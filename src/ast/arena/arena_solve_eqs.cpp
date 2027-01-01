/*++
Copyright (c) 2026 Microsoft Corporation
--*/
#include "ast/arena/arena_solve_eqs.h"
#include "ast/arena/arena_node_set.h"
#include "ast/ast_util.h"
#include "params/tactic_params.hpp"
#include "util/hash.h"
#include "util/map.h"
#include <algorithm>
#include <map>
#include <stdexcept>
#include <tuple>
#include <bit>
#include <optional>
#include <unordered_map>
#include <vector>

namespace arena {

struct solve_eqs_arena::trial {
    solve_eqs_arena& solver;
    checkpoint saved;
    bool committed = false;
    explicit trial(solve_eqs_arena& s): solver(s), saved(s.mark()) { ++s.m_open_trials; }
    ~trial() {
        --solver.m_open_trials;
        if (!committed) solver.rollback(saved);
    }
};

solve_eqs_arena::solve_eqs_arena(ast_manager& m, params_ref const& p):
    m_arena(m), b(m_arena, p), m_assertions(m, m_arena), m_rewriter(m_arena, p), m_params(p), m_arena_params(m_params) {
    register_solve_eqs_plugins(m_plugins, p);
}

solve_eqs_arena::checkpoint solve_eqs_arena::mark() const {
    return {m_assertions.mark(), m_definitions.size(), m_dropped.size(), m_steps};
}

void solve_eqs_arena::rollback(checkpoint const& c) {
    shrink_dropped(c.dropped);
    m_definitions.shrink(c.definitions);
    m_assertions.rollback(c.assertions);
    m_steps = c.steps;
}

void solve_eqs_arena::add_dropped(unsigned i) {
    SASSERT(!m_definitions[i].is_dropped);
    m_dropped.push_back(i);
    m_definitions[i].is_dropped = true;
    ++m_dropped_slots.insert_if_not_there(m_definitions[i].slot, 0);
}

void solve_eqs_arena::shrink_dropped(unsigned n) {
    while (m_dropped.size() > n) {
        auto& d = m_definitions[m_dropped.back()];
        d.is_dropped = false;
        auto& count = m_dropped_slots.find_core(d.slot)->get_data().m_value;
        if (--count == 0) m_dropped_slots.erase(d.slot);
        m_dropped.pop_back();
    }
}

void solve_eqs_arena::push() {
    m_assertions.push();
    m_scopes.push_back({m_definitions.size(), m_dropped.size(), m_policies.size()});
}

void solve_eqs_arena::pop(unsigned n) {
    if (n > m_scopes.size()) throw std::invalid_argument("arena equation scope underflow");
    if (!n) return;
    auto s = m_scopes[m_scopes.size() - n];
    shrink_dropped(s.dropped);
    m_definitions.shrink(s.definitions);
    m_policies.shrink(s.policies);
    m_assertions.pop(n);
    m_scopes.shrink(m_scopes.size() - n);
}

bool solve_eqs_arena::is_variable(node_id n) const {
    return m_arena.get_kind(n) == AST_APP && !m_arena.num_args(n) && is_symbol(m_arena.get_decl(n));
}

bool solve_eqs_arena::is_symbol(func_decl* decl) const {
    return decl->get_arity() == 0 && decl->get_family_id() == null_family_id && !decl->is_polymorphic();
}

void solve_eqs_arena::set_policy(expr* variable, policy tag) {
    if (!variable || !is_uninterp_const(variable) || to_app(variable)->get_decl()->is_polymorphic())
        throw std::invalid_argument("arena elimination policies require monomorphic constants");
    auto* symbol = to_app(variable)->get_decl();
    if (tag == policy::keep)
        for (auto i : m_dropped)
            if (m_definitions[i].symbol == symbol)
                throw std::invalid_argument("cannot keep a symbol after dropping its definition");
    m_policies.push_back({func_decl_ref(symbol, b.m), tag});
}

solve_eqs_arena::policy solve_eqs_arena::get_policy(func_decl* symbol) const {
    for (unsigned i = m_policies.size(); i-- > 0;)
        if (m_policies[i].symbol == symbol) return m_policies[i].tag;
    return arena_solve_eqs_params(m_params).keep_others() ? policy::keep : policy::may;
}

void solve_eqs_arena::step() {
    if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
    if (m_steps >= m_arena_params.max_steps())
        throw rewriter_exception(Z3_MAX_STEPS_MSG);
    ++m_steps;
}

bool solve_eqs_arena::ground(node_id n, bool binders, node_set* closed) {
    struct item { node_id n; unsigned depth; };
    vector<item> todo{{n, 0}};
    u64_map<bool> seen;
    // Nodes outside every binder: whether they are closed does not depend on the context.
    vector<node_id> outer;
    while (!todo.empty()) {
        if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
        auto [n, depth] = todo.back(); todo.pop_back();
        if (closed && depth == 0) {
            if (closed->contains(n)) continue;
            outer.push_back(n);
        }
        uint64_t key = (uint64_t(n.index) << 32) | depth;
        if (seen.contains(key)) continue;
        seen.insert(key, true);
        ++m_stats.ground_visits;
        auto kind = m_arena.get_kind(n);
        if (kind == AST_VAR) {
            if (m_arena.get_var_index(n) >= depth) return false;
            continue;
        }
        if (kind == AST_QUANTIFIER) {
            if (!binders || depth > UINT_MAX - m_arena.num_decls(n)) return false;
            depth += m_arena.num_decls(n);
        }
        for (auto child : b.args_view(n)) todo.push_back({child, depth});
    }
    if (closed)
        for (auto m : outer) closed->insert(m);
    return true;
}

uint64_t const* solve_eqs_arena::signature(node_id root) const {
    auto& idx = *m_occurs;
    auto key_bit = [&](node_id n, uint64_t* w) {
        if (is_variable(n)) {
            unsigned k = m_arena.get_decl(n)->get_id() & 255;
            w[k / 64] |= uint64_t(1) << (k % 64);
        }
        else if (idx.terms) {
            unsigned k = structural_hash(n, idx.hashes) & 255;
            w[k / 64] |= uint64_t(1) << (k % 64);
        }
    };
    if (idx.slot[root] == UINT_MAX) {
        struct frame { node_id n; unsigned next = 0; };
        vector<frame> todo{{root}};
        while (!todo.empty()) {
            if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
            auto& f = todo.back();
            auto args = b.args_view(f.n);
            if (f.next < args.size()) {
                auto child = args[f.next++];
                if (idx.slot[child] == UINT_MAX) todo.push_back({child});
                continue;
            }
            auto n = f.n;
            todo.pop_back();
            if (idx.slot[n] != UINT_MAX) continue;
            ++m_stats.graph_visits;
            uint64_t w[4] = {0, 0, 0, 0};
            key_bit(n, w);
            for (auto child : b.args_view(n)) {
                unsigned s = idx.slot[child];
                for (unsigned i = 0; i < 4; ++i) w[i] |= idx.words[4 * s + i];
            }
            idx.slot[n] = idx.words.size() / 4;
            for (unsigned i = 0; i < 4; ++i) idx.words.push_back(w[i]);
        }
    }
    return idx.words.data() + 4 * idx.slot[root];
}

bool solve_eqs_arena::occurs(node_id variable, node_id term) const {
    unsigned key = UINT_MAX;
    if (m_occurs && (is_variable(variable) || m_occurs->terms)) {
        key = (is_variable(variable) ? m_arena.get_decl(variable)->get_id()
                                      : structural_hash(variable, m_occurs->hashes)) & 255;
        if (!(signature(term)[key / 64] & (uint64_t(1) << (key % 64)))) return false;
    }
    vector<node_id> todo{term};
    node_set seen;
    while (!todo.empty()) {
        if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
        auto n = todo.back(); todo.pop_back();
        ++m_stats.occurs_visits;
        if (b.equal(n, variable)) return true;
        if (seen.contains(n)) continue;
        seen.insert(n);
        for (auto child : b.args_view(n))
            if (key == UINT_MAX || (signature(child)[key / 64] & (uint64_t(1) << (key % 64))))
                todo.push_back(child);
    }
    return false;
}

void solve_eqs_arena::collect_symbols(node_id root, ptr_vector<func_decl>& symbols) const {
    node_set seen;
    obj_hashtable<func_decl> present;
    for (auto* s : symbols) present.insert(s);
    collect_symbols(root, symbols, seen, present);
}

void solve_eqs_arena::collect_symbols(node_id root, ptr_vector<func_decl>& symbols, node_set& seen,
                                      obj_hashtable<func_decl>& present) const {
    vector<node_id> todo{root};
    while (!todo.empty()) {
        if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
        auto n = m_arena.find(todo.back()); todo.pop_back();
        if (seen.contains(n)) continue;
        seen.insert(n);
        if (is_variable(n) && !present.contains(m_arena.get_decl(n))) {
            present.insert(m_arena.get_decl(n));
            symbols.push_back(m_arena.get_decl(n));
        }
        for (auto child : b.args_view(n)) todo.push_back(child);
    }
}

unsigned solve_eqs_arena::structural_hash(node_id root, node_index_map<unsigned>& memo) const {
    root = m_arena.find(root);
    unsigned h = 0;
    if (memo.find(root.index, h)) return h;
    vector<node_id> todo{root};
    while (!todo.empty()) {
        if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
        auto n = todo.back();
        if (memo.contains(n.index)) { todo.pop_back(); continue; }
        auto args = b.args_view(n);
        bool ready = true;
        for (auto child : args) {
            child = m_arena.find(child);
            if (!memo.contains(child.index)) { todo.push_back(child); ready = false; }
        }
        if (!ready) continue;
        todo.pop_back();
        auto kind = m_arena.get_kind(n);
        // Quantifiers compare by binder (same_binder), so only their kind and arity are hashed.
        unsigned key = kind == AST_VAR ? m_arena.get_var_index(n) :
                       kind == AST_QUANTIFIER ? 0 : m_arena.get_decl(n)->get_id();
        unsigned hn = hash_u_u(static_cast<unsigned>(kind), hash_u_u(key, args.size()));
        for (auto child : args) hn = combine_hash(hn, memo[m_arena.find(child).index]);
        memo.insert(n.index, hn);
    }
    return memo[root.index];
}

// Use counts of the candidate variables outside their own assertions, exactly as one walk
// per assertion would count them, from one pass over the query:
// count(r, i) = #edges p -> r with p reachable from assertion i (+1 if r is root i), and
// uses = sum_i count(r, i) - count(r, own assertion), summed over the representatives
// structurally equal to a term variable or over the occurrences of an atom's symbol.
// Each node gets a bitset of the assertions that reach it (one union pass in topological
// order): totals are popcounts and own counts are bit tests. Assertions are processed in
// chunks of words whose bitsets fit a bound, so the cost is (edges * assertions / 64) word
// operations for any query; per-assertion walks were quadratic on assertions that share a
// large DAG (sage/app7: 24M visits). Representatives and symbols are numbered densely;
// totals and incoming edges (CSR, parent position or nodes.size() + slot) are arrays.
void solve_eqs_arena::count_uses(vector<proposal>& ps, unsigned max_occs) {
    if (ps.empty()) return;
    bool const has_terms = std::any_of(ps.begin(), ps.end(), [&](proposal const& p) {
        return !is_variable(p.candidate.variable);
    });
    node_set seen;
    svector<node_id> post;
    struct frame { node_id n; unsigned next = 0; };
    vector<frame> todo;
    unsigned_vector slots;
    svector<node_id> roots;
    for (unsigned i = 0; i < num_assertions(); ++i) {
        auto const& v = m_assertions.at(m_assertions.current(i));
        if (v.retained) continue;
        auto root = m_arena.find(v.node);
        slots.push_back(i);
        roots.push_back(root);
        if (seen.contains(root)) continue;
        seen.insert(root);
        todo.push_back({root});
        while (!todo.empty()) {
            if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
            auto& f = todo.back();
            auto args = b.args_view(f.n);
            if (f.next < args.size()) {
                auto child = args[f.next++];
                if (!seen.contains(child)) { seen.insert(child); todo.push_back({child}); }
                continue;
            }
            post.push_back(f.n);
            todo.pop_back();
        }
    }
    unsigned count = post.size();
    node_vector<unsigned> number(UINT_MAX);
    vector<node_id> nodes;                       // parents before children
    for (unsigned k = count; k-- > 0;) {
        number[post[k]] = nodes.size();
        nodes.push_back(post[k]);
    }
    node_vector<unsigned> term_id(UINT_MAX);     // representative -> dense id
    vector<node_id> term_reps;
    u_map<unsigned> atom_id;                     // symbol id -> dense id
    auto term_of = [&](node_id child) {
        auto r = m_arena.find(child);
        unsigned& t = term_id[r];
        if (t == UINT_MAX) { t = term_reps.size(); term_reps.push_back(r); }
        return t;
    };
    auto atom_of = [&](node_id child) -> unsigned {
        if (!is_variable(child)) return UINT_MAX;
        unsigned next = atom_id.size();
        return atom_id.insert_if_not_there(m_arena.get_decl(child)->get_id(), next);
    };
    // Every child and root is a census node: its atom and term ids are computed once per
    // node, not once per incoming edge, and edges read them through the child position.
    unsigned_vector node_atom(count, UINT_MAX), node_term(has_terms ? count : 0, UINT_MAX);
    for (unsigned k = 0; k < count; ++k) {
        node_atom[k] = atom_of(nodes[k]);
        if (has_terms) node_term[k] = term_of(nodes[k]);
    }
    // Edges in node order (child position) and (dense id, parent) pairs.
    unsigned_vector edge_begin, edge_child;
    svector<std::pair<unsigned, unsigned>> term_pairs, atom_pairs;
    for (unsigned k = 0; k < count; ++k) {
        edge_begin.push_back(edge_child.size());
        for (auto child : b.args_view(nodes[k])) {
            unsigned c = number[child];
            unsigned a = node_atom[c];
            edge_child.push_back(c);
            if (has_terms) term_pairs.push_back({node_term[c], k});
            if (a != UINT_MAX) atom_pairs.push_back({a, k});
        }
    }
    edge_begin.push_back(edge_child.size());
    unsigned_vector root_term, root_atom;
    for (unsigned s = 0; s < slots.size(); ++s) {
        root_atom.push_back(node_atom[number[roots[s]]]);
        if (has_terms) {
            root_term.push_back(node_term[number[roots[s]]]);
            term_pairs.push_back({root_term.back(), count + slots[s]});
        }
        if (root_atom.back() != UINT_MAX) atom_pairs.push_back({root_atom.back(), count + slots[s]});
    }
    auto group = [](svector<std::pair<unsigned, unsigned>> const& pairs, unsigned ids,
                    unsigned_vector& begin, unsigned_vector& edges) {
        begin.resize(ids + 1, 0);
        for (auto const& [id, parent] : pairs) ++begin[id + 1];
        for (unsigned i = 0; i < ids; ++i) begin[i + 1] += begin[i];
        unsigned_vector next(begin);
        edges.resize(pairs.size());
        for (auto const& [id, parent] : pairs) edges[next[id]++] = parent;
    };
    unsigned_vector term_begin, term_edges, atom_begin, atom_edges;
    group(atom_pairs, atom_id.size(), atom_begin, atom_edges);
    // As in legacy solve-eqs, the cap counts DAG parent edges and root occurrences,
    // not per-assertion reachability. Apply it before computing the latter.
    if (max_occs != UINT_MAX) {
        unsigned live = 0;
        for (unsigned i = 0; i < ps.size(); ++i) {
            auto& p = ps[i];
            auto variable = p.candidate.variable;
            unsigned a;
            if (p.tag != policy::must && is_variable(variable) &&
                atom_id.find(m_arena.get_decl(variable)->get_id(), a) &&
                atom_begin[a + 1] - atom_begin[a] > max_occs)
                continue;
            if (live != i) ps[live] = std::move(p);
            ++live;
        }
        ps.shrink(live);
        if (ps.empty()) return;
    }
    if (has_terms) group(term_pairs, term_reps.size(), term_begin, term_edges);
    svector<uint64_t> term_total(term_reps.size(), uint64_t(0)), atom_total(atom_id.size(), uint64_t(0));
    for (unsigned s = 0; s < slots.size(); ++s) {
        if (has_terms) ++term_total[root_term[s]];
        if (root_atom[s] != UINT_MAX) ++atom_total[root_atom[s]];
    }
    // The dense ids each proposal counts: the structurally equal representatives of a term
    // variable (hashed children first with structural_hash's formula), or its atom's symbol.
    // Hashes of the census nodes live in a dense array; the memo serves only nodes outside it.
    node_index_map<unsigned> hashes;
    unsigned_vector h;
    auto hash_of = [&](node_id n) {
        n = m_arena.find(n);
        unsigned k = number[n];
        return k != UINT_MAX ? h[k] : structural_hash(n, hashes);
    };
    if (has_terms) {
        h.resize(count, 0u);
        for (unsigned k = count; k-- > 0;) {
            auto n = nodes[k];
            auto kind = m_arena.get_kind(n);
            unsigned key = kind == AST_VAR ? m_arena.get_var_index(n) :
                           kind == AST_QUANTIFIER ? 0 : m_arena.get_decl(n)->get_id();
            auto args = b.args_view(n);
            unsigned hn = hash_u_u(static_cast<unsigned>(kind), hash_u_u(key, args.size()));
            for (auto child : args) hn = combine_hash(hn, h[number[m_arena.find(child)]]);
            h[k] = hn;
        }
    }
    svector<std::pair<unsigned, unsigned>> buckets;   // (hash, term id), sorted by hash
    for (unsigned t = 0; t < term_reps.size(); ++t) buckets.push_back({hash_of(term_reps[t]), t});
    std::stable_sort(buckets.begin(), buckets.end(), [](auto const& x, auto const& y) { return x.first < y.first; });
    vector<unsigned_vector> ids(ps.size());
    for (unsigned q = 0; q < ps.size(); ++q) {
        auto variable = ps[q].candidate.variable;
        if (is_variable(variable)) {
            unsigned a;
            if (atom_id.find(m_arena.get_decl(variable)->get_id(), a)) ids[q].push_back(a);
            continue;
        }
        unsigned hv = hash_of(variable);
        auto it = std::lower_bound(buckets.begin(), buckets.end(), hv,
                                   [](auto const& x, unsigned h) { return x.first < h; });
        for (; it != buckets.end() && it->first == hv; ++it)
            if (b.equal(term_reps[it->second], variable)) ids[q].push_back(it->second);
    }

    svector<bool> wanted_terms(term_reps.size(), false), wanted_atoms(atom_id.size(), false);
    for (unsigned q = 0; q < ps.size(); ++q) {
        auto& wanted = is_variable(ps[q].candidate.variable) ? wanted_atoms : wanted_terms;
        for (unsigned id : ids[q]) wanted[id] = true;
    }
    auto counts_atom = [&](unsigned e) {
        unsigned a = node_atom[edge_child[e]];
        return a != UINT_MAX && wanted_atoms[a];
    };
    auto counts_term = [&](unsigned e) {
        return has_terms && wanted_terms[node_term[edge_child[e]]];
    };
    // An edge needs assertion reachability only if it counts a candidate use or
    // leads to another such edge. Number the needed parents children-first.
    unsigned_vector reach_id(count, UINT_MAX), active_begin, active_edges;
    for (unsigned k = count; k-- > 0;) {
        unsigned start = active_edges.size();
        for (unsigned e = edge_begin[k]; e < edge_begin[k + 1]; ++e)
            if (reach_id[edge_child[e]] != UINT_MAX || counts_atom(e) || counts_term(e))
                active_edges.push_back(e);
        if (active_edges.size() != start) {
            reach_id[k] = active_begin.size();
            active_begin.push_back(start);
        }
    }
    unsigned active = active_begin.size();
    active_begin.push_back(active_edges.size());
    svector<uint64_t> own(ps.size(), uint64_t(0));
    unsigned words = (num_assertions() + 63) / 64;
    unsigned chunk = std::max(1u, std::min(words, static_cast<unsigned>((1u << 22) / std::max(1u, active))));
    svector<uint64_t> reach;
    uint64_t visits = count;
    for (unsigned base = 0; base < words; base += chunk) {
        unsigned w = std::min(chunk, words - base);
        reach.reset();
        reach.resize(uint64_t(active) * w, 0);
        for (unsigned s = 0; s < slots.size(); ++s) {
            unsigned i = slots[s];
            if (i / 64 < base || i / 64 >= base + w) continue;
            unsigned row = reach_id[number[roots[s]]];
            if (row != UINT_MAX)
                reach[uint64_t(row) * w + i / 64 - base] |= uint64_t(1) << (i % 64);
        }
        for (unsigned k = active; k-- > 0;) {
            if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
            uint64_t const* bits = reach.data() + uint64_t(k) * w;
            uint64_t weight = 0;
            for (unsigned j = 0; j < w; ++j) weight += std::popcount(bits[j]);
            if (!weight) continue;
            for (unsigned l = active_begin[k]; l < active_begin[k + 1]; ++l) {
                unsigned e = active_edges[l];
                ++visits;
                unsigned row = reach_id[edge_child[e]];
                if (row != UINT_MAX) {
                    uint64_t* target = reach.data() + uint64_t(row) * w;
                    for (unsigned j = 0; j < w; ++j) target[j] |= bits[j];
                }
                if (counts_term(e)) term_total[node_term[edge_child[e]]] += weight;
                if (counts_atom(e)) {
                    auto& total = atom_total[node_atom[edge_child[e]]];
                    if (total > UINT64_MAX - weight) throw std::overflow_error("arena atom use count overflow");
                    total += weight;
                }
            }
        }
        for (unsigned q = 0; q < ps.size(); ++q) {
            unsigned except = ps[q].slot;
            if (except / 64 < base || except / 64 >= base + w) continue;
            bool atom = is_variable(ps[q].candidate.variable);
            auto const& begin = atom ? atom_begin : term_begin;
            auto const& edges = atom ? atom_edges : term_edges;
            for (unsigned id : ids[q])
                for (unsigned k = begin[id]; k < begin[id + 1]; ++k) {
                    unsigned e = edges[k];
                    if (e >= count ? e - count == except
                                   : (reach[uint64_t(reach_id[e]) * w + except / 64 - base] >> (except % 64)) & 1)
                        ++own[q];
                }
        }
    }
    for (unsigned q = 0; q < ps.size(); ++q) {
        bool atom = is_variable(ps[q].candidate.variable);
        uint64_t total = 0;
        for (unsigned id : ids[q]) total += atom ? atom_total[id] : term_total[id];
        ps[q].uses = static_cast<unsigned>(std::min<uint64_t>(UINT_MAX, total - own[q]));
    }
    m_stats.term_use_visits += visits;
    m_stats.atom_use_visits += visits;
}

vector<solve_eqs_arena::proposal> solve_eqs_arena::candidates() {
    vector<proposal> result;
    // Assertions share subterms; each one is checked for free variables once. Without any
    // bound-variable node in the arena (QF queries), every assertion is closed.
    node_set closed;
    bool vars = m_arena.has_vars();
    for (unsigned i = 0; i < num_assertions(); ++i) {
        auto const& v = m_assertions.at(m_assertions.current(i));
        if (v.retained) continue;
        auto n = m_arena.find(v.node);
        if ((vars && !ground(n, true, &closed)) || b.is_true(n) || b.is_false(n)) continue;
        for (unsigned j = 0; j < m_plugins.size(); ++j) {
            vector<solve_eqs_plugin::candidate> choices;
            m_plugins[j]->get_candidates(b, n, choices);
            for (auto& c : choices) {
                proposal p{i, j, n, std::move(c)};
                if (is_variable(p.candidate.variable)) p.tag = get_policy(m_arena.get_decl(p.candidate.variable));
                if (p.tag == policy::keep) continue;
                result.push_back(std::move(p));
            }
        }
    }
    unsigned max_occs = m_params.get_uint("solve_eqs_max_occs", tactic_params(m_params).solve_eqs_max_occs());
    count_uses(result, max_occs);
    bool drop_defs = arena_solve_eqs_params(m_params).drop_defs();
    unsigned live = 0;
    for (unsigned i = 0; i < result.size(); ++i) {
        auto& p = result[i];
        if (!p.uses && !(is_variable(p.candidate.variable) && (p.tag == policy::must || drop_defs)))
            continue;
        m_plugins[p.plugin]->term_leaves(b, p.equation, p.candidate, p.leaves);
        if (live != i) result[live] = std::move(p);
        ++live;
    }
    result.shrink(live);
    // Term keys are hashed into the signatures only if some candidate variable needs them;
    // this must be known before the first signature is computed.
    if (m_occurs)
        for (auto const& p : result) m_occurs->terms |= !is_variable(p.candidate.variable);
    unsigned kept = 0;
    for (unsigned i = 0; i < result.size(); ++i) {
        auto& p = result[i];
        bool cyclic = false;
        for (auto leaf : p.leaves) cyclic |= occurs(p.candidate.variable, leaf);
        if (cyclic) { ++m_stats.self_cyclic; continue; }
        if (kept != i) result[kept] = std::move(p);
        ++kept;
    }
    result.shrink(kept);
    return result;
}

bool solve_eqs_arena::order(vector<proposal> const& choices, unsigned_vector const& plan,
                          unsigned_vector& ordered, unsigned_vector& cycle) const {
    unsigned size = plan.size();
    ++m_stats.order_calls;
    if (arena_solve_eqs_params(m_params).phase_graph()) {
        // One Tarjan pass over the plan's dependency graph instead of a leaf-cone walk per
        // item: vertices are plan items and query nodes; item i -> its leaves, node -> its
        // children, and a node equal to the variable of item j -> j. Items on a nontrivial
        // SCC form a cycle; otherwise items complete dependency-first. DFS starts at items
        // in plan order, so independent items keep plan order.
        u_map<unsigned> atom_item;
        node_index_map<unsigned> hashes;
        u_map<unsigned_vector> term_items;
        for (unsigned i = 0; i < size; ++i) {
            auto variable = choices[plan[i]].candidate.variable;
            if (is_variable(variable)) atom_item.insert(m_arena.get_decl(variable)->get_id(), i);
            else term_items.insert_if_not_there(structural_hash(variable, hashes), {}).push_back(i);
        }
        auto item_of = [&](node_id n) {
            unsigned j;
            if (is_variable(n)) return atom_item.find(m_arena.get_decl(n)->get_id(), j) ? j : UINT_MAX;
            if (term_items.empty()) return UINT_MAX;
            auto* bucket = term_items.find_core(structural_hash(n, hashes));
            if (bucket)
                for (unsigned k : bucket->get_data().m_value)
                    if (b.equal(n, choices[plan[k]].candidate.variable)) return k;
            return UINT_MAX;
        };
        unsigned const unvisited = UINT_MAX;
        node_vector<unsigned> vertex(unvisited);
        vector<node_id> nodes;
        unsigned_vector index(size, unvisited), low(size, unvisited);
        svector<bool> on_stack(size, false);
        auto vertex_of = [&](node_id n) {
            unsigned& v = vertex[n];
            if (v == unvisited) {
                v = size + nodes.size();
                nodes.push_back(n);
                index.push_back(unvisited); low.push_back(unvisited); on_stack.push_back(false);
            }
            return v;
        };
        struct frame { unsigned v, next = 0; bool item_edge = false; };
        vector<frame> todo;
        unsigned_vector stack;
        unsigned counter = 0;
        auto enter = [&](unsigned v) {
            index[v] = low[v] = counter++;
            stack.push_back(v);
            on_stack[v] = true;
            todo.push_back({v});
            ++m_stats.graph_visits;
        };
        ordered.reset(); cycle.reset();
        for (unsigned root = 0; root < size; ++root) {
            if (index[root] != unvisited) continue;
            enter(root);
            while (!todo.empty()) {
                if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
                unsigned v = todo.back().v, next = unvisited;
                if (v < size) {
                    auto const& leaves = choices[plan[v]].leaves;
                    if (todo.back().next < leaves.size()) next = vertex_of(leaves[todo.back().next++]);
                }
                else {
                    auto n = nodes[v - size];
                    if (!todo.back().item_edge) {
                        todo.back().item_edge = true;
                        next = item_of(n);
                    }
                    if (next == unvisited) {
                        auto args = b.args_view(n);
                        if (todo.back().next < args.size()) next = vertex_of(args[todo.back().next++]);
                    }
                }
                if (next != unvisited) {
                    if (index[next] == unvisited) enter(next);
                    else if (on_stack[next]) low[v] = std::min(low[v], index[next]);
                    continue;
                }
                todo.pop_back();
                if (!todo.empty()) low[todo.back().v] = std::min(low[todo.back().v], low[v]);
                if (low[v] != index[v]) continue;
                bool nontrivial = stack.back() != v;
                unsigned member;
                do {
                    member = stack.back(); stack.pop_back();
                    on_stack[member] = false;
                    if (member >= size) continue;
                    if (nontrivial) cycle.push_back(plan[member]);
                    else ordered.push_back(plan[member]);
                } while (member != v);
                if (!cycle.empty()) { ordered.reset(); return false; }
            }
        }
        return true;
    }
    vector<unsigned_vector> edges, reverse;
    edges.resize(size); reverse.resize(size);
    u_map<unsigned> atoms;
    unsigned_vector terms;
    for (unsigned i = 0; i < size; ++i) {
        auto variable = choices[plan[i]].candidate.variable;
        if (is_variable(variable)) atoms.insert(m_arena.get_decl(variable)->get_id(), i);
        else terms.push_back(i);
    }
    for (unsigned i = 0; i < size; ++i) {
        vector<node_id> todo(choices[plan[i]].leaves);
        node_set seen;
        uint_set dependencies;
        while (!todo.empty()) {
            if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
            auto n = todo.back(); todo.pop_back();
            if (seen.contains(n)) continue;
            seen.insert(n);
            m_stats.order_visits += 1 + terms.size();
            unsigned dependency;
            if (is_variable(n) && atoms.find(m_arena.get_decl(n)->get_id(), dependency)) dependencies.insert(dependency);
            for (unsigned j : terms)
                if (b.equal(n, choices[plan[j]].candidate.variable)) dependencies.insert(j);
            for (auto child : b.args_view(n)) todo.push_back(child);
        }
        for (unsigned j : dependencies) { edges[i].push_back(j); reverse[j].push_back(i); }
    }
    // Kosaraju's two iterative walks also produce dependency-first commit order.
    svector<bool> seen(size, false);
    unsigned_vector finished;
    struct frame { unsigned node, next = 0; };
    vector<frame> todo;
    for (unsigned i = 0; i < size; ++i) {
        if (seen[i]) continue;
        seen[i] = true; todo.push_back({i});
        while (!todo.empty()) {
            if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
            auto& f = todo.back();
            if (f.next == edges[f.node].size()) { finished.push_back(f.node); todo.pop_back(); }
            else {
                unsigned child = edges[f.node][f.next++];
                if (!seen[child]) { seen[child] = true; todo.push_back({child}); }
            }
        }
    }
    seen.reset(); seen.resize(size, false);
    cycle.reset(); ordered.reset();
    for (unsigned i = finished.size(); i-- > 0;) {
        unsigned root = finished[i];
        if (seen[root]) continue;
        unsigned_vector component, stack;
        stack.push_back(root); seen[root] = true;
        while (!stack.empty()) {
            if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
            unsigned n = stack.back(); stack.pop_back(); component.push_back(n);
            for (unsigned child : reverse[n])
                if (!seen[child]) { seen[child] = true; stack.push_back(child); }
        }
        if (component.size() > 1 || edges[root].contains(root)) {
            for (unsigned n : component) cycle.push_back(plan[n]);
            return false;
        }
    }
    for (unsigned n : finished) ordered.push_back(plan[n]);
    return true;
}

unsigned solve_eqs_arena::apply(vector<proposal> const& choices, unsigned_vector const& ordered, bool speculative,
                                rewrite_arena::checkpoint const* since) {
    struct item { unsigned proposal; node_id term; symbol rule; };
    vector<item> items;
    // Costed trials stack accepted choices, which can rewrite the structure along a later
    // choice's path. Solving reads that structure, so a changed path is enumerated again
    // from the current equation: the candidate is solved only if it is still offered.
    auto intact = [&](proposal const& p) {
        auto const& c = p.candidate;
        if (c.nodes.empty()) return true;
        if (c.nodes.size() != c.path.size()) return false;
        auto n = p.equation;
        for (unsigned k = 0; k < c.path.size(); ++k) {
            if (c.path[k] >= m_arena.num_args(n) || m_arena.arg(n, c.path[k]) != c.nodes[k]) return false;
            n = c.nodes[k];
        }
        return !m_arena.is_replaced(n);
    };
    vector<solve_eqs_plugin::candidate> fresh;
    auto current = [&](proposal const& p) -> solve_eqs_plugin::candidate const* {
        if (intact(p)) return &p.candidate;
        if (m_arena.is_replaced(p.candidate.variable)) return nullptr;
        fresh.reset();
        m_plugins[p.plugin]->get_candidates(b, m_arena.find(p.equation), fresh);
        for (auto const& c : fresh)
            if (c.variable == p.candidate.variable && c.path == p.candidate.path && c.rank == p.candidate.rank)
                return &c;
        return nullptr;
    };
    for (unsigned i : ordered) {
        auto const& p = choices[i];
        auto const* c = current(p);
        if (!c) {
            ++m_stats.declined;
            continue;
        }
        symbol rule;
        auto term = m_plugins[p.plugin]->solve(b, m_arena.find(p.equation), *c, rule);
        // The candidate's leaves were acyclic, but the constructed term is checked as well:
        // an invalid solved form is declined, leaving its equation in place.
        if (b.equal(p.candidate.variable, term) || occurs(p.candidate.variable, term)) {
            ++m_stats.declined;
            continue;
        }
        items.push_back({i, term, rule});
    }
    for (auto const& item : items) {
        if (!item.rule.is_null()) {
            auto const& p = choices[item.proposal];
            auto solved = b.mk_basic(OP_EQ, {p.candidate.variable, item.term});
            m_arena.replace(p.equation, solved, item.rule);
            if (!speculative) ++m_stats.orientations;
        }
    }
    unsigned count = 0;
    for (auto const& item : items) {
        auto const& p = choices[item.proposal];
        auto const& v = m_assertions.at(m_assertions.current(p.slot));
        if (v.retained || m_arena.is_replaced(p.candidate.variable)) continue;
        auto variable = m_arena.find(p.candidate.variable), term = m_arena.find(item.term);
        if (b.equal(variable, term)) continue;
        // An earlier item of this batch can substitute into a compound variable (edges retarget
        // on replace), e.g. y := -2 turns the atom (= y -2) into (= -2 -2). Defining that stale
        // node would hide it from normalization; decline it and let normalization reduce it.
        if (!is_variable(variable) && m_arena.num_args(variable)) {
            auto mark = m_arena.mark();
            node_id reduced;
            symbol r;
            bool stale = m_rewriter.reduce_node(variable, reduced, r) && !b.equal(variable, reduced);
            m_arena.rollback(mark);
            if (stale) {
                ++m_stats.declined;
                continue;
            }
        }
        step();
        definition d{p.slot, 0, m_arena.proof_version(variable), m_arena.proof_version(term),
                     is_variable(variable) ? m_arena.get_decl(variable) : nullptr, {}};
        // Retaining the equation drops its root before the replacement adds the variable's
        // uses to the term. If the term is reachable only through the equation, its query
        // count would fall to zero and be restored, each time walking its cone, which on
        // chained definitions spans all earlier ones (quadratic). A temporary root keeps it.
        unsigned pin = m_arena.add_root(term);
        m_assertions.refresh(p.slot);
        d.assertion = m_assertions.retain(p.slot);
        d.term_node = term;
        // A compound variable cannot be dropped, so its definition is exported. Keep its
        // arguments in the query: they stay normalized, and lookahead and sharing see them.
        if (!d.symbol && m_arena.get_kind(variable) == AST_APP && m_arena.num_args(variable)) {
            d.arg_roots = m_arena.num_root_slots();
            d.num_arg_roots = m_arena.num_args(variable);
            for (unsigned k = 0; k < m_arena.num_args(variable); ++k)
                m_arena.add_root(m_arena.arg(variable, k));
        }
        m_definitions.push_back(std::move(d));
        m_arena.replace_asserted(variable, term, m_definitions.back().assertion);
        m_arena.remove_root(pin);
        // An incremental commit reads this phase's journal; normalize forgets it afterwards.
        if (!speculative && !since && permanent_now()) m_arena.forget_undo();
        ++count;
    }
    normalize(since, speculative);
    if (!speculative) m_stats.substitutions += count;
    return count;
}

bool solve_eqs_arena::phase() {
    // Occurrence signatures stay valid until the first replacement: they serve the candidate
    // filter and the final apply, not the trials (whose replacements are rolled back).
    occurs_index index;
    bool indexed = arena_solve_eqs_params(m_params).phase_graph();
    struct occurs_scope {
        occurs_index*& slot;
        ~occurs_scope() { slot = nullptr; }
    } scope{m_occurs};
    m_occurs = indexed ? &index : nullptr;
    auto choices = candidates();
    if (choices.empty()) return false;
    using priority = solve_eqs_plugin::priority;
    bool costed = arena_solve_eqs_params(m_params).cost() && !m_cost_exhausted;
    unsigned_vector plan, ordered, cycle;
    cost expected_cost;
    bool verify_cost = false;
    // Choices name the slots present now. Accepted (stacked) trials stay applied, and their
    // normalization can flatten a rewritten assertion into new slots; those wait for the next
    // phase, so per-slot tables and loops are bounded by this count, not num_assertions().
    unsigned const num_slots = num_assertions();
    svector<bool> theory(num_slots, false);
    for (auto const& p : choices)
        if (p.candidate.rank == priority::theory) theory[p.slot] = true;
    svector<bool> blocked(choices.size(), false);
    // Slots and variables of the plan are indexed: checking each choice against the whole
    // plan was quadratic in the number of definitions.
    svector<bool> plan_slots(num_slots, false);
    node_index_map<unsigned> hashes;
    u_map<unsigned_vector> plan_variables;
    auto add_plan = [&](unsigned i) {
        plan.push_back(i);
        plan_slots[choices[i].slot] = true;
        plan_variables.insert_if_not_there(structural_hash(choices[i].candidate.variable, hashes), {}).push_back(i);
    };
    auto reset_plan = [&] {
        for (unsigned j : plan) plan_slots[choices[j].slot] = false;
        plan.reset();
        plan_variables.reset();
    };
    auto compatible = [&](unsigned i) {
        if (plan_slots[choices[i].slot]) return false;
        auto* same = plan_variables.find_core(structural_hash(choices[i].candidate.variable, hashes));
        if (same)
            for (unsigned j : same->get_data().m_value)
                if (b.equal(choices[i].candidate.variable, choices[j].candidate.variable))
                    return false;
        return true;
    };
    if (!costed || !m_cost) {
        while (true) {
            reset_plan();
            for (bool required : {true, false})
                for (auto rank : {priority::definition, priority::theory, priority::term})
                    for (bool written : {true, false}) {
                        if (costed && !required && rank != priority::definition) continue;
                        for (unsigned i = 0; i < choices.size(); ++i) {
                            auto const& p = choices[i];
                            if (costed && !required && !written && theory[p.slot]) continue;
                            if (!blocked[i] && p.candidate.rank == rank && p.candidate.written == written &&
                                (p.tag == policy::must) == required && compatible(i)) add_plan(i);
                        }
                    }
            if (order(choices, plan, ordered, cycle)) break;
            unsigned loser = cycle[0];
            for (unsigned i : cycle)
                if ((choices[loser].tag == policy::must && choices[i].tag != policy::must) ||
                    (choices[loser].tag == choices[i].tag && choices[i].uses <= choices[loser].uses)) loser = i;
            blocked[loser] = true;
            ++m_stats.cycle_breaks;
        }
    }
    if (plan.empty() && costed) {
        m_occurs = nullptr;
        auto baseline = current_cost();
        if (!m_cost_budget) {
            uint64_t factor = arena_solve_eqs_params(m_params).cost_budget();
            m_cost_budget = factor ? factor * std::max<uint64_t>(baseline.nodes, 1024) : UINT64_MAX;
        }
        // Charges a trial's renormalization steps (rolled back with the trial) and its measurement.
        auto charge = [&](unsigned steps, cost const& after) { m_cost_work += (m_steps - steps) + after.nodes; };
        // Trials renormalize incrementally when the phase starts at a fixpoint. A recorded one
        // is trusted: probing it with a full normalization never rewrote on the QF_BV cohort.
        std::optional<bool> incremental;
        bool verify = arena_solve_eqs_params(m_params).verify_fixpoint();
        if (!verify && m_fixpoint && m_arena.is_valid(*m_fixpoint)) incremental = true;
        unsigned trials = 0, limit = arena_solve_eqs_params(m_params).max_trials();
        // A long run of rejected trials means the remaining optional choices rarely pay for their cost.
        unsigned& rejections = m_rejections;
        unsigned max_rejections = arena_solve_eqs_params(m_params).max_rejections();
        // Stacked trials keep the accepted plan applied and cost each further choice alone on
        // top of it, instead of replaying plan + choice from the phase start for every trial.
        // A choice is only valid on top of the plan while the plan left its equation and
        // variable untouched; other choices are recomputed by the next phase.
        bool stacking = arena_solve_eqs_params(m_params).stack_trials();
        scoped_ptr<trial> stack;
        vector<unsigned_vector> by_slot(num_slots);
        for (unsigned i = 0; i < choices.size(); ++i) by_slot[choices[i].slot].push_back(i);
        auto gain_of = [&](cost const& after) {
            return after.gates != baseline.gates ? (after.gates < baseline.gates ? baseline.gates - after.gates : 0) :
                after.nodes != baseline.nodes ? (after.nodes < baseline.nodes ? baseline.nodes - after.nodes : 0) :
                after.edges < baseline.edges ? baseline.edges - after.edges : 0;
        };
        // Batched trials: most optional choices pay off, so a group of slots is costed with one
        // renormalization and one measurement instead of one per choice. Each slot contributes
        // its preferred orientation (written, then fewest uses), the order the per-slot
        // comparison uses to break cost ties. A rejected group falls back to per-slot trials.
        // Small phases are cheap to cost per slot and keep the finer per-slot choice.
        unsigned batch_size = stacking ? arena_solve_eqs_params(m_params).trial_batch() : 0;
        unsigned slots_with_choices = 0;
        for (auto const& s : by_slot) slots_with_choices += !s.empty();
        if (slots_with_choices < 4 * batch_size) batch_size = 0;
        svector<bool> unbatched(num_slots, false);
        auto preferred = [&](unsigned slot) {
            unsigned pick = UINT_MAX;
            for (unsigned i : by_slot[slot]) {
                auto const& p = choices[i];
                if (p.tag == policy::must) return UINT_MAX;
                if (!compatible(i) || m_arena.is_replaced(p.equation) || m_arena.is_replaced(p.candidate.variable)) continue;
                if (pick == UINT_MAX || (p.candidate.written && !choices[pick].candidate.written) ||
                    (p.candidate.written == choices[pick].candidate.written && p.uses < choices[pick].uses)) pick = i;
            }
            return pick;
        };
        auto try_batch = [&](unsigned first) {
            if (batch_size <= 1 || trials >= limit || (max_rejections && rejections >= max_rejections)) return false;
            unsigned_vector members;
            for (unsigned slot = first; slot < num_slots && members.size() < batch_size; ++slot) {
                if (unbatched[slot]) continue;
                unsigned i = preferred(slot);
                if (i == UINT_MAX) continue;
                bool clash = false;
                for (unsigned j : members)
                    clash |= b.equal(choices[i].candidate.variable, choices[j].candidate.variable);
                if (!clash) members.push_back(i);
            }
            if (members.size() < 2) return false;
            auto give_up = [&] { for (unsigned j : members) unbatched[choices[j].slot] = true; return false; };
            if (!order(choices, members, ordered, cycle)) return give_up();
            if (!incremental) {
                trial probe(*this);
                bool rewrote = false;
                m_rewriter.normalize_query([&] { rewrote = true; });
                incremental = !rewrote;
                if (rewrote) m_fixpoint.reset();
            }
            // An accepted batch stays applied on the stack of accepted choices. A rejected
            // batch is rolled back, and so is a stack opened only for it: the per-slot trials
            // then run exactly as without batching.
            bool fresh_stack = !stack;
            if (fresh_stack) stack = alloc(trial, *this);
            scoped_ptr<trial> scope = alloc(trial, *this);
            auto reject = [&] {
                ++m_stats.batches_rejected;
                scope = nullptr;
                if (fresh_stack) stack = nullptr;
                return give_up();
            };
            auto since = m_arena.mark();
            unsigned steps = m_steps;
            unsigned applied = apply(choices, ordered, true, *incremental ? &since : nullptr);
            if (!applied) return reject();
            m_stats.trial_substitutions += applied;
            auto after = current_cost();
            charge(steps, after);
            ++trials; ++m_stats.trials;
            if (!(after < baseline) || gain_of(after) < arena_solve_eqs_params(m_params).min_gain())
                return reject();
            scope->committed = true;
            scope = nullptr;
            ++m_stats.batches_accepted;
            rejections = 0;
            for (unsigned j : members) { add_plan(j); unbatched[choices[j].slot] = true; }
            baseline = after;
            return true;
        };
        for (unsigned slot = 0; slot < num_slots; ++slot) {
            if (m_cost_work > m_cost_budget) {
                m_cost_exhausted = true;
                ++m_stats.cost_budget_exhausted;
                break;
            }
            if (!unbatched[slot] && try_batch(slot)) { --slot; continue; }
            unsigned best = UINT_MAX;
            cost best_cost;
            for (unsigned i : by_slot[slot]) {
                if (!compatible(i)) continue;
                bool required = choices[i].tag == policy::must;
                if (!required && (trials >= limit || (max_rejections && rejections >= max_rejections))) continue;
                if (stack) {
                    auto const& p = choices[i];
                    if (m_arena.is_replaced(p.equation) || m_arena.is_replaced(p.candidate.variable)) {
                        ++m_stats.deferred; continue;
                    }
                    ordered.reset(); ordered.push_back(i);
                }
                else {
                    unsigned_vector attempt(plan); attempt.push_back(i);
                    if (!order(choices, attempt, ordered, cycle)) continue;
                }
                cost after;
                // Trials renormalize only around their edits once the committed query is a
                // fixpoint; a full sweep per trial dominated costed phases.
                if (!incremental) {
                    trial probe(*this);
                    bool rewrote = false;
                    m_rewriter.normalize_query([&] { rewrote = true; });
                    incremental = !rewrote;
                    if (rewrote) m_fixpoint.reset();
                }
                {
                    trial scope(*this);
                    auto since = m_arena.mark();
                    unsigned steps = m_steps;
                    unsigned applied = apply(choices, ordered, true, *incremental ? &since : nullptr);
                    if (!applied) continue;
                    m_stats.trial_substitutions += applied;
                    after = current_cost();
                    charge(steps, after);
                }
                ++trials; ++m_stats.trials;
                uint64_t gain = after.gates != baseline.gates ? (after.gates < baseline.gates ? baseline.gates - after.gates : 0) :
                    after.nodes != baseline.nodes ? (after.nodes < baseline.nodes ? baseline.nodes - after.nodes : 0) :
                    after.edges < baseline.edges ? baseline.edges - after.edges : 0;
                if (!required && (!(after < baseline) || gain < arena_solve_eqs_params(m_params).min_gain())) {
                    ++m_stats.cost_rejected; ++rejections; continue;
                }
                bool best_required = best != UINT_MAX && choices[best].tag == policy::must;
                if (best == UINT_MAX || (required && !best_required) ||
                    (required == best_required && (after < best_cost ||
                     (after == best_cost && ((choices[i].candidate.written && !choices[best].candidate.written) ||
                      (choices[i].candidate.written == choices[best].candidate.written && choices[i].uses < choices[best].uses)))))) {
                    best = i; best_cost = after;
                }
            }
            if (best == UINT_MAX) continue;
            rejections = 0;
            add_plan(best);
            baseline = best_cost;
            if (stacking) {
                if (!stack) stack = alloc(trial, *this);
                ordered.reset(); ordered.push_back(best);
                auto since = m_arena.mark();
                apply(choices, ordered, true, *incremental ? &since : nullptr);
            }
        }
        stack = nullptr;
        expected_cost = baseline;
        // The replay applies the plan at once; stacked costs may order rewrites differently.
        verify_cost = !stacking || plan.size() <= 1;
        if (m_cost_exhausted) {
            // Costing ran out of budget: the remaining slots take their choices as an uncosted
            // phase would, and the non-expansion guards of the callers still apply. Without
            // costs, an optional choice is skipped when its estimated growth is positive:
            // copying a term with L leaves into U occurrences adds about U * L nodes and
            // removes the occurrences and the equation, about U + L + 1. Substituting long
            // sums into several others (Gaussian fill-in) otherwise grows the query. Definitions
            // of compound terms are kept as equations and cannot shrink the query; they are only
            // taken when costed (an uncosted one can resolve into a cycle through normalization).
            auto grows = [&](proposal const& p) {
                uint64_t uses = p.uses, leaves = p.leaves.size();
                return uses * leaves > uses + leaves + 1;
            };
            for (bool required : {true, false})
                for (auto rank : {priority::definition, priority::theory, priority::term})
                    for (bool written : {true, false})
                        for (unsigned i = 0; i < choices.size(); ++i) {
                            auto const& p = choices[i];
                            if (p.candidate.rank == rank && p.candidate.written == written &&
                                (p.tag == policy::must) == required && (required || (!grows(p) && is_variable(p.candidate.variable))) &&
                                compatible(i)) add_plan(i);
                        }
            verify_cost = false;
        }
    }
    // Each costed choice was acyclic alone on top of the plan, but the plan replays at once:
    // break any cycle by dropping a member instead of failing the whole simplification.
    while (!plan.empty() && !order(choices, plan, ordered, cycle)) {
        unsigned loser = cycle[0];
        for (unsigned i : cycle)
            if (choices[i].tag != policy::must && choices[loser].tag == policy::must) loser = i;
        unsigned_vector rest;
        for (unsigned i : plan) if (i != loser) rest.push_back(i);
        plan.swap(rest);
        verify_cost = false;
        ++m_stats.cycle_breaks;
    }
    if (plan.empty()) return false;
    if (!arena_solve_eqs_params(m_params).batch() && ordered.size() > 1) ordered.shrink(1);
    // Replacement retargets edges but does not merge parents that become congruent, so a
    // query can hold structurally equal copies of a planned variable. A choice on such a copy
    // is incompatible with the plan and would wait for the next phase, which finds the next
    // copy waiting in turn: a whole-query phase per copy. Merging the copies into the
    // planned variable now lets this phase eliminate them all; their equations become
    // instances of the planned one.
    unsigned merged = 0;
    {
        svector<bool> planned(choices.size(), false);
        for (unsigned j : ordered) planned[j] = true;
        for (unsigned i = 0; i < choices.size(); ++i) {
            if (planned[i] || m_arena.is_replaced(choices[i].candidate.variable)) continue;
            auto copy = m_arena.find(choices[i].candidate.variable);
            auto* same = plan_variables.find_core(structural_hash(copy, hashes));
            if (!same) continue;
            for (unsigned j : same->get_data().m_value) {
                if (!planned[j]) continue;
                auto original = m_arena.find(choices[j].candidate.variable);
                if (original == copy || !b.equal(original, copy)) continue;
                step();
                m_arena.replace(copy, original, symbol("arena.solve_eqs.congruence"));
                ++merged;
                break;
            }
        }
    }
    m_stats.merged_copies += merged;
    // Occurrence signatures are valid only until the first replacement.
    m_occurs = indexed && !merged ? &index : nullptr;
    rewrite_arena::checkpoint const* since = nullptr;
    if (arena_solve_eqs_params(m_params).incremental_phase() && m_fixpoint && m_arena.is_valid(*m_fixpoint))
        since = &*m_fixpoint;
    m_incremental_commit |= since != nullptr;
    m_stats.incremental_phases += since != nullptr;
    if (!apply(choices, ordered, false, since)) return false;
    // The replay is sound either way; a different cost only means the estimate drifted.
    if (verify_cost && ordered.size() == plan.size() && !(current_cost() == expected_cost))
        ++m_stats.replay_drift;
    ++m_stats.phases;
    return true;
}

bool solve_eqs_arena::cost::operator<(cost const& other) const {
    return std::tie(gates, nodes, edges) < std::tie(other.gates, other.nodes, other.edges);
}

svector<bool> solve_eqs_arena::droppable() const {
    ptr_vector<func_decl> symbols;
    obj_hashtable<func_decl> live;
    node_set seen;
    for (unsigned i = 0; i < num_assertions(); ++i) {
        auto const& v = m_assertions.at(m_assertions.current(i));
        if (!v.retained) collect_symbols(m_arena.find(v.node), symbols, seen, live);
    }
    return droppable(live);
}

void solve_eqs_arena::version_symbols(unsigned version, ptr_vector<func_decl>& symbols,
                                      obj_hashtable<func_decl>& present,
                                      hashtable<unsigned, u_hash, u_eq>& seen) const {
    unsigned_vector todo;
    todo.push_back(version);
    while (!todo.empty()) {
        if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
        unsigned v = todo.back(); todo.pop_back();
        if (seen.contains(v)) continue;
        seen.insert(v);
        auto r = m_arena.proof_metadata(v);
        if (r.tag == rewrite_arena::proof_record::kind::replacement) { todo.push_back(r.target_version); continue; }
        for (unsigned i = 0; i < r.child_count; ++i) todo.push_back(m_arena.proof_child(v, i));
        auto* decl = r.child_count ? nullptr : m_arena.proof_decl(v);
        if (decl && is_symbol(decl) && !present.contains(decl)) {
            present.insert(decl);
            symbols.push_back(decl);
        }
    }
}

ptr_vector<func_decl> const& solve_eqs_arena::definition_symbols(unsigned i) const {
    auto const& d = m_definitions[i];
    if (!d.has_symbols) {
        obj_hashtable<func_decl> present;
        hashtable<unsigned, u_hash, u_eq> seen;
        version_symbols(d.variable, d.symbols, present, seen);
        version_symbols(d.term, d.symbols, present, seen);
        d.has_symbols = true;
    }
    return d.symbols;
}

svector<bool> solve_eqs_arena::droppable(obj_hashtable<func_decl> const& live) const {
    svector<bool> result(m_definitions.size(), false);
    obj_map<func_decl, unsigned_vector> defining;
    for (unsigned i = 0; i < result.size(); ++i) {
        auto* symbol = m_definitions[i].symbol;
        result[i] = symbol && get_policy(symbol) != policy::keep && !live.contains(symbol);
        if (result[i]) defining.insert_if_not_there(symbol, unsigned_vector()).push_back(i);
    }
    // A definition that stays keeps every definition of a symbol it mentions.
    bool changed;
    do {
        changed = false;
        for (unsigned i = 0; i < result.size(); ++i) {
            if (result[i] || m_definitions[i].is_dropped) continue;
            for (auto* s : definition_symbols(i)) {
                unsigned_vector* js = defining.find_core(s) ? &defining.find_core(s)->get_data().m_value : nullptr;
                if (!js) continue;
                for (unsigned j : *js)
                    if (result[j]) { result[j] = false; changed = true; }
            }
        }
    } while (changed);
    return result;
}

bool solve_eqs_arena::dropped(unsigned slot) const {
    return m_dropped_slots.contains(slot);
}

void solve_eqs_arena::drop_definitions() {
    if (!arena_solve_eqs_params(m_params).drop_defs()) return;
    auto drop = droppable();
    for (unsigned i = 0; i < drop.size(); ++i)
        if (drop[i] && !m_definitions[i].is_dropped) { add_dropped(i); ++m_stats.dropped; }
}

solve_eqs_arena::cost solve_eqs_arena::current_cost() const {
    return m_cost ? m_cost(*this) : measure(arena_solve_eqs_params(m_params).cost_dropped());
}

solve_eqs_arena::cost solve_eqs_arena::measure(bool projected) const {
    auto add = query_cost::add;
    // Only retained (definition or context) slots are skipped. The unretained roots are
    // walked first; their symbols are the live symbols that the projection needs, so it
    // does not take a separate walk of the query.
    svector<bool> skip(num_assertions(), false);
    for (unsigned i : m_dropped) skip[m_definitions[i].slot] = true;
    auto root_version = [&](unsigned i) {
        unsigned version = m_assertions.at(m_assertions.current(i)).recipe;
        auto* decl = m_arena.proof_decl(version);
        bool trivial = decl && decl->get_family_id() == b.m.get_basic_family_id() && decl->get_decl_kind() == OP_TRUE;
        return trivial ? UINT_MAX : version;
    };
    unsigned_vector roots;
    for (unsigned i = 0; i < num_assertions(); ++i) {
        if (m_assertions.at(m_assertions.current(i)).retained) continue;
        SASSERT(!skip[i]);
        unsigned version = root_version(i);
        if (version != UINT_MAX) roots.push_back(version);
    }
    // Signatures are slices [kind, payload, child ids...] of one flat buffer, so the walk
    // allocates no per-node vectors; costed trials measure the whole query each time.
    unsigned_vector buffer;
    struct signature { unsigned offset, size; };
    struct signature_hash {
        unsigned_vector const& buffer;
        size_t operator()(signature const& s) const {
            unsigned h = 0;
            for (unsigned i = 0; i < s.size; ++i) h = combine_hash(h, hash_u(buffer[s.offset + i]));
            return h;
        }
    };
    struct signature_eq {
        unsigned_vector const& buffer;
        bool operator()(signature const& x, signature const& y) const {
            if (x.size != y.size) return false;
            for (unsigned i = 0; i < x.size; ++i)
                if (buffer[x.offset + i] != buffer[y.offset + i]) return false;
            return true;
        }
    };
    // Ids are assigned in insertion order, so the container does not affect the cost.
    std::unordered_map<signature, unsigned, signature_hash, signature_eq> canonical(
        64, signature_hash{buffer}, signature_eq{buffer});
    node_index_map<unsigned> ids;
    struct frame { unsigned version, next = 0; };
    vector<frame> todo;
    cost result;
    obj_hashtable<func_decl> live;
    auto walk = [&](unsigned root) {
        todo.push_back({root});
        while (!todo.empty()) {
            if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
            auto& f = todo.back();
            if (ids.contains(f.version)) { todo.pop_back(); continue; }
            auto r = m_arena.proof_metadata(f.version);
            if (r.tag == rewrite_arena::proof_record::kind::replacement) {
                unsigned id;
                if (ids.find(r.target_version, id)) { ids.insert(f.version, id); todo.pop_back(); }
                else todo.push_back({r.target_version});
                continue;
            }
            if (f.next < r.child_count) {
                auto child = m_arena.proof_child(f.version, f.next++);
                if (!ids.contains(child)) todo.push_back({child});
                continue;
            }
            auto* decl = m_arena.proof_decl(f.version);
            unsigned offset = buffer.size();
            buffer.push_back(static_cast<unsigned>(decl ? AST_APP : m_arena.get_expr(r.node)->get_kind()));
            buffer.push_back(decl ? decl->get_id() : r.node.index);
            for (unsigned i = 0; i < r.child_count; ++i) buffer.push_back(ids.find(m_arena.proof_child(f.version, i)));
            auto [it, fresh] = canonical.emplace(signature{offset, buffer.size() - offset}, static_cast<unsigned>(canonical.size()));
            if (!fresh) buffer.shrink(offset);
            ids.insert(f.version, it->second);
            todo.pop_back();
            if (projected && decl && !r.child_count && is_symbol(decl)) live.insert(decl);
            if (!fresh) continue;
            ++result.nodes; result.edges = add(result.edges, r.child_count);
            if (!decl) continue;
            result.gates = add(result.gates, query_cost::weight(b, decl, r.child_count));
        }
    };
    for (unsigned root : roots) walk(root);
    if (projected) {
        auto drop = droppable(live);
        for (unsigned i = 0; i < drop.size(); ++i)
            if (drop[i]) skip[m_definitions[i].slot] = true;
    }
    unsigned count = roots.size();
    for (unsigned i = 0; i < num_assertions(); ++i) {
        if (skip[i] || !m_assertions.at(m_assertions.current(i)).retained) continue;
        unsigned version = root_version(i);
        if (version == UINT_MAX) continue;
        ++count;
        walk(version);
    }
    // The cost of the root conjunction does not depend on the order of the walks.
    result.edges = add(result.edges, count);
    if (count > 1) result.gates = add(result.gates, count - 1);
    return result;
}

void solve_eqs_arena::check_must() const {
    for (auto const& p : m_policies) {
        if (get_policy(p.symbol) != policy::must) continue;
        for (unsigned i = 0; i < num_assertions(); ++i) {
            auto const& v = m_assertions.at(m_assertions.current(i));
            if (v.retained) continue;
            ptr_vector<func_decl> symbols;
            collect_symbols(m_arena.find(v.node), symbols);
            if (symbols.contains(p.symbol)) throw default_exception("arena solve-eqs could not eliminate a required symbol");
        }
        if (arena_solve_eqs_params(m_params).drop_defs())
            for (unsigned i = 0; i < m_definitions.size(); ++i)
                if (!m_definitions[i].is_dropped && definition_symbols(i).contains(p.symbol))
                    throw default_exception("arena solve-eqs could not drop a required symbol's definition");
    }
}

dependent_expr const& solve_eqs_arena::read(unsigned i) {
    unsigned id = m_assertions.current(i);
    if (!dropped(i)) {
        if (m_assertions.at(id).retained)
            if (auto* e = read_definition(i, id)) return *e;
        return m_assertions.read(i);
    }
    if (!m_true) {
        expr_ref truth(b.m.mk_true(), b.m);
        proof_ref proof(b.m.mk_true_proof(), b.m);
        m_true = alloc(dependent_expr, b.m, truth, proof, nullptr);
    }
    return *m_true;
}

dependent_expr const* solve_eqs_arena::read_definition(unsigned i, unsigned id) {
    if (m_slot_definitions_size != m_definitions.size()) {
        m_slot_definitions.reset();
        for (unsigned j = 0; j < m_definitions.size(); ++j)
            m_slot_definitions.insert(m_definitions[j].slot, j);
        m_slot_definitions_size = m_definitions.size();
    }
    unsigned j;
    if (!m_slot_definitions.find(i, j)) return nullptr;
    auto const& d = m_definitions[j];
    if (d.slot != i || d.assertion != id || d.is_dropped || !d.term_node.valid()) return nullptr;
    // A kept definition is retained in its solved form, but its term and the arguments of a
    // compound variable may have been rewritten since. Export it over their current versions
    // so the goal shares the rewritten structure instead of keeping a stale copy.
    auto& m = b.m;
    unsigned current = m_arena.proof_version(m_arena.find(d.term_node));
    expr_ref variable(m_arena.get_proof_record(d.variable).after, m), updated(variable, m);
    proof_ref congruence(m);
    expr_dependency_ref dependency(m);
    auto record = m_arena.proof_metadata(d.variable);
    if (d.arg_roots != UINT_MAX && is_app(variable) && record.tag != rewrite_arena::proof_record::kind::replacement &&
        record.child_count == to_app(variable)->get_num_args() && record.child_count == d.num_arg_roots &&
        d.arg_roots + record.child_count <= m_arena.num_root_slots()) {
        expr_ref_vector args(m);
        proof_ref_vector proofs(m);
        bool changed = false;
        for (unsigned k = 0; k < record.child_count; ++k) {
            unsigned from = m_arena.proof_child(d.variable, k);
            unsigned to = m_arena.proof_version(m_arena.root(d.arg_roots + k));
            args.push_back(m_arena.get_proof_record(to).after);
            if (from == to) continue;
            changed = true;
            proof_ref pr(m);
            expr_dependency_ref dep(m);
            if (!m_assertions.rewrite_justification(from, to, pr, dep)) return nullptr;
            dependency = m.mk_join(dependency, dep);
            if (pr) proofs.push_back(pr);
        }
        if (changed) {
            updated = m.mk_app(to_app(variable)->get_decl(), args.size(), args.data());
            if (m.proofs_enabled())
                congruence = m.mk_congruence(to_app(variable), to_app(updated), proofs.size(), proofs.data());
        }
    }
    if (current == d.term && updated == variable) return nullptr;
    expr_ref before(m_arena.get_proof_record(d.term).after, m);
    expr_ref after(m_arena.get_proof_record(current).after, m);
    auto const& source = m_assertions.read_version(id);
    // Only a retained fact of the solved shape (the forms assertion_proof accepts) is updated.
    auto solved_shape = [&](expr* fact) {
        expr *x = nullptr, *y = nullptr, *arg = nullptr;
        if (fact == variable && m.is_true(before)) return true;
        if (m.is_not(fact, arg)) return arg == variable && m.is_false(before);
        if (m.is_eq(fact, x, y)) return (x == variable && y == before) || (x == before && y == variable);
        return false;
    };
    if (!solved_shape(source.fml())) return nullptr;
    proof_ref rewrite(m);
    if (current != d.term) {
        expr_dependency_ref dep(m);
        if (!m_assertions.rewrite_justification(d.term, current, rewrite, dep)) return nullptr;
        dependency = m.mk_join(dependency, dep);
    }
    dependency = m.mk_join(dependency, source.dep());
    expr_ref equation(m.mk_eq(updated, after), m), fact(equation, m);
    proof_ref normalized(m);
    if (updated != variable) {
        // The variable was rebuilt over rewritten arguments but is not itself a query node,
        // so it may be reducible (e.g. a ground (bvand 7 0)): normalize the exported fact.
        if (!m_export_rewriter) m_export_rewriter = alloc(arena_rewriter, m, m_params);
        (*m_export_rewriter)(equation, fact, normalized);
    }
    else if (m.is_true(after)) fact = updated;
    else if (m.is_false(after)) fact = m.mk_not(updated);
    proof_ref p(m);
    if (m.proofs_enabled()) {
        p = m.mk_transitivity(m.mk_symmetry(congruence), m_assertions.assertion_proof(id, variable, before), rewrite);
        if (fact != equation) p = m.mk_modus_ponens(p, normalized ? normalized.get() : m.mk_rewrite(equation, fact));
    }
    m_exports.push_back(alloc(dependent_expr, m, fact, p, dependency));
    return m_exports.back();
}

void solve_eqs_arena::get_definitions(vector<dependent_expr>& definitions) {
    for (unsigned i = 0; i < m_definitions.size(); ++i) {
        if (!m_definitions[i].is_dropped) continue;
        auto const& d = m_definitions[i];
        expr_ref variable(m_arena.get_proof_record(d.variable).after, b.m);
        expr_ref term(m_arena.get_proof_record(d.term).after, b.m);
        auto const& source = m_assertions.read_version(d.assertion);
        proof_ref p(b.m);
        if (source.pr()) p = m_assertions.assertion_proof(d.assertion, variable, term);
        expr_ref equation(b.m.mk_eq(variable, term), b.m);
        definitions.push_back(dependent_expr(b.m, equation, p, source.dep()));
    }
}

void solve_eqs_arena::get_param_descrs(param_descrs& r) {
    arena_rewriter::get_param_descrs(r);
    r.insert("ite_solver", CPK_BOOL, "extract conditional definitions", "true");
    r.insert("theory_solver", CPK_BOOL, "enable arithmetic equation extraction", "true");
    r.insert("solve_eqs_max_occs", CPK_UINT, "(default: infty) maximum number of occurrences of a constant eliminated by an optional definition", "4294967295");
    r.insert("solve_eqs.max_occs", CPK_UINT, "maximum number of occurrences for considering a variable for gaussian eliminations.", "4294967295", "tactic");
    arena_solve_eqs_params::collect_param_descrs(r);
}

void solve_eqs_arena::normalize(rewrite_arena::checkpoint const* since, bool speculative) {
    if (since) m_rewriter.normalize_query_since(*since, [&] { step(); });
    else m_rewriter.normalize_query([&] { step(); }, {}, permanent_now());
    m_assertions.refresh();
    while (m_assertions.flatten()) {
        // Negated disjuncts were built as (not a): normalize them, then split again.
        m_rewriter.normalize_query([&] { step(); }, {}, permanent_now());
        m_assertions.refresh();
    }
    if (speculative) return;
    m_fixpoint.reset();
    // normalize_query stops at a false root without reaching a fixpoint.
    for (unsigned i = 0; i < num_assertions(); ++i) {
        auto const& v = m_assertions.at(m_assertions.current(i));
        if (!v.retained && b.is_false(m_arena.find(v.node))) return;
    }
    if (permanent_now()) m_arena.forget_undo();
    m_fixpoint = m_arena.mark();
}

// A query with a false assertion is unsatisfiable: further phases, costed trials and
// pipeline passes only spend time on it (sage/app7: 4s after normalization found false).
// Phases still run while some symbol must be eliminated.
bool solve_eqs_arena::required_pending() const {
    for (auto const& p : m_policies)
        if (get_policy(p.symbol) == policy::must) return true;
    return false;
}

// Under solve_eqs.max_occs (2 in the QF_BV preamble), eliminating one step of an unrolled
// chain lowers the next step's occurrence count, so late phases each release a few
// definitions at the price of a whole-query census and renormalization (zipcpu: phases 4-29
// planned 1-3 of 3,543 substitutions). Legacy solve-eqs stops after 20 such rounds.
bool solve_eqs_arena::phase_limit() const {
    unsigned max_phases = arena_solve_eqs_params(m_params).max_phases();
    return max_phases && m_stats.phases >= max_phases && !required_pending();
}

bool solve_eqs_arena::inconsistent() {
    if (required_pending()) return false;
    for (unsigned i = 0; i < num_assertions(); ++i) {
        auto const& v = m_assertions.at(m_assertions.current(i));
        if (!v.retained && b.is_false(m_arena.find(v.node))) return true;
    }
    return false;
}

void solve_eqs_arena::reduce() {
    m_rewriter.check_state();
    // The whole call is transactional, including assertion-version invalidations.
    std::optional<trial> scope;
    if (!m_permanent) scope.emplace(*this);
    m_steps = 0;
    m_stats = {};
    m_rejections = 0;
    m_cost_work = m_cost_budget = 0;
    m_cost_exhausted = false;
    m_fixpoint.reset();
    m_incremental_commit = false;
    m_rewriter.prepare_plugins();
    for (auto* plugin : m_plugins) plugin->reset();
    auto preprocess = [&] {
        unsigned size = m_assertions.size();
        for (auto* plugin : m_plugins) plugin->pre_process(b, m_assertions, m_params);
        return m_assertions.size() != size;
    };
    preprocess();
    normalize();
    if (preprocess()) normalize();
    while (true) {
        while (!inconsistent() && !phase_limit() && phase())
            if (preprocess()) normalize();
        // Incremental commits restore the fixpoint of their edits (normalize_query_since); a
        // full pass confirms it only when verifying.
        if (!m_incremental_commit || !arena_solve_eqs_params(m_params).verify_fixpoint() || inconsistent()) break;
        m_incremental_commit = false;
        unsigned steps = m_steps;
        normalize();
        if (m_steps == steps) break;
    }
    drop_definitions();
    check_must();
    m_rewriter.check_state();
    if (scope) scope->committed = true;
}

solve_eqs_arena::pipeline_result solve_eqs_arena::reduce_pipeline(unsigned context) {
    if (context > num_assertions()) throw std::invalid_argument("arena pipeline context exceeds its assertions");
    unsigned_vector frozen;
    for (unsigned i = 0; i < context; ++i) {
        auto const& v = m_assertions.at(m_assertions.current(i));
        if (!v.retained) throw std::invalid_argument("arena pipeline context must be retained");
        frozen.push_back(v.recipe);
    }
    for (unsigned i = 0; i < num_assertions(); ++i)
        if (!ground(m_arena.find(m_assertions.at(m_assertions.current(i)).node)))
            throw std::invalid_argument("arena pipelines require ground, quantifier-free assertions");
    std::optional<trial> scope;
    if (!m_permanent) scope.emplace(*this);
    reduce();
    if (inconsistent()) {
        m_assertions.refresh();
        if (scope) scope->committed = true;
        pipeline_result r;
        r.steps = m_steps;
        return r;
    }
    auto lookahead = m_rewriter.lookahead_query([&] {
        if (m_steps >= m_arena_params.max_steps())
            throw rewriter_exception("arena pipeline step limit");
        ++m_steps;
    }, frozen);
    auto linear = linear_bv::run(b, m_params, [&] { step(); }, frozen);
    params_ref sharing(m_params);
    sharing.set_uint("arena_max_steps", m_arena_params.max_steps() - m_steps);
    rewrite_session session(m_arena, sharing);
    auto completion = session.compress_bv();
    m_steps += session.num_steps();
    m_assertions.refresh();
    m_rewriter.check_state();
    if (scope) scope->committed = true;
    return {completion, m_steps, session.num_steps(), session.num_trials(), lookahead, linear};
}

}
