/*++
Copyright (c) 2026 Microsoft Corporation
--*/
#include "ast/arena/solve_eqs_arena.h"
#include "ast/arena/node_set.h"
#include "ast/ast_util.h"
#include "util/map.h"
#include <algorithm>
#include <map>
#include <stdexcept>
#include <tuple>
#include <vector>

namespace arena {

struct solve_eqs_arena::trial {
    solve_eqs_arena& solver;
    checkpoint saved;
    bool committed = false;
    explicit trial(solve_eqs_arena& s): solver(s), saved(s.mark()) {}
    ~trial() { if (!committed) solver.rollback(saved); }
};

solve_eqs_arena::solve_eqs_arena(ast_manager& m, params_ref const& p):
    m_arena(m), b(m_arena, p), m_assertions(m, m_arena), m_rewriter(m_arena, p), m_params(p) {
    register_solve_eqs_plugins(m_plugins, p);
}

solve_eqs_arena::checkpoint solve_eqs_arena::mark() const {
    return {m_assertions.mark(), m_definitions.size(), m_dropped.size(), m_steps};
}

void solve_eqs_arena::rollback(checkpoint const& c) {
    m_dropped.shrink(c.dropped);
    m_definitions.shrink(c.definitions);
    m_assertions.rollback(c.assertions);
    m_steps = c.steps;
}

void solve_eqs_arena::push() {
    m_assertions.push();
    m_scopes.push_back({m_definitions.size(), m_dropped.size(), m_policies.size()});
}

void solve_eqs_arena::pop(unsigned n) {
    if (n > m_scopes.size()) throw std::invalid_argument("arena equation scope underflow");
    if (!n) return;
    auto s = m_scopes[m_scopes.size() - n];
    m_dropped.shrink(s.dropped);
    m_definitions.shrink(s.definitions);
    m_policies.shrink(s.policies);
    m_assertions.pop(n);
    m_scopes.shrink(m_scopes.size() - n);
}

bool solve_eqs_arena::is_variable(node_id n) const {
    return m_arena.get_kind(n) == AST_APP && !m_arena.num_args(n) &&
        m_arena.get_decl(n)->get_family_id() == null_family_id &&
        !m_arena.get_decl(n)->is_polymorphic();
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
    return m_params.get_bool("arena_solve_eqs_keep_others", false) ? policy::keep : policy::may;
}

void solve_eqs_arena::step() {
    if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
    if (m_steps >= m_params.get_uint("arena_max_steps", 10000))
        throw rewriter_exception(Z3_MAX_STEPS_MSG);
    ++m_steps;
}

bool solve_eqs_arena::ground(node_id n, bool binders) const {
    struct item { node_id n; unsigned depth; };
    vector<item> todo{{n, 0}};
    u64_map<bool> seen;
    while (!todo.empty()) {
        if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
        auto [n, depth] = todo.back(); todo.pop_back();
        uint64_t key = (uint64_t(n.index) << 32) | depth;
        if (seen.contains(key)) continue;
        seen.insert(key, true);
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
    return true;
}

bool solve_eqs_arena::occurs(node_id variable, node_id term) const {
    vector<node_id> todo{term};
    node_set seen;
    while (!todo.empty()) {
        if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
        auto n = todo.back(); todo.pop_back();
        if (b.equal(n, variable)) return true;
        if (seen.contains(n)) continue;
        seen.insert(n);
        for (auto child : b.args_view(n)) todo.push_back(child);
    }
    return false;
}

unsigned solve_eqs_arena::uses(node_id variable, unsigned except) const {
    unsigned result = 0;
    for (unsigned i = 0; i < num_assertions(); ++i) {
        auto const& v = m_assertions.at(m_assertions.current(i));
        if (i == except || v.retained) continue;
        vector<node_id> todo{m_arena.find(v.node)};
        node_set seen;
        while (!todo.empty()) {
            if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
            auto n = todo.back(); todo.pop_back();
            if (b.equal(variable, n)) { if (result != UINT_MAX) ++result; continue; }
            if (seen.contains(n)) continue;
            seen.insert(n);
            for (auto child : b.args_view(n)) todo.push_back(child);
        }
    }
    return result;
}

void solve_eqs_arena::collect_symbols(node_id root, ptr_vector<func_decl>& symbols) const {
    vector<node_id> todo{root};
    node_set seen;
    while (!todo.empty()) {
        if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
        auto n = m_arena.find(todo.back()); todo.pop_back();
        if (seen.contains(n)) continue;
        seen.insert(n);
        if (is_variable(n) && !symbols.contains(m_arena.get_decl(n))) symbols.push_back(m_arena.get_decl(n));
        for (auto child : b.args_view(n)) todo.push_back(child);
    }
}

vector<solve_eqs_arena::proposal> solve_eqs_arena::candidates() {
    vector<proposal> result;
    u_map<uint64_t> total_uses;
    u64_map<uint64_t> owner_uses;
    bool indexed = false;
    auto atom_uses = [&](node_id variable, unsigned except) {
        if (!indexed) {
            for (unsigned i = 0; i < num_assertions(); ++i) {
                auto const& v = m_assertions.at(m_assertions.current(i));
                if (v.retained) continue;
                vector<node_id> todo{m_arena.find(v.node)};
                node_set seen;
                while (!todo.empty()) {
                    if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
                    ++m_stats.atom_use_visits;
                    auto n = todo.back(); todo.pop_back();
                    // Count repeated atom edges before deduplicating shared parents.
                    if (is_variable(n)) {
                        unsigned symbol = m_arena.get_decl(n)->get_id();
                        auto& total = total_uses.insert_if_not_there(symbol, 0);
                        auto& local = owner_uses.insert_if_not_there((uint64_t(symbol) << 32) | i, 0);
                        if (total == UINT64_MAX) throw std::overflow_error("arena atom use count overflow");
                        ++total;
                        ++local;
                        continue;
                    }
                    if (seen.contains(n)) continue;
                    seen.insert(n);
                    for (auto child : b.args_view(n)) todo.push_back(child);
                }
            }
            indexed = true;
        }
        unsigned symbol = m_arena.get_decl(variable)->get_id();
        uint64_t total = 0, local = 0;
        total_uses.find(symbol, total);
        owner_uses.find((uint64_t(symbol) << 32) | except, local);
        return static_cast<unsigned>(std::min<uint64_t>(UINT_MAX, total - local));
    };
    for (unsigned i = 0; i < num_assertions(); ++i) {
        auto const& v = m_assertions.at(m_assertions.current(i));
        if (v.retained) continue;
        auto n = m_arena.find(v.node);
        if (!ground(n, true) || b.is_true(n) || b.is_false(n)) continue;
        for (unsigned j = 0; j < m_plugins.size(); ++j) {
            vector<solve_eqs_plugin::candidate> choices;
            m_plugins[j]->get_candidates(b, n, choices);
            for (auto& c : choices) {
                proposal p{i, j, n, std::move(c)};
                bool atom = is_variable(p.candidate.variable);
                if (atom) p.tag = get_policy(m_arena.get_decl(p.candidate.variable));
                if (p.tag == policy::keep) continue;
                p.uses = atom ? atom_uses(p.candidate.variable, i) : uses(p.candidate.variable, i);
                if (!p.uses && !(atom && (p.tag == policy::must || m_params.get_bool("arena_solve_eqs_drop_defs", false))))
                    continue;
                m_plugins[j]->term_leaves(b, n, p.candidate, p.leaves);
                bool cyclic = false;
                for (auto leaf : p.leaves) cyclic |= occurs(p.candidate.variable, leaf);
                if (!cyclic) result.push_back(std::move(p));
            }
        }
    }
    return result;
}

bool solve_eqs_arena::order(vector<proposal> const& choices, unsigned_vector const& plan,
                          unsigned_vector& ordered, unsigned_vector& cycle) const {
    unsigned size = plan.size();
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

unsigned solve_eqs_arena::apply(vector<proposal> const& choices, unsigned_vector const& ordered, bool speculative) {
    struct item { unsigned proposal; node_id term; symbol rule; };
    vector<item> items;
    for (unsigned i : ordered) {
        auto const& p = choices[i];
        symbol rule;
        auto term = m_plugins[p.plugin]->solve(b, p.equation, p.candidate, rule);
        if (b.equal(p.candidate.variable, term) || occurs(p.candidate.variable, term))
            throw std::logic_error("arena equation plugin returned an invalid solved form");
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
        step();
        definition d{p.slot, 0, m_arena.proof_version(variable), m_arena.proof_version(term),
                     is_variable(variable) ? m_arena.get_decl(variable) : nullptr, {}};
        collect_symbols(variable, d.symbols); collect_symbols(term, d.symbols);
        m_assertions.refresh(p.slot);
        d.assertion = m_assertions.retain(p.slot);
        m_definitions.push_back(std::move(d));
        m_arena.replace_asserted(variable, term, m_definitions.back().assertion);
        ++count;
    }
    normalize();
    if (!speculative) m_stats.substitutions += count;
    return count;
}

bool solve_eqs_arena::phase() {
    auto choices = candidates();
    if (choices.empty()) return false;
    using priority = solve_eqs_plugin::priority;
    bool costed = m_params.get_bool("arena_solve_eqs_cost", true);
    unsigned_vector plan, ordered, cycle;
    cost expected_cost;
    bool verify_cost = false;
    svector<bool> theory(num_assertions(), false);
    for (auto const& p : choices)
        if (p.candidate.rank == priority::theory) theory[p.slot] = true;
    svector<bool> blocked(choices.size(), false);
    auto compatible = [&](unsigned i) {
        for (unsigned j : plan)
            if (choices[i].slot == choices[j].slot || b.equal(choices[i].candidate.variable, choices[j].candidate.variable))
                return false;
        return true;
    };
    if (!costed || !m_cost) {
        while (true) {
            plan.reset();
            for (bool required : {true, false})
                for (auto rank : {priority::definition, priority::theory, priority::term})
                    for (bool written : {true, false}) {
                        if (costed && !required && rank != priority::definition) continue;
                        for (unsigned i = 0; i < choices.size(); ++i) {
                            auto const& p = choices[i];
                            if (costed && !required && !written && theory[p.slot]) continue;
                            if (!blocked[i] && p.candidate.rank == rank && p.candidate.written == written &&
                                (p.tag == policy::must) == required && compatible(i)) plan.push_back(i);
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
        auto baseline = current_cost();
        unsigned trials = 0, limit = m_params.get_uint("arena_solve_eqs_max_trials", 128);
        for (unsigned slot = 0; slot < num_assertions(); ++slot) {
            unsigned best = UINT_MAX;
            cost best_cost;
            for (unsigned i = 0; i < choices.size(); ++i) {
                if (choices[i].slot != slot || !compatible(i)) continue;
                bool required = choices[i].tag == policy::must;
                if (trials >= limit && !required) continue;
                unsigned_vector attempt(plan); attempt.push_back(i);
                if (!order(choices, attempt, ordered, cycle)) continue;
                cost after;
                {
                    trial scope(*this);
                    if (!apply(choices, ordered, true)) continue;
                    after = current_cost();
                }
                ++trials; ++m_stats.trials;
                uint64_t gain = after.gates != baseline.gates ? (after.gates < baseline.gates ? baseline.gates - after.gates : 0) :
                    after.nodes != baseline.nodes ? (after.nodes < baseline.nodes ? baseline.nodes - after.nodes : 0) :
                    after.edges < baseline.edges ? baseline.edges - after.edges : 0;
                if (!required && (!(after < baseline) || gain < m_params.get_uint("arena_solve_eqs_min_gain", 1))) {
                    ++m_stats.cost_rejected; continue;
                }
                bool best_required = best != UINT_MAX && choices[best].tag == policy::must;
                if (best == UINT_MAX || (required && !best_required) ||
                    (required == best_required && (after < best_cost ||
                     (after == best_cost && ((choices[i].candidate.written && !choices[best].candidate.written) ||
                      (choices[i].candidate.written == choices[best].candidate.written && choices[i].uses < choices[best].uses)))))) {
                    best = i; best_cost = after;
                }
            }
            if (best != UINT_MAX) { plan.push_back(best); baseline = best_cost; }
        }
        expected_cost = baseline;
        verify_cost = true;
    }
    if (plan.empty()) return false;
    if (!order(choices, plan, ordered, cycle)) throw std::logic_error("cyclic arena equation plan");
    if (!m_params.get_bool("arena_solve_eqs_batch", true) && ordered.size() > 1) ordered.shrink(1);
    if (!apply(choices, ordered, false)) return false;
    if (verify_cost && ordered.size() == plan.size() && !(current_cost() == expected_cost))
        throw std::logic_error("arena equation plan changed during replay");
    ++m_stats.phases;
    return true;
}

bool solve_eqs_arena::cost::operator<(cost const& other) const {
    return std::tie(gates, nodes, edges) < std::tie(other.gates, other.nodes, other.edges);
}

svector<bool> solve_eqs_arena::droppable() const {
    svector<bool> result(m_definitions.size(), false);
    ptr_vector<func_decl> live;
    for (unsigned i = 0; i < num_assertions(); ++i) {
        auto const& v = m_assertions.at(m_assertions.current(i));
        if (!v.retained) collect_symbols(m_arena.find(v.node), live);
    }
    for (unsigned i = 0; i < result.size(); ++i) {
        auto* symbol = m_definitions[i].symbol;
        result[i] = symbol && get_policy(symbol) != policy::keep && !live.contains(symbol);
    }
    bool changed;
    do {
        changed = false;
        for (unsigned i = 0; i < result.size(); ++i) {
            if (result[i] || m_dropped.contains(i)) continue;
            for (unsigned j = 0; j < result.size(); ++j)
                if (result[j] && m_definitions[i].symbols.contains(m_definitions[j].symbol)) {
                    result[j] = false; changed = true;
                }
        }
    } while (changed);
    return result;
}

bool solve_eqs_arena::dropped(unsigned slot) const {
    for (unsigned i : m_dropped) if (m_definitions[i].slot == slot) return true;
    return false;
}

void solve_eqs_arena::drop_definitions() {
    if (!m_params.get_bool("arena_solve_eqs_drop_defs", false)) return;
    auto drop = droppable();
    for (unsigned i = 0; i < drop.size(); ++i)
        if (drop[i] && !m_dropped.contains(i)) { m_dropped.push_back(i); ++m_stats.dropped; }
}

solve_eqs_arena::cost solve_eqs_arena::current_cost() const {
    return m_cost ? m_cost(*this) : measure(m_params.get_bool("arena_solve_eqs_cost_dropped", true));
}

solve_eqs_arena::cost solve_eqs_arena::measure(bool projected) const {
    auto add = query_cost::add;
    auto drop = projected ? droppable() : svector<bool>();
    svector<bool> skip(num_assertions(), false);
    for (unsigned i : m_dropped) skip[m_definitions[i].slot] = true;
    for (unsigned i = 0; i < drop.size(); ++i)
        if (drop[i]) skip[m_definitions[i].slot] = true;
    unsigned_vector roots;
    for (unsigned i = 0; i < num_assertions(); ++i) {
        if (skip[i]) continue;
        unsigned version = m_assertions.at(m_assertions.current(i)).recipe;
        auto* decl = m_arena.proof_decl(version);
        if (decl && decl->get_family_id() == b.m.get_basic_family_id() && decl->get_decl_kind() == OP_TRUE) continue;
        roots.push_back(version);
    }
    struct signature {
        unsigned kind, payload;
        std::vector<unsigned> children;
        bool operator<(signature const& other) const {
            return std::tie(kind, payload, children) < std::tie(other.kind, other.payload, other.children);
        }
    };
    std::map<signature, unsigned> canonical;
    u_map<unsigned> ids;
    struct frame { unsigned version, next = 0; };
    vector<frame> todo;
    cost result;
    result.edges = roots.size();
    if (roots.size() > 1) result.gates = roots.size() - 1;
    for (unsigned root : roots) {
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
            signature key{static_cast<unsigned>(decl ? AST_APP :
                          r.node.kind() == rewrite_arena::node_kind::var ? AST_VAR : AST_QUANTIFIER),
                          decl ? decl->get_id() : r.node.index, {}};
            for (unsigned i = 0; i < r.child_count; ++i) key.children.push_back(ids.find(m_arena.proof_child(f.version, i)));
            auto [it, fresh] = canonical.emplace(std::move(key), static_cast<unsigned>(canonical.size()));
            ids.insert(f.version, it->second);
            todo.pop_back();
            if (!fresh) continue;
            ++result.nodes; result.edges = add(result.edges, r.child_count);
            if (!decl) continue;
            result.gates = add(result.gates, query_cost::weight(b, decl, r.child_count));
        }
    }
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
        if (m_params.get_bool("arena_solve_eqs_drop_defs", false))
            for (unsigned i = 0; i < m_definitions.size(); ++i)
                if (!m_dropped.contains(i) && m_definitions[i].symbols.contains(p.symbol))
                    throw default_exception("arena solve-eqs could not drop a required symbol's definition");
    }
}

dependent_expr const& solve_eqs_arena::read(unsigned i) {
    m_assertions.current(i);
    if (!dropped(i)) return m_assertions.read(i);
    if (!m_true) {
        expr_ref truth(b.m.mk_true(), b.m);
        proof_ref proof(b.m.mk_true_proof(), b.m);
        m_true = alloc(dependent_expr, b.m, truth, proof, nullptr);
    }
    return *m_true;
}

void solve_eqs_arena::get_definitions(vector<dependent_expr>& definitions) {
    for (unsigned i = 0; i < m_definitions.size(); ++i) {
        if (!m_dropped.contains(i)) continue;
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
    r.insert("arena_max_steps", CPK_UINT, "maximum committed arena rewrite and substitution steps", "10000");
    r.insert("arena_solve_eqs_cost", CPK_BOOL, "choose nontrivial equation orientations by whole-query cost", "true");
    r.insert("arena_solve_eqs_cost_dropped", CPK_BOOL, "price the query after dropping reconstructible definitions", "true");
    r.insert("arena_solve_eqs_max_trials", CPK_UINT, "maximum optional equation plans costed per phase", "128");
    r.insert("arena_solve_eqs_min_gain", CPK_UINT, "minimum lexicographic gate/node/edge improvement", "1");
    r.insert("arena_solve_eqs_batch", CPK_BOOL, "commit acyclic equation plans before normalizing", "true");
    r.insert("arena_solve_eqs_drop_defs", CPK_BOOL, "drop definitions and export model reconstruction equalities", "false");
    r.insert("arena_solve_eqs_keep_others", CPK_BOOL, "keep constants not explicitly assigned an elimination policy", "false");
}

void solve_eqs_arena::normalize() {
    m_rewriter.normalize_query([&] { step(); });
    m_assertions.refresh();
    m_assertions.flatten();
}

void solve_eqs_arena::reduce() {
    m_rewriter.check_state();
    // The whole call is transactional, including assertion-version invalidations.
    trial scope(*this);
    m_steps = 0;
    m_stats = {};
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
    while (phase())
        if (preprocess()) normalize();
    drop_definitions();
    check_must();
    m_rewriter.check_state();
    scope.committed = true;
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
    trial scope(*this);
    reduce();
    auto lookahead = m_rewriter.lookahead_query([&] {
        if (m_steps >= m_params.get_uint("arena_max_steps", 10000))
            throw rewriter_exception("arena pipeline step limit");
        ++m_steps;
    }, frozen);
    auto linear = linear_bv::run(b, m_params, [&] { step(); }, frozen);
    params_ref sharing(m_params);
    sharing.set_uint("arena_max_steps", m_params.get_uint("arena_max_steps", 10000) - m_steps);
    rewrite_session session(m_arena, sharing);
    auto completion = session.compress_bv();
    m_steps += session.num_steps();
    m_assertions.refresh();
    m_rewriter.check_state();
    scope.committed = true;
    return {completion, m_steps, session.num_steps(), session.num_trials(), lookahead, linear};
}

}
