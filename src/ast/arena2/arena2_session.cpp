/*++
Copyright (c) 2026 Microsoft Corporation

--*/
#include "ast/arena2/arena2_session.h"
#include "ast/ast_util.h"
#include "ast/array_decl_plugin.h"
#include "util/map.h"
#include "ast/arena2/arena2_node_set.h"
#include <map>
#include <stdexcept>
#include <tuple>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace arena2 {

namespace {
class trial {
    rewrite_arena& a;
    rewrite_arena::checkpoint mark;
    bool open = true;
public:
    explicit trial(rewrite_arena& a): a(a), mark(a.mark()) {}
    ~trial() { if (open) a.rollback(mark); }
    void commit() { open = false; }
};
}

rewrite_session::rewrite_session(ast_manager& m, params_ref const& p):
    m_owned_arena(alloc(rewrite_arena, m)), m_arena(*m_owned_arena), m_builder(m_arena, p),
    m_bridge(m_arena), m_inputs(m), m_rewriter(m_arena, p), m_params(p), m_arena_params(m_params) {
    m_arena.set_statistics(&m_statistics);
}

rewrite_session::rewrite_session(rewrite_arena& arena, params_ref const& p):
    m_arena(arena), m_builder(arena, p), m_bridge(arena), m_inputs(m_builder.m),
    m_rewriter(arena, p), m_params(p), m_arena_params(m_params) {}

unsigned rewrite_session::add_root(expr* term) {
    if (!term || !is_ground(term) || has_quantifiers(term))
        throw std::invalid_argument("arena sessions require ground, quantifier-free terms");
    m_rewriter.check_state();
    trial scope(m_arena);
    auto id = m_bridge.import_expr(term);
    auto root = m_arena.add_root(id);
    m_rewriter.check_state();
    m_inputs.push_back(term);
    scope.commit();
    return root;
}

proof_ref rewrite_session::proof(unsigned slot) {
    auto result = m_arena.extract_proof(m_arena.root_origin(slot));
    auto* before = to_app(m_builder.m.get_fact(result))->get_arg(0);
    if (before == m_inputs.get(slot)) return result;
    // Re-import can reuse terms already rewritten unconditionally in this session.
    proof_ref imported(m_builder.m.mk_rewrite(m_inputs.get(slot), before, symbol("arena.import")), m_builder.m);
    return proof_ref(m_builder.m.mk_transitivity(imported, result), m_builder.m);
}

void rewrite_session::step() {
    if (m_steps >= m_arena_params.max_steps())
        throw rewriter_exception(Z3_MAX_STEPS_MSG);
    ++m_steps;
}

template<typename Visit>
void rewrite_session::for_each_postorder(Visit&& visit) const {
    struct frame { node_id id; unsigned next; };
    vector<frame> todo;
    node_set seen;
    for (unsigned i = 0; i < m_arena.num_root_slots(); ++i) {
        auto root = m_arena.root(i);
        if (root == node_id{} || seen.contains(root)) continue;
        todo.push_back({root, 0});
        while (!todo.empty()) {
            if (!m_builder.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
            auto& top = todo.back();
            if (top.next < m_arena.num_args(top.id)) {
                auto child = m_arena.arg(top.id, top.next++);
                if (!seen.contains(child)) todo.push_back({child, 0});
            }
            else {
                seen.insert(top.id);
                visit(top.id);
                todo.pop_back();
            }
        }
    }
}

vector<node_id> rewrite_session::postorder() const {
    vector<node_id> result;
    for_each_postorder([&](node_id n) { result.push_back(n); });
    return result;
}

void rewrite_session::rewrite() {
    trial session(m_arena);
    m_rewriter.prepare_plugins();
    m_steps = 0;
    m_rewriter.normalize_query([&] { step(); }, [&](node_id n) {
        return m_arena_params.private_store() && private_store(n);
    });
    session.commit();
}

bool rewrite_session::cost::operator<(cost const& other) const {
    return std::tie(bv_gates, nodes, edges) < std::tie(other.bv_gates, other.nodes, other.edges);
}

rewrite_session::cost rewrite_session::measure() const {
    node_index_map<unsigned> ids;
    return measure(ids);
}

rewrite_session::cost rewrite_session::measure(node_index_map<unsigned>& ids) const {
    auto add = query_cost::add;
    // Keys are slices of one flat buffer, [decl, child ids...], so measuring allocates no
    // per-node vectors; compress_bv measures the whole query for every sharing trial.
    unsigned_vector buffer;
    struct key { unsigned offset, size; };
    struct key_hash {
        unsigned_vector const& buffer;
        size_t operator()(key const& k) const {
            unsigned h = 0;
            for (unsigned i = 0; i < k.size; ++i) h = combine_hash(h, hash_u(buffer[k.offset + i]));
            return h;
        }
    };
    struct key_eq {
        unsigned_vector const& buffer;
        bool operator()(key const& x, key const& y) const {
            if (x.size != y.size) return false;
            for (unsigned i = 0; i < x.size; ++i)
                if (buffer[x.offset + i] != buffer[y.offset + i]) return false;
            return true;
        }
    };
    // Ids follow insertion order, so hashed containers give the same cost as ordered ones.
    std::unordered_map<key, unsigned, key_hash, key_eq> canonical(64, key_hash{buffer}, key_eq{buffer});
    ids.reset();
    cost result;
    for_each_postorder([&](node_id n) {
        unsigned offset = buffer.size();
        buffer.push_back(m_arena.get_decl(n)->get_id());
        for (unsigned i = 0; i < m_arena.num_args(n); ++i)
            buffer.push_back(ids.find(m_arena.arg(n, i).index));
        auto [it, fresh] = canonical.emplace(key{offset, buffer.size() - offset}, static_cast<unsigned>(canonical.size()));
        ids.insert(n.index, it->second);
        if (!fresh) { buffer.shrink(offset); return; }
        ++result.nodes;
        unsigned arity = m_arena.num_args(n);
        result.edges = add(result.edges, arity);
        result.bv_gates = add(result.bv_gates, query_cost::weight(m_builder, m_arena.get_decl(n), arity, true));
    });
    return result;
}

bool rewrite_session::private_store(node_id n) {
    if (m_arena.is_replaced(n) || !m_arena.query_uses(n)) return false;
    array_util arrays(m_builder.m);
    if (!m_builder.is(n, arrays.get_family_id(), OP_SELECT)) return false;
    if (m_arena.num_args(n) != 2) return false;
    auto store = m_arena.arg(n, 0);
    if (!m_builder.is(store, m_arena.get_decl(n)->get_family_id(), OP_STORE) ||
        m_arena.num_args(store) != 3 || m_arena.query_uses(store) != 1) return false;
    trial candidate(m_arena);
    auto stored_index = m_arena.arg(store, 1), index = m_arena.arg(n, 1);
    auto condition = m_builder.mk_basic(OP_EQ, {stored_index, index});
    auto fallback = m_builder.mk_app(m_arena.get_decl(n), {m_arena.arg(store, 0), index});
    auto result = m_builder.mk_basic(OP_ITE, {condition, m_arena.arg(store, 2), fallback});
    step();
    m_arena.replace(n, result, symbol("arena.array.private-store"));
    candidate.commit();
    return true;
}

rewrite_session::compression_status rewrite_session::compress_bv() {
    m_rewriter.check_state();
    trial session(m_arena);
    m_steps = m_trials = m_skipped_measures = 0;
    struct pair { node_id x, y; func_decl* decl; };
    unsigned max_trials = m_arena_params.max_trials();
    auto status = compression_status::trial_limit;
    while (m_trials < max_trials) {
        node_index_map<unsigned> ids;
        cost best_cost = measure(ids);
        pair best{};
        auto nodes = postorder();
        // Structural ids of the binary add/mul nodes in the query before any trial. A trial
        // only replaces operand lists, so a node whose cone it changes contains the shared
        // pair and is too large to equal it: the pair is structurally new exactly when its
        // key is absent here.
        struct binary_key {
            unsigned decl, x, y;
            bool operator==(binary_key const&) const = default;
        };
        struct binary_hash {
            size_t operator()(binary_key const& k) const { return combine_hash(hash_u_u(k.decl, k.x), hash_u(k.y)); }
        };
        std::unordered_set<binary_key, binary_hash> binary;
        // The n-ary sums and products, in postorder. A trial replaces only these, and a
        // replacement redirects only the replaced node, so no other node can become one
        // during a trial: scanning them instead of the whole query is exact.
        vector<node_id> lists;
        for (auto n : nodes)
            if (m_arena.num_args(n) >= 3 && (m_builder.is_bv(n, OP_BADD) || m_builder.is_bv(n, OP_BMUL)))
                lists.push_back(n);
        for (auto n : nodes)
            if (m_arena.num_args(n) == 2 && (m_builder.is_bv(n, OP_BADD) || m_builder.is_bv(n, OP_BMUL)))
                binary.insert({m_arena.get_decl(n)->get_id(), ids.find(m_arena.find(m_arena.arg(n, 0)).index),
                               ids.find(m_arena.find(m_arena.arg(n, 1)).index)});
        // Returns the number of rewritten operand lists; fresh reports whether the shared
        // pair is a new row with no structurally equal binary node in the query.
        auto apply = [&](pair const& p, bool& fresh) {
            size_t before = m_arena.num_nodes();
            auto shared = m_builder.mk_app(p.decl, {p.x, p.y});
            fresh = m_arena.num_nodes() > before &&
                !binary.contains({p.decl->get_id(), ids.find(m_arena.find(p.x).index), ids.find(m_arena.find(p.y).index)});
            unsigned changed = 0;
            for (auto n : lists) {
                if (!m_builder.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
                n = m_arena.find(n);
                if (m_arena.get_decl(n) != p.decl) continue;
                if (m_arena.num_args(n) < 3) continue;
                auto args = m_builder.args_view(n);
                unsigned x = args.size(), y = args.size();
                for (unsigned i = 0; i < args.size(); ++i) {
                    if (x == args.size() && m_builder.equal(args[i], p.x)) x = i;
                    else if (y == args.size() && m_builder.equal(args[i], p.y)) y = i;
                }
                if (x == args.size() || y == args.size()) continue;
                vector<node_id> next{shared};
                for (unsigned i = 0; i < args.size(); ++i) if (i != x && i != y) next.push_back(args[i]);
                auto replacement = m_builder.mk_app(p.decl, next);
                m_arena.replace(n, replacement, symbol("arena.bv.share"));
                ++changed;
            }
            return changed;
        };
        bool exhausted = false;
        for (auto n : nodes) {
            if (!(m_builder.is_bv(n, OP_BADD) || m_builder.is_bv(n, OP_BMUL))) continue;
            auto args = m_builder.copy_args(n);
            for (unsigned i = 0; i < args.size() && !exhausted; ++i) {
                for (unsigned j = i + 1; j < args.size(); ++j) {
                    if (m_trials == max_trials) { exhausted = true; break; }
                    if (!m_builder.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
                    ++m_trials;
                    trial candidate(m_arena);
                    pair p{args[i], args[j], m_arena.get_decl(n)};
                    bool fresh;
                    unsigned changed = apply(p, fresh);
                    // A new pair node shared by a single operand list adds a node and an edge
                    // and keeps the gate weight (w + w(k-2) = w(k-1)), so it cannot improve
                    // the cost; skip measuring the whole query.
                    if (changed == 1 && fresh) { ++m_skipped_measures; continue; }
                    if (changed) {
                        auto c = measure();
                        if (c < best_cost) { best_cost = c; best = p; }
                    }
                }
            }
            if (exhausted) break;
        }
        m_rewriter.check_state();
        if (!best.decl) {
            status = exhausted ? compression_status::trial_limit : compression_status::complete;
            break;
        }
        step();
        trial candidate(m_arena);
        bool fresh;
        if (!apply(best, fresh) || !(measure() == best_cost))
            throw std::logic_error("arena candidate changed during replay");
        m_rewriter.check_state();
        candidate.commit();
    }
    session.commit();
    return status;
}

}
