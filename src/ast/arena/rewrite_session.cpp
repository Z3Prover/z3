/*++
Copyright (c) 2026 Microsoft Corporation

--*/
#include "ast/arena/rewrite_session.h"
#include "ast/ast_util.h"
#include "ast/array_decl_plugin.h"
#include "util/map.h"
#include "ast/arena/node_set.h"
#include <map>
#include <stdexcept>
#include <tuple>
#include <vector>

namespace arena {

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
    m_arena(m), m_builder(m_arena, p), m_bridge(m_arena), m_inputs(m), m_rewriter(m_arena, p), m_params(p) {
    m_arena.set_statistics(&m_statistics);
}

unsigned rewrite_session::add_root(expr* term) {
    if (!term || !is_ground(term) || has_quantifiers(term))
        throw std::invalid_argument("arena sessions require ground, quantifier-free terms");
    trial scope(m_arena);
    auto id = m_bridge.import_expr(term);
    auto root = m_arena.add_root(id);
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
    if (m_steps >= m_params.get_uint("arena_max_steps", 10000))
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
            if (!m_builder.m.limit().inc()) throw rewriter_exception(Z3_CANCELED_MSG);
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
    bool changed;
    do {
        changed = false;
        for (auto id : postorder()) {
            if (m_arena.is_replaced(id) || m_arena.query_uses(id) == 0) continue;
            trial candidate(m_arena);
            node_id result;
            symbol rule;
            if (m_rewriter.reduce_node(id, result, rule) && !m_builder.equal(id, result)) {
                step();
                m_arena.replace(id, result, rule);
                candidate.commit();
                changed = true;
            }
        }
        if (m_params.get_bool("arena_private_store", false))
            for (auto id : postorder())
                if (private_store(id)) changed = true;
    } while (changed);
    session.commit();
}

bool rewrite_session::cost::operator<(cost const& other) const {
    return std::tie(bv_gates, nodes, edges) < std::tie(other.bv_gates, other.nodes, other.edges);
}

rewrite_session::cost rewrite_session::measure() const {
    auto add = [](uint64_t x, uint64_t y) {
        return x > UINT64_MAX - y ? UINT64_MAX : x + y;
    };
    auto mul = [](uint64_t x, uint64_t y) {
        return y && x > UINT64_MAX / y ? UINT64_MAX : x * y;
    };
    using key = std::pair<unsigned, std::vector<unsigned>>;
    std::map<key, unsigned> canonical;
    u_map<unsigned> ids;
    cost result;
    for_each_postorder([&](node_id n) {
        key k{m_arena.get_decl(n)->get_id(), {}};
        for (unsigned i = 0; i < m_arena.num_args(n); ++i)
            k.second.push_back(ids.find(m_arena.arg(n, i).index));
        auto [it, fresh] = canonical.emplace(std::move(k), static_cast<unsigned>(canonical.size()));
        ids.insert(n.index, it->second);
        if (!fresh) return;
        ++result.nodes;
        unsigned arity = m_arena.num_args(n);
        result.edges += arity;
        if (arity > 1 && (m_builder.is_bv(n, OP_BADD) || m_builder.is_bv(n, OP_BMUL))) {
            uint64_t width = m_builder.bv.get_bv_size(m_arena.get_sort(n));
            result.bv_gates = add(result.bv_gates,
                mul(mul(arity - 1, width), m_builder.is_bv(n, OP_BMUL) ? width : 1));
        }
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

void rewrite_session::compress_bv() {
    trial session(m_arena);
    m_steps = m_trials = 0;
    struct pair { node_id x, y; func_decl* decl; };
    unsigned max_trials = m_params.get_uint("arena_max_trials", 128);
    while (m_trials < max_trials) {
        cost best_cost = measure();
        pair best{};
        auto nodes = postorder();
        auto apply = [&](pair const& p) {
            auto shared = m_builder.mk_app(p.decl, {p.x, p.y});
            bool changed = false;
            for (auto n : nodes) {
                if (!m_builder.m.limit().inc()) throw rewriter_exception(Z3_CANCELED_MSG);
                n = m_arena.find(n);
                if (m_arena.get_decl(n) != p.decl || m_arena.num_args(n) < 3) continue;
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
                changed = true;
            }
            return changed;
        };
        for (auto n : nodes) {
            if (m_trials >= max_trials) break;
            if (!(m_builder.is_bv(n, OP_BADD) || m_builder.is_bv(n, OP_BMUL))) continue;
            auto args = m_builder.copy_args(n);
            for (unsigned i = 0; i < args.size() && m_trials < max_trials; ++i) {
                for (unsigned j = i + 1; j < args.size() && m_trials < max_trials; ++j) {
                    if (!m_builder.m.limit().inc()) throw rewriter_exception(Z3_CANCELED_MSG);
                    ++m_trials;
                    trial candidate(m_arena);
                    pair p{args[i], args[j], m_arena.get_decl(n)};
                    if (apply(p)) {
                        auto c = measure();
                        if (c < best_cost) { best_cost = c; best = p; }
                    }
                }
            }
        }
        if (!best.decl) break;
        step();
        trial candidate(m_arena);
        if (!apply(best) || !(measure() == best_cost))
            throw std::logic_error("arena candidate changed during replay");
        candidate.commit();
    }
    session.commit();
}

}
