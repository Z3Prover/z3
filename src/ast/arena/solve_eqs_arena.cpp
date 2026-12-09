/*++
Copyright (c) 2026 Microsoft Corporation
--*/
#include "ast/arena/solve_eqs_arena.h"
#include "ast/arena/node_set.h"

namespace arena {

solve_eqs_arena::solve_eqs_arena(ast_manager& m, params_ref const& p):
    m_arena(m), b(m_arena, p), m_assertions(m, m_arena), m_rewriter(m_arena, p), m_params(p) {}

void solve_eqs_arena::step() {
    if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
    if (++m_steps > m_params.get_uint("arena_max_steps", 10000))
        throw rewriter_exception(Z3_MAX_STEPS_MSG);
}

bool solve_eqs_arena::ground(node_id n) const {
    vector<node_id> todo{n};
    node_set seen;
    while (!todo.empty()) {
        if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
        auto n = todo.back(); todo.pop_back();
        if (seen.contains(n)) continue;
        seen.insert(n);
        if (m_arena.get_kind(n) != AST_APP) return false;
        for (auto child : b.args_view(n)) todo.push_back(child);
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

bool solve_eqs_arena::candidate(node_id n, node_id& variable, node_id& term) {
    if (!ground(n) || b.is_true(n) || b.is_false(n)) return false;
    if (b.is_basic(n, OP_EQ)) {
        variable = m_arena.arg(n, 0);
        term = m_arena.arg(n, 1);
        auto atom = [&](node_id x) {
            return m_arena.num_args(x) == 0 && m_arena.get_decl(x)->get_family_id() == null_family_id &&
                !m_arena.get_decl(x)->is_polymorphic();
        };
        auto value = [&](node_id x) {
            rational r;
            return b.is_true(x) || b.is_false(x) || b.numeral(x, r) || b.bv_numeral(x, r);
        };
        if (value(variable) && value(term)) return false;
        if (value(variable) || (!value(term) && !atom(variable) && atom(term)) ||
            (!value(term) && atom(variable) == atom(term) && b.compare(variable, term) < 0))
            std::swap(variable, term);
    }
    else {
        variable = b.is_basic(n, OP_NOT) ? m_arena.arg(n, 0) : n;
        term = b.boolean(!b.is_basic(n, OP_NOT));
    }
    return !b.equal(variable, term) && !occurs(variable, term);
}

void solve_eqs_arena::normalize() {
    bool changed;
    do {
        changed = false;
        vector<node_id> order;
        node_set seen;
        struct frame { node_id n; unsigned next = 0; };
        vector<frame> todo;
        for (unsigned i = 0; i < m_arena.num_root_slots(); ++i) {
            auto root = m_arena.root(i);
            if (root == node_id{} || seen.contains(root)) continue;
            todo.push_back({root});
            while (!todo.empty()) {
                if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
                auto& f = todo.back();
                if (f.next < m_arena.num_args(f.n)) {
                    auto child = m_arena.arg(f.n, f.next++);
                    if (!seen.contains(child)) todo.push_back({child});
                }
                else {
                    seen.insert(f.n);
                    order.push_back(f.n);
                    todo.pop_back();
                }
            }
        }
        for (auto n : order) {
            if (m_arena.is_replaced(n) || !m_arena.query_uses(n)) continue;
            auto mark = m_arena.mark();
            node_id result;
            symbol rule;
            if (m_rewriter.reduce_node(n, result, rule) && !b.equal(n, result)) {
                step();
                m_arena.replace(n, result, rule);
                changed = true;
            }
            else m_arena.rollback(mark);
        }
    } while (changed);
    m_assertions.refresh();
    m_assertions.flatten();
}

void solve_eqs_arena::reduce() {
    // The whole call is transactional, including assertion-version invalidations.
    auto mark = m_assertions.mark();
    try {
        m_steps = 0;
        m_rewriter.prepare_plugins();
        normalize();
        bool changed;
        do {
            changed = false;
            for (unsigned i = 0; i < num_assertions(); ++i) {
                auto const& v = m_assertions.at(m_assertions.current(i));
                if (v.retained) continue;
                node_id variable, term;
                if (!candidate(m_arena.find(v.node), variable, term)) continue;
                bool used = false;
                for (unsigned j = 0; j < num_assertions() && !used; ++j) {
                    auto const& other = m_assertions.at(m_assertions.current(j));
                    if (i != j && !other.retained) used = occurs(variable, m_arena.find(other.node));
                }
                if (!used) continue;
                step();
                unsigned reason = m_assertions.retain(i);
                m_arena.replace_asserted(variable, term, reason);
                normalize();
                changed = true;
            }
        } while (changed);
    }
    catch (...) { m_assertions.rollback(mark); throw; }
}

}
