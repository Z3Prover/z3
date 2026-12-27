/*++
Copyright (c) 2026 Microsoft Corporation
--*/
#include "ast/arena2/arena2_solve_eqs_plugin.h"
#include "ast/arena2/arena2_node_set.h"
#include "params/tactic_params.hpp"

namespace arena2 {

namespace {

bool is_variable(rewrite_builder& b, node_id n) {
    return b.a.get_kind(n) == AST_APP && b.a.num_args(n) == 0 &&
        b.a.get_decl(n)->get_family_id() == null_family_id &&
        !b.a.get_decl(n)->is_polymorphic();
}

class basic_solve_eqs : public solve_eqs_plugin {
    bool m_ite_solver;
public:
    explicit basic_solve_eqs(params_ref const& p):
        m_ite_solver(p.get_bool("ite_solver", tactic_params(p).solve_eqs_ite_solver())) {}

    void get_candidates(rewrite_builder& b, node_id n, vector<candidate>& out) override {
        if (!b.is_basic(n, OP_EQ)) {
            auto conditional = [&](node_id condition, node_id yes, node_id no) {
                if (!b.is_basic(yes, OP_EQ) || !b.is_basic(no, OP_EQ)) return;
                for (unsigned i = 0; i < 2; ++i)
                    for (unsigned j = 0; j < 2; ++j) {
                        auto variable = b.a.arg(yes, i);
                        if (!is_variable(b, variable) || !b.equal(variable, b.a.arg(no, j))) continue;
                        candidate c{variable};
                        c.condition = condition;
                        c.then_term = b.a.arg(yes, 1 - i);
                        c.else_term = b.a.arg(no, 1 - j);
                        out.push_back(std::move(c));
                    }
            };
            if (m_ite_solver && b.is_basic(n, OP_ITE))
                conditional(b.a.arg(n, 0), b.a.arg(n, 1), b.a.arg(n, 2));
            if (m_ite_solver && (b.is_basic(n, OP_OR) || b.is_basic(n, OP_AND)) && b.a.num_args(n) == 2) {
                auto lhs = b.a.arg(n, 0), rhs = b.a.arg(n, 1);
                auto inner = b.is_basic(n, OP_OR) ? OP_AND : OP_OR;
                if (b.is_basic(lhs, inner) && b.is_basic(rhs, inner) &&
                    b.a.num_args(lhs) == 2 && b.a.num_args(rhs) == 2)
                    for (unsigned i = 0; i < 2; ++i)
                        for (unsigned j = 0; j < 2; ++j) {
                            auto x = b.a.arg(lhs, i), y = b.a.arg(rhs, j);
                            if ((b.is_basic(x, OP_NOT) && b.equal(b.a.arg(x, 0), y)) ||
                                (b.is_basic(y, OP_NOT) && b.equal(x, b.a.arg(y, 0)))) {
                                auto yes = b.a.arg(lhs, 1 - i), no = b.a.arg(rhs, 1 - j);
                                if (inner == OP_OR) std::swap(yes, no);
                                conditional(x, yes, no);
                            }
                        }
            }
            auto variable = b.is_basic(n, OP_NOT) ? b.a.arg(n, 0) : n;
            out.push_back({variable});
            return;
        }
        auto x = b.a.arg(n, 0), y = b.a.arg(n, 1);
        auto value = [&](node_id t) {
            rational r;
            return b.is_true(t) || b.is_false(t) || b.numeral(t, r) || b.bv_numeral(t, r);
        };
        if (value(x) && value(y)) return;
        if (value(x) || (!value(y) && !is_variable(b, x) && is_variable(b, y)) ||
            (!value(y) && is_variable(b, x) == is_variable(b, y) && b.compare(x, y) < 0))
            std::swap(x, y);
        candidate first{x, y, is_variable(b, x) || value(y) ? priority::definition : priority::term};
        first.written = x == b.a.arg(n, 0);
        out.push_back(std::move(first));
        if (!value(y)) {
            candidate second{y, x, is_variable(b, y) || value(x) ? priority::definition : priority::term};
            second.written = y == b.a.arg(n, 0);
            out.push_back(std::move(second));
        }
    }

    node_id solve(rewrite_builder& b, node_id n, candidate const& c, symbol& rule) override {
        if (c.condition != node_id{}) {
            rule = symbol("arena.solve-eqs.ite");
            return b.mk_basic(OP_ITE, {c.condition, c.then_term, c.else_term});
        }
        rule = symbol::null;
        return c.term == node_id{} ? b.boolean(!b.is_basic(n, OP_NOT)) : c.term;
    }

    void term_leaves(rewrite_builder& b, node_id n, candidate const& c, vector<node_id>& out) override {
        if (c.condition != node_id{}) {
            out.push_back(c.condition);
            out.push_back(c.then_term);
            out.push_back(c.else_term);
        }
        else solve_eqs_plugin::term_leaves(b, n, c, out);
    }
};

class bv_solve_eqs : public solve_eqs_plugin {
    bool invertible(rewrite_builder& b, node_id n, unsigned i) {
        if (b.is_bv(n, OP_BADD) || b.is_bv(n, OP_BSUB) || b.is_bv(n, OP_BNEG) ||
            b.is_bv(n, OP_BNOT) || b.is_bv(n, OP_BXOR)) return true;
        if (!b.is_bv(n, OP_BMUL)) return false;
        rational r;
        for (unsigned j = 0; j < b.a.num_args(n); ++j) {
            if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
            if (i != j && (!b.bv_numeral(b.a.arg(n, j), r) || !r.is_odd())) return false;
        }
        return true;
    }

public:
    void get_candidates(rewrite_builder& b, node_id n, vector<candidate>& out) override {
        if (!b.is_basic(n, OP_EQ) || !b.bv.is_bv_sort(b.a.get_sort(b.a.arg(n, 0)))) return;
        struct frame { node_id n; unsigned next = 0; };
        vector<frame> todo;
        unsigned_vector path;
        for (unsigned side = 0; side < 2; ++side) {
            node_set seen;
            path.reset();
            path.push_back(side);
            todo.push_back({b.a.arg(n, side)});
            seen.insert(todo.back().n);
            while (!todo.empty()) {
                if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
                auto& f = todo.back();
                if (is_variable(b, f.n) && path.size() > 1) {
                    candidate c{f.n, {}, priority::theory};
                    c.path = path;
                    for (auto const& g : todo) c.nodes.push_back(g.n);
                    c.written = side == 0;
                    out.push_back(std::move(c));
                }
                if (f.next == b.a.num_args(f.n)) {
                    todo.pop_back();
                    path.pop_back();
                }
                else {
                    unsigned i = f.next++;
                    if (!invertible(b, f.n, i)) continue;
                    auto child = b.a.arg(f.n, i);
                    if (seen.contains(child)) continue;
                    seen.insert(child);
                    path.push_back(i);
                    todo.push_back({child});
                }
            }
        }
    }

    void term_leaves(rewrite_builder& b, node_id n, candidate const& c, vector<node_id>& out) override {
        out.push_back(b.a.arg(n, 1 - c.path[0]));
        auto lhs = b.a.arg(n, c.path[0]);
        for (unsigned k = 1; k < c.path.size(); ++k) {
            if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
            unsigned i = c.path[k];
            for (unsigned j = 0; j < b.a.num_args(lhs); ++j)
                if (i != j) out.push_back(b.a.arg(lhs, j));
            lhs = b.a.arg(lhs, i);
        }
    }

    node_id solve(rewrite_builder& b, node_id n, candidate const& c, symbol& rule) override {
        auto lhs = b.a.arg(n, c.path[0]);
        auto rhs = b.a.arg(n, 1 - c.path[0]);
        unsigned width = b.bv.get_bv_size(b.a.get_sort(lhs));
        for (unsigned k = 1; k < c.path.size(); ++k) {
            if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
            unsigned i = c.path[k];
            if (b.is_bv(lhs, OP_BNEG)) rhs = b.mk_bv(OP_BNEG, {rhs});
            else if (b.is_bv(lhs, OP_BNOT)) rhs = b.mk_bv(OP_BNOT, {rhs});
            else if (b.is_bv(lhs, OP_BSUB)) {
                if (i != 0)
                    rhs = b.mk_bv(OP_BSUB, {b.a.arg(lhs, 0), rhs});
                for (unsigned j = 1; j < b.a.num_args(lhs); ++j) {
                    if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
                    if (i != j)
                        rhs = b.mk_bv(i == 0 ? OP_BADD : OP_BSUB, {rhs, b.a.arg(lhs, j)});
                }
            }
            else if (b.is_bv(lhs, OP_BMUL)) {
                rational coefficient(1), r, inverse;
                for (unsigned j = 0; j < b.a.num_args(lhs); ++j) {
                    if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
                    if (i == j) continue;
                    VERIFY(b.bv_numeral(b.a.arg(lhs, j), r));
                    coefficient = mod(coefficient * r, rational::power_of_two(width));
                }
                VERIFY(coefficient.mult_inverse(width, inverse));
                auto factor = b.bv_number(inverse, width);
                rhs = b.mk_bv(OP_BMUL, {factor, rhs});
            }
            else {
                auto op = b.is_bv(lhs, OP_BXOR) ? OP_BXOR : OP_BSUB;
                for (unsigned j = 0; j < b.a.num_args(lhs); ++j) {
                    if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
                    if (i != j) rhs = b.mk_bv(op, {rhs, b.a.arg(lhs, j)});
                }
            }
            lhs = b.a.arg(lhs, i);
        }
        rule = symbol("arena.solve-eqs.bv");
        return rhs;
    }
};

}

void register_solve_eqs_plugins(scoped_ptr_vector<solve_eqs_plugin>& plugins, params_ref const& params) {
    plugins.push_back(alloc(basic_solve_eqs, params));
    plugins.push_back(alloc(bv_solve_eqs));
    register_theory_solve_eqs_plugins(plugins, params);
}

}
