/*++
Copyright (c) 2026 Microsoft Corporation
--*/
#include "ast/arena/arena_solve_eqs_plugin.h"
#include "ast/arena/arena_node_set.h"
#include "params/tactic_params.hpp"
#include "params/arena_params.hpp"
#include <unordered_map>

namespace arena {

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

// The linear form of l - r. Atoms are representatives in first-occurrence order;
// occurrences counts their linear positions before coefficients are merged.
struct linear_form {
    vector<node_id> atoms;
    vector<rational> coefficients;
    unsigned_vector occurrences;
    rational constant;
    unsigned width = 0;  // bit-vector width, 0 for arithmetic
    sort* range = nullptr;
};

// Bit-vector coefficients are kept modulo 2^w as the representative of least magnitude, so
// -1 stays -1 instead of 2^w - 1: wide vectors (tens of thousands of bits) then need no
// 2^w-bit arithmetic unless a coefficient is that large.
void reduce_symmetric(rational& c, unsigned width) {
    if (abs(c).get_num_bits() < width)
        return;
    rational modulus = rational::power_of_two(width);
    c = mod(c, modulus);
    if (c.get_num_bits() == width)
        c -= modulus;
}

// Bounded like linear_bv: a DAG is expanded along every path, so visits are counted.
bool linearize(rewrite_builder& b, node_id equation, linear_form& f) {
    if (!b.is_basic(equation, OP_EQ)) return false;
    f.range = b.a.get_sort(b.a.arg(equation, 0));
    bool bv = b.bv.is_bv_sort(f.range);
    if (!bv && !b.arith.is_int_real(f.range)) return false;
    if (bv) f.width = b.bv.get_bv_size(f.range);
    unsigned const max_visits = 256, max_atoms = 64;
    unsigned visits = 0;
    std::unordered_map<unsigned, unsigned> index;
    vector<std::pair<node_id, rational>> todo;
    todo.push_back({b.a.arg(equation, 0), rational::one()});
    todo.push_back({b.a.arg(equation, 1), rational::minus_one()});
    while (!todo.empty()) {
        if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
        if (++visits > max_visits) return false;
        auto [n, c] = todo.back();
        todo.pop_back();
        n = b.a.find(n);
        if (c.is_zero()) continue;
        rational r;
        if (bv ? b.bv_numeral(n, r) : b.numeral(n, r)) { f.constant += c * r; continue; }
        if (!bv && b.is_arith(n, OP_TO_REAL) && b.numeral(b.a.arg(n, 0), r)) { f.constant += c * r; continue; }
        unsigned arity = b.a.num_args(n);
        bool add = bv ? b.is_bv(n, OP_BADD) : b.is_arith(n, OP_ADD);
        bool sub = bv ? b.is_bv(n, OP_BSUB) : b.is_arith(n, OP_SUB);
        bool neg = bv ? b.is_bv(n, OP_BNEG) : b.is_arith(n, OP_UMINUS);
        bool mul = bv ? b.is_bv(n, OP_BMUL) : b.is_arith(n, OP_MUL);
        if (add || sub) {
            for (unsigned i = 0; i < arity; ++i)
                todo.push_back({b.a.arg(n, i), sub && i > 0 ? -c : c});
            continue;
        }
        if (neg && arity == 1) { todo.push_back({b.a.arg(n, 0), -c}); continue; }
        if (mul) {
            rational product(1);
            unsigned other = UINT_MAX, others = 0;
            for (unsigned i = 0; i < arity; ++i) {
                if (bv ? b.bv_numeral(b.a.arg(n, i), r) : b.numeral(b.a.arg(n, i), r)) product *= r;
                else { other = i; ++others; }
            }
            if (others == 0) { f.constant += c * product; continue; }
            if (others == 1) { todo.push_back({b.a.arg(n, other), c * product}); continue; }
        }
        if (!bv && b.is_arith(n, OP_DIV) && arity == 2 && b.numeral(b.a.arg(n, 1), r) && !r.is_zero()) {
            todo.push_back({b.a.arg(n, 0), c / r});
            continue;
        }
        auto it = index.find(n.index);
        if (it == index.end()) {
            if (f.atoms.size() == max_atoms) return false;
            index.emplace(n.index, f.atoms.size());
            f.atoms.push_back(n);
            f.coefficients.push_back(c);
            f.occurrences.push_back(1);
        }
        else {
            f.coefficients[it->second] += c;
            ++f.occurrences[it->second];
        }
    }
    if (bv) {
        for (auto& c : f.coefficients) reduce_symmetric(c, f.width);
        reduce_symmetric(f.constant, f.width);
    }
    return true;
}

// The factor that divides x's coefficient out exactly: its inverse modulo 2^w for
// bit-vectors, 1/c for reals; integers need c to divide every other coefficient and k.
bool linear_inverse(rewrite_builder& b, linear_form const& f, unsigned k, rational& inverse) {
    rational const& c = f.coefficients[k];
    if (c.is_zero()) return false;
    if (f.width) {
        if (!c.is_odd()) return false;
        if (c.is_one() || c.is_minus_one()) { inverse = c; return true; }
        return (c.is_neg() ? mod(c, rational::power_of_two(f.width)) : c).mult_inverse(f.width, inverse);
    }
    if (b.arith.is_int(f.range)) {
        for (unsigned j = 0; j < f.atoms.size(); ++j)
            if (j != k && !divides(c, f.coefficients[j])) return false;
        if (!divides(c, f.constant)) return false;
    }
    inverse = rational::one() / c;
    return true;
}

bool linear_variable(rewrite_builder& b, linear_form const& f, unsigned k) {
    return f.occurrences[k] > 1 && is_variable(b, f.atoms[k]);
}

}

void linear_candidates(rewrite_builder& b, node_id equation, vector<solve_eqs_plugin::candidate>& out) {
    linear_form f;
    if (!linearize(b, equation, f)) return;
    rational inverse;
    for (unsigned k = 0; k < f.atoms.size(); ++k) {
        if (!linear_variable(b, f, k) || !linear_inverse(b, f, k, inverse)) continue;
        solve_eqs_plugin::candidate c{f.atoms[k], {}, solve_eqs_plugin::priority::theory};
        c.linear = true;
        out.push_back(std::move(c));
    }
}

void linear_leaves(rewrite_builder& b, node_id equation, node_id variable, vector<node_id>& out) {
    linear_form f;
    if (!linearize(b, equation, f)) return;
    for (unsigned k = 0; k < f.atoms.size(); ++k)
        if (f.atoms[k] != b.a.find(variable) && !f.coefficients[k].is_zero()) out.push_back(f.atoms[k]);
}

node_id linear_solve(rewrite_builder& b, node_id equation, node_id variable) {
    linear_form f;
    if (!linearize(b, equation, f)) return variable;
    unsigned k = 0;
    while (k < f.atoms.size() && f.atoms[k] != b.a.find(variable)) ++k;
    rational inverse;
    if (k == f.atoms.size() || !linear_variable(b, f, k) || !linear_inverse(b, f, k, inverse)) return variable;
    rational modulus = f.width ? rational::power_of_two(f.width) : rational::zero();
    auto scale = [&](rational const& c) {
        rational r = -c * inverse;
        return f.width ? mod(r, modulus) : r;
    };
    auto number = [&](rational const& r) { return f.width ? b.bv_number(r, f.width) : b.number(r, f.range); };
    vector<node_id> sum;
    for (unsigned j = 0; j < f.atoms.size(); ++j) {
        if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
        if (j == k) continue;
        rational r = scale(f.coefficients[j]);
        if (r.is_zero()) continue;
        if (r.is_one()) { sum.push_back(f.atoms[j]); continue; }
        auto factor = number(r);
        sum.push_back(f.width ? b.mk_bv(OP_BMUL, {factor, f.atoms[j]}) : b.mk_arith(OP_MUL, {factor, f.atoms[j]}));
    }
    rational constant = scale(f.constant);
    if (!constant.is_zero() || sum.empty()) sum.push_back(number(constant));
    if (sum.size() == 1) return sum[0];
    return f.width ? b.mk_bv(OP_BADD, sum) : b.mk_arith(OP_ADD, sum);
}

namespace {

class bv_solve_eqs : public solve_eqs_plugin {
    bool m_linear;
    // Reused across equations: a fresh node_set sizes its bit vector by the highest node
    // index, so each equation would clear memory proportional to the arena.
    node_set m_seen;
    vector<node_id> m_marked;
    void mark(node_id n) { m_seen.insert(n); m_marked.push_back(n); }
    void unmark() {
        for (auto n : m_marked) m_seen.erase(n);
        m_marked.reset();
    }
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
    explicit bv_solve_eqs(params_ref const& p): m_linear(arena_solve_eqs_params(p).linear()) {}

    void get_candidates(rewrite_builder& b, node_id n, vector<candidate>& out) override {
        if (!b.is_basic(n, OP_EQ) || !b.bv.is_bv_sort(b.a.get_sort(b.a.arg(n, 0)))) return;
        if (m_linear) linear_candidates(b, n, out);
        struct frame { node_id n; unsigned next = 0; };
        vector<frame> todo;
        unsigned_vector path;
        struct cleanup { bv_solve_eqs& p; ~cleanup() { p.unmark(); } } clear{*this};
        for (unsigned side = 0; side < 2; ++side) {
            unmark();
            path.reset();
            path.push_back(side);
            todo.push_back({b.a.arg(n, side)});
            mark(todo.back().n);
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
                    if (m_seen.contains(child)) continue;
                    mark(child);
                    path.push_back(i);
                    todo.push_back({child});
                }
            }
        }
    }

    void term_leaves(rewrite_builder& b, node_id n, candidate const& c, vector<node_id>& out) override {
        if (c.linear) { linear_leaves(b, n, c.variable, out); return; }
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
        if (c.linear) {
            rule = symbol("arena.solve-eqs.linear");
            return linear_solve(b, n, c.variable);
        }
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
    plugins.push_back(alloc(bv_solve_eqs, params));
    register_theory_solve_eqs_plugins(plugins, params);
}

}
