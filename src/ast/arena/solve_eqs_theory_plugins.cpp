/*++
Copyright (c) 2026 Microsoft Corporation
--*/
#include "ast/arena/solve_eqs_plugin.h"
#include "ast/arena/assertion_bridge.h"
#include "ast/array_decl_plugin.h"
#include "ast/ff_decl_plugin.h"
#include <map>
#include <unordered_map>
#include <unordered_set>

namespace arena {
namespace {

bool variable(rewrite_builder& b, node_id n) {
    return b.a.get_kind(n) == AST_APP && !b.a.num_args(n) &&
        b.a.get_decl(n)->get_family_id() == null_family_id &&
        !b.a.get_decl(n)->is_polymorphic();
}

vector<node_id> subterms(rewrite_builder& b, node_id root) {
    vector<node_id> result, todo{root};
    node_set seen;
    while (!todo.empty()) {
        if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
        auto n = b.a.find(todo.back());
        todo.pop_back();
        if (seen.contains(n)) continue;
        seen.insert(n);
        result.push_back(n);
        for (auto child : b.args_view(n)) todo.push_back(child);
    }
    return result;
}

bool numeral(rewrite_builder& b, node_id n, rational& value) {
    bool negative = false;
    while (b.is_arith(n, OP_TO_REAL) || b.is_arith(n, OP_UMINUS)) {
        negative ^= b.is_arith(n, OP_UMINUS);
        n = b.a.arg(n, 0);
    }
    if (!b.numeral(n, value)) return false;
    if (negative) value.neg();
    return true;
}

void infer(rewrite_builder& b, assertion_bridge& assertions, node_id equality, unsigned_vector const& premises) {
    for (unsigned i = 0; i < assertions.size(); ++i) {
        if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
        auto existing = assertions.at(assertions.current(i)).node;
        if (b.equal(equality, existing) ||
            (b.is_basic(equality, OP_EQ) && b.is_basic(existing, OP_EQ) &&
             b.equal(b.a.arg(equality, 0), b.a.arg(existing, 1)) &&
             b.equal(b.a.arg(equality, 1), b.a.arg(existing, 0)))) return;
    }
    expr_dependency_ref dependency(b.m);
    for (unsigned i : premises) dependency = b.m.mk_join(dependency, assertions.read(i).dep());
    rewrite_arena_bridge bridge(b.a);
    auto expression = bridge.export_expr(equality);
    assertions.assert_expr(expression, nullptr, dependency);
}

class arith_solve_eqs : public solve_eqs_plugin {
    std::unordered_set<uint64_t> m_inferred;
    bool m_enabled;
public:
    explicit arith_solve_eqs(params_ref const& p): m_enabled(p.get_bool("theory_solver", true)) {}
    void reset() override { m_inferred.clear(); }
    void get_candidates(rewrite_builder& b, node_id n, vector<candidate>& out) override {
        if (!m_enabled || !b.is_basic(n, OP_EQ) ||
            !b.arith.is_int_real(b.a.get_sort(b.a.arg(n, 0)))) return;
        struct frame { node_id n; unsigned next = 0; };
        for (unsigned side = 0; side < 2; ++side) {
            vector<frame> todo{{b.a.arg(n, side)}};
            node_set seen;
            seen.insert(todo.back().n);
            unsigned_vector path; path.push_back(side);
            while (!todo.empty()) {
                if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
                auto& f = todo.back();
                if (!f.next && path.size() > 1 && variable(b, f.n)) {
                    candidate c{f.n, {}, priority::theory};
                    c.path = path; c.written = side == 0;
                    out.push_back(std::move(c));
                }
                if (f.next == b.a.num_args(f.n)) { todo.pop_back(); path.pop_back(); continue; }
                unsigned i = f.next++;
                bool invertible = b.is_arith(f.n, OP_ADD) || b.is_arith(f.n, OP_UMINUS) ||
                    (b.is_arith(f.n, OP_SUB) && b.a.num_args(f.n) == 2);
                if (b.is_arith(f.n, OP_MUL)) {
                    invertible = true;
                    rational coefficient(1), r;
                    for (unsigned j = 0; j < b.a.num_args(f.n); ++j)
                        if (i != j) {
                            if (!numeral(b, b.a.arg(f.n, j), r) || r.is_zero()) invertible = false;
                            else coefficient *= r;
                        }
                    invertible &= b.arith.is_real(b.a.get_sort(f.n)) || coefficient == 1 || coefficient == -1;
                }
                auto child = b.a.arg(f.n, i);
                if (invertible && !seen.contains(child)) {
                    seen.insert(child); path.push_back(i); todo.push_back({child});
                }
            }
        }
    }

    void term_leaves(rewrite_builder& b, node_id n, candidate const& c, vector<node_id>& out) override {
        out.push_back(b.a.arg(n, 1 - c.path[0]));
        auto lhs = b.a.arg(n, c.path[0]);
        for (unsigned k = 1; k < c.path.size(); ++k) {
            if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
            for (unsigned i = 0; i < b.a.num_args(lhs); ++i)
                if (i != c.path[k]) out.push_back(b.a.arg(lhs, i));
            lhs = b.a.arg(lhs, c.path[k]);
        }
    }

    node_id solve(rewrite_builder& b, node_id n, candidate const& c, symbol& rule) override {
        auto lhs = b.a.arg(n, c.path[0]), rhs = b.a.arg(n, 1 - c.path[0]);
        for (unsigned k = 1; k < c.path.size(); ++k) {
            if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
            unsigned selected = c.path[k];
            if (b.is_arith(lhs, OP_UMINUS)) rhs = b.mk_arith(OP_UMINUS, {rhs});
            else if (b.is_arith(lhs, OP_SUB)) {
                auto other = b.a.arg(lhs, 1 - selected);
                rhs = selected == 0 ? b.mk_arith(OP_ADD, {rhs, other}) :
                    b.mk_arith(OP_SUB, {other, rhs});
            }
            else if (b.is_arith(lhs, OP_MUL)) {
                rational coefficient(1), r;
                for (unsigned i = 0; i < b.a.num_args(lhs); ++i)
                    if (i != selected) {
                        VERIFY(numeral(b, b.a.arg(lhs, i), r));
                        coefficient *= r;
                    }
                if (b.arith.is_real(b.a.get_sort(lhs))) {
                    auto divisor = b.number(coefficient, b.a.get_sort(lhs));
                    rhs = b.mk_arith(OP_DIV, {rhs, divisor});
                }
                else if (coefficient == -1) rhs = b.mk_arith(OP_UMINUS, {rhs});
            }
            else
                for (unsigned i = 0; i < b.a.num_args(lhs); ++i)
                    if (i != selected) rhs = b.mk_arith(OP_SUB, {rhs, b.a.arg(lhs, i)});
            lhs = b.a.arg(lhs, selected);
        }
        rule = symbol("arena.solve-eqs.arith");
        return rhs;
    }

    void pre_process(rewrite_builder& b, assertion_bridge& assertions, params_ref const& params) override {
        // Context-derived equalities need inference proofs, not unconditional rewrite leaves.
        if (b.m.proofs_enabled() || !params.get_bool("theory_solver", true)) return;
        struct bound { node_id term; rational value; unsigned slot; bool lower, strict; };
        struct fact { node_id term; unsigned slot; };
        vector<bound> bounds;
        vector<fact> nonzero;
        unsigned size = assertions.size();
        for (unsigned i = 0; i < size; ++i) {
            if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
            auto const& v = assertions.at(assertions.current(i));
            if (v.retained) continue;
            auto n = b.a.find(v.node);
            bool negative = b.is_basic(n, OP_NOT);
            if (negative) n = b.a.arg(n, 0);
            if (negative && b.is_basic(n, OP_EQ)) {
                auto lhs = b.a.arg(n, 0), rhs = b.a.arg(n, 1);
                rational value;
                if (numeral(b, lhs, value)) std::swap(lhs, rhs);
                if (numeral(b, rhs, value) && value.is_zero()) nonzero.push_back({lhs, i});
            }
            if (b.a.get_kind(n) != AST_APP || b.a.get_decl(n)->get_family_id() != b.arith.get_family_id())
                continue;
            auto kind = b.a.get_decl(n)->get_decl_kind();
            if (kind != OP_LE && kind != OP_GE && kind != OP_LT && kind != OP_GT) continue;
            bool lower = kind == OP_GE || kind == OP_GT;
            bool strict = kind == OP_LT || kind == OP_GT;
            if (negative) { lower = !lower; strict = !strict; }
            auto term = b.a.arg(n, 0), value_node = b.a.arg(n, 1);
            rational value;
            if (numeral(b, term, value)) { std::swap(term, value_node); lower = !lower; }
            if (!numeral(b, value_node, value)) continue;
            bounds.push_back({term, value, i, lower, strict});
            if ((lower && (value.is_pos() || (strict && value.is_zero()))) ||
                (!lower && (value.is_neg() || (strict && value.is_zero()))))
                nonzero.push_back({term, i});
        }
        std::map<std::pair<unsigned, rational>, unsigned> lower_bounds;
        for (auto const& lo : bounds)
            if (lo.lower && !lo.strict && variable(b, lo.term))
                lower_bounds.emplace(std::make_pair(b.a.find(lo.term).index, lo.value), lo.slot);
        for (auto const& hi : bounds) {
            if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
            if (hi.lower || hi.strict || !variable(b, hi.term)) continue;
            auto lo = lower_bounds.find({b.a.find(hi.term).index, hi.value});
            if (lo == lower_bounds.end()) continue;
            auto value = b.number(hi.value, b.a.get_sort(hi.term));
            auto equality = b.mk_basic(OP_EQ, {hi.term, value});
            unsigned_vector premises;
            premises.push_back(lo->second); premises.push_back(hi.slot);
            infer(b, assertions, equality, premises);
        }
        for (unsigned slot = 0; slot < size; ++slot) {
            if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
            auto const& v = assertions.at(assertions.current(slot));
            auto equation = b.a.find(v.node);
            if (v.retained || !b.is_basic(equation, OP_EQ) ||
                !b.arith.is_int_real(b.a.get_sort(b.a.arg(equation, 0)))) continue;
            for (unsigned side = 0; side < 2; ++side) {
                auto lhs = b.a.arg(equation, side), rhs = b.a.arg(equation, 1 - side);
                if (b.is_arith(lhs, OP_MUL) && b.arith.is_real(b.a.get_sort(lhs))) {
                    auto factors = b.args_view(lhs);
                    for (unsigned i = 0; i < factors.size(); ++i) {
                        if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
                        if (!variable(b, factors[i])) continue;
                        uint64_t key = (uint64_t(equation.index) << 32) | factors[i].index;
                        if (m_inferred.contains(key)) continue;
                        vector<node_id> divisor;
                        unsigned_vector premises; premises.push_back(slot);
                        bool safe = true, contextual = false;
                        rational r;
                        for (unsigned j = 0; j < factors.size(); ++j) {
                            if (i == j) continue;
                            if (numeral(b, factors[j], r)) {
                                if (r.is_zero()) { safe = false; break; }
                            }
                            else {
                                bool found = false;
                                for (auto const& f : nonzero)
                                    if (b.equal(f.term, factors[j])) {
                                        premises.push_back(f.slot); found = true; contextual = true; break;
                                    }
                                if (!found) { safe = false; break; }
                            }
                            divisor.push_back(factors[j]);
                        }
                        if (!safe || !contextual || divisor.empty()) continue;
                        auto denominator = divisor.size() == 1 ? divisor[0] : b.mk_arith(OP_MUL, divisor);
                        auto solved = b.mk_arith(OP_DIV, {rhs, denominator});
                        auto equality = b.mk_basic(OP_EQ, {factors[i], solved});
                        infer(b, assertions, equality, premises);
                        m_inferred.insert(key);
                    }
                }
                if (b.is_arith(lhs, OP_TO_REAL) && variable(b, b.a.arg(lhs, 0))) {
                    node_id value;
                    rational r;
                    if (b.is_arith(rhs, OP_TO_REAL)) value = b.a.arg(rhs, 0);
                    else if (numeral(b, rhs, r) && r.is_int()) value = b.number(r, b.arith.mk_int());
                    else continue;
                    auto equality = b.mk_basic(OP_EQ, {b.a.arg(lhs, 0), value});
                    unsigned_vector premises; premises.push_back(slot);
                    infer(b, assertions, equality, premises);
                }
            }
        }
    }
};

class array_solve_eqs : public solve_eqs_plugin {
    node_set m_processed;
public:
    void reset() override { m_processed = node_set(); }
    void get_candidates(rewrite_builder&, node_id, vector<candidate>&) override {}
    node_id solve(rewrite_builder&, node_id, candidate const&, symbol&) override { UNREACHABLE(); return {}; }

    void pre_process(rewrite_builder& b, assertion_bridge& assertions, params_ref const&) override {
        if (b.m.proofs_enabled()) return;
        array_util arrays(b.m);
        node_set blocked;
        vector<node_id> pending;
        std::unordered_map<unsigned, vector<node_id>> aliases;
        auto constants = [&](node_id root) {
            vector<node_id> result, todo{root};
            node_set seen;
            while (!todo.empty()) {
                if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
                auto n = b.a.find(todo.back()); todo.pop_back();
                if (seen.contains(n)) continue;
                seen.insert(n);
                if (b.is_basic(n, OP_ITE)) {
                    todo.push_back(b.a.arg(n, 1)); todo.push_back(b.a.arg(n, 2));
                }
                else if (variable(b, n)) result.push_back(n);
            }
            return result;
        };
        unsigned size = assertions.size();
        for (unsigned i = 0; i < size; ++i)
            for (auto n : subterms(b, assertions.at(assertions.current(i)).node)) {
                if (b.a.get_kind(n) != AST_APP) continue;
                bool uninterpreted = b.a.get_decl(n)->get_family_id() == null_family_id;
                bool equality = b.is_basic(n, OP_EQ) && arrays.is_array(b.a.get_sort(b.a.arg(n, 0)));
                if (!uninterpreted && !equality) continue;
                vector<node_id> values;
                for (auto arg : b.args_view(n))
                    if (arrays.is_array(b.a.get_sort(arg)))
                        values.append(constants(arg));
                if (uninterpreted) {
                    for (auto value : values)
                        if (!blocked.contains(value)) { blocked.insert(value); pending.push_back(value); }
                }
                else
                    for (unsigned j = 1; j < values.size(); ++j) {
                        aliases[values[0].index].push_back(values[j]);
                        aliases[values[j].index].push_back(values[0]);
                    }
            }
        for (unsigned next = 0; next < pending.size(); ++next)
            for (auto n : aliases[pending[next].index])
                if (!blocked.contains(n)) { blocked.insert(n); pending.push_back(n); }
        for (unsigned slot = 0; slot < size; ++slot) {
            if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
            auto const& v = assertions.at(assertions.current(slot));
            auto n = b.a.find(v.node);
            if (v.retained || b.a.get_kind(n) != AST_QUANTIFIER) continue;
            auto* q = b.a.get_quantifier_template(n);
            if (!is_forall(q)) continue;
            auto eq = b.a.arg(n, 0);
            node_id guard;
            if (b.is_basic(eq, OP_IMPLIES)) {
                guard = b.a.arg(eq, 0); eq = b.a.arg(eq, 1);
            }
            else if (b.is_basic(eq, OP_OR) && b.a.num_args(eq) == 2) {
                auto x = b.a.arg(eq, 0), y = b.a.arg(eq, 1);
                if (b.is_basic(y, OP_EQ)) { guard = b.negate(x); eq = y; }
                else if (b.is_basic(x, OP_EQ)) { guard = b.negate(y); eq = x; }
            }
            if (!b.is_basic(eq, OP_EQ)) continue;
            auto lhs = b.a.arg(eq, 0), rhs = b.a.arg(eq, 1);
            if (guard == node_id{} && b.is_basic(lhs, OP_ITE) && b.is_basic(rhs, OP_ITE) &&
                b.equal(b.a.arg(lhs, 0), b.a.arg(rhs, 0)) &&
                b.equal(b.a.arg(lhs, 2), b.a.arg(rhs, 2))) {
                guard = b.a.arg(lhs, 0);
                lhs = b.a.arg(lhs, 1); rhs = b.a.arg(rhs, 1);
            }
            auto select = [&](node_id term) {
                if (!b.is(term, arrays.get_family_id(), OP_SELECT) ||
                    b.a.num_args(term) != q->get_num_decls() + 1) return false;
                for (unsigned i = 1; i < b.a.num_args(term); ++i)
                    if (b.a.get_kind(b.a.arg(term, i)) != AST_VAR ||
                        b.a.get_var_index(b.a.arg(term, i)) != q->get_num_decls() - i) return false;
                return true;
            };
            if (!select(lhs)) std::swap(lhs, rhs);
            if (!select(lhs)) continue;
            auto array = b.a.arg(lhs, 0);
            if (!variable(b, array) || blocked.contains(array) || m_processed.contains(array)) continue;
            bool safe = true;
            for (auto term : subterms(b, rhs))
                safe &= !b.equal(term, array) && b.a.get_kind(term) != AST_QUANTIFIER;
            if (guard != node_id{})
                for (auto term : subterms(b, guard))
                    safe &= !b.equal(term, array) && b.a.get_kind(term) != AST_QUANTIFIER;
            if (!safe) continue;
            auto body = rhs;
            if (guard != node_id{}) {
                app_ref fresh(b.m.mk_fresh_const("array-def", b.a.get_sort(array)), b.m);
                auto args = b.copy_args(lhs);
                args[0] = b.mk_app(fresh->get_decl(), {});
                auto fallback = b.mk(arrays.get_family_id(), OP_SELECT, args);
                body = b.mk_basic(OP_ITE, {guard, rhs, fallback});
            }
            rewrite_arena_bridge bridge(b.a);
            auto expression = bridge.export_expr(body);
            quantifier_ref lambda(b.m.mk_lambda(q->get_num_decls(), q->get_decl_sorts(),
                                               q->get_decl_names(), expression), b.m);
            auto term = b.a.mk_quantifier(lambda, body);
            auto equality = b.mk_basic(OP_EQ, {array, term});
            unsigned_vector premises; premises.push_back(slot);
            infer(b, assertions, equality, premises);
            m_processed.insert(array);
        }
    }
};

class ff_solve_eqs : public solve_eqs_plugin {
    bool literal(rewrite_builder& b, node_id n, rational& r) {
        ff_util ff(b.m);
        if (!b.is(n, ff.get_fid(), OP_FF_NUM)) return false;
        r = b.a.get_decl(n)->get_parameter(0).get_rational();
        return true;
    }
public:
    void get_candidates(rewrite_builder& b, node_id n, vector<candidate>& out) override {
        ff_util ff(b.m);
        if (!b.is_basic(n, OP_EQ) || !ff.is_ff(b.a.get_sort(b.a.arg(n, 0)))) return;
        struct frame { node_id n; unsigned next = 0; };
        for (unsigned side = 0; side < 2; ++side) {
            vector<frame> todo{{b.a.arg(n, side)}};
            node_set seen;
            seen.insert(todo.back().n);
            unsigned_vector path; path.push_back(side);
            while (!todo.empty()) {
                if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
                auto& f = todo.back();
                if (!f.next && path.size() > 1 && variable(b, f.n)) {
                    candidate c{f.n, {}, priority::theory};
                    c.path = path; c.written = side == 0;
                    out.push_back(std::move(c));
                }
                if (f.next == b.a.num_args(f.n)) { todo.pop_back(); path.pop_back(); continue; }
                unsigned i = f.next++;
                bool invertible = b.is(f.n, ff.get_fid(), OP_FF_ADD) ||
                    b.is(f.n, ff.get_fid(), OP_FF_NEG);
                if (b.is(f.n, ff.get_fid(), OP_FF_MUL)) {
                    invertible = true;
                    rational r, coefficient(1), inverse, unused;
                    for (unsigned j = 0; j < b.a.num_args(f.n); ++j)
                        if (i != j) {
                            if (!literal(b, b.a.arg(f.n, j), r)) invertible = false;
                            else coefficient *= r;
                        }
                    invertible &= gcd(coefficient, ff.modulus(b.a.get_sort(f.n)), inverse, unused).is_one();
                }
                auto child = b.a.arg(f.n, i);
                if (invertible && !seen.contains(child)) {
                    seen.insert(child); path.push_back(i); todo.push_back({child});
                }
            }
        }
    }

    void term_leaves(rewrite_builder& b, node_id n, candidate const& c, vector<node_id>& out) override {
        out.push_back(b.a.arg(n, 1 - c.path[0]));
        auto lhs = b.a.arg(n, c.path[0]);
        for (unsigned k = 1; k < c.path.size(); ++k) {
            if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
            for (unsigned i = 0; i < b.a.num_args(lhs); ++i)
                if (i != c.path[k]) out.push_back(b.a.arg(lhs, i));
            lhs = b.a.arg(lhs, c.path[k]);
        }
    }

    node_id solve(rewrite_builder& b, node_id n, candidate const& c, symbol& rule) override {
        ff_util ff(b.m);
        auto family = ff.get_fid();
        auto lhs = b.a.arg(n, c.path[0]), rhs = b.a.arg(n, 1 - c.path[0]);
        auto* sort = b.a.get_sort(lhs);
        auto const& modulus = ff.modulus(sort);
        for (unsigned k = 1; k < c.path.size(); ++k) {
            if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
            if (b.is(lhs, family, OP_FF_NEG)) rhs = b.mk(family, OP_FF_NEG, {rhs});
            else if (b.is(lhs, family, OP_FF_ADD)) {
                for (unsigned i = 0; i < b.a.num_args(lhs); ++i)
                    if (i != c.path[k]) {
                        auto negative = b.mk(family, OP_FF_NEG, {b.a.arg(lhs, i)});
                        rhs = b.mk(family, OP_FF_ADD, {rhs, negative});
                    }
            }
            else {
                rational coefficient(1), value, inverse, unused;
                for (unsigned i = 0; i < b.a.num_args(lhs); ++i)
                    if (i != c.path[k]) {
                        VERIFY(literal(b, b.a.arg(lhs, i), value));
                        coefficient = mod(coefficient * value, modulus);
                    }
                VERIFY(gcd(coefficient, modulus, inverse, unused).is_one());
                parameter p(mod(inverse, modulus));
                auto factor = b.mk(family, OP_FF_NUM, {}, 1, &p, sort);
                rhs = b.mk(family, OP_FF_MUL, {factor, rhs});
            }
            lhs = b.a.arg(lhs, c.path[k]);
        }
        rule = symbol("arena.solve-eqs.ff");
        return rhs;
    }
};

}

void register_theory_solve_eqs_plugins(scoped_ptr_vector<solve_eqs_plugin>& plugins, params_ref const& params) {
    plugins.push_back(alloc(arith_solve_eqs, params));
    plugins.push_back(alloc(array_solve_eqs));
    plugins.push_back(alloc(ff_solve_eqs));
}

}
