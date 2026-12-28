/*++
Copyright (c) 2026 Microsoft Corporation
--*/
#include "ast/arena2/arena2_solve_eqs_plugin.h"
#include "ast/arena2/arena2_assertion_bridge.h"
#include "ast/arena2/arena2_der_rewriter.h"
#include "params/arena_params.hpp"
#include "ast/array_decl_plugin.h"
#include "ast/datatype_decl_plugin.h"
#include "ast/ff_decl_plugin.h"
#include "ast/fpa_decl_plugin.h"
#include "ast/seq_decl_plugin.h"
#include <map>
#include <unordered_map>
#include <unordered_set>

namespace arena2 {
namespace {

bool variable(rewrite_builder& b, node_id n) {
    return b.a.get_kind(n) == AST_APP && !b.a.num_args(n) &&
        b.a.get_decl(n)->get_family_id() == null_family_id &&
        !b.a.get_decl(n)->is_polymorphic();
}

func_decl* unary_datatype_inverse(rewrite_builder& b, node_id n) {
    if (b.a.get_kind(n) != AST_APP || b.a.num_args(n) != 1) return nullptr;
    datatype::util dt(b.m);
    auto* decl = b.a.get_decl(n);
    auto* constructor = dt.is_constructor(decl) ? decl :
        dt.is_accessor(decl) ? dt.get_accessor_constructor(decl) : nullptr;
    if (!constructor || constructor->get_arity() != 1 ||
        dt.get_datatype_num_constructors(constructor->get_range()) != 1) return nullptr;
    return dt.is_constructor(decl) ? (*dt.get_constructor_accessors(decl))[0] : constructor;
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

// Assertions bucketed by a structural hash that is symmetric for equalities, so checking
// whether an inferred equality is already asserted compares it with bucket mates only,
// not with every assertion. Assertions added since the last check are indexed lazily.
class inferred_index {
    rewrite_builder& b;
    structural_index m_hashes;
    std::unordered_map<uint64_t, vector<node_id>> m_buckets;
    unsigned m_indexed = 0;
    uint64_t equation_key(node_id n) {
        uint64_t x = m_hashes.hash(b.a.arg(n, 0)), y = m_hashes.hash(b.a.arg(n, 1));
        if (x > y) std::swap(x, y);
        return (x * UINT64_C(0x100000001b3)) ^ y ^ UINT64_C(0x5bd1e9955bd1e995);
    }
    // Structurally equal nodes get the same key, and so do equalities with swapped sides.
    uint64_t key(node_id n) {
        n = b.a.find(n);
        return b.is_basic(n, OP_EQ) ? equation_key(n) : m_hashes.hash(n);
    }
public:
    rewrite_builder& builder;
    assertion_bridge& assertions;
    inferred_index(rewrite_builder& b, assertion_bridge& assertions):
        b(b), m_hashes(b), builder(b), assertions(assertions) {}
    bool contains(node_id equality) {
        for (; m_indexed < assertions.size(); ++m_indexed) {
            auto n = assertions.at(assertions.current(m_indexed)).node;
            uint64_t k = key(n);
            m_buckets[k].push_back(n);
            // The swapped-sides test reads the asserted equality itself, whose
            // representative may no longer be an equality.
            if (b.is_basic(n, OP_EQ) && equation_key(n) != k) m_buckets[equation_key(n)].push_back(n);
        }
        auto it = m_buckets.find(key(equality));
        if (it == m_buckets.end()) return false;
        for (auto existing : it->second) {
            if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
            if (b.equal(equality, existing) ||
                (b.is_basic(equality, OP_EQ) && b.is_basic(existing, OP_EQ) &&
                 b.equal(b.a.arg(equality, 0), b.a.arg(existing, 1)) &&
                 b.equal(b.a.arg(equality, 1), b.a.arg(existing, 0)))) return true;
        }
        return false;
    }
};

void infer(inferred_index& seen, node_id equality, unsigned_vector const& premises) {
    auto& b = seen.builder;
    auto& assertions = seen.assertions;
    if (seen.contains(equality)) return;
    expr_dependency_ref dependency(b.m);
    for (unsigned i : premises) dependency = b.m.mk_join(dependency, assertions.read(i).dep());
    rewrite_arena_bridge bridge(b.a);
    auto expression = bridge.export_expr(equality);
    assertions.assert_expr(expression, nullptr, dependency);
}

class arith_solve_eqs : public solve_eqs_plugin {
    std::unordered_set<uint64_t> m_inferred;
    bool m_enabled, m_linear;
public:
    explicit arith_solve_eqs(params_ref const& p):
        m_enabled(p.get_bool("theory_solver", true)), m_linear(arena_solve_eqs_params(p).linear()) {}
    void reset() override { m_inferred.clear(); }
    void get_candidates_core(rewrite_builder& b, node_id n, vector<candidate>& out, bool quotients) {
        if (!m_enabled || !b.is_basic(n, OP_EQ) ||
            !b.arith.is_int_real(b.a.get_sort(b.a.arg(n, 0)))) return;
        struct frame { node_id n; unsigned next = 0; bool quotient = false; };
        for (unsigned side = 0; side < 2; ++side) {
            vector<frame> todo{{b.a.arg(n, side)}};
            node_set seen;
            seen.insert(todo.back().n);
            unsigned_vector path; path.push_back(side);
            while (!todo.empty()) {
                if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
                auto& f = todo.back();
                if (!f.next && path.size() > 1 && variable(b, f.n) && (!quotients || f.quotient)) {
                    candidate c{f.n, {}, priority::theory};
                    c.path = path; c.written = side == 0;
                    for (auto const& g : todo) c.nodes.push_back(g.n);
                    out.push_back(std::move(c));
                }
                if (f.next == b.a.num_args(f.n)) { todo.pop_back(); path.pop_back(); continue; }
                unsigned i = f.next++;
                bool quotient = false;
                bool invertible = b.is_arith(f.n, OP_ADD) || b.is_arith(f.n, OP_UMINUS) ||
                    (b.is_arith(f.n, OP_SUB) && b.a.num_args(f.n) == 2) ||
                    unary_datatype_inverse(b, f.n);
                if (b.is_arith(f.n, OP_MUL)) {
                    invertible = true;
                    rational coefficient(1), r;
                    for (unsigned j = 0; j < b.a.num_args(f.n); ++j)
                        if (i != j) {
                            if (!numeral(b, b.a.arg(f.n, j), r) || r.is_zero()) invertible = false;
                            else coefficient *= r;
                        }
                    quotient = b.arith.is_int(b.a.get_sort(f.n)) && coefficient != 1 && coefficient != -1;
                    invertible &= quotients || !quotient;
                }
                auto child = b.a.arg(f.n, i);
                if (invertible && !seen.contains(child)) {
                    seen.insert(child); path.push_back(i); todo.push_back({child, 0, f.quotient || quotient});
                }
            }
        }
    }

    void get_candidates(rewrite_builder& b, node_id n, vector<candidate>& out) override {
        get_candidates_core(b, n, out, false);
        if (m_enabled && m_linear && b.is_basic(n, OP_EQ) && b.arith.is_int_real(b.a.get_sort(b.a.arg(n, 0))))
            linear_candidates(b, n, out);
    }

    void term_leaves(rewrite_builder& b, node_id n, candidate const& c, vector<node_id>& out) override {
        if (c.linear) { linear_leaves(b, n, c.variable, out); return; }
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
        if (c.linear) {
            rule = symbol("arena.solve-eqs.linear");
            return linear_solve(b, n, c.variable);
        }
        auto lhs = b.a.arg(n, c.path[0]), rhs = b.a.arg(n, 1 - c.path[0]);
        for (unsigned k = 1; k < c.path.size(); ++k) {
            if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
            unsigned selected = c.path[k];
            if (auto* inverse = unary_datatype_inverse(b, lhs)) rhs = b.mk_app(inverse, {rhs});
            else if (b.is_arith(lhs, OP_UMINUS)) rhs = b.mk_arith(OP_UMINUS, {rhs});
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
                else if (coefficient != 1) {
                    auto divisor = b.number(coefficient, b.a.get_sort(lhs));
                    rhs = b.mk_arith(OP_IDIV, {rhs, divisor});
                }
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
        inferred_index seen(b, assertions);
        // Context-derived equalities need inference proofs, not unconditional rewrite leaves.
        if (b.m.proofs_enabled() || !params.get_bool("theory_solver", true)) return;
        unsigned max_quotient_terms = arena_solve_eqs_params(params).max_quotient_terms();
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
            infer(seen, equality, premises);
        }
        for (unsigned slot = 0; slot < size; ++slot) {
            if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
            auto const& v = assertions.at(assertions.current(slot));
            auto equation = b.a.find(v.node);
            if (v.retained || !b.is_basic(equation, OP_EQ) ||
                !b.arith.is_int_real(b.a.get_sort(b.a.arg(equation, 0)))) continue;
            auto monomials = [&](node_id side) { return b.is_arith(side, OP_ADD) ? b.a.num_args(side) : 1u; };
            if (b.arith.is_int(b.a.get_sort(b.a.arg(equation, 0))) &&
                monomials(b.a.arg(equation, 0)) + monomials(b.a.arg(equation, 1)) <= max_quotient_terms) {
                vector<candidate> choices;
                get_candidates_core(b, equation, choices, true);
                for (auto const& c : choices) {
                    if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
                    uint64_t key = (uint64_t(equation.index) << 32) | c.variable.index;
                    if (m_inferred.contains(key)) continue;
                    symbol rule;
                    auto term = solve(b, equation, c, rule);
                    auto equality = b.mk_basic(OP_EQ, {c.variable, term});
                    unsigned_vector premises; premises.push_back(slot);
                    // This is a consequence, not an equivalence: retain the divisibility constraint.
                    infer(seen, equality, premises);
                    m_inferred.insert(key);
                }
            }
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
                        infer(seen, equality, premises);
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
                    infer(seen, equality, premises);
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
        inferred_index seen(b, assertions);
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
        // Only universally quantified array definitions are rewritten below.
        bool quantified = false;
        for (unsigned i = 0; i < size && !quantified; ++i) {
            auto const& v = assertions.at(assertions.current(i));
            quantified = !v.retained && b.a.get_kind(b.a.find(v.node)) == AST_QUANTIFIER;
        }
        if (!quantified) return;
        // Blocking and aliasing are set effects, so shared subterms are visited once.
        node_set visited;
        vector<node_id> walk;
        for (unsigned i = 0; i < size; ++i) {
            walk.push_back(assertions.at(assertions.current(i)).node);
            while (!walk.empty()) {
                if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
                auto n = b.a.find(walk.back());
                walk.pop_back();
                if (visited.contains(n)) continue;
                visited.insert(n);
                for (auto child : b.args_view(n)) walk.push_back(child);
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
            unsigned_vector indices;
            auto select = [&](node_id term) {
                indices.reset();
                if (!b.is(term, arrays.get_family_id(), OP_SELECT) ||
                    b.a.num_args(term) != q->get_num_decls() + 1) return false;
                for (unsigned i = 1; i < b.a.num_args(term); ++i) {
                    if (b.a.get_kind(b.a.arg(term, i)) != AST_VAR ||
                        b.a.get_var_index(b.a.arg(term, i)) >= q->get_num_decls()) return false;
                    unsigned index = b.a.get_var_index(b.a.arg(term, i));
                    if (indices.contains(index)) return false;
                    indices.push_back(index);
                }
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
            ptr_vector<sort> domains;
            svector<symbol> names;
            vector<node_id> bindings;
            bindings.resize(q->get_num_decls());
            bool reordered = false;
            for (unsigned i = 0; i < indices.size(); ++i) {
                unsigned decl = q->get_num_decls() - 1 - indices[i];
                domains.push_back(q->get_decl_sort(decl));
                names.push_back(q->get_decl_name(decl));
                bindings[indices[i]] = b.mk_var(indices.size() - 1 - i, domains.back());
                reordered |= decl != i;
            }
            if (reordered) body = arena_der_rewriter(b).instantiate(body, bindings);
            rewrite_arena_bridge bridge(b.a);
            auto expression = bridge.export_expr(body);
            quantifier_ref lambda(b.m.mk_lambda(domains.size(), domains.data(), names.data(), expression), b.m);
            auto term = b.a.mk_quantifier(lambda, body);
            auto equality = b.mk_basic(OP_EQ, {array, term});
            unsigned_vector premises; premises.push_back(slot);
            infer(seen, equality, premises);
            m_processed.insert(array);
        }
    }
};

class datatype_solve_eqs : public solve_eqs_plugin {
    std::unordered_set<uint64_t> m_inferred;
public:
    void reset() override { m_inferred.clear(); }
    void get_candidates(rewrite_builder& b, node_id n, vector<candidate>& out) override {
        if (!b.is_basic(n, OP_EQ)) return;
        for (unsigned side = 0; side < 2; ++side) {
            auto lhs = b.a.arg(n, side);
            if (!unary_datatype_inverse(b, lhs) || !variable(b, b.a.arg(lhs, 0))) continue;
            candidate c{b.a.arg(lhs, 0), b.a.arg(n, 1 - side), priority::theory};
            c.path.push_back(side); c.nodes.push_back(lhs); c.written = side == 0;
            out.push_back(std::move(c));
        }
    }

    node_id solve(rewrite_builder& b, node_id n, candidate const& c, symbol& rule) override {
        auto* inverse = unary_datatype_inverse(b, b.a.arg(n, c.path[0]));
        rule = symbol("arena.solve-eqs.datatype");
        return b.mk_app(inverse, {c.term});
    }

    void pre_process(rewrite_builder& b, assertion_bridge& assertions, params_ref const&) override {
        inferred_index seen(b, assertions);
        if (b.m.proofs_enabled()) return;
        datatype::util dt(b.m);
        unsigned size = assertions.size();
        for (unsigned slot = 0; slot < size; ++slot) {
            if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
            auto const& v = assertions.at(assertions.current(slot));
            auto equation = b.a.find(v.node);
            if (v.retained || !b.is_basic(equation, OP_EQ)) continue;
            for (unsigned side = 0; side < 2; ++side) {
                auto lhs = b.a.arg(equation, side), rhs = b.a.arg(equation, 1 - side);
                if (b.a.get_kind(lhs) != AST_APP || !dt.is_constructor(b.a.get_decl(lhs))) continue;
                auto const& accessors = *dt.get_constructor_accessors(b.a.get_decl(lhs));
                for (unsigned i = 0; i < b.a.num_args(lhs); ++i) {
                    if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
                    auto field = b.a.arg(lhs, i);
                    if (!variable(b, field)) continue;
                    uint64_t key = (uint64_t(equation.index) << 32) | field.index;
                    if (m_inferred.contains(key)) continue;
                    auto value = b.mk_app(accessors[i], {rhs});
                    auto equality = b.mk_basic(OP_EQ, {field, value});
                    unsigned_vector premises; premises.push_back(slot);
                    // Keep the constructor equation, including its recognizer and other fields.
                    infer(seen, equality, premises);
                    m_inferred.insert(key);
                }
            }
        }
    }
};

class seq_solve_eqs : public solve_eqs_plugin {
    std::unordered_set<uint64_t> m_inferred;
public:
    void reset() override { m_inferred.clear(); }
    void get_candidates(rewrite_builder&, node_id, vector<candidate>&) override {}
    node_id solve(rewrite_builder&, node_id, candidate const&, symbol&) override { UNREACHABLE(); return {}; }

    void pre_process(rewrite_builder& b, assertion_bridge& assertions, params_ref const&) override {
        inferred_index seen(b, assertions);
        if (b.m.proofs_enabled()) return;
        seq_util seq(b.m);
        auto family = seq.get_family_id();
        unsigned size = assertions.size();
        for (unsigned slot = 0; slot < size; ++slot) {
            if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
            auto const& v = assertions.at(assertions.current(slot));
            auto equation = b.a.find(v.node);
            if (v.retained || !b.is_basic(equation, OP_EQ)) continue;
            for (unsigned side = 0; side < 2; ++side) {
                auto lhs = b.a.arg(equation, side), rhs = b.a.arg(equation, 1 - side);
                if (!b.is(lhs, family, OP_SEQ_CONCAT)) continue;
                vector<node_id> parts, todo{lhs};
                while (!todo.empty()) {
                    if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
                    auto part = todo.back(); todo.pop_back();
                    if (b.is(part, family, OP_SEQ_CONCAT) && (part == lhs || b.can_flatten(part)))
                        for (unsigned i = b.a.num_args(part); i-- > 0;) todo.push_back(b.a.arg(part, i));
                    else parts.push_back(part);
                }
                for (unsigned i = 0; i < parts.size(); ++i) {
                    if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
                    if (!variable(b, parts[i])) continue;
                    uint64_t key = (uint64_t(equation.index) << 32) | parts[i].index;
                    if (m_inferred.contains(key)) continue;
                    auto offset = b.number(rational(0), b.arith.mk_int());
                    auto length = b.mk(family, OP_SEQ_LENGTH, {rhs});
                    for (unsigned j = 0; j < parts.size(); ++j) {
                        if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
                        if (j == i) continue;
                        auto count = b.mk(family, OP_SEQ_LENGTH, {parts[j]});
                        if (j < i) offset = b.mk_arith(OP_ADD, {offset, count});
                        length = b.mk_arith(OP_SUB, {length, count});
                    }
                    auto value = b.mk(family, OP_SEQ_EXTRACT, {rhs, offset, length});
                    auto equality = b.mk_basic(OP_EQ, {parts[i], value});
                    unsigned_vector premises; premises.push_back(slot);
                    // Extraction alone does not establish the prefix, suffix or minimum length.
                    infer(seen, equality, premises);
                    m_inferred.insert(key);
                }
            }
        }
    }
};

class fpa_solve_eqs : public solve_eqs_plugin {
public:
    void get_candidates(rewrite_builder& b, node_id n, vector<candidate>& out) override {
        if (!b.is_basic(n, OP_EQ)) return;
        fpa_util fp(b.m);
        for (unsigned side = 0; side < 2; ++side) {
            auto lhs = b.a.arg(n, side);
            if (!b.is(lhs, fp.get_family_id(), OP_FPA_NEG) || !variable(b, b.a.arg(lhs, 0))) continue;
            candidate c{b.a.arg(lhs, 0), b.a.arg(n, 1 - side), priority::theory};
            c.written = side == 0;
            out.push_back(std::move(c));
        }
    }
    node_id solve(rewrite_builder& b, node_id, candidate const& c, symbol& rule) override {
        fpa_util fp(b.m);
        rule = symbol("arena.solve-eqs.fpa");
        return b.mk(fp.get_family_id(), OP_FPA_NEG, {c.term});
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
                    for (auto const& g : todo) c.nodes.push_back(g.n);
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
    plugins.push_back(alloc(datatype_solve_eqs));
    plugins.push_back(alloc(seq_solve_eqs));
    plugins.push_back(alloc(fpa_solve_eqs));
}

}
