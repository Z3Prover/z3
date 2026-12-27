/*++
Copyright (c) 2026 Microsoft Corporation

--*/
#include "params/poly_rewriter_params.hpp"
#include "ast/arena2/arena2_arith_rewriter.h"
#include "math/polynomial/algebraic_numbers.h"
#include "params/arith_rewriter_params.hpp"
#include "params/arena_params.hpp"
#include <algorithm>

namespace arena2 {

static void erase_factor(sbuffer<node_id, 2>& factors, unsigned i) {
    for (unsigned j = i + 1; j < factors.size(); ++j) factors[j - 1] = factors[j];
    factors.pop_back();
}

arith_rewriter::options const& arith_rewriter::opt() const {
    unsigned global = gparams::generation();
    if (m_options_generation == m_params_generation && m_options_global == global) return m_options;
    auto const& a = arith_params();
    auto& o = m_options;
    o.algebraic_number_evaluator = a.algebraic_number_evaluator();
    o.max_degree = a.max_degree();
    o.sort_sums = a.sort_sums();
    o.mul_to_power = a.mul_to_power();
    o.expand_power = a.expand_power();
    o.gcd_rounding = a.gcd_rounding();
    o.elim_to_real = a.elim_to_real();
    o.arith_lhs = a.arith_lhs();
    o.eq2ineq = a.eq2ineq();
    o.arith_ineq_lhs = a.arith_ineq_lhs();
    o.elim_rem = a.elim_rem();
    o.push_to_real = a.push_to_real();
    o.expand_tan = a.expand_tan();
    o.factor = m_arena_params->factor();
    o.arith_eq_isolate = m_arena_params->arith_eq_isolate();
    o.arena2_arith_done = m_params->get_bool("arena2_arith_done", true);
    o.sort_eq = m_params->get_bool("sort_eq", false);
    o.arena2_sub_atoms = m_params->get_bool("arena2_sub_atoms", true);
    o.difference_bound = m_params->get_bool("arena2_difference_bound", true);
    o.sum_done = m_params->get_bool("arena2_sum_done", true);
    o.coefficient_monomials = m_params->get_bool("arena2_coefficient_monomials", true);
    o.same_sign_split = m_params->get_bool("arena2_same_sign_split", true);
    auto const& poly = poly_params();
    o.hoist_mul = poly.hoist_mul();
    o.som = poly.som();
    o.som_blowup = poly.som_blowup();
    m_options_generation = m_params_generation;
    m_options_global = global;
    return m_options;
}

bool arith_rewriter::algebraic(node_id n, node_id& result) {
    auto const& p = opt();
    if (!p.algebraic_number_evaluator) return false;
    auto kind = b.a.get_decl(n)->get_decl_kind();
    if (kind != OP_ADD && kind != OP_MUL && kind != OP_SUB && kind != OP_UMINUS && kind != OP_DIV)
        return false;
    auto args = b.args_view(n);
    bool irrational = false;
    for (auto arg : args) irrational |= b.is_arith(arg, OP_IRRATIONAL_ALGEBRAIC_NUM);
    if (!irrational) return false;
    auto& am = b.arith.am();
    scoped_anum value(am), accumulator(am);
    for (unsigned i = 0; i < args.size(); ++i) {
        if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
        auto arg = args[i];
        rational r;
        if (b.numeral(arg, r)) am.set(value, r.to_mpq());
        else if (b.is_arith(arg, OP_IRRATIONAL_ALGEBRAIC_NUM)) {
            expr_ref literal(b.m.mk_const(b.a.get_decl(arg)), b.m);
            auto const& number = b.arith.to_irrational_algebraic_numeral(literal);
            if (am.degree(number) > p.max_degree) return false;
            am.set(value, number);
        }
        else return false;
        if (!i) am.set(accumulator, value);
        else if (kind == OP_ADD) am.add(accumulator, value, accumulator);
        else if (kind == OP_MUL) am.mul(accumulator, value, accumulator);
        else if (kind == OP_SUB) am.sub(accumulator, value, accumulator);
        else {
            if (am.is_zero(value)) return false;
            am.div(accumulator, value, accumulator);
        }
    }
    if (kind == OP_UMINUS) am.neg(accumulator);
    app_ref literal(b.arith.mk_numeral(am, accumulator, false), b.m);
    result = b.mk_app(literal->get_decl(), {});
    return true;
}

void arith_rewriter::collect(node_id n, rational const& coefficient, monomials& terms, term_index* index) {
    scoped_ptr<term_index> local;
    // Factors are hashed over their whole structure: unflattened shared sums often agree
    // up to the depth and fanout of the bounded hash, and colliding buckets made merging
    // quadratic in the number of terms.
    auto key = [&](monomial const& t) {
        uint64_t h = t.factors.size();
        for (auto f : t.factors) h = h * UINT64_C(0x100000001b3) ^ index->get().hashes.full_hash(f);
        return h;
    };
    struct item { node_id n; rational coefficient; };
    // Inline: most collected sums are small, and every comparison and sum collects (a2t14).
    buffer<item, true, 8> todo;
    todo.push_back({n, coefficient});
    while (!todo.empty()) {
        auto current = todo.back();
        todo.pop_back();
        if ((b.is_arith(current.n, OP_ADD) || b.is_arith(current.n, OP_SUB)) && b.can_flatten(current.n)) {
            bool subtract = b.is_arith(current.n, OP_SUB);
            for (unsigned i = b.a.num_args(current.n); i > 0; --i)
                todo.push_back({b.a.arg(current.n, i - 1), subtract && i > 1 ? -current.coefficient : current.coefficient});
            continue;
        }
        if (b.is_arith(current.n, OP_UMINUS)) {
            todo.push_back({b.a.arg(current.n, 0), -current.coefficient});
            continue;
        }
        monomial term;
        term.coefficient = current.coefficient;
        sbuffer<node_id, 4> factors;
        factors.push_back(current.n);
        while (!factors.empty()) {
            auto factor = factors.back();
            factors.pop_back();
            rational value;
            if (b.numeral(factor, value))
                term.coefficient *= value;
            else if (b.is_arith(factor, OP_MUL) && (b.can_flatten(factor) || coefficient_product(factor))) {
                for (unsigned i = b.a.num_args(factor); i > 0; --i)
                    factors.push_back(b.a.arg(factor, i - 1));
            }
            else if (b.is_arith(factor, OP_UMINUS)) {
                term.coefficient.neg();
                factors.push_back(b.a.arg(factor, 0));
            }
            else
                term.factors.push_back(factor);
        }
        if (term.coefficient.is_zero())
            continue;
        std::sort(term.factors.begin(), term.factors.end(), [&](node_id x, node_id y) { return b.compare(x, y) < 0; });
        auto same = [&](monomial const& prior) {
            if (prior.factors.size() != term.factors.size())
                return false;
            for (unsigned i = 0; i < term.factors.size(); ++i)
                if (!b.equal(prior.factors[i], term.factors[i])) return false;
            return true;
        };
        if (terms.size() >= 8 && !index) {
            local = alloc(term_index, b);
            index = local.get();
        }
        if (terms.size() < 8) {
            bool merged = false;
            for (auto& prior : terms)
                if (same(prior)) {
                    prior.coefficient += term.coefficient;
                    merged = true;
                    break;
                }
            if (!merged)
                terms.push_back(std::move(term));
            continue;
        }
        // Structurally equal factor lists hash alike, and each bucket lists terms in
        // order, so this merges into the same prior term as a scan of all terms.
        for (; index->indexed < terms.size(); ++index->indexed)
            index->get().buckets[key(terms[index->indexed])].push_back(index->indexed);
        auto& bucket = index->get().buckets[key(term)];
        bool merged = false;
        for (unsigned i : bucket)
            if (same(terms[i])) {
                terms[i].coefficient += term.coefficient;
                merged = true;
                break;
            }
        if (!merged) {
            bucket.push_back(terms.size());
            terms.push_back(std::move(term));
            index->indexed = terms.size();
        }
    }
}

node_id arith_rewriter::render(monomials const& terms, sort* s) {
    sbuffer<node_id, 8> args;
    for (auto const& term : terms) {
        if (term.coefficient.is_zero())
            continue;
        if (term.factors.empty()) {
            args.push_back(b.number(term.coefficient, s));
            continue;
        }
        sbuffer<node_id, 4> factors;
        if (!term.coefficient.is_one()) factors.push_back(b.number(term.coefficient, s));
        for (auto n : term.factors) {
            if (b.a.get_sort(n) != s && b.arith.is_real(s) && b.arith.is_int(b.a.get_sort(n)))
                n = b.mk_arith(OP_TO_REAL, {n});
            factors.push_back(n);
        }
        node_id body = factors.size() == 1 ? factors[0] : b.mk_arith(OP_MUL, factors);
        args.push_back(body);
    }
    if (args.empty()) return b.number(rational(0), s);
    if (args.size() == 1) return args[0];
    if (opt().sort_sums)
        std::sort(args.begin(), args.end(), [&](node_id x, node_id y) { return b.compare(x, y) < 0; });
    return b.mk_arith(OP_ADD, args);
}

// (- x y) over two distinct atoms (no numeral and no +, -, *, unary minus at the top):
// build what collect()+render() builds, (+ x (* -1 y)), without collecting monomials (a2t7).
bool arith_rewriter::sub_atoms(node_id x, node_id y, sort* s, node_id& result) {
    rational value;
    auto atom = [&](node_id n) {
        return b.a.get_sort(n) == s && !b.numeral(n, value) && !b.is_arith(n, OP_ADD) && !b.is_arith(n, OP_SUB) &&
            !b.is_arith(n, OP_MUL) && !b.is_arith(n, OP_UMINUS);
    };
    if (!atom(x) || !atom(y) || b.equal(x, y)) return false;
    auto minus_one = b.number(rational(-1), s);
    node_id negated = b.mk_arith(OP_MUL, {minus_one, y});
    node_id first = x, second = negated;
    if (opt().sort_sums && b.compare(second, first) < 0) std::swap(first, second);
    result = b.mk_arith(OP_ADD, {first, second});
    return true;
}

bool arith_rewriter::coefficient_product(node_id n) const {
    rational value;
    return opt().coefficient_monomials && b.a.num_args(n) == 2 && b.numeral(b.a.arg(n, 0), value);
}

node_id arith_rewriter::sum(argument_view args, sort* s) {
    monomials terms;
    term_index index(b);
    for (auto n : args)
        collect(n, rational(1), terms, &index);
    if (opt().hoist_mul && !opt().som && terms.size() > 1) {
        vector<node_id> common;
        for (auto f : terms[0].factors) common.push_back(f);
        for (unsigned i = 1; i < terms.size(); ++i) {
            vector<node_id> next;
            auto remaining = terms[i].factors;
            for (auto n : common) {
                for (unsigned j = 0; j < remaining.size(); ++j) {
                    if (b.equal(n, remaining[j])) {
                        next.push_back(n);
                        remaining[j] = remaining.back();
                        remaining.pop_back();
                        break;
                    }
                }
            }
            common = std::move(next);
        }
        if (!common.empty()) {
            for (auto& term : terms) {
                for (auto n : common) {
                    for (unsigned j = 0; j < term.factors.size(); ++j) {
                        if (b.equal(n, term.factors[j])) {
                            term.factors[j] = term.factors.back();
                            term.factors.pop_back();
                            break;
                        }
                    }
                }
            }
            common.push_back(render(terms, s));
            auto hoisted = product(common, s, false);
            m_render_final = false;
            return hoisted;
        }
        // Factor the first pair of terms (smallest i, then smallest j > i) that share a
        // factor. Equal factors hash alike, so only terms listed under the hash of one of
        // term i's factors are candidates; a scan of all pairs was quadratic in the sum.
        auto& hashes = index.get().hashes;
        std::unordered_map<uint64_t, unsigned_vector> occurs;
        for (unsigned i = 0; i < terms.size(); ++i) {
            if (terms[i].coefficient.is_zero()) continue;
            for (auto f : terms[i].factors) {
                auto& list = occurs[hashes.full_hash(f)];
                if (list.empty() || list.back() != i) list.push_back(i);
            }
        }
        auto first_sharing = [&](unsigned i) {
            unsigned best = UINT_MAX;
            for (auto f : terms[i].factors) {
                uint64_t h = hashes.full_hash(f);
                for (unsigned j : occurs[h]) {
                    if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
                    if (j <= i) continue;
                    if (j >= best) break;
                    bool shares = false;
                    for (auto g : terms[j].factors)
                        if (hashes.full_hash(g) == h && b.equal(f, g)) { shares = true; break; }
                    if (shares) { best = j; break; }
                }
            }
            return best;
        };
        for (unsigned i = 0; i < terms.size(); ++i) {
            if (terms[i].coefficient.is_zero()) continue;
            unsigned j = first_sharing(i);
            if (j != UINT_MAX) {
                vector<node_id> shared;
                auto remaining = terms[j].factors;
                for (auto factor : terms[i].factors) {
                    for (unsigned k = 0; k < remaining.size(); ++k) {
                        if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
                        if (!b.equal(factor, remaining[k])) continue;
                        shared.push_back(factor);
                        erase_factor(remaining, k);
                        break;
                    }
                }
                if (shared.empty()) continue;
                monomials residual;
                residual.push_back(terms[i]);
                residual.push_back(terms[j]);
                for (auto& term : residual)
                    for (auto factor : shared)
                        for (unsigned k = 0; k < term.factors.size(); ++k) {
                            if (!b.equal(factor, term.factors[k])) continue;
                            erase_factor(term.factors, k);
                            break;
                        }
                shared.push_back(render(residual, s));
                terms[i].coefficient = rational(1);
                terms[i].factors.reset();
                for (auto f : shared) terms[i].factors.push_back(f);
                terms[j].coefficient = rational(0);
                auto factored = render(terms, s);
                m_render_final = false;
                return factored;
            }
        }
    }
    auto rendered = render(terms, s);
    m_render_final = true;
    return rendered;
}

node_id arith_rewriter::product(argument_view args, sort* s, bool expand) {
    if (expand && opt().som) {
        bool distributed = false, allowed = true;
        uint64_t combinations = 1;
        uint64_t limit = uint64_t(std::max(1u, args.size())) * opt().som_blowup;
        for (auto n : args) {
            unsigned choices = b.is_arith(n, OP_ADD) ? b.a.num_args(n) : 1;
            distributed |= choices > 1;
            if (choices && combinations > limit / choices) { allowed = false; break; }
            combinations *= choices;
        }
        if (distributed && allowed) {
            vector<node_id> monomials;
            sbuffer<node_id, 3> factors;
            factors.resize(args.size());
            sbuffer<unsigned, 3> positions(args.size(), 0);
            for (uint64_t i = 0; i < combinations; ++i) {
                if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
                for (unsigned j = 0; j < args.size(); ++j)
                    factors[j] = b.is_arith(args[j], OP_ADD) ? b.a.arg(args[j], positions[j]) : args[j];
                monomials.push_back(product(factors, s, false));
                for (unsigned j = args.size(); j-- > 0;) {
                    unsigned choices = b.is_arith(args[j], OP_ADD) ? b.a.num_args(args[j]) : 1;
                    if (++positions[j] < choices) break;
                    positions[j] = 0;
                }
            }
            auto distributed_sum = sum(monomials, s);
            m_render_final = false;
            return distributed_sum;
        }
    }
    bool final = true;
    monomial term;
    term.coefficient = rational(1);
    sbuffer<node_id, 3> todo;
    for (auto arg : args) todo.push_back(arg);
    while (!todo.empty()) {
        auto n = todo.back();
        todo.pop_back();
        rational value;
        if (b.numeral(n, value)) term.coefficient *= value;
        else if (b.is_arith(n, OP_MUL) && (b.can_flatten(n) || coefficient_product(n))) {
            for (auto child : b.args_view(n)) todo.push_back(child);
        }
        else if (b.is_arith(n, OP_UMINUS)) {
            term.coefficient.neg();
            todo.push_back(b.a.arg(n, 0));
        }
        else term.factors.push_back(n);
    }
    std::sort(term.factors.begin(), term.factors.end(), [&](node_id x, node_id y) { return b.compare(x, y) < 0; });
    if (expand && !term.coefficient.is_zero() && !term.coefficient.is_one() &&
        term.factors.size() == 1 && b.is_arith(term.factors[0], OP_ADD)) {
        monomials terms;
        term_index index(b);
        for (auto child : b.args_view(term.factors[0])) collect(child, term.coefficient, terms, &index);
        m_render_final = false;
        return render(terms, s);
    }
    if (opt().mul_to_power && !opt().expand_power &&
        !opt().som) {
        struct power { node_id base; rational exponent; };
        buffer<power, true, 3> powers;
        for (auto factor : term.factors) {
            rational exponent(1), value;
            if (b.is_arith(factor, OP_POWER) && b.numeral(b.a.arg(factor, 1), value) && value.is_int() && value.is_pos()) {
                exponent = value;
                factor = b.a.arg(factor, 0);
            }
            bool found = false;
            for (auto& prior : powers) {
                if (!b.equal(prior.base, factor)) continue;
                prior.exponent += exponent;
                found = true;
                break;
            }
            if (!found) powers.push_back({factor, exponent});
        }
        vector<node_id> factors;
        for (auto const& p : powers) {
            auto n = p.base;
            if (!p.exponent.is_one()) {
                final = false;
                auto exponent = b.number(p.exponent, s);
                n = b.mk_arith(OP_POWER, {n, exponent});
            }
            factors.push_back(n);
        }
        term.factors.reset();
        for (auto f : factors) term.factors.push_back(f);
    }
    monomials terms;
    terms.push_back(std::move(term));
    auto rendered = render(terms, s);
    m_render_final = final;
    return rendered;
}

bool arith_rewriter::integral(node_id n) const {
    sbuffer<node_id, 3> todo;
    todo.push_back(n);
    while (!todo.empty()) {
        auto current = todo.back(); todo.pop_back();
        if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
        if (b.arith.is_int(b.a.get_sort(current)) || (b.is_arith(current, OP_TO_REAL) &&
            b.arith.is_int(b.a.get_sort(b.a.arg(current, 0))))) continue;
        rational value;
        if (b.numeral(current, value)) { if (!value.is_int()) return false; continue; }
        if (!b.is_arith(current, OP_ADD) && !b.is_arith(current, OP_MUL) &&
            !b.is_arith(current, OP_SUB) && !b.is_arith(current, OP_UMINUS)) return false;
        for (auto child : b.args_view(current)) todo.push_back(child);
    }
    return true;
}

bool arith_rewriter::nonnegative(monomial const& term, sort* s) const {
    sbuffer<node_id, 3> odd;
    for (unsigned i = 0; i < term.factors.size();) {
        auto factor = term.factors[i];
        unsigned j = i + 1;
        while (j < term.factors.size() && b.equal(factor, term.factors[j])) ++j;
        rational value;
        bool positive_power = b.is_arith(factor, OP_POWER) &&
            ((b.numeral(b.a.arg(factor, 1), value) && value.is_int() && value.is_pos() && value.is_even()) ||
             (b.numeral(b.a.arg(factor, 0), value) && value.is_pos()));
        if ((j - i) % 2 && !positive_power) odd.push_back(factor);
        i = j;
    }
    if (odd.empty()) return true;
    if (!b.arith.is_int(s) || odd.size() != 2) return false;
    auto consecutive = [&](node_id x, node_id y) {
        if (!b.is_arith(y, OP_ADD)) return false;
        rational offset(0), value;
        unsigned occurrences = 0;
        for (auto child : b.args_view(y)) {
            if (b.numeral(child, value)) offset += value;
            else if (b.equal(child, x)) ++occurrences;
            else return false;
        }
        return occurrences == 1 && (offset.is_one() || offset.is_minus_one());
    };
    return consecutive(odd[0], odd[1]) || consecutive(odd[1], odd[0]);
}

node_id arith_rewriter::zero_product(monomial const& term, sort* s) {
    sbuffer<node_id, 3> equalities;
    auto zero = b.number(rational(0), s);
    for (unsigned i = 0; i < term.factors.size(); ++i) {
        auto factor = term.factors[i];
        if (i && b.equal(factor, term.factors[i - 1])) continue;
        rational exponent;
        if (b.is_arith(factor, OP_POWER) && b.numeral(b.a.arg(factor, 1), exponent) &&
            exponent.is_int() && exponent.is_pos()) factor = b.a.arg(factor, 0);
        equalities.push_back(b.mk_basic(OP_EQ, {factor, zero}));
    }
    return equalities.size() == 1 ? equalities[0] : b.mk_basic(OP_OR, equalities);
}

br_status arith_rewriter::special_comparison(decl_kind kind, node_id lhs, rational const& bound, node_id& result) {
    auto predicate = [&](node_id x, node_id y) {
        return kind == equality_kind ? b.mk_basic(OP_EQ, {x, y}) : b.mk_arith(kind, {x, y});
    };
    rational exponent;
    if (bound.is_zero() && kind != equality_kind && b.is_arith(lhs, OP_POWER) &&
        b.numeral(b.a.arg(lhs, 1), exponent) && exponent.is_int() && exponent > rational(2)) {
        auto base = b.a.arg(lhs, 0);
        if (exponent.is_even()) {
            auto two = b.number(rational(2), b.a.get_sort(lhs));
            base = b.mk_arith(OP_POWER, {base, two});
        }
        auto zero = b.number(rational(0), b.a.get_sort(lhs));
        result = predicate(base, zero);
        return BR_REWRITE_FULL;
    }
    if (b.is_arith(lhs, OP_MOD)) {
        rational modulus;
        auto divisor = b.a.arg(lhs, 1);
        if (b.numeral(divisor, modulus) && !modulus.is_zero()) {
            auto high = abs(modulus) - rational(1);
            if ((kind == equality_kind && (bound.is_neg() || bound > high)) ||
                (kind == OP_LE && bound.is_neg()) || (kind == OP_GE && bound > high)) {
                result = b.boolean(false); return BR_DONE;
            }
            if ((kind == OP_LE && bound >= high) || (kind == OP_GE && bound <= rational(0))) {
                result = b.boolean(true); return BR_DONE;
            }
            if (kind == equality_kind && bound >= rational(0) && bound <= high) {
                monomials terms;
                collect(b.a.arg(lhs, 0), rational(1), terms);
                rational offset(0);
                monomial const* body = nullptr;
                unsigned count = 0;
                for (auto const& term : terms) {
                    if (term.factors.empty()) offset += term.coefficient;
                    else if (!term.coefficient.is_zero()) { body = &term; ++count; }
                }
                rational a, inverse;
                if (count == 1 && !body->coefficient.is_one() &&
                    gcd(abs(modulus), body->coefficient, a, inverse).is_one()) {
                    monomial scaled = *body;
                    scaled.coefficient = rational(1);
                    monomials reduced; reduced.push_back(std::move(scaled));
                    auto numerator = render(reduced, b.arith.mk_int());
                    auto remainder = b.mk_arith(OP_MOD, {numerator, divisor});
                    auto value = b.number(mod(inverse * (bound - offset), abs(modulus)), b.arith.mk_int());
                    result = b.mk_basic(OP_EQ, {remainder, value});
                    return BR_REWRITE_FULL;
                }
            }
        }
    }
    if (b.is_arith(lhs, OP_TO_INT)) {
        auto arg = b.a.arg(lhs, 0);
        auto lower = b.number(bound, b.arith.mk_real());
        auto upper = b.number(bound + rational(1), b.arith.mk_real());
        if (kind == OP_GE) result = b.mk_arith(OP_GE, {arg, lower});
        else if (kind == OP_LE) result = b.mk_arith(OP_LT, {arg, upper});
        else if (kind == equality_kind) {
            auto ge = b.mk_arith(OP_GE, {arg, lower});
            auto lt = b.mk_arith(OP_LT, {arg, upper});
            result = b.mk_basic(OP_AND, {ge, lt});
        }
        else return BR_FAILED;
        return BR_REWRITE_FULL;
    }
    if (b.is_basic(lhs, OP_ITE)) {
        for (unsigned branch : {1u, 2u}) {
            rational value;
            if (!b.numeral(b.a.arg(lhs, branch), value)) continue;
            // Expanding a value-ITE chain can duplicate a large shared decision tree.
            if (b.is_basic(b.a.arg(lhs, 3 - branch), OP_ITE)) continue;
            bool holds = kind == equality_kind ? value == bound : kind == OP_LE ? value <= bound :
                kind == OP_GE ? value >= bound : kind == OP_LT ? value < bound : value > bound;
            auto condition = b.a.arg(lhs, 0);
            if ((branch == 2) == holds) condition = b.mk_basic(OP_NOT, {condition});
            auto numeral = b.number(bound, b.a.get_sort(lhs));
            auto other = predicate(b.a.arg(lhs, 3 - branch), numeral);
            result = b.mk_basic(holds ? OP_OR : OP_AND, {condition, other});
            return BR_REWRITE_FULL;
        }
    }
    return BR_FAILED;
}

// a2t19: (op (- x y) c) over two distinct atoms, the difference-logic atom, without
// collecting monomials. Builds exactly what comparison()'s split form builds: x op y + c
// (y alone for c = 0), with Int strict bounds tightened. The two terms have opposite
// signs, so neither sign rule nor special_comparison applies.
br_status arith_rewriter::difference_bound(decl_kind kind, node_id lhs, node_id rhs, node_id& result) {
    auto const& o = opt();
    if (!o.difference_bound || kind == equality_kind || o.arith_lhs || o.arith_ineq_lhs) return BR_FAILED;
    if (!b.is_arith(lhs, OP_SUB) || b.a.num_args(lhs) != 2 || !b.can_flatten(lhs)) return BR_FAILED;
    rational c;
    if (!b.numeral(rhs, c)) return BR_FAILED;
    sort* s = b.a.get_sort(lhs);
    node_id x = b.a.arg(lhs, 0), y = b.a.arg(lhs, 1);
    rational value;
    auto atom = [&](node_id n) {
        return b.a.get_sort(n) == s && !b.numeral(n, value) && !b.is_arith(n, OP_ADD) && !b.is_arith(n, OP_SUB) &&
            !b.is_arith(n, OP_MUL) && !b.is_arith(n, OP_UMINUS);
    };
    if (!atom(x) || !atom(y) || b.equal(x, y)) return BR_FAILED;
    bool is_int = b.arith.is_int(s);
    if (!is_int && o.elim_to_real && integral(x) && integral(y)) return BR_FAILED;
    if (is_int && kind == OP_LT) { kind = OP_LE; c -= rational(1); }
    else if (is_int && kind == OP_GT) { kind = OP_GE; c += rational(1); }
    node_id right = y;
    if (!c.is_zero()) {
        node_id args[2] = {y, b.number(c, s)};
        if (o.sort_sums && b.compare(args[1], args[0]) < 0) std::swap(args[0], args[1]);
        right = b.mk_arith(OP_ADD, {args[0], args[1]});
    }
    result = b.mk_arith(kind, {x, right});
    return o.arena2_arith_done ? BR_DONE : BR_REWRITE_FULL;
}

br_status arith_rewriter::comparison(decl_kind kind, node_id lhs, node_id rhs, node_id& result) {
    sort* s = b.a.get_sort(lhs);
    if (!b.arith.is_int_real(s)) return BR_FAILED;
    if (auto status = difference_bound(kind, lhs, rhs, result); status != BR_FAILED) return status;
    rational x, y;
    if (b.numeral(lhs, x) && b.numeral(rhs, y)) {
        result = b.boolean(kind == equality_kind ? x == y : kind == OP_LE ? x <= y : kind == OP_GE ? x >= y : kind == OP_LT ? x < y : x > y);
        return BR_DONE;
    }
    monomials terms;
    term_index index(b);
    collect(lhs, rational(1), terms, &index);
    collect(rhs, rational(-1), terms, &index);
    rational bound(0);
    monomials nonconstant;
    for (auto& term : terms) {
        if (term.factors.empty()) bound -= term.coefficient;
        else if (!term.coefficient.is_zero()) nonconstant.push_back(std::move(term));
    }
    if (nonconstant.empty()) {
        result = b.boolean(kind == equality_kind ? bound.is_zero() : kind == OP_LE ? bound >= rational(0) :
                           kind == OP_GE ? bound <= rational(0) : kind == OP_LT ? bound > rational(0) : bound < rational(0));
        return BR_DONE;
    }
    if (nonconstant.size() == 1) {
        rational coefficient = nonconstant[0].coefficient;
        bound /= coefficient;
        nonconstant[0].coefficient = rational(1);
        if (coefficient.is_neg()) {
            if (kind == OP_LE) kind = OP_GE;
            else if (kind == OP_GE) kind = OP_LE;
            else if (kind == OP_LT) kind = OP_GT;
            else if (kind == OP_GT) kind = OP_LT;
        }
    }
    if (b.arith.is_int(s)) {
        if (kind == equality_kind && !bound.is_int()) { result = b.boolean(false); return BR_DONE; }
        if (kind == OP_LE) bound = floor(bound);
        else if (kind == OP_GE) bound = ceil(bound);
        else if (kind == OP_LT) { kind = OP_LE; bound = ceil(bound) - rational(1); }
        else if (kind == OP_GT) { kind = OP_GE; bound = floor(bound) + rational(1); }
        if (opt().gcd_rounding) {
            rational divisor(0);
            for (auto const& term : nonconstant) divisor = gcd(divisor, abs(term.coefficient));
            if (divisor > rational(1)) {
                if (kind == equality_kind && !mod(bound, divisor).is_zero()) { result = b.boolean(false); return BR_DONE; }
                bound = kind == OP_LE ? floor(bound / divisor) : kind == OP_GE ? ceil(bound / divisor) : bound / divisor;
                for (auto& term : nonconstant) term.coefficient /= divisor;
            }
        }
    }
    if (nonconstant.size() == 1 && nonconstant[0].factors.size() == 1) {
        auto status = special_comparison(kind, nonconstant[0].factors[0], bound, result);
        if (status != BR_FAILED) return status;
    }
    if (bound.is_zero() && kind == equality_kind) {
        if (nonconstant.size() == 1 &&
            (nonconstant[0].factors.size() > 1 || b.is_arith(nonconstant[0].factors[0], OP_POWER))) {
            result = zero_product(nonconstant[0], s);
            return BR_REWRITE_FULL;
        }
        if (nonconstant.size() > 1) {
            for (auto factor : nonconstant[0].factors) {
                bool common = true;
                for (unsigned i = 1; i < nonconstant.size() && common; ++i) {
                    bool found = false;
                    for (auto child : nonconstant[i].factors) found |= b.equal(factor, child);
                    common &= found;
                }
                if (!common) continue;
                for (auto& term : nonconstant) {
                    for (unsigned i = 0; i < term.factors.size(); ++i) {
                        if (!b.equal(factor, term.factors[i])) continue;
                        erase_factor(term.factors, i);
                        break;
                    }
                }
                auto zero = b.number(rational(0), s);
                auto factor_zero = b.mk_basic(OP_EQ, {factor, zero});
                auto residual = render(nonconstant, s);
                auto residual_zero = b.mk_basic(OP_EQ, {residual, zero});
                result = b.mk_basic(OP_OR, {factor_zero, residual_zero});
                return BR_REWRITE_FULL;
            }
        }
    }
    bool positive = true, negative = true, converted = false;
    // ARENA2_PLAN.md 16.4 F4: render() builds sums and products of monomials over normalized
    // factors, which are already normal forms; a comparison over them is final unless factors
    // were coerced with to_int. Renormalizing it re-collects the same terms (a2p1).
    auto rendered = [&]() {
        return !converted && opt().arena2_arith_done ? BR_DONE : BR_REWRITE_FULL;
    };
    for (auto const& term : nonconstant) {
        bool known = nonnegative(term, s);
        positive &= known && term.coefficient.is_pos();
        negative &= known && term.coefficient.is_neg();
        if (!positive && !negative) break;
    }
    if ((positive && ((kind == OP_GE && bound <= rational(0)) || (kind == OP_GT && bound.is_neg()))) ||
        (negative && ((kind == OP_LE && bound >= rational(0)) || (kind == OP_LT && bound.is_pos())))) {
        result = b.boolean(true); return BR_DONE;
    }
    if ((positive && ((kind == OP_LE && bound.is_neg()) || (kind == OP_LT && bound <= rational(0)) ||
                      (kind == equality_kind && bound.is_neg()))) ||
        (negative && ((kind == OP_GE && bound.is_pos()) || (kind == OP_GT && bound >= rational(0)) ||
                      (kind == equality_kind && bound.is_pos())))) {
        result = b.boolean(false); return BR_DONE;
    }
    if (bound.is_zero() && ((positive && (kind == OP_LE || kind == equality_kind)) ||
                           (negative && (kind == OP_GE || kind == equality_kind)))) {
        sbuffer<node_id, 3> zeroes;
        for (auto const& term : nonconstant) zeroes.push_back(zero_product(term, s));
        result = zeroes.size() == 1 ? zeroes[0] : b.mk_basic(OP_AND, zeroes);
        return BR_REWRITE_FULL;
    }
    if (b.arith.is_real(s) && opt().elim_to_real) {
        bool integer = true;
        for (auto const& term : nonconstant) {
            integer &= term.coefficient.is_int();
            for (auto factor : term.factors) integer &= integral(factor);
        }
        if (integer) {
            if (kind == equality_kind && !bound.is_int()) { result = b.boolean(false); return BR_DONE; }
            if (kind == OP_LE) bound = floor(bound);
            else if (kind == OP_GE) bound = ceil(bound);
            else if (kind == OP_LT) { kind = OP_LE; bound = ceil(bound) - rational(1); }
            else if (kind == OP_GT) { kind = OP_GE; bound = floor(bound) + rational(1); }
            s = b.arith.mk_int();
            converted = true;
            for (auto& term : nonconstant)
                for (auto& factor : term.factors) factor = b.mk_arith(OP_TO_INT, {factor});
        }
    }
    if (kind == equality_kind && opt().arith_eq_isolate &&
        !opt().arith_lhs && !opt().eq2ineq &&
        nonconstant.size() > 1) {
        unsigned pivot = nonconstant.size();
        for (unsigned i = 0; i < nonconstant.size(); ++i) {
            if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
            auto const& term = nonconstant[i];
            if (term.factors.size() != 1 ||
                (b.arith.is_int(s) && !abs(term.coefficient).is_one())) continue;
            if (pivot == nonconstant.size() || b.compare(term.factors[0], nonconstant[pivot].factors[0]) < 0)
                pivot = i;
        }
        if (pivot != nonconstant.size()) {
            auto left = nonconstant[pivot].factors[0];
            rational coefficient = nonconstant[pivot].coefficient;
            monomials rest;
            for (unsigned i = 0; i < nonconstant.size(); ++i) {
                if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
                if (i == pivot) continue;
                nonconstant[i].coefficient /= -coefficient;
                rest.push_back(std::move(nonconstant[i]));
            }
            if (!bound.is_zero()) {
                monomial constant;
                constant.coefficient = bound / coefficient;
                rest.push_back(std::move(constant));
            }
            auto right = render(rest, s);
            if (opt().sort_eq && b.compare(right, left) < 0)
                std::swap(left, right);
            result = b.mk_basic(OP_EQ, {left, right});
            return rendered();
        }
    }
    bool split = !opt().arith_lhs &&
        (kind == equality_kind ? !opt().eq2ineq : !opt().arith_ineq_lhs);
    if (split && nonconstant.size() > 1) {
        // Split by sign: sum(positive) op sum(-negative) + bound. Unlike the zero-right-hand-side
        // form, this adds no -1 multipliers, so x = y, x <= y and x = y + z keep their size.
        monomials left_terms, right_terms;
        for (auto& term : nonconstant) {
            if (term.coefficient.is_pos()) left_terms.push_back(std::move(term));
            else {
                term.coefficient.neg();
                right_terms.push_back(std::move(term));
            }
        }
        if (left_terms.empty()) {
            std::swap(left_terms, right_terms);
            bound.neg();
            if (kind == OP_LE) kind = OP_GE;
            else if (kind == OP_GE) kind = OP_LE;
            else if (kind == OP_LT) kind = OP_GT;
            else if (kind == OP_GT) kind = OP_LT;
        }
        // a2t25: all terms share a sign and the bound is zero, so the split form would be
        // (sum) op 0. Moving the last term with a non-unit coefficient across only flips that
        // coefficient: (<= (* c x) y) stays as small as its input instead of growing a sum.
        if (opt().same_sign_split && right_terms.empty() && bound.is_zero() && left_terms.size() > 1) {
            unsigned k = left_terms.size();
            for (unsigned i = left_terms.size(); i-- > 0;)
                if (!left_terms[i].coefficient.is_one()) { k = i; break; }
            if (k < left_terms.size()) {
                monomial moved = std::move(left_terms[k]);
                for (unsigned i = k + 1; i < left_terms.size(); ++i) left_terms[i - 1] = std::move(left_terms[i]);
                left_terms.pop_back();
                moved.coefficient.neg();
                right_terms.push_back(std::move(moved));
            }
        }
        if (!bound.is_zero()) {
            monomial constant;
            constant.coefficient = bound;
            right_terms.push_back(std::move(constant));
        }
        node_id left = render(left_terms, s);
        node_id right = right_terms.empty() ? b.number(rational(0), s) : render(right_terms, s);
        if (kind != equality_kind) {
            result = b.mk_arith(kind, {left, right});
            return rendered();
        }
        if (opt().sort_eq && b.compare(right, left) < 0)
            std::swap(left, right);
        result = b.mk_basic(OP_EQ, {left, right});
        return rendered();
    }
    if (opt().arith_lhs || (kind != equality_kind && opt().arith_ineq_lhs)) {
        monomial const* leading = &nonconstant[0];
        for (auto const& term : nonconstant)
            if (std::lexicographical_compare(term.factors.begin(), term.factors.end(),
                    leading->factors.begin(), leading->factors.end(),
                    [&](node_id x, node_id y) { return b.compare(x, y) < 0; })) leading = &term;
        if (leading->coefficient.is_neg()) {
            for (auto& term : nonconstant) term.coefficient.neg();
            bound.neg();
            if (kind == OP_LE) kind = OP_GE;
            else if (kind == OP_GE) kind = OP_LE;
            else if (kind == OP_LT) kind = OP_GT;
            else if (kind == OP_GT) kind = OP_LT;
        }
    }
    auto left = render(nonconstant, s);
    auto right = b.number(bound, s);
    if (kind == equality_kind && opt().eq2ineq) {
        auto le = b.mk_arith(OP_LE, {left, right});
        auto ge = b.mk_arith(OP_GE, {left, right});
        result = b.mk_basic(OP_AND, {le, ge});
    }
    else {
        result = kind == equality_kind ? b.mk_basic(OP_EQ, {left, right}) : b.mk_arith(kind, {left, right});
        return rendered();
    }
    return BR_REWRITE_FULL;
}

br_status arith_rewriter::division(decl_kind kind, node_id lhs, node_id rhs, node_id& result) {
    rational x, y;
    bool nx = b.numeral(lhs, x), ny = b.numeral(rhs, y);
    sort* s = b.a.get_sort(lhs);
    if (ny && y.is_zero()) return BR_FAILED;
    if (nx && ny) {
        rational value = kind == OP_DIV ? x / y : kind == OP_IDIV ? div(x, y) : mod(x, y);
        if (kind == OP_REM && y.is_neg()) value.neg();
        result = b.number(value, s);
        return BR_DONE;
    }
    if (ny && kind == OP_DIV) {
        auto inverse = b.number(rational(1) / y, s);
        result = product({inverse, lhs}, s);
        return BR_REWRITE_FULL;
    }
    if (ny && kind == OP_IDIV && (y.is_one() || y.is_minus_one())) {
        if (y.is_one()) result = lhs;
        else { auto minus = b.number(rational(-1), s); result = product({minus, lhs}, s); }
        return BR_REWRITE_FULL;
    }
    if (ny && (kind == OP_MOD || kind == OP_REM) && (y.is_one() || y.is_minus_one())) {
        result = b.number(rational(0), s);
        return BR_DONE;
    }
    if (kind == OP_MOD && ny && b.is_arith(lhs, OP_MOD) && b.equal(b.a.arg(lhs, 1), rhs)) {
        result = lhs;
        return BR_DONE;
    }
    if (kind == OP_MOD && !ny) {
        if (b.is_arith(lhs, OP_MOD) && b.equal(b.a.arg(lhs, 1), rhs)) {
            auto zero = b.number(rational(0), s);
            auto inner = b.mk_arith(OP_MOD, {b.a.arg(lhs, 0), zero});
            auto undefined = b.mk_arith(OP_MOD, {inner, zero});
            auto condition = b.mk_basic(OP_EQ, {rhs, zero});
            result = b.mk_basic(OP_ITE, {condition, undefined, lhs});
            return BR_REWRITE_FULL;
        }
        if (b.is_arith(rhs, OP_MUL) && b.a.num_args(rhs) == 2 &&
            b.numeral(b.a.arg(rhs, 0), y) && y.is_minus_one()) {
            result = b.mk_arith(OP_MOD, {lhs, b.a.arg(rhs, 1)});
            return BR_REWRITE_FULL;
        }
        if (b.is_basic(rhs, OP_ITE)) {
            auto left = b.mk_arith(OP_MOD, {lhs, b.a.arg(rhs, 1)});
            auto right = b.mk_arith(OP_MOD, {lhs, b.a.arg(rhs, 2)});
            result = b.mk_basic(OP_ITE, {b.a.arg(rhs, 0), left, right});
            return BR_REWRITE_FULL;
        }
        if (b.is_arith(lhs, OP_ADD)) {
            monomials terms;
            collect(lhs, rational(1), terms);
            bool changed = false;
            for (auto& term : terms) {
                if (term.factors.size() == 1 && b.equal(term.factors[0], rhs)) {
                    term.coefficient = rational(0);
                    changed = true;
                }
            }
            if (changed) {
                auto numerator = render(terms, s);
                result = b.mk_arith(OP_MOD, {numerator, rhs});
                return BR_REWRITE_FULL;
            }
        }
    }
    if (ny && (kind == OP_MOD || kind == OP_IDIV)) {
        monomials terms;
        collect(lhs, rational(1), terms);
        if (kind == OP_IDIV) {
            rational common = abs(y);
            for (auto const& term : terms) common = gcd(common, abs(term.coefficient));
            if (common > rational(1)) {
                for (auto& term : terms) term.coefficient /= common;
                auto numerator = render(terms, s);
                auto divisor = b.number(y / common, s);
                result = b.mk_arith(OP_IDIV, {numerator, divisor});
                return BR_REWRITE_FULL;
            }
        }
        monomials quotient;
        bool changed = false;
        for (auto& term : terms) {
            if (kind == OP_MOD) {
                for (auto& factor : term.factors) {
                    if (b.is_arith(factor, OP_MOD) && b.equal(b.a.arg(factor, 1), rhs)) {
                        factor = b.a.arg(factor, 0);
                        changed = true;
                    }
                }
            }
            rational q = div(term.coefficient, y);
            rational remainder = term.coefficient - q * y;
            if (kind == OP_MOD) {
                changed |= remainder != term.coefficient;
                term.coefficient = remainder;
            }
            else if (!q.is_zero()) {
                auto divided = term;
                divided.coefficient = q;
                quotient.push_back(std::move(divided));
                term.coefficient = remainder;
                changed = true;
            }
        }
        if (changed) {
            auto remainder = render(terms, s);
            auto residual = b.mk_arith(kind, {remainder, rhs});
            if (kind == OP_MOD) result = residual;
            else { auto whole = render(quotient, s); result = sum({whole, residual}, s); }
            return BR_REWRITE_FULL;
        }
        if (kind == OP_MOD && y.is_pos() && terms.size() == 1 && !terms[0].factors.empty() &&
            terms[0].coefficient > rational(1) && mod(y, terms[0].coefficient).is_zero()) {
            auto coefficient = terms[0].coefficient;
            terms[0].coefficient = rational(1);
            auto numerator = render(terms, s);
            auto divisor = b.number(y / coefficient, s);
            auto remainder = b.mk_arith(OP_MOD, {numerator, divisor});
            auto scalar = b.number(coefficient, s);
            result = product({scalar, remainder}, s);
            return BR_REWRITE_FULL;
        }
    }
    if (kind == OP_REM && (ny || opt().elim_rem)) {
        auto remainder = b.mk_arith(OP_MOD, {lhs, rhs});
        auto negative = b.mk_arith(OP_UMINUS, {remainder});
        if (ny) result = y.is_neg() ? negative : remainder;
        else {
            auto zero = b.number(rational(0), s);
            auto condition = b.mk_arith(OP_GE, {rhs, zero});
            result = b.mk_basic(OP_ITE, {condition, remainder, negative});
        }
        return BR_REWRITE_FULL;
    }
    if (b.equal(lhs, rhs) && (kind == OP_IDIV || kind == OP_MOD)) {
        auto zero = b.number(rational(0), s);
        auto undefined = b.mk_arith(kind, {zero, zero});
        auto condition = b.mk_basic(OP_EQ, {rhs, zero});
        auto value = b.number(rational(kind == OP_IDIV ? 1 : 0), s);
        result = b.mk_basic(OP_ITE, {condition, undefined, value});
        return BR_REWRITE_FULL;
    }
    return BR_FAILED;
}

br_status arith_rewriter::power(node_id base, node_id exponent, node_id& result) {
    rational x, y;
    bool nx = b.numeral(base, x), ny = b.numeral(exponent, y);
    sort* s = b.a.get_sort(base);
    bool integer = b.arith.is_int(s);
    unsigned limit = opt().max_degree;
    if (integer) {
        if (ny && y.is_neg()) {
            auto zero = b.number(rational(0), s);
            auto one = b.number(rational(1), s);
            auto minus_one = b.number(rational(-1), s);
            auto is_one = b.mk_basic(OP_EQ, {base, one});
            auto is_minus_one = b.mk_basic(OP_EQ, {base, minus_one});
            auto other = b.mk_basic(OP_ITE, {is_minus_one, y.is_even() ? one : minus_one, zero});
            result = b.mk_basic(OP_ITE, {is_one, one, other});
            return BR_REWRITE_FULL;
        }
        if ((nx && x.is_one()) || (ny && y.is_zero())) { result = b.number(rational(1), s); return BR_DONE; }
        if (ny && y.is_one()) { result = base; return BR_DONE; }
        if (nx && ny && (x.is_zero() || x.is_minus_one())) {
            result = b.number(x.is_zero() ? rational(0) : y.is_even() ? rational(1) : rational(-1), s);
            return BR_DONE;
        }
        if (nx && (x.is_zero() || x.is_minus_one())) {
            auto zero = b.number(rational(0), s);
            auto one = b.number(rational(1), s);
            node_id tested = exponent;
            if (x.is_minus_one()) {
                auto two = b.number(rational(2), s);
                tested = b.mk_arith(OP_MOD, {exponent, two});
            }
            auto condition = b.mk_basic(OP_EQ, {tested, zero});
            auto other = x.is_zero() ? zero : b.number(rational(-1), s);
            result = b.mk_basic(OP_ITE, {condition, one, other});
            return BR_REWRITE_FULL;
        }
        if (b.is_arith(base, OP_POWER)) {
            auto inner = b.a.arg(base, 1);
            auto degree = b.mk_arith(OP_MUL, {inner, exponent});
            auto zero = b.number(rational(0), s);
            auto inner_negative = b.mk_arith(OP_LT, {inner, zero});
            auto outer_negative = b.mk_arith(OP_LT, {exponent, zero});
            auto both_negative = b.mk_basic(OP_AND, {inner_negative, outer_negative});
            auto negated = b.mk_arith(OP_UMINUS, {degree});
            auto corrected = b.mk_basic(OP_ITE, {both_negative, negated, degree});
            result = b.mk_arith(OP_POWER, {b.a.arg(base, 0), corrected});
            return BR_REWRITE_FULL;
        }
    }
    if ((nx && x.is_one()) || (ny && y.is_zero())) { result = b.number(rational(1), s); return BR_DONE; }
    if (ny && y.is_one()) {
        result = base;
        return BR_REWRITE_FULL;
    }
    if (nx && ny && x.is_neg() && denominator(y).is_even()) { result = b.number(rational(0), s); return BR_DONE; }
    if (nx && x.is_zero()) {
        auto zero = b.number(rational(0), s);
        auto one = b.number(rational(1), s);
        auto condition = b.mk_basic(OP_EQ, {exponent, zero});
        result = b.mk_basic(OP_ITE, {condition, one, zero});
        return BR_REWRITE_FULL;
    }
    if (nx && ny && y.is_int() && abs(y).is_unsigned() && abs(y).get_unsigned() <= limit) {
        rational value = ::power(x, abs(y).get_unsigned());
        if (y.is_neg()) value = rational(1) / value;
        result = b.number(value, s);
        return BR_DONE;
    }
    if (!integer && ny && y.is_neg()) {
        auto zero = b.number(rational(0), s);
        auto one = b.number(rational(1), s);
        auto condition = b.mk_basic(OP_EQ, {base, zero});
        auto reciprocal = b.mk_arith(OP_DIV, {one, base});
        if (!y.is_minus_one()) {
            auto positive = b.number(-y, s);
            reciprocal = b.mk_arith(OP_POWER, {reciprocal, positive});
        }
        result = b.mk_basic(OP_ITE, {condition, zero, reciprocal});
        return BR_REWRITE_FULL;
    }
    bool expand = opt().expand_power ||
        (opt().som && (integer || (b.a.get_kind(base) == AST_APP &&
            b.a.get_decl(base)->get_family_id() == b.arith.get_family_id()))) ||
        (integer && !opt().mul_to_power && ny && y <= rational(10));
    if (ny && y.is_unsigned() && y.get_unsigned() <= limit && expand) {
        vector<node_id> factors(y.get_unsigned(), base);
        result = product(factors, s);
        return BR_REWRITE_FULL;
    }
    if (!integer && ny && y.is_int() && !y.is_zero() && b.is_arith(base, OP_POWER)) {
        rational inner;
        if (b.numeral(b.a.arg(base, 1), inner) && inner.is_int() && inner.is_pos()) {
            auto degree = b.number(inner * y, s);
            result = b.mk_arith(OP_POWER, {b.a.arg(base, 0), degree});
            return BR_REWRITE_FULL;
        }
    }
    return BR_FAILED;
}

br_status arith_rewriter::transcendental(decl_kind kind, node_id arg, node_id& result) {
    rational value;
    if (b.numeral(arg, value) && value.is_zero()) {
        bool one = kind == OP_COS || kind == OP_COSH || kind == OP_EXP;
        if (kind == OP_ACOS) {
            auto pi = b.mk_arith(OP_PI, {});
            auto half = b.number(rational(1, 2), b.arith.mk_real());
            result = product({half, pi}, b.arith.mk_real());
        }
        else if (kind != OP_LOG && kind != OP_ACOSH) result = b.number(rational(one ? 1 : 0), b.arith.mk_real());
        else return BR_FAILED;
        return BR_REWRITE_FULL;
    }
    if (b.numeral(arg, value) && value.is_one() && (kind == OP_LOG || kind == OP_ACOS || kind == OP_ACOSH)) {
        result = b.number(rational(0), b.arith.mk_real());
        return BR_DONE;
    }
    if ((kind == OP_SIN && b.is_arith(arg, OP_ASIN)) || (kind == OP_COS && b.is_arith(arg, OP_ACOS))) {
        auto x = b.a.arg(arg, 0);
        if (b.numeral(x, value) && abs(value) <= rational(1)) { result = x; return BR_DONE; }
    }
    if ((kind == OP_TAN && b.is_arith(arg, OP_ATAN)) || (kind == OP_SINH && b.is_arith(arg, OP_ASINH)) ||
        (kind == OP_LOG && b.is_arith(arg, OP_EXP))) { result = b.a.arg(arg, 0); return BR_DONE; }
    if (kind == OP_TAN && opt().expand_tan) {
        auto sine = b.mk_arith(OP_SIN, {arg});
        auto cosine = b.mk_arith(OP_COS, {arg});
        result = b.mk_arith(OP_DIV, {sine, cosine});
        return BR_REWRITE_FULL;
    }
    rational multiple(1);
    bool pi = b.is_arith(arg, OP_PI);
    if (b.is_arith(arg, OP_MUL) && b.a.num_args(arg) == 2) {
        auto x = b.a.arg(arg, 0), y = b.a.arg(arg, 1);
        pi = (b.numeral(x, multiple) && b.is_arith(y, OP_PI)) || (b.numeral(y, multiple) && b.is_arith(x, OP_PI));
    }
    if (pi && (kind == OP_SIN || kind == OP_COS || kind == OP_TAN)) {
        if (kind == OP_COS) multiple += rational(1, 2);
        rational phase = multiple - rational(2) * floor(multiple / rational(2));
        if (kind != OP_TAN && (phase.is_zero() || phase == rational(1))) result = b.number(rational(0), b.arith.mk_real());
        else if (kind != OP_TAN && (phase == rational(1, 2) || phase == rational(3, 2)))
            result = b.number(phase == rational(1, 2) ? rational(1) : rational(-1), b.arith.mk_real());
        else if (kind == OP_TAN && multiple.is_int()) result = b.number(rational(0), b.arith.mk_real());
        else return BR_FAILED;
        return BR_DONE;
    }
    return BR_FAILED;
}

std::pair<br_status, symbol> arith_rewriter::reduce_eq(node_id lhs, node_id rhs, node_id& result) {
    if (opt().factor) {
        auto status = factor.reduce_eq(lhs, rhs, result).first;
        if (status != BR_FAILED) return {status, symbol::null};
    }
    return {comparison(equality_kind, lhs, rhs, result), symbol::null};
}

// Comparisons over their new arguments, before the engine builds them (a2t21): reduce() reads
// only the two arguments of a comparison, after factor (excluded here) and algebraic(), which
// does not apply to comparisons.
br_status arith_rewriter::reduce_args(func_decl* d, argument_view args, node_id& result) {
    if (d->get_family_id() != b.arith.get_family_id() || args.size() != 2 || opt().factor) return BR_FAILED;
    auto kind = d->get_decl_kind();
    if (kind != OP_LE && kind != OP_GE && kind != OP_LT && kind != OP_GT) return BR_FAILED;
    return comparison(kind, args[0], args[1], result);
}

std::pair<br_status, symbol> arith_rewriter::reduce(node_id n, node_id& result) {
    if (b.a.get_kind(n) != AST_APP || b.a.get_decl(n)->get_family_id() != b.arith.get_family_id()) return {BR_FAILED, symbol::null};
    if (opt().factor) {
        auto status = factor.reduce(n, result).first;
        if (status != BR_FAILED) return {status, symbol::null};
    }
    if (algebraic(n, result)) return {BR_DONE, symbol::null};
    auto args = b.args_view(n);
    auto kind = b.a.get_decl(n)->get_decl_kind();
    sort* s = b.a.get_sort(n);
    rational value;
    switch (kind) {
    case OP_LE: case OP_GE: case OP_LT: case OP_GT: return {comparison(kind, args[0], args[1], result), symbol::null};
    case OP_ADD: case OP_MUL: case OP_SUB: case OP_UMINUS:
        if (!b.arith.is_int_real(s)) return {BR_FAILED, symbol::null};
        if (kind == OP_ADD || kind == OP_MUL) {
            m_render_final = false;
            result = kind == OP_ADD ? sum(args, s) : product(args, s);
            if (m_render_final && opt().sum_done && opt().arena2_arith_done) return {BR_DONE, symbol::null};
        }
        else if (kind == OP_SUB && args.size() == 2 && opt().arena2_sub_atoms && sub_atoms(args[0], args[1], s, result)) {
            if (opt().arena2_arith_done) return {BR_DONE, symbol::null};
        }
        else {
            monomials terms;
            term_index index(b);
            for (unsigned i = 0; i < args.size(); ++i) collect(args[i], rational(kind == OP_UMINUS || i > 0 ? -1 : 1), terms, &index);
            result = render(terms, s);
            // As in comparison(): render() over collected normalized terms is a normal form.
            if (opt().arena2_arith_done) return {BR_DONE, symbol::null};
        }
        break;
    case OP_DIV: case OP_IDIV: case OP_MOD: case OP_REM:
        if (args.size() == 1) { result = args[0]; break; }
        if (args.size() > 2) {
            result = args[0];
            for (unsigned i = 1; i < args.size(); ++i) result = b.mk_arith(kind, {result, args[i]});
            break;
        }
        return {division(kind, args[0], args[1], result), symbol::null};
    case OP_IDIVIDES: {
        auto divisor = b.number(rational(b.a.get_decl(n)->get_parameter(0).get_int()), b.arith.mk_int());
        auto remainder = b.mk_arith(OP_MOD, {args[0], divisor});
        auto zero = b.number(rational(0), b.arith.mk_int());
        result = b.mk_basic(OP_EQ, {remainder, zero});
        break;
    }
    case OP_TO_REAL:
        if (b.numeral(args[0], value)) result = b.number(value, s);
        else if (b.arith.is_real(b.a.get_sort(args[0]))) result = args[0];
        else if (opt().push_to_real && (b.is_arith(args[0], OP_ADD) || b.is_arith(args[0], OP_MUL))) {
            vector<node_id> coerced;
            for (auto child : b.args_view(args[0])) coerced.push_back(b.mk_arith(OP_TO_REAL, {child}));
            result = b.mk_arith(b.a.get_decl(args[0])->get_decl_kind(), coerced);
        }
        else return {BR_FAILED, symbol::null};
        break;
    case OP_TO_INT:
        if (b.numeral(args[0], value)) result = b.number(floor(value), s);
        else if (b.arith.is_int(b.a.get_sort(args[0]))) result = args[0];
        else if (b.is_arith(args[0], OP_TO_REAL)) result = b.a.arg(args[0], 0);
        else if (integral(args[0])) {
            sbuffer<node_id, 3> children;
            for (auto child : b.args_view(args[0])) children.push_back(b.mk_arith(OP_TO_INT, {child}));
            result = b.mk_arith(b.a.get_decl(args[0])->get_decl_kind(), children);
        }
        else if (b.is_arith(args[0], OP_ADD)) {
            sbuffer<node_id, 3> integers, reals;
            for (auto child : b.args_view(args[0])) {
                if (integral(child)) integers.push_back(b.mk_arith(OP_TO_INT, {child}));
                else reals.push_back(child);
            }
            if (integers.empty()) return {BR_FAILED, symbol::null};
            auto residual = reals.size() == 1 ? reals[0] : b.mk_arith(OP_ADD, reals);
            integers.push_back(b.mk_arith(OP_TO_INT, {residual}));
            result = b.mk_arith(OP_ADD, integers);
        }
        else return {BR_FAILED, symbol::null};
        break;
    case OP_IS_INT:
        if (b.numeral(args[0], value)) result = b.boolean(value.is_int());
        else if (integral(args[0])) result = b.boolean(true);
        else {
            auto truncated = b.mk_arith(OP_TO_INT, {args[0]});
            auto real = b.mk_arith(OP_TO_REAL, {truncated});
            result = b.mk_basic(OP_EQ, {real, args[0]});
        }
        break;
    case OP_ABS: {
        if (b.numeral(args[0], value)) { result = b.number(abs(value), s); break; }
        auto zero = b.number(rational(0), s);
        auto condition = b.mk_arith(OP_GE, {args[0], zero});
        auto negative = b.mk_arith(OP_UMINUS, {args[0]});
        result = b.mk_basic(OP_ITE, {condition, args[0], negative});
        break;
    }
    case OP_POWER: return {power(args[0], args[1], result), symbol::null};
    case OP_SIN: case OP_COS: case OP_TAN: case OP_ASIN: case OP_ACOS: case OP_ATAN:
    case OP_SINH: case OP_COSH: case OP_TANH: case OP_ASINH: case OP_ACOSH: case OP_ATANH:
    case OP_EXP: case OP_LOG: return {transcendental(kind, args[0], result), symbol::null};
    default: return {BR_FAILED, symbol::null};
    }
    if (b.numeral(result, value) && opt().arena2_arith_done) return {BR_DONE, symbol::null};
    return {BR_REWRITE_FULL, symbol::null};
}

}
