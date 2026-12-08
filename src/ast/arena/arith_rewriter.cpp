/*++
Copyright (c) 2026 Microsoft Corporation

--*/
#include "ast/arena/arith_rewriter.h"
#include <algorithm>

namespace arena {

void arith_rewriter::collect(node_id n, rational const& coefficient, vector<monomial>& terms) {
    struct item { node_id n; rational coefficient; };
    vector<item> todo;
    todo.push_back({n, coefficient});
    while (!todo.empty()) {
        auto current = todo.back();
        todo.pop_back();
        if (b.is_arith(current.n, OP_ADD) || b.is_arith(current.n, OP_SUB)) {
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
        vector<node_id> factors{current.n};
        while (!factors.empty()) {
            auto factor = factors.back();
            factors.pop_back();
            rational value;
            if (b.numeral(factor, value))
                term.coefficient *= value;
            else if (b.is_arith(factor, OP_MUL)) {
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
        bool merged = false;
        for (auto& prior : terms) {
            if (prior.factors.size() != term.factors.size())
                continue;
            bool same = true;
            for (unsigned i = 0; i < term.factors.size(); ++i)
                same &= b.equal(prior.factors[i], term.factors[i]);
            if (same) {
                prior.coefficient += term.coefficient;
                merged = true;
                break;
            }
        }
        if (!merged)
            terms.push_back(std::move(term));
    }
}

node_id arith_rewriter::render(vector<monomial> const& terms, sort* s) {
    vector<node_id> args;
    for (auto const& term : terms) {
        if (term.coefficient.is_zero())
            continue;
        if (term.factors.empty()) {
            args.push_back(b.number(term.coefficient, s));
            continue;
        }
        vector<node_id> factors;
        for (auto n : term.factors) {
            if (b.a.get_sort(n) != s && b.arith.is_real(s) && b.arith.is_int(b.a.get_sort(n)))
                n = b.mk_arith(OP_TO_REAL, {n});
            factors.push_back(n);
        }
        node_id body = factors.size() == 1 ? factors[0] : b.mk_arith(OP_MUL, factors);
        if (!term.coefficient.is_one()) {
            auto constant = b.number(term.coefficient, s);
            body = b.mk_arith(OP_MUL, {constant, body});
        }
        args.push_back(body);
    }
    if (args.empty()) return b.number(rational(0), s);
    if (args.size() == 1) return args[0];
    if (m_params->get_bool("sort_sums", false))
        std::sort(args.begin(), args.end(), [&](node_id x, node_id y) { return b.compare(x, y) < 0; });
    return b.mk_arith(OP_ADD, args);
}

node_id arith_rewriter::sum(argument_view args, sort* s) {
    vector<monomial> terms;
    for (auto n : args)
        collect(n, rational(1), terms);
    if (m_params->get_bool("hoist_mul", false) && !m_params->get_bool("som", false) && terms.size() > 1) {
        vector<node_id> common = terms[0].factors;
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
            return product(common, s, false);
        }
    }
    return render(terms, s);
}

node_id arith_rewriter::product(argument_view args, sort* s, bool expand) {
    if (expand && m_params->get_bool("som", false)) {
        bool distributed = false, allowed = true;
        uint64_t combinations = 1;
        uint64_t limit = uint64_t(std::max(1u, args.size())) * m_params->get_uint("som_blowup", 10);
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
                if (!b.m.limit().inc()) throw rewriter_exception(Z3_CANCELED_MSG);
                for (unsigned j = 0; j < args.size(); ++j)
                    factors[j] = b.is_arith(args[j], OP_ADD) ? b.a.arg(args[j], positions[j]) : args[j];
                monomials.push_back(product(factors, s, false));
                for (unsigned j = args.size(); j-- > 0;) {
                    unsigned choices = b.is_arith(args[j], OP_ADD) ? b.a.num_args(args[j]) : 1;
                    if (++positions[j] < choices) break;
                    positions[j] = 0;
                }
            }
            return sum(monomials, s);
        }
    }
    monomial term;
    term.coefficient = rational(1);
    sbuffer<node_id, 3> todo;
    for (auto arg : args) todo.push_back(arg);
    while (!todo.empty()) {
        auto n = todo.back();
        todo.pop_back();
        rational value;
        if (b.numeral(n, value)) term.coefficient *= value;
        else if (b.is_arith(n, OP_MUL)) {
            for (auto child : b.args_view(n)) todo.push_back(child);
        }
        else if (b.is_arith(n, OP_UMINUS)) {
            term.coefficient.neg();
            todo.push_back(b.a.arg(n, 0));
        }
        else term.factors.push_back(n);
    }
    std::sort(term.factors.begin(), term.factors.end(), [&](node_id x, node_id y) { return b.compare(x, y) < 0; });
    if (m_params->get_bool("mul_to_power", false) && !m_params->get_bool("expand_power", false)) {
        vector<node_id> factors;
        for (unsigned i = 0; i < term.factors.size();) {
            unsigned j = i + 1;
            while (j < term.factors.size() && b.equal(term.factors[i], term.factors[j])) ++j;
            auto n = term.factors[i];
            if (j - i > 1) {
                auto exponent = b.number(rational(j - i), b.arith.mk_real());
                if (b.arith.is_int(b.a.get_sort(n))) n = b.mk_arith(OP_TO_REAL, {n});
                n = b.mk_arith(OP_POWER, {n, exponent});
                if (b.arith.is_int(s)) n = b.mk_arith(OP_TO_INT, {n});
            }
            factors.push_back(n);
            i = j;
        }
        term.factors = std::move(factors);
    }
    vector<monomial> terms;
    terms.push_back(std::move(term));
    return render(terms, s);
}

br_status arith_rewriter::comparison(decl_kind kind, node_id lhs, node_id rhs, node_id& result) {
    sort* s = b.a.get_sort(lhs);
    if (!b.arith.is_int_real(s)) return BR_FAILED;
    rational x, y;
    if (b.numeral(lhs, x) && b.numeral(rhs, y)) {
        result = b.boolean(kind == equality_kind ? x == y : kind == OP_LE ? x <= y : kind == OP_GE ? x >= y : kind == OP_LT ? x < y : x > y);
        return BR_DONE;
    }
    vector<monomial> terms;
    collect(lhs, rational(1), terms);
    collect(rhs, rational(-1), terms);
    rational bound(0);
    vector<monomial> nonconstant;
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
        if (m_params->get_bool("gcd_rounding", false)) {
            rational divisor(0);
            for (auto const& term : nonconstant) divisor = gcd(divisor, abs(term.coefficient));
            if (divisor > rational(1)) {
                if (kind == equality_kind && !mod(bound, divisor).is_zero()) { result = b.boolean(false); return BR_DONE; }
                bound = kind == OP_LE ? floor(bound / divisor) : kind == OP_GE ? ceil(bound / divisor) : bound / divisor;
                for (auto& term : nonconstant) term.coefficient /= divisor;
            }
        }
    }
    auto left = render(nonconstant, s);
    auto right = b.number(bound, s);
    if (kind == equality_kind && m_params->get_bool("eq2ineq", false)) {
        auto le = b.mk_arith(OP_LE, {left, right});
        auto ge = b.mk_arith(OP_GE, {left, right});
        result = b.mk_basic(OP_AND, {le, ge});
    }
    else result = kind == equality_kind ? b.mk_basic(OP_EQ, {left, right}) : b.mk_arith(kind, {left, right});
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
    if (ny && (kind == OP_MOD || kind == OP_IDIV)) {
        vector<monomial> terms;
        collect(lhs, rational(1), terms);
        vector<monomial> quotient;
        bool changed = false;
        for (auto& term : terms) {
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
    }
    if (kind == OP_REM && (ny || m_params->get_bool("elim_rem", false))) {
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
    sort* s = b.arith.mk_real();
    if ((nx && x.is_one()) || (ny && y.is_zero())) { result = b.number(rational(1), s); return BR_DONE; }
    if (ny && y.is_one()) {
        result = b.arith.is_int(b.a.get_sort(base)) ? b.mk_arith(OP_TO_REAL, {base}) : base;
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
    unsigned limit = m_params->get_uint("max_degree", 64);
    if (nx && ny && y.is_int() && abs(y).is_unsigned() && abs(y).get_unsigned() <= limit) {
        rational value = ::power(x, abs(y).get_unsigned());
        if (y.is_neg()) value = rational(1) / value;
        result = b.number(value, s);
        return BR_DONE;
    }
    if (ny && y.is_unsigned() && y.get_unsigned() <= limit && m_params->get_bool("expand_power", false)) {
        vector<node_id> factors(y.get_unsigned(), base);
        result = product(factors, s);
        return BR_REWRITE_FULL;
    }
    if (ny && y.is_int() && y.is_pos() && b.is_arith(base, OP_POWER)) {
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
    if (kind == OP_TAN && m_params->get_bool("expand_tan", false)) {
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

br_status arith_rewriter::reduce(node_id n, node_id& result) {
    if (b.a.get_kind(n) != AST_APP || b.a.get_decl(n)->get_family_id() != b.arith.get_family_id()) return BR_FAILED;
    auto args = b.args_view(n);
    auto kind = b.a.get_decl(n)->get_decl_kind();
    sort* s = b.a.get_sort(n);
    rational value;
    switch (kind) {
    case OP_LE: case OP_GE: case OP_LT: case OP_GT: return comparison(kind, args[0], args[1], result);
    case OP_ADD: case OP_MUL: case OP_SUB: case OP_UMINUS:
        if (!b.arith.is_int_real(s)) return BR_FAILED;
        if (kind == OP_ADD) result = sum(args, s);
        else if (kind == OP_MUL) result = product(args, s);
        else {
            vector<monomial> terms;
            for (unsigned i = 0; i < args.size(); ++i) collect(args[i], rational(kind == OP_UMINUS || i > 0 ? -1 : 1), terms);
            result = render(terms, s);
        }
        break;
    case OP_DIV: case OP_IDIV: case OP_MOD: case OP_REM:
        if (args.size() == 1) { result = args[0]; break; }
        if (args.size() > 2) {
            result = args[0];
            for (unsigned i = 1; i < args.size(); ++i) result = b.mk_arith(kind, {result, args[i]});
            break;
        }
        return division(kind, args[0], args[1], result);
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
        else if (m_params->get_bool("push_to_real", true) && (b.is_arith(args[0], OP_ADD) || b.is_arith(args[0], OP_MUL))) {
            vector<node_id> coerced;
            for (auto child : b.args_view(args[0])) coerced.push_back(b.mk_arith(OP_TO_REAL, {child}));
            result = b.mk_arith(b.a.get_decl(args[0])->get_decl_kind(), coerced);
        }
        else return BR_FAILED;
        break;
    case OP_TO_INT:
        if (b.numeral(args[0], value)) result = b.number(floor(value), s);
        else if (b.is_arith(args[0], OP_TO_REAL)) result = b.a.arg(args[0], 0);
        else return BR_FAILED;
        break;
    case OP_IS_INT:
        if (b.numeral(args[0], value)) result = b.boolean(value.is_int());
        else if (b.is_arith(args[0], OP_TO_REAL)) result = b.boolean(true);
        else return BR_FAILED;
        break;
    case OP_ABS: {
        if (b.numeral(args[0], value)) { result = b.number(abs(value), s); break; }
        auto zero = b.number(rational(0), s);
        auto condition = b.mk_arith(OP_GE, {args[0], zero});
        auto negative = b.mk_arith(OP_UMINUS, {args[0]});
        result = b.mk_basic(OP_ITE, {condition, args[0], negative});
        break;
    }
    case OP_POWER: return power(args[0], args[1], result);
    case OP_SIN: case OP_COS: case OP_TAN: case OP_ASIN: case OP_ACOS: case OP_ATAN:
    case OP_SINH: case OP_COSH: case OP_TANH: case OP_ASINH: case OP_ACOSH: case OP_ATANH:
    case OP_EXP: case OP_LOG: return transcendental(kind, args[0], result);
    default: return BR_FAILED;
    }
    return BR_REWRITE_FULL;
}

}
