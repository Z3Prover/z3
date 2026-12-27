/*++
Copyright (c) 2026 Microsoft Corporation
--*/
#include "ast/arena2/arena2_pb_rewriter.h"
#include <algorithm>

namespace arena2 {
std::pair<br_status, symbol> pb_rewriter::reduce(node_id n, node_id& result) {
    if (b.a.get_kind(n) != AST_APP || b.a.get_decl(n)->get_family_id() != get_family_id()) return {BR_FAILED, symbol::null};
    if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
    auto* f = b.a.get_decl(n);
    auto kind = f->get_decl_kind();
    if (kind != OP_AT_MOST_K && kind != OP_AT_LEAST_K && kind != OP_PB_LE && kind != OP_PB_GE && kind != OP_PB_EQ)
        return {BR_FAILED, symbol::null};
    bool le = kind == OP_AT_MOST_K || kind == OP_PB_LE;
    bool equality = kind == OP_PB_EQ;
    rational target = u.get_k(f);
    if (le) target.neg();
    struct term { node_id arg; rational coefficient; };
    vector<term> terms;
    for (unsigned i = 0; i < b.a.num_args(n); ++i) {
        if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
        auto arg = b.a.arg(n, i);
        auto coeff = u.get_coeff(f, i);
        if (le) coeff.neg();
        while (b.is_basic(arg, OP_NOT) && b.a.num_args(arg) == 1) {
            if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
            target -= coeff;
            coeff.neg();
            arg = b.a.arg(arg, 0);
        }
        if (b.is_true(arg)) target -= coeff;
        else if (!b.is_false(arg) && !coeff.is_zero()) terms.push_back({arg, coeff});
    }
    auto order = [&](term const& x, term const& y) { return b.compare(x.arg, y.arg) < 0; };
    std::sort(terms.begin(), terms.end(), order);
    vector<term> merged;
    for (auto const& t : terms) {
        if (!merged.empty() && b.equal(merged.back().arg, t.arg))
            merged.back().coefficient += t.coefficient;
        else
            merged.push_back(t);
    }
    rational scale = denominator(target);
    for (auto const& t : merged) {
        if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
        scale = lcm(scale, denominator(t.coefficient));
    }
    target *= scale;
    terms.reset();
    rational high(0);
    for (auto const& t : merged) {
        auto coeff = t.coefficient * scale;
        if (coeff.is_zero()) continue;
        auto arg = t.arg;
        if (coeff.is_neg()) {
            target -= coeff;
            coeff.neg();
            arg = b.negate(arg);
        }
        terms.push_back({arg, coeff});
        high += coeff;
    }
    if ((!equality && target <= rational(0)) ||
        (equality && high.is_zero() && target.is_zero())) {
        result = b.boolean(true); return {BR_DONE, symbol::null};
    }
    if (target > high || (equality && target.is_neg())) {
        result = b.boolean(false); return {BR_DONE, symbol::null};
    }
    if (terms.size() == 1) {
        bool off = equality ? target.is_zero() : rational(0) >= target;
        bool on = equality ? terms[0].coefficient == target : terms[0].coefficient >= target;
        result = off == on ? b.boolean(on) : on ? terms[0].arg : b.negate(terms[0].arg);
        return {BR_REWRITE1, symbol::null};
    }
    if (!equality)
        for (auto const& t : terms) {
            if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
            if (t.coefficient >= target && high - t.coefficient < target) {
                result = t.arg;
                return {BR_REWRITE1, symbol::null};
            }
        }
    auto combine = [&](decl_kind op, vector<node_id> const& args) {
        vector<node_id> kept;
        bool conjunction = op == OP_AND;
        for (auto arg : args) {
            if (conjunction ? b.is_false(arg) : b.is_true(arg))
                return b.boolean(!conjunction);
            if (!(conjunction ? b.is_true(arg) : b.is_false(arg)))
                kept.push_back(arg);
        }
        return kept.empty() ? b.boolean(conjunction) :
            kept.size() == 1 ? kept[0] : b.mk_basic(op, kept);
    };
    if (equality && (target.is_zero() || target == high)) {
        vector<node_id> args;
        for (auto const& t : terms) args.push_back(t.arg);
        result = target.is_zero() ? b.negate(combine(OP_OR, args)) : combine(OP_AND, args);
        return {BR_REWRITE3, symbol::null};
    }
    if (!equality) {
        high = rational(0);
        for (auto& t : terms) {
            if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
            if (t.coefficient > target) t.coefficient = target;
            high += t.coefficient;
        }
        if (high == target) {
            for (auto& t : terms) t.coefficient = rational(1);
            target = rational(terms.size());
        }
        rational divisor(0);
        for (auto const& t : terms) {
            if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
            if (t.coefficient != target)
                divisor = divisor.is_zero() ? t.coefficient : gcd(divisor, t.coefficient);
        }
        if (divisor.is_zero()) {
            for (auto& t : terms) t.coefficient = rational(1);
            target = rational(1);
        }
        else if (divisor > rational(1)) {
            auto rounded = ceil(target / divisor);
            for (auto& t : terms)
                t.coefficient = t.coefficient == target ? rounded : t.coefficient / divisor;
            target = rounded;
        }
        rational low = terms[0].coefficient, high_coefficient = low;
        for (auto const& t : terms) {
            low = std::min(low, t.coefficient);
            high_coefficient = std::max(high_coefficient, t.coefficient);
        }
        auto quotient = target / high_coefficient;
        if (!quotient.is_int() && floor(quotient) == ceil(target / low) - rational(1)) {
            target = floor(quotient) + rational(1);
            for (auto& t : terms) t.coefficient = rational(1);
        }
        rational below(0);
        vector<node_id> sufficient;
        for (auto const& t : terms) {
            if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
            if (t.coefficient < target) below += t.coefficient;
            else sufficient.push_back(t.arg);
        }
        if (below.is_pos() && below < target && !sufficient.empty()) {
            result = combine(OP_OR, sufficient);
            return {BR_REWRITE3, symbol::null};
        }
    }
    std::sort(terms.begin(), terms.end(), order);
    auto constraint = [&](vector<term> const& residual, rational const& bound) {
        vector<node_id> args;
        vector<parameter> ps;
        bool unit = true;
        ps.push_back(parameter(bound));
        for (auto const& t : residual) {
            args.push_back(t.arg);
            ps.push_back(parameter(t.coefficient));
            unit &= t.coefficient.is_one();
        }
        if (!equality) {
            if (bound <= rational(0)) return b.boolean(true);
            if (residual.empty()) return b.boolean(false);
            if (residual.size() == 1)
                return residual[0].coefficient >= bound ? residual[0].arg : b.boolean(false);
            if (unit && bound.is_one() && args.size() < 10) return combine(OP_OR, args);
            if (unit && bound == rational(args.size())) return combine(OP_AND, args);
        }
        return b.mk(get_family_id(), equality ? OP_PB_EQ : OP_PB_GE, args, ps.size(), ps.data());
    };
    if (!equality) {
        bool unit = true;
        high = rational(0);
        for (auto const& t : terms) {
            unit &= t.coefficient.is_one();
            high += t.coefficient;
        }
        if (unit && ((target.is_one() && terms.size() < 10) || target == rational(terms.size()))) {
            result = constraint(terms, target);
            return {BR_REWRITE3, symbol::null};
        }
        vector<node_id> conjunction, disjunction;
        vector<term> residual;
        for (auto const& t : terms) {
            if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
            if (high - t.coefficient < target) {
                conjunction.push_back(t.arg);
                high -= t.coefficient;
                target -= t.coefficient;
            }
            else if (t.coefficient >= target && target.is_pos())
                disjunction.push_back(t.arg);
            else
                residual.push_back(t);
        }
        if (!conjunction.empty() || !disjunction.empty()) {
            disjunction.push_back(constraint(residual, target));
            conjunction.push_back(combine(OP_OR, disjunction));
            result = combine(OP_AND, conjunction);
            return {BR_REWRITE3, symbol::null};
        }
    }
    auto output_kind = equality ? OP_PB_EQ : OP_PB_GE;
    bool changed = kind != output_kind || target != u.get_k(f) || terms.size() != b.a.num_args(n);
    for (unsigned i = 0; !changed && i < terms.size(); ++i)
        changed = !b.equal(terms[i].arg, b.a.arg(n, i)) || terms[i].coefficient != u.get_coeff(f, i);
    if (!changed) return {BR_FAILED, symbol::null};
    result = constraint(terms, target);
    return {BR_REWRITE1, symbol::null};
}
}
