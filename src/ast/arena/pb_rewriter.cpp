/*++
Copyright (c) 2026 Microsoft Corporation
--*/
#include "ast/arena/pb_rewriter.h"
#include <algorithm>

namespace arena {
br_status pb_rewriter::reduce(node_id n, node_id& result) {
    if (b.a.get_kind(n) != AST_APP || b.a.get_decl(n)->get_family_id() != get_family_id()) return BR_FAILED;
    if (!b.m.limit().inc()) throw rewriter_exception(Z3_CANCELED_MSG);
    auto* f = b.a.get_decl(n);
    auto kind = f->get_decl_kind();
    if (kind != OP_AT_MOST_K && kind != OP_AT_LEAST_K && kind != OP_PB_LE && kind != OP_PB_GE && kind != OP_PB_EQ)
        return BR_FAILED;
    bool le = kind == OP_AT_MOST_K || kind == OP_PB_LE;
    bool equality = kind == OP_PB_EQ;
    rational target = u.get_k(f);
    if (le) target.neg();
    struct term { node_id arg; rational coefficient; };
    vector<term> terms;
    for (unsigned i = 0; i < b.a.num_args(n); ++i) {
        if (!b.m.limit().inc()) throw rewriter_exception(Z3_CANCELED_MSG);
        auto arg = b.a.arg(n, i);
        auto coeff = u.get_coeff(f, i);
        if (le) coeff.neg();
        while (b.is_basic(arg, OP_NOT) && b.a.num_args(arg) == 1) {
            if (!b.m.limit().inc()) throw rewriter_exception(Z3_CANCELED_MSG);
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
        if (!b.m.limit().inc()) throw rewriter_exception(Z3_CANCELED_MSG);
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
        result = b.boolean(true); return BR_DONE;
    }
    if (target > high || (equality && target.is_neg())) {
        result = b.boolean(false); return BR_DONE;
    }
    if (terms.size() == 1) {
        bool off = equality ? target.is_zero() : rational(0) >= target;
        bool on = equality ? terms[0].coefficient == target : terms[0].coefficient >= target;
        result = off == on ? b.boolean(on) : on ? terms[0].arg : b.negate(terms[0].arg);
        return BR_REWRITE1;
    }
    if (!equality)
        for (auto const& t : terms) {
            if (!b.m.limit().inc()) throw rewriter_exception(Z3_CANCELED_MSG);
            if (t.coefficient >= target && high - t.coefficient < target) {
                result = t.arg;
                return BR_REWRITE1;
            }
        }
    if (!equality)
        for (auto& t : terms)
            if (t.coefficient > target) t.coefficient = target;
    std::sort(terms.begin(), terms.end(), order);
    auto output_kind = equality ? OP_PB_EQ : OP_PB_GE;
    bool changed = kind != output_kind || target != u.get_k(f) || terms.size() != b.a.num_args(n);
    for (unsigned i = 0; !changed && i < terms.size(); ++i)
        changed = !b.equal(terms[i].arg, b.a.arg(n, i)) || terms[i].coefficient != u.get_coeff(f, i);
    if (!changed) return BR_FAILED;
    vector<node_id> args;
    vector<parameter> ps;
    ps.push_back(parameter(target));
    for (auto const& t : terms) {
        args.push_back(t.arg);
        ps.push_back(parameter(t.coefficient));
    }
    result = b.mk(get_family_id(), output_kind, args, ps.size(), ps.data());
    return BR_REWRITE1;
}
}
