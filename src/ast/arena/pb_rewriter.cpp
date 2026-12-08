/*++
Copyright (c) 2026 Microsoft Corporation
--*/
#include "ast/arena/pb_rewriter.h"

namespace arena {
br_status pb_rewriter::reduce(node_id n, node_id& result) {
    if (b.a.get_kind(n) != AST_APP || b.a.get_decl(n)->get_family_id() != get_family_id()) return BR_FAILED;
    if (!b.m.limit().inc()) throw rewriter_exception(Z3_CANCELED_MSG);
    auto* f = b.a.get_decl(n);
    auto kind = f->get_decl_kind();
    if (kind != OP_AT_MOST_K && kind != OP_AT_LEAST_K && kind != OP_PB_LE && kind != OP_PB_GE && kind != OP_PB_EQ)
        return BR_FAILED;
    bool le = kind == OP_AT_MOST_K || kind == OP_PB_LE;
    bool ge = kind == OP_AT_LEAST_K || kind == OP_PB_GE;
    rational target = u.get_k(f), low(0), high(0);
    vector<node_id> args;
    vector<rational> coeffs;
    bool changed = false;
    for (unsigned i = 0; i < b.a.num_args(n); ++i) {
        if (!b.m.limit().inc()) throw rewriter_exception(Z3_CANCELED_MSG);
        auto arg = b.a.arg(n, i);
        auto coeff = u.get_coeff(f, i);
        if (b.is_true(arg)) { target -= coeff; changed = true; }
        else if (b.is_false(arg) || coeff.is_zero()) changed = true;
        else {
            args.push_back(arg); coeffs.push_back(coeff);
            if (coeff.is_neg()) low += coeff; else high += coeff;
        }
    }
    if ((le && high <= target) || (ge && low >= target) || (!le && !ge && low == high && low == target)) {
        result = b.boolean(true); return BR_DONE;
    }
    if ((le && low > target) || (ge && high < target) || (!le && !ge && (target < low || target > high))) {
        result = b.boolean(false); return BR_DONE;
    }
    if (args.size() == 1) {
        auto c = coeffs[0];
        bool off = le ? rational(0) <= target : ge ? rational(0) >= target : target.is_zero();
        bool on = le ? c <= target : ge ? c >= target : c == target;
        result = off == on ? b.boolean(on) : on ? args[0] : b.negate(args[0]);
        return BR_REWRITE1;
    }
    if (!changed) return BR_FAILED;
    vector<parameter> ps;
    ps.push_back(parameter(target));
    for (auto const& c : coeffs) ps.push_back(parameter(c));
    // Use the weighted form to avoid narrowing adjusted cardinality bounds to unsigned.
    result = b.mk(get_family_id(), le ? OP_PB_LE : ge ? OP_PB_GE : OP_PB_EQ,
                  args, ps.size(), ps.data());
    return BR_REWRITE1;
}
}
