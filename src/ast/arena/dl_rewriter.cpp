/*++
Copyright (c) 2026 Microsoft Corporation
--*/
#include "ast/arena/dl_rewriter.h"

namespace arena {
bool dl_rewriter::literal(node_id n, rational& value) const {
    if (!b.is(n, get_family_id(), datalog::OP_DL_CONSTANT)) return false;
    value = b.a.get_decl(n)->get_parameter(0).get_rational(); return true;
}
br_status dl_rewriter::reduce(node_id n, node_id& result) {
    if (!b.is(n, get_family_id(), datalog::OP_DL_LT)) return BR_FAILED;
    if (!b.m.limit().inc()) throw rewriter_exception(Z3_CANCELED_MSG);
    auto x = b.a.arg(n, 0), y = b.a.arg(n, 1);
    rational a, c;
    bool lx = literal(x, a), ly = literal(y, c);
    if (lx && ly) result = b.boolean(a < c);
    else if (b.equal(x, y) || (ly && c.is_zero())) result = b.boolean(false);
    else if (lx && a.is_zero()) {
        result = b.negate(b.mk_basic(OP_EQ, {x, y})); return BR_REWRITE_FULL;
    }
    else return BR_FAILED;
    return BR_DONE;
}
br_status dl_rewriter::reduce_eq(node_id lhs, node_id rhs, node_id& result) {
    if (!b.m.limit().inc()) throw rewriter_exception(Z3_CANCELED_MSG);
    if (b.a.get_sort(lhs) != b.a.get_sort(rhs)) return BR_FAILED;
    rational x, y;
    if (!literal(lhs, x) || !literal(rhs, y)) return BR_FAILED;
    result = b.boolean(x == y); return BR_DONE;
}
}
