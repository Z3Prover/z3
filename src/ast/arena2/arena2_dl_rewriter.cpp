/*++
Copyright (c) 2026 Microsoft Corporation
--*/
#include "ast/arena2/arena2_dl_rewriter.h"

namespace arena2 {
bool dl_rewriter::literal(node_id n, rational& value) const {
    if (!b.is(n, get_family_id(), datalog::OP_DL_CONSTANT)) return false;
    value = b.a.get_decl(n)->get_parameter(0).get_rational(); return true;
}
std::pair<br_status, symbol> dl_rewriter::reduce(node_id n, node_id& result) {
    if (!b.is(n, get_family_id(), datalog::OP_DL_LT)) return {BR_FAILED, symbol::null};
    if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
    auto x = b.a.arg(n, 0), y = b.a.arg(n, 1);
    rational a, c;
    bool lx = literal(x, a), ly = literal(y, c);
    if (lx && ly) result = b.boolean(a < c);
    else if (b.equal(x, y) || (ly && c.is_zero())) result = b.boolean(false);
    else if (lx && a.is_zero()) {
        result = b.negate(b.mk_basic(OP_EQ, {x, y})); return {BR_REWRITE_FULL, symbol::null};
    }
    else return {BR_FAILED, symbol::null};
    return {BR_DONE, symbol::null};
}
std::pair<br_status, symbol> dl_rewriter::reduce_eq(node_id lhs, node_id rhs, node_id& result) {
    if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
    if (b.a.get_sort(lhs) != b.a.get_sort(rhs)) return {BR_FAILED, symbol::null};
    rational x, y;
    if (!literal(lhs, x) || !literal(rhs, y)) return {BR_FAILED, symbol::null};
    result = b.boolean(x == y); return {BR_DONE, symbol::null};
}
}
