/*++
Copyright (c) 2026 Microsoft Corporation
--*/
#include "ast/arena2/arena2_char_rewriter.h"

namespace arena2 {

bool char_rewriter::value(node_id n, unsigned& c) const {
    if (!b.is(n, fid, OP_CHAR_CONST)) return false;
    c = b.a.get_decl(n)->get_parameter(0).get_int();
    return true;
}

std::pair<br_status, symbol> char_rewriter::reduce(node_id n, node_id& result) {
    if (b.a.get_kind(n) != AST_APP || b.a.get_decl(n)->get_family_id() != fid) return {BR_FAILED, symbol::null};
    auto args = b.args_view(n);
    unsigned x = 0, y = 0;
    rational r;
    switch (b.a.get_decl(n)->get_decl_kind()) {
    case OP_CHAR_LE: {
        bool vx = value(args[0], x), vy = value(args[1], y);
        if (b.equal(args[0], args[1]) || (vx && x == 0) || (vy && y == char_decl_plugin::max_char()))
            result = b.boolean(true);
        else if (vx && vy) result = b.boolean(x <= y);
        else return {BR_FAILED, symbol::null};
        break;
    }
    case OP_CHAR_TO_INT:
        if (!value(args[0], x)) return {BR_FAILED, symbol::null};
        result = b.number(rational(x), b.arith.mk_int());
        break;
    case OP_CHAR_TO_BV:
        if (!value(args[0], x)) return {BR_FAILED, symbol::null};
        result = b.bv_number(rational(x), char_decl_plugin::num_bits());
        break;
    case OP_CHAR_FROM_BV:
        if (b.is(args[0], fid, OP_CHAR_TO_BV)) {
            result = b.a.arg(args[0], 0);
            break;
        }
        if (!b.bv_numeral(args[0], r) || !r.is_unsigned() || r > rational(char_decl_plugin::max_char()))
            return {BR_FAILED, symbol::null};
        {
            parameter p(r.get_unsigned());
            result = b.mk(fid, OP_CHAR_CONST, {}, 1, &p);
        }
        break;
    case OP_CHAR_IS_DIGIT:
        if (!value(args[0], x)) return {BR_FAILED, symbol::null};
        result = b.boolean('0' <= x && x <= '9');
        break;
    default: return {BR_FAILED, symbol::null};
    }
    return {BR_DONE, symbol::null};
}

std::pair<br_status, symbol> char_rewriter::reduce_eq(node_id lhs, node_id rhs, node_id& result) {
    unsigned x, y;
    if (!value(lhs, x) || !value(rhs, y)) return {BR_FAILED, symbol::null};
    result = b.boolean(x == y);
    return {BR_DONE, symbol::null};
}

}
