/*++
Copyright (c) 2026 Microsoft Corporation
--*/
#include "ast/arena2/arena2_finite_set_rewriter.h"
#include "ast/array_decl_plugin.h"

namespace arena2 {
node_id finite_set_rewriter::empty(sort* s) {
    parameter p(s); return b.mk(get_family_id(), OP_FINITE_SET_EMPTY, {}, 1, &p);
}
std::pair<br_status, symbol> finite_set_rewriter::reduce(node_id n, node_id& result) {
    if (b.a.get_kind(n) != AST_APP || b.a.get_decl(n)->get_family_id() != get_family_id()) return {BR_FAILED, symbol::null};
    if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
    auto args = b.args_view(n);
    auto k = b.a.get_decl(n)->get_decl_kind();
    switch (k) {
    case OP_FINITE_SET_UNION:
    case OP_FINITE_SET_INTERSECT: {
        bool un = k == OP_FINITE_SET_UNION;
        if (b.equal(args[0], args[1])) { result = args[0]; return {BR_DONE, symbol::null}; }
        for (unsigned i = 0; i < 2; ++i) {
            if (is(args[i], OP_FINITE_SET_EMPTY)) { result = args[un ? 1 - i : i]; return {BR_DONE, symbol::null}; }
            if (is(args[i], un ? OP_FINITE_SET_INTERSECT : OP_FINITE_SET_UNION)) {
                auto nested = b.args_view(args[i]);
                if (b.equal(args[1-i], nested[0]) || b.equal(args[1-i], nested[1])) {
                    result = args[1-i]; return {BR_DONE, symbol::null};
                }
            }
        }
        return {BR_FAILED, symbol::null};
    }
    case OP_FINITE_SET_DIFFERENCE:
        if (b.equal(args[0], args[1])) result = empty(b.a.get_sort(n));
        else if (is(args[0], OP_FINITE_SET_EMPTY) || is(args[1], OP_FINITE_SET_EMPTY)) result = args[0];
        else return {BR_FAILED, symbol::null};
        return {BR_DONE, symbol::null};
    case OP_FINITE_SET_SUBSET:
        if (b.equal(args[0], args[1]) || is(args[0], OP_FINITE_SET_EMPTY)) { result = b.boolean(true); return {BR_DONE, symbol::null}; }
        if (is(args[1], OP_FINITE_SET_EMPTY)) result = b.mk_basic(OP_EQ, args);
        else result = b.mk_basic(OP_EQ, {mk(OP_FINITE_SET_INTERSECT, args), args[0]});
        return {BR_REWRITE_FULL, symbol::null};
    case OP_FINITE_SET_IN: {
        auto elem = args[0], set = args[1];
        if (is(set, OP_FINITE_SET_EMPTY)) { result = b.boolean(false); return {BR_DONE, symbol::null}; }
        if (is(set, OP_FINITE_SET_SINGLETON)) {
            result = b.mk_basic(OP_EQ, {elem, b.a.arg(set, 0)}); return {BR_REWRITE1, symbol::null};
        }
        if (is(set, OP_FINITE_SET_UNION) || is(set, OP_FINITE_SET_INTERSECT) || is(set, OP_FINITE_SET_DIFFERENCE)) {
            auto left = mk(OP_FINITE_SET_IN, {elem, b.a.arg(set, 0)});
            auto right = mk(OP_FINITE_SET_IN, {elem, b.a.arg(set, 1)});
            if (is(set, OP_FINITE_SET_DIFFERENCE)) right = b.negate(right);
            result = b.mk_basic(is(set, OP_FINITE_SET_UNION) ? OP_OR : OP_AND, {left, right});
            return {BR_REWRITE_FULL, symbol::null};
        }
        if (is(set, OP_FINITE_SET_RANGE)) {
            auto lo = b.mk_arith(OP_LE, {b.a.arg(set, 0), elem});
            auto hi = b.mk_arith(OP_LE, {elem, b.a.arg(set, 1)});
            result = b.mk_basic(OP_AND, {lo, hi}); return {BR_REWRITE_FULL, symbol::null};
        }
        return {BR_FAILED, symbol::null};
    }
    case OP_FINITE_SET_SIZE:
        if (is(args[0], OP_FINITE_SET_EMPTY) || is(args[0], OP_FINITE_SET_SINGLETON)) {
            result = b.number(rational(is(args[0], OP_FINITE_SET_SINGLETON) ? 1 : 0), b.arith.mk_int()); return {BR_DONE, symbol::null};
        }
        if (is(args[0], OP_FINITE_SET_RANGE)) {
            auto range = b.args_view(args[0]);
            auto size = b.mk_arith(OP_ADD, {b.mk_arith(OP_SUB, {range[1], range[0]}), b.number(rational(1), b.arith.mk_int())});
            result = b.mk_basic(OP_ITE, {b.mk_arith(OP_LE, range), size, b.number(rational(0), b.arith.mk_int())});
            return {BR_REWRITE_FULL, symbol::null};
        }
        return {BR_FAILED, symbol::null};
    case OP_FINITE_SET_MAP:
    case OP_FINITE_SET_FILTER: {
        auto set = args[1];
        if (is(set, OP_FINITE_SET_EMPTY)) { result = empty(b.a.get_sort(n)); return {BR_DONE, symbol::null}; }
        if (!is(set, OP_FINITE_SET_SINGLETON)) return {BR_FAILED, symbol::null};
        array_util arrays(b.m);
        auto value = b.mk(arrays.get_family_id(), OP_SELECT, {args[0], b.a.arg(set, 0)});
        result = k == OP_FINITE_SET_MAP ? mk(OP_FINITE_SET_SINGLETON, {value}) :
            b.mk_basic(OP_ITE, {value, set, empty(b.a.get_sort(n))});
        return {BR_REWRITE_FULL, symbol::null};
    }
    default: return {BR_FAILED, symbol::null};
    }
}
std::pair<br_status, symbol> finite_set_rewriter::reduce_eq(node_id lhs, node_id rhs, node_id& result) {
    if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
    if (b.a.get_sort(lhs) != b.a.get_sort(rhs)) return {BR_FAILED, symbol::null};
    if (is(lhs, OP_FINITE_SET_SINGLETON) && is(rhs, OP_FINITE_SET_SINGLETON)) {
        result = b.mk_basic(OP_EQ, {b.a.arg(lhs, 0), b.a.arg(rhs, 0)}); return {BR_REWRITE1, symbol::null};
    }
    if ((is(lhs, OP_FINITE_SET_EMPTY) && is(rhs, OP_FINITE_SET_SINGLETON)) ||
        (is(rhs, OP_FINITE_SET_EMPTY) && is(lhs, OP_FINITE_SET_SINGLETON))) {
        result = b.boolean(false); return {BR_DONE, symbol::null};
    }
    if (is(lhs, OP_FINITE_SET_EMPTY) && is(rhs, OP_FINITE_SET_EMPTY)) { result = b.boolean(true); return {BR_DONE, symbol::null}; }
    return {BR_FAILED, symbol::null};
}
}
