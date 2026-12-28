/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    api_interrupt.cpp

Abstract:

    Z3_interrupt is called while no check is running. The assertion that
    follows must not be ignored by the next check.

--*/

#include "api/z3.h"
#include "util/debug.h"

static void tst_assert_after_interrupt(char const* logic) {
    Z3_config cfg = Z3_mk_config();
    Z3_context ctx = Z3_mk_context(cfg);
    Z3_del_config(cfg);
    Z3_solver s = logic ? Z3_mk_solver_for_logic(ctx, Z3_mk_string_symbol(ctx, logic)) : Z3_mk_solver(ctx);
    Z3_solver_inc_ref(ctx, s);
    Z3_sort int_sort = Z3_mk_int_sort(ctx);
    Z3_ast x = Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, "x"), int_sort);
    Z3_solver_assert(ctx, s, Z3_mk_gt(ctx, x, Z3_mk_int(ctx, 5, int_sort)));
    ENSURE(Z3_solver_check(ctx, s) == Z3_L_TRUE);
    Z3_interrupt(ctx);
    Z3_solver_assert(ctx, s, Z3_mk_lt(ctx, x, Z3_mk_int(ctx, 3, int_sort)));
    ENSURE(Z3_solver_check(ctx, s) == Z3_L_FALSE);
    Z3_solver_dec_ref(ctx, s);
    Z3_del_context(ctx);
}

void tst_api_interrupt() {
    tst_assert_after_interrupt(nullptr);
    tst_assert_after_interrupt("QF_LIA");
}
