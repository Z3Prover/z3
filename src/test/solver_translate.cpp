/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    solver_translate.cpp

Abstract:

    A solver is copied after a check that stopped at its resource limit.
    The model of the copy has to satisfy the assertions of the solver.

--*/

#include "api/z3.h"
#include "util/debug.h"

// x = y + 1, y * y = 49. Returns false if the limit did not stop the check.
static bool tst_copy_after_unknown(unsigned limit) {
    Z3_config cfg = Z3_mk_config();
    Z3_context src = Z3_mk_context(cfg), dst = Z3_mk_context(cfg);
    Z3_del_config(cfg);
    Z3_sort int_sort = Z3_mk_int_sort(src);
    Z3_ast x = Z3_mk_const(src, Z3_mk_string_symbol(src, "x"), int_sort);
    Z3_ast y = Z3_mk_const(src, Z3_mk_string_symbol(src, "y"), int_sort);
    Z3_ast y1[2] = { y, Z3_mk_int(src, 1, int_sort) }, yy[2] = { y, y };
    Z3_ast eqs[2] = { Z3_mk_eq(src, x, Z3_mk_add(src, 2, y1)),
                      Z3_mk_eq(src, Z3_mk_mul(src, 2, yy), Z3_mk_int(src, 49, int_sort)) };
    Z3_ast both = Z3_mk_and(src, 2, eqs);
    Z3_solver s = Z3_mk_solver(src);
    Z3_solver_inc_ref(src, s);
    Z3_solver_assert(src, s, eqs[0]);
    Z3_solver_assert(src, s, eqs[1]);

    Z3_params p = Z3_mk_params(src);
    Z3_params_inc_ref(src, p);
    Z3_params_set_uint(src, p, Z3_mk_string_symbol(src, "rlimit"), limit);
    Z3_solver_set_params(src, s, p);
    bool stopped = Z3_solver_check(src, s) == Z3_L_UNDEF;
    Z3_params_dec_ref(src, p);

    Z3_solver t = Z3_solver_translate(src, s, dst);
    Z3_solver_inc_ref(dst, t);
    p = Z3_mk_params(dst);
    Z3_params_inc_ref(dst, p);
    Z3_params_set_uint(dst, p, Z3_mk_string_symbol(dst, "rlimit"), 0);
    Z3_solver_set_params(dst, t, p);
    Z3_params_dec_ref(dst, p);
    ENSURE(Z3_solver_check(dst, t) == Z3_L_TRUE);
    Z3_model m = Z3_solver_get_model(dst, t);
    Z3_model_inc_ref(dst, m);
    Z3_ast value = nullptr;
    ENSURE(Z3_model_eval(dst, m, Z3_translate(src, both, dst), true, &value));
    ENSURE(Z3_get_bool_value(dst, value) == Z3_L_TRUE);
    Z3_model_dec_ref(dst, m);
    Z3_solver_dec_ref(dst, t);
    Z3_solver_dec_ref(src, s);
    Z3_del_context(dst);
    Z3_del_context(src);
    return stopped;
}

void tst_solver_translate() {
    ENSURE(tst_copy_after_unknown(100));
    ENSURE(tst_copy_after_unknown(200));
}
