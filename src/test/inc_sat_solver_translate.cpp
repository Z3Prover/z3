/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    inc_sat_solver_translate.cpp

Abstract:

    A copy of the incremental SAT solver uses the same bits for a bit-vector
    constant in its new assertions as in the clauses that were copied.
    Assertions that are pending when the solver is copied are preprocessed.

--*/

#include "ast/reg_decl_plugins.h"
#include "ast/bv_decl_plugin.h"
#include "ast/ast_translation.h"
#include "model/model.h"
#include "sat/sat_solver/inc_sat_solver.h"
#include "solver/solver.h"
#include "util/util.h"

namespace {
    enum class scope { none, popped, inside };
}

static void tst_translate(scope sc, ast_manager& m, ast_manager& dst) {
    bv_util bv(m), dst_bv(dst);
    params_ref p;
    ref<solver> s = mk_inc_sat_solver(m, p);
    expr_ref x(m.mk_const("x", bv.mk_sort(8)), m), y(m.mk_const("y", bv.mk_sort(8)), m);
    expr_ref three(bv.mk_numeral(3, 8), m);
    expr_ref x_is_3(m.mk_eq(x, three), m), x_lt_y(m.mk_not(bv.mk_ule(y, x)), m);
    s->assert_expr(x_is_3);
    if (sc != scope::none)
        s->push();
    s->assert_expr(x_lt_y);
    ENSURE(s->check_sat(0, nullptr) == l_true);
    if (sc == scope::popped)
        s->pop(1);

    ref<solver> t = s->translate(dst, p);
    ast_translation tr(m, dst);
    expr_ref x2(tr(x.get()), dst), y2(tr(y.get()), dst);
    expr_ref four(dst_bv.mk_numeral(4, 8), dst), five(dst_bv.mk_numeral(5, 8), dst);
    expr_ref y_is_5(dst.mk_eq(y2, five), dst);

    // the model of the copy satisfies the old and the new assertions
    t->push();
    t->assert_expr(y_is_5);
    ENSURE(t->check_sat(0, nullptr) == l_true);
    model_ref mdl;
    t->get_model(mdl);
    ENSURE(mdl);
    ENSURE(mdl->is_true(tr(x_is_3.get())));
    ENSURE(mdl->is_true(y_is_5));
    t->pop(1);

    t->assert_expr(dst.mk_eq(x2, four));
    ENSURE(t->check_sat(0, nullptr) == l_false);

    // the original solver is not changed
    ENSURE(s->check_sat(0, nullptr) == l_true);
}

// x != 3 is not internalized when the solver is copied
static void tst_pending(ast_manager& m, ast_manager& dst) {
    bv_util bv(m), dst_bv(dst);
    params_ref p;
    ref<solver> s = mk_inc_sat_solver(m, p);
    expr_ref x(m.mk_const("x", bv.mk_sort(8)), m);
    expr_ref three(bv.mk_numeral(3, 8), m);
    expr* args[2] = { x, three };
    s->assert_expr(m.mk_distinct(2, args));

    ref<solver> t = s->translate(dst, p);
    ast_translation tr(m, dst);
    expr_ref x2(tr(x.get()), dst), three2(dst_bv.mk_numeral(3, 8), dst);
    ENSURE(t->check_sat(0, nullptr) == l_true);
    t->assert_expr(dst.mk_eq(x2, three2));
    ENSURE(t->check_sat(0, nullptr) == l_false);
}

void tst_inc_sat_solver_translate() {
    {
        ast_manager m, dst;
        reg_decl_plugins(m);
        reg_decl_plugins(dst);
        tst_pending(m, dst);
        tst_pending(m, m);
    }
    for (scope sc : { scope::none, scope::popped, scope::inside }) {
        ast_manager m, dst;
        reg_decl_plugins(m);
        reg_decl_plugins(dst);
        tst_translate(sc, m, dst);
        tst_translate(sc, m, m);
    }
}
