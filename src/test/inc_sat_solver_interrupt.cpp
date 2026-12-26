/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    inc_sat_solver_interrupt.cpp

Abstract:

    Checks of the incremental SAT solver after a check that stopped at its
    resource limit while it preprocessed new assertions. The bits of the
    bit-vector constants in the earlier assertions are still in use.

--*/

#include "ast/reg_decl_plugins.h"
#include "ast/bv_decl_plugin.h"
#include "model/model.h"
#include "sat/sat_solver/inc_sat_solver.h"
#include "solver/solver.h"
#include "util/rlimit.h"
#include "util/util.h"

static lbool check_limited(solver& s, unsigned limit) {
    scoped_rlimit _limit(s.get_manager().limit(), limit);
    try {
        return s.check_sat(0, nullptr);
    }
    catch (z3_exception&) {
        return l_undef;
    }
}

enum class scope { none, push, pop_after_stop };

// x = 0 is internalized. The check of x = 1 stops at the limit and is repeated without it.
// Returns false if the limit did not stop the check.
static bool tst_unsat(unsigned limit, scope sc) {
    ast_manager m;
    reg_decl_plugins(m);
    bv_util bv(m);
    params_ref p;
    ref<solver> s = mk_inc_sat_solver(m, p);
    expr_ref x(m.mk_const("x", bv.mk_sort(4)), m);
    expr_ref x_is_1(m.mk_eq(x, bv.mk_numeral(1, 4)), m);
    s->assert_expr(m.mk_eq(x, bv.mk_numeral(0, 4)));
    ENSURE(s->check_sat(0, nullptr) == l_true);
    if (sc != scope::none)
        s->push();
    s->assert_expr(x_is_1);
    lbool r = check_limited(*s, limit);
    ENSURE(r != l_true);
    if (sc == scope::pop_after_stop) {
        s->pop(1);
        ENSURE(s->check_sat(0, nullptr) == l_true);
        s->assert_expr(x_is_1);
    }
    lbool r2 = s->check_sat(0, nullptr);
    ENSURE(r2 != l_true);
    ENSURE(limit > 1 || r2 == l_false);
    return r == l_undef;
}

// The stopped check is the first one that uses y, and bits of y may exist when it stops.
// The model of the next check has to define x and y.
static bool tst_model(unsigned limit, unsigned& num_sat) {
    ast_manager m;
    reg_decl_plugins(m);
    bv_util bv(m);
    params_ref p;
    ref<solver> s = mk_inc_sat_solver(m, p);
    expr_ref x(m.mk_const("x", bv.mk_sort(4)), m), y(m.mk_const("y", bv.mk_sort(4)), m);
    expr_ref_vector fmls(m);
    fmls.push_back(bv.mk_ule(bv.mk_numeral(5, 4), x));
    fmls.push_back(m.mk_eq(bv.mk_bv_mul(x, y), bv.mk_numeral(13, 4)));
    fmls.push_back(m.mk_not(bv.mk_ule(y, x)));
    s->assert_expr(fmls.get(0));
    ENSURE(s->check_sat(0, nullptr) == l_true);
    s->push();
    s->assert_expr(fmls.get(1));
    s->assert_expr(fmls.get(2));
    bool stopped = check_limited(*s, limit) == l_undef;
    lbool r = s->check_sat(0, nullptr);
    ENSURE(r != l_false);
    if (r == l_true) {
        ++num_sat;
        model_ref mdl;
        s->get_model(mdl);
        ENSURE(mdl);
        for (expr* f : fmls)
            ENSURE(mdl->is_true(f));
    }
    return stopped;
}

static void tst_pending_formulas(unsigned limit, bool stop_push, unsigned& num_stopped) {
    ast_manager m;
    reg_decl_plugins(m);
    bv_util bv(m);
    params_ref p;
    ref<solver> s = mk_inc_sat_solver(m, p);
    expr_ref x(m.mk_const("x", bv.mk_sort(8)), m);
    expr_ref assumption(m.mk_const("p", m.mk_bool_sort()), m);
    expr* assumptions[] = { assumption };
    s->assert_expr(bv.mk_ult(x, bv.mk_numeral(5, 8)));
    if (stop_push) {
        {
            scoped_rlimit _limit(m.limit(), limit);
            try {
                s->push();
            }
            catch (z3_exception&) {}
            if (m.limit().is_canceled())
                ++num_stopped;
        }
        ENSURE(s->check_sat(1, assumptions) == l_true);
        s->pop(1);
    }
    else {
        scoped_rlimit _limit(m.limit(), limit);
        try {
            if (s->check_sat(1, assumptions) == l_undef)
                ++num_stopped;
        }
        catch (z3_exception&) {
            ++num_stopped;
        }
    }
    ENSURE(s->check_sat(1, assumptions) == l_true);
}

void tst_inc_sat_solver_interrupt() {
    for (scope sc : { scope::none, scope::push, scope::pop_after_stop }) {
        unsigned limit = 1;
        while (tst_unsat(limit, sc))
            ++limit;
        ENSURE(limit > 1);
    }
    unsigned limit = 1, num_sat = 0;
    while (tst_model(limit, num_sat))
        ++limit;
    ENSURE(limit > 1);
    ENSURE(num_sat > 1);
    for (bool stop_push : { false, true }) {
        unsigned num_stopped = 0;
        for (unsigned limit = 1; limit <= 160; ++limit)
            tst_pending_formulas(limit, stop_push, num_stopped);
        ENSURE(num_stopped > 0);
    }
}
