/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    inc_sat_solver_push.cpp

Abstract:

    A push of the incremental SAT solver that fails at its resource limit
    does not create a scope. The next pop removes the scope before it.

--*/

#include "ast/reg_decl_plugins.h"
#include "ast/bv_decl_plugin.h"
#include "sat/sat_solver/inc_sat_solver.h"
#include "solver/solver.h"
#include "util/rlimit.h"
#include "util/util.h"

// x = 1 is asserted in the first scope. The second push stops at the limit.
// Returns false if the limit did not stop the push.
static bool tst_push(unsigned limit, unsigned& num_failed) {
    ast_manager m;
    reg_decl_plugins(m);
    bv_util bv(m);
    params_ref p;
    ref<solver> s = mk_inc_sat_solver(m, p);
    expr_ref x(m.mk_const("x", bv.mk_sort(8)), m);
    expr_ref one(bv.mk_numeral(1, 8), m), two(bv.mk_numeral(2, 8), m);
    s->push();
    s->assert_expr(m.mk_eq(x, one));
    bool failed = false, stopped = false;
    {
        scoped_rlimit _limit(m.limit(), limit);
        try {
            s->push();
        }
        catch (z3_exception&) {
            failed = true;
        }
        stopped = !m.inc();
    }
    ENSURE(s->get_scope_level() == (failed ? 1u : 2u));
    if (failed)
        ++num_failed;
    s->pop(failed ? 1 : 2);
    s->assert_expr(m.mk_eq(x, two));
    ENSURE(s->check_sat(0, nullptr) == l_true);
    return stopped;
}

void tst_inc_sat_solver_push() {
    unsigned limit = 1, num_failed = 0;
    while (tst_push(limit, num_failed))
        ++limit;
    ENSURE(num_failed > 0);
}
