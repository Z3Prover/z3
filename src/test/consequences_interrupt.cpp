/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    consequences_interrupt.cpp

Abstract:

    get_consequences stops at its resource limit inside of a scope of the
    user. The scope must not be popped.

--*/

#include "ast/arith_decl_plugin.h"
#include "ast/reg_decl_plugins.h"
#include "smt/smt_solver.h"
#include "solver/solver.h"
#include "util/rlimit.h"

// Returns false if the limit did not stop get_consequences.
static bool tst_stopped_in_scope(unsigned limit) {
    ast_manager m;
    reg_decl_plugins(m);
    arith_util a(m);
    params_ref p;
    ref<solver> s = mk_smt_solver(m, p, symbol::null);
    expr_ref x(m.mk_const(symbol("x"), a.mk_int()), m);
    expr_ref b(m.mk_const(symbol("b"), m.mk_bool_sort()), m);
    expr_ref_vector asms(m), vars(m), conseq(m);
    asms.push_back(m.mk_not(b));
    vars.push_back(x);
    s->push();
    s->assert_expr(a.mk_ge(x, a.mk_int(5)));
    lbool r = l_undef;
    {
        scoped_rlimit _limit(m.limit(), limit);
        try {
            r = s->get_consequences(asms, vars, conseq);
        }
        catch (z3_exception&) {
        }
    }
    s->push();
    s->assert_expr(a.mk_le(x, a.mk_int(3)));
    ENSURE(s->check_sat(0, nullptr) == l_false);
    s->pop(1);
    s->assert_expr(a.mk_le(x, a.mk_int(7)));
    ENSURE(s->check_sat(0, nullptr) == l_true);
    s->pop(1);
    s->assert_expr(a.mk_ge(x, a.mk_int(9)));
    ENSURE(s->check_sat(0, nullptr) == l_true);
    return r == l_undef;
}

void tst_consequences_interrupt() {
    // every limit up to the first one that lets get_consequences complete
    unsigned limit = 1;
    while (tst_stopped_in_scope(limit))
        ++limit;
    ENSURE(limit > 1);
}
