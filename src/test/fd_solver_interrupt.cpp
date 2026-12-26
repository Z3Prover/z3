/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    fd_solver_interrupt.cpp

Abstract:

    A check of the finite domain solver stops at its resource limit while
    cardinality constraints are preprocessed. The next check has to take
    all assertions into account.

--*/

#include "ast/pb_decl_plugin.h"
#include "ast/reg_decl_plugins.h"
#include "solver/solver.h"
#include "tactic/fd_solver/fd_solver.h"
#include "util/rlimit.h"

// At most one of a, b, c is true, a | b and c are true: unsatisfiable.
// Returns false if the limit stopped the first check.
static bool tst_limit(unsigned limit) {
    ast_manager m;
    reg_decl_plugins(m);
    pb_util pb(m);
    params_ref p;
    ref<solver> s = mk_fd_solver(m, p);
    expr_ref a(m.mk_const("a", m.mk_bool_sort()), m);
    expr_ref b(m.mk_const("b", m.mk_bool_sort()), m);
    expr_ref c(m.mk_const("c", m.mk_bool_sort()), m);
    expr* args[3] = { a, b, c };
    s->assert_expr(pb.mk_at_most_k(3, args, 1));
    s->assert_expr(m.mk_or(a, b));
    s->assert_expr(c);
    lbool r = l_undef;
    {
        scoped_rlimit _limit(m.limit(), limit);
        try {
            r = s->check_sat(0, nullptr);
        }
        catch (z3_exception&) {
            // the check stopped at the limit
        }
    }
    ENSURE(r != l_true);
    ENSURE(s->check_sat(0, nullptr) == l_false);
    return r == l_false;
}

void tst_fd_solver_interrupt() {
    unsigned limit = 1;
    while (!tst_limit(limit))
        ++limit;
    ENSURE(limit > 1);
}
