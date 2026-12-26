/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    seq_solver_interrupt.cpp

Abstract:

    A check on string constraints stops at its resource limit inside of a
    scope. After the scope is popped, the arithmetic backend of the sequence
    solver must not keep any of its constraints: the next check would answer
    unsat for satisfiable assertions.

--*/

#include "ast/reg_decl_plugins.h"
#include "ast/seq_decl_plugin.h"
#include "smt/smt_solver.h"
#include "solver/solver.h"
#include "util/rlimit.h"

static lbool check_limited(solver& s, unsigned limit) {
    scoped_rlimit _limit(s.get_manager().limit(), limit);
    try {
        return s.check_sat(0, nullptr);
    }
    catch (z3_exception&) {
        return l_undef;
    }
}

// y ++ "b" = "ab" ++ x is checked under the limit in a scope. Then the scope
// is popped and y = "" is checked without a limit.
// Returns false if the limit did not stop the first check.
static bool tst_pop_after_stop(ast_manager& m, unsigned limit) {
    seq_util u(m);
    params_ref p;
    ref<solver> s = mk_smt_solver(m, p, symbol::null);
    sort* str = u.str.mk_string_sort();
    expr_ref x(m.mk_const(symbol("x"), str), m);
    expr_ref y(m.mk_const(symbol("y"), str), m);
    expr_ref b(u.str.mk_string(zstring("b")), m);
    expr_ref ab(u.str.mk_string(zstring("ab")), m);
    expr_ref empty(u.str.mk_string(zstring("")), m);
    s->push();
    expr_ref ab_x(u.str.mk_concat(ab, x), m);
    expr_ref y_b(u.str.mk_concat(y, b), m);
    s->assert_expr(m.mk_eq(y_b, ab_x));
    lbool r = check_limited(*s, limit);
    ENSURE(r != l_false);
    s->pop(1);
    s->assert_expr(m.mk_eq(y, empty));
    ENSURE(s->check_sat(0, nullptr) == l_true);
    return r == l_undef;
}

void tst_seq_solver_interrupt() {
    ast_manager m;
    reg_decl_plugins(m);
    // every limit up to the first one that lets the first check complete
    unsigned limit = 1;
    while (tst_pop_after_stop(m, limit))
        ++limit;
    ENSURE(limit > 1);
}
