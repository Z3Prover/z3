/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    seq_eq_interrupt.cpp

Abstract:

    A check on string constraints stops at its resource limit after the
    sequence solver has refuted a part of a word equation. The equation must
    not be left behind without that part: the next check in the same scope
    would answer sat for unsatisfiable assertions.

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

// "a" is a prefix of x and x is a suffix of "b". This is checked under the
// limit in a scope and then again in the same scope without a limit.
// Returns false if the limit did not stop the first check.
static bool tst_repeated_check(unsigned limit) {
    ast_manager m;
    reg_decl_plugins(m);
    seq_util u(m);
    params_ref p;
    ref<solver> s = mk_smt_solver(m, p, symbol::null);
    expr_ref x(m.mk_const(symbol("x"), u.str.mk_string_sort()), m);
    expr_ref a(u.str.mk_string(zstring("a")), m);
    expr_ref b(u.str.mk_string(zstring("b")), m);
    s->push();
    s->assert_expr(u.str.mk_prefix(a, x));
    s->assert_expr(u.str.mk_suffix(x, b));
    lbool r = check_limited(*s, limit);
    ENSURE(r != l_true);
    ENSURE(s->check_sat(0, nullptr) == l_false);
    return r == l_undef;
}

void tst_seq_eq_interrupt() {
    // every limit up to the first one that lets the first check complete
    unsigned limit = 1;
    while (tst_repeated_check(limit))
        ++limit;
    ENSURE(limit > 1);
}
