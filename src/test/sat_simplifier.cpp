/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    sat_simplifier.cpp

Abstract:

    Test that a limit that stops the simplifier of the SAT solver does not
    change the answers of later checks.

--*/

#include "sat/sat_solver.h"
#include "util/util.h"

// Every group of five variables a, b, c, d, e has the clauses (a b c d e), (~a c d e) and (~b c d e).
// Subsumption resolution shortens the first one to (c d e). Without c, d and e the clauses are unsat.
// Returns false when the simplifier was not stopped.
static bool check_after_stopped_simplifier(unsigned num_groups, unsigned limit) {
    params_ref p;
    reslimit rlim;
    sat::solver s(p, rlim);
    s.set_incremental(true);
    for (unsigned i = 0; i < 5 * num_groups; ++i)
        s.mk_var(true);
    for (unsigned i = 0; i < num_groups; ++i) {
        sat::literal a(5 * i, false), b(5 * i + 1, false), c(5 * i + 2, false), d(5 * i + 3, false), e(5 * i + 4, false);
        sat::literal c1[5] = { a, b, c, d, e }, c2[4] = { ~a, c, d, e }, c3[4] = { ~b, c, d, e };
        s.mk_clause(5, c1);
        s.mk_clause(4, c2);
        s.mk_clause(4, c3);
    }
    bool stopped = false;
    rlim.push(limit);
    try {
        s.simplify(false);
    }
    catch (z3_exception const&) {
        stopped = true;
    }
    rlim.pop();
    for (unsigned i = 0; i < num_groups; ++i) {
        sat::literal asms[3] = { sat::literal(5 * i + 2, true), sat::literal(5 * i + 3, true), sat::literal(5 * i + 4, true) };
        ENSURE(s.check(3, asms) == l_false);
    }
    return stopped;
}

void tst_sat_simplifier() {
    unsigned limit = 1;
    while (check_after_stopped_simplifier(5, limit))
        ++limit;
    ENSURE(limit > 1);
}
