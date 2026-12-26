/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    nlqsat.cpp

Abstract:

    A tactic can be run several times. A run of nlqsat must not see the clauses and atoms of the run before it,
    also when that run was stopped by a resource limit. The logic NRA uses nlqsat for quantified problems.

--*/
#include "api/z3.h"
#include "util/debug.h"
#include <iostream>
#include <string>

static std::string eval(std::string const& commands) {
    Z3_config cfg = Z3_mk_config();
    Z3_context ctx = Z3_mk_context(cfg);
    Z3_del_config(cfg);
    std::string result = Z3_eval_smtlib2_string(ctx, commands.c_str());
    Z3_del_context(ctx);
    return result;
}

// A check that stops at a resource limit, then a check without a limit, which has to answer sat.
static void check_limits(std::string const& problem) {
    unsigned stopped = 0;
    for (unsigned limit = 1; limit < 100000; ++limit) {
        std::string result = eval(problem + "(set-option :rlimit " + std::to_string(limit) + ")(check-sat)"
                                  "(set-option :rlimit 0)(check-sat)");
        if (result == "sat\nsat\n")
            break;
        if (result != "unknown\nsat\n")
            std::cout << "rlimit " << limit << ": " << result;
        ENSURE(result == "unknown\nsat\n");
        ++stopped;
    }
    // limit 1 stops the first check in any build
    ENSURE(stopped > 0);
}

void tst_nlqsat() {
    std::string bool_problem =
        "(set-logic NRA)(declare-const q Bool)(declare-const r Bool)"
        "(assert (forall ((p Bool)) (or (and p q) (and (not p) r))))";
    std::string real_problem =
        "(set-logic NRA)(declare-const x Real)"
        "(assert (forall ((y Real)) (>= (+ (* y y) x) 0.0)))";
    ENSURE(eval(real_problem + "(check-sat)(check-sat)(check-sat)") == "sat\nsat\nsat\n");
    check_limits(bool_problem);
    check_limits(real_problem);
}
