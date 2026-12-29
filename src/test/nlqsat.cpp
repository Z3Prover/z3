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

// A check that stops at a resource limit, then a check with a high limit, which has to answer sat.
static void check_limits(std::string const& problem) {
    unsigned stopped = 0;
    for (unsigned limit = 1; limit < 100000; ++limit) {
        std::string result = eval(problem + "(set-option :rlimit " + std::to_string(limit) + ")(check-sat)"
                                  "(set-option :rlimit 1000000)(check-sat)");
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

// The parameters of a solver also hold for its later checks.
static void check_params(std::string const& problem) {
    Z3_config cfg = Z3_mk_config();
    Z3_context ctx = Z3_mk_context(cfg);
    Z3_del_config(cfg);
    Z3_solver s = Z3_mk_solver(ctx);
    Z3_solver_inc_ref(ctx, s);
    Z3_solver_from_string(ctx, s, problem.c_str());
    Z3_params p = Z3_mk_params(ctx);
    Z3_params_inc_ref(ctx, p);
    Z3_params_set_uint(ctx, p, Z3_mk_string_symbol(ctx, "rlimit"), 1);
    Z3_solver_set_params(ctx, s, p);
    for (unsigned i = 0; i < 5; ++i)
        ENSURE(Z3_solver_check(ctx, s) == Z3_L_UNDEF);
    Z3_params_dec_ref(ctx, p);
    Z3_solver_dec_ref(ctx, s);
    Z3_del_context(ctx);
}

// The goals of a check are run one by one. The statistics have the sum over the goals, not one entry for each.
static void check_statistics() {
    Z3_config cfg = Z3_mk_config();
    Z3_context ctx = Z3_mk_context(cfg);
    Z3_del_config(cfg);
    Z3_tactic split = Z3_mk_tactic(ctx, "split-clause");
    Z3_tactic_inc_ref(ctx, split);
    Z3_tactic nlqsat = Z3_mk_tactic(ctx, "nlqsat");
    Z3_tactic_inc_ref(ctx, nlqsat);
    Z3_tactic t = Z3_tactic_and_then(ctx, split, nlqsat);
    Z3_tactic_inc_ref(ctx, t);
    Z3_solver s = Z3_mk_solver_from_tactic(ctx, t);
    Z3_solver_inc_ref(ctx, s);
    Z3_solver_from_string(ctx, s,
        "(declare-const x Real)"
        "(assert (< x 0.0))"
        // the first goal is unsat, the second one is sat
        "(assert (or (forall ((y Real)) (>= (+ (* y y) x) 0.0)) (forall ((y Real)) (>= (+ (* y y) (* (- 1.0) x)) 0.0))))");
    ENSURE(Z3_solver_check(ctx, s) == Z3_L_TRUE);
    Z3_stats st = Z3_solver_get_statistics(ctx, s);
    Z3_stats_inc_ref(ctx, st);
    unsigned entries = 0;
    for (unsigned i = 0; i < Z3_stats_size(ctx, st); ++i)
        if (std::string(Z3_stats_get_key(ctx, st, i)) == "qsat num rounds")
            ++entries;
    ENSURE(entries == 1);
    Z3_stats_dec_ref(ctx, st);
    Z3_solver_dec_ref(ctx, s);
    Z3_tactic_dec_ref(ctx, t);
    Z3_tactic_dec_ref(ctx, nlqsat);
    Z3_tactic_dec_ref(ctx, split);
    Z3_del_context(ctx);
}

void tst_nlqsat() {
    std::string bool_problem =
        "(set-logic NRA)(declare-const q Bool)(declare-const r Bool)"
        "(assert (forall ((p Bool)) (or (and p q) (and (not p) r))))";
    std::string real_problem =
        "(set-logic NRA)(declare-const x Real)"
        "(assert (forall ((y Real)) (>= (+ (* y y) x) 0.0)))";
    ENSURE(eval(real_problem + "(check-sat)(check-sat)(check-sat)") == "sat\nsat\nsat\n");
    // atoms that are always true or always false; the limit ends a run that repeats itself
    std::string identity =
        "(set-logic NRA)(declare-const x Real)(declare-const y Real)(set-option :rlimit 1000000)"
        "(assert (forall ((z Real)) (= (* (+ x z) (- x z)) (- (* x x) (* z z)))))";
    ENSURE(eval(identity + "(check-sat)(check-sat)") == "sat\nsat\n");
    std::string no_identity =
        "(set-logic NRA)(declare-const x Real)(set-option :rlimit 1000000)"
        "(assert (exists ((z Real)) (and (> (* z z) x) (not (= (* (+ x z) (- x z)) (- (* x x) (* z z)))))))";
    ENSURE(eval(no_identity + "(check-sat)(check-sat)") == "unsat\nunsat\n");
    check_params("(declare-const x Real)(assert (forall ((y Real)) (>= (+ (* y y) x) 0.0)))");
    // a parameter that a strategy sets
    ENSURE(eval("(declare-const x Real)(declare-fun f (Real) Real)(declare-const a Bool)(declare-const b Bool)"
                "(assert (forall ((y Real)) (>= (+ (* y y) (f x)) 0.0)))"
                "(assert (or a b))(assert (or a (not b)))(assert (or (not a) b))(assert (or (not a) (not b)))"
                "(check-sat-using (using-params (or-else nlqsat smt) :max_conflicts 0))") == "unknown\n");
    check_statistics();
    check_limits(bool_problem);
    check_limits(real_problem);
}
