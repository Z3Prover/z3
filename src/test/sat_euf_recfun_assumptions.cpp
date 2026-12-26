/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    sat_euf_recfun_assumptions.cpp

Abstract:

    With sat.euf and sat.smt the recfun solver is created when the first recursive function is
    internalized. That can be during the search: in an instance of a quantifier, or of the body
    of a lambda. The solver then adds its round limit to the assumptions when they are next
    re-initialized. A conflict with the round limit has to start the next round, as it does
    when the recursive function is internalized before the search. It ended the check instead:
    with unsat when the caller has no assumptions, and with a core that is not made of the
    caller's assumptions otherwise, see issue #12123. The arithmetic solver has assumptions
    of its own for integer power terms, and was affected in the same way.

--*/
#include "api/z3.h"
#include "util/debug.h"
#include <iostream>
#include <string>

namespace {

    // sat.euf, sat.smt, sat.burst_search and rlimit are parameters of the process: the core is selected by
    // setting one of the first two, and a script that sets one of the others with set-option sets it for the
    // tests that run later. The value of a parameter is restored on scope exit.
    struct scoped_param {
        char const* m_id;
        std::string m_value;
        bool        m_found;
        scoped_param(char const* id): m_id(id) {
            Z3_string value = nullptr;
            m_found = Z3_global_param_get(id, &value) && value;
            if (m_found)
                m_value = value;
        }
        ~scoped_param() {
            if (m_found)
                Z3_global_param_set(m_id, m_value.c_str());
        }
    };

    std::string eval(char const* core, std::string const& script) {
        scoped_param _core(core), _rlimit("rlimit"), _burst("sat.burst_search");
        Z3_global_param_set(core, "true");
        // The rounds of the recfun solver need not end, and which path a script takes depends on the random
        // seed. A check that does not end is stopped by the limit; the other checks use less than a tenth of it.
        Z3_global_param_set("rlimit", "500000");
        Z3_config cfg = Z3_mk_config();
        Z3_context ctx = Z3_mk_context(cfg);
        Z3_del_config(cfg);
        Z3_set_error_handler(ctx, nullptr);
        std::string response = Z3_eval_smtlib2_string(ctx, script.c_str());
        Z3_del_context(ctx);
        return response;
    }

    void check(char const* core, std::string const& script, char const* expected, char const* alternative = nullptr) {
        std::string response = eval(core, script);
        bool ok = response == expected || (alternative && response == alternative);
        if (!ok)
            std::cerr << core << "\n" << script << "\nproduced: " << response << "expected: " << expected;
        ENSURE(ok);
    }

    std::string cores = "(set-option :produce-unsat-cores true)";
    std::string noburst = "(set-option :sat.burst_search 0)";

    // cnt occurs only in the body of a lambda. The equality of the two lambdas is handled as a quantifier.
    std::string cnt =
        "(declare-const p Bool)(declare-const f (Array Int Int))(declare-const d Int)"
        "(define-fun-rec cnt ((n Int)) Int (ite (<= n 0) 0 (+ 1 (cnt (- n 1)))))";
    std::string guarded(char const* hi) {
        return std::string("(assert (=> p (= (lambda ((n Int)) (ite (and (<= 0 n) (<= n ") + hi + ")) (select f n) d))"
            " (lambda ((n Int)) (ite (and (<= 0 n) (<= n " + hi + ")) (cnt n) d)))))";
    }

    // two has two recursive cases: two(1) = 2, two(2) = 3, two(3) = 5.
    std::string two =
        "(define-fun-rec two ((n Int)) Int"
        " (ite (<= n 0) 0 (ite (= (mod n 2) 0) (+ 1 (two (- n 1))) (+ 2 (two (- n 1))))))";

    // The recursive function fun occurs only in the body of a quantifier: g(x) = val for an x in 1..3.
    std::string quant(char const* fun, char const* val) {
        return std::string("(declare-fun g (Int) Int)(declare-const x Int)"
            "(assert (forall ((n Int)) (=> (and (<= 0 n) (<= n 3)) (= (g n) (") + fun + " n)))))"
            "(assert (and (<= 1 x) (<= x 3) (= (g x) " + val + ")))";
    }

    // two occurs only in the body of a lambda that the array a equals after a decision.
    std::string lam = two +
        "(declare-sort U 0)(declare-fun k (U) Int)(declare-const u U)(declare-const a (Array U Int))"
        "(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)"
        "(assert (=> p (= a (lambda ((v U)) (two (k v))))))(assert (=> q (= a (lambda ((v U)) (two (k v))))))"
        "(assert (or p q))";

    void check_core(char const* core) {
        // The round limit was the core of check-sat-assuming.
        check(core, cnt + guarded("2") + "(check-sat-assuming (p))(eval (select f 2))", "sat\n2\n");
        check(core, cnt + guarded("4") + "(check-sat-assuming (p))(eval (select f 4))", "sat\n4\n");
        check(core, cnt + guarded("2") + "(check-sat-assuming (p))(check-sat-assuming ((not p)))(check-sat-assuming (p))",
              "sat\nsat\nsat\n");
        // Without the burst search check() calls search() once: the next round has to start within that call.
        check(core, noburst + cnt + guarded("2") + "(check-sat-assuming (p))(eval (select f 2))", "sat\n2\n");
        // Cores that are made of the assumptions are reported as before.
        check(core, cores + cnt + guarded("2") + "(assert (=> p (= (select f 2) 5)))(check-sat-assuming (p))(get-unsat-core)",
              "unsat\n(p)\n");
        check(core, cores + cnt + guarded("2") + "(declare-const q Bool)(declare-const r Bool)(declare-const y Int)"
              "(assert (=> q (= (select f 2) 5)))(assert (=> r (> y 0)))"
              "(check-sat-assuming (p q r))(get-unsat-core)(check-sat-assuming (p r))(eval (select f 2))(check-sat-assuming (q r))",
              "unsat\n(q p)\nsat\n2\nsat\n", "unsat\n(p q)\nsat\n2\nsat\n");
        check(core, cores + cnt + guarded("2") + "(push)(check-sat-assuming (p))(eval (select f 2))(pop)"
              "(push)(assert (=> p (= (select f 2) 5)))(check-sat-assuming (p))(get-unsat-core)(pop)"
              "(check-sat-assuming (p))(eval (select f 1))",
              "sat\n2\nunsat\n(p)\nsat\n1\n");
        // Without assumptions the answer was unsat also when x = 3 is a solution. Without a solution it stays unsat.
        check(core, "(define-fun-rec cnt ((n Int)) Int (ite (<= n 0) 0 (+ 1 (cnt (- n 1)))))" + quant("cnt", "3") +
              "(check-sat)(eval x)", "sat\n3\n");
        check(core, "(define-fun-rec cnt ((n Int)) Int (ite (<= n 0) 0 (+ 1 (cnt (- n 1)))))" + quant("cnt", "5") +
              "(check-sat)", "unsat\n");
        check(core, two + quant("two", "5") + "(check-sat)(eval x)", "sat\n3\n");
        check(core, two + quant("two", "4") + "(check-sat)", "unsat\n");
        check(core, noburst + two + quant("two", "5") + "(check-sat)(eval x)", "sat\n3\n");
        // The arithmetic solver starts to track assumptions when the first integer power term is internalized: 2^2 = 4.
        check(core, "(declare-fun g (Int) Int)(declare-const x Int)"
              "(assert (forall ((n Int)) (=> (and (<= 0 n) (<= n 2)) (= (g n) (^ 2 n)))))"
              "(assert (and (<= 1 x) (<= x 2) (= (g x) 4)))(check-sat)(eval x)", "sat\n2\n");
        // With sat.euf and unsat cores enabled the check runs the sat tactic, which looked up the round limit
        // among its assumptions.
        check(core, cores + two + quant("two", "5") + "(check-sat)(eval x)", "sat\n3\n");
        check(core, cores + two + quant("two", "4") + "(check-sat)", "unsat\n");
        // two(2) = 3: unsat, and r is not needed for it. The core was made of assumptions of the recfun solver.
        // With some random seeds this check does not end: model-based quantifier instantiation repeats one
        // instance of the lambda. unknown is acceptable.
        check(core, lam + "(assert (and (<= 2 (k u)) (<= (k u) 2) (= (select a u) 77)))(check-sat-assuming (r))",
              "unsat\n", "unknown\n");
        // two(1) = 2: satisfiable. The array solver is incomplete for the lambda: unknown is acceptable, unsat is not.
        check(core, lam + "(assert (and (<= 1 (k u)) (<= (k u) 1) (>= (select a u) 1)))(check-sat)", "unknown\n", "sat\n");
        // The input of the issue. With sat.euf the rounds do not reach a model within the limit, with sat.smt
        // the answer is sat. The answer is not a conflict of the assumptions.
        check(core, "(set-option :rlimit 200000)(declare-const p Bool)(declare-datatype Lst ((nil) (cons (hd Int) (tl Lst))))"
              "(declare-const f (Array Lst Int))(declare-const d Int)"
              "(define-fun-rec len ((l Lst)) Int (ite (is-nil l) 0 (+ 1 (len (tl l)))))"
              "(define-fun canonL ((g (Array Lst Int))) (Array Lst Int) (lambda ((l Lst)) (ite (is-cons l) (select g l) d)))"
              "(assert (=> p (= (canonL f) (lambda ((l Lst)) (ite (is-cons l) (+ (hd l) (len l)) d)))))"
              "(check-sat-assuming (p))", "unknown\n", "sat\n");
    }
}

void tst_sat_euf_recfun_assumptions() {
    check_core("sat.euf");
    check_core("sat.smt");
}
