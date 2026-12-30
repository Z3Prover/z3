/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    macro_finder_option.cpp

Abstract:

    The setup of AUFLIRA, AUFNIRA and UFLRA turns the macro finder on. An option that is set
    afterwards updates the parameters of the solver. It keeps the macro finder, unless the
    value of smt.macro_finder changes: the definition of a macro is not among the formulas
    any more, and the macro has to be expanded in later formulas.

--*/
#include "api/z3.h"
#include "util/debug.h"
#include <iostream>
#include <string>
#include <vector>

namespace {

    // set-option changes these global parameters for the process.
    void check(std::string const& script, char const* expected) {
        std::vector<std::pair<char const*, std::string>> old_values;
        for (auto [id, value] : { std::pair("smt.macro_finder", "false"), std::pair("smt.quasi_macros", "false"),
                                  std::pair("smt.mbqi", "true"), std::pair("smt.threads", "1"), std::pair("rlimit", "0") }) {
            Z3_string old_value = nullptr;
            ENSURE(Z3_global_param_get(id, &old_value));
            old_values.push_back({ id, old_value });
            Z3_global_param_set(id, value);
        }
        Z3_config cfg = Z3_mk_config();
        Z3_context ctx = Z3_mk_context(cfg);
        Z3_del_config(cfg);
        Z3_set_error_handler(ctx, nullptr);
        std::string response = Z3_eval_smtlib2_string(ctx, ("(set-option :rlimit 1000000)" + script).c_str());
        Z3_del_context(ctx);
        for (auto const& [id, value] : old_values)
            Z3_global_param_set(id, value.c_str());
        if (response != expected)
            std::cerr << script << "\nproduced: " << response << "expected: " << expected;
        ENSURE(response == expected);
    }
}

void tst_macro_finder_option() {
    std::string decl_f = "(declare-fun f (Int) Int)";
    std::string def_f = "(assert (forall ((x Int)) (= (f x) (+ x 1))))";
    std::string f = decl_f + def_f;
    std::string not_f0 = "(assert (not (= (f 0) 1)))(check-sat)";
    // options that do not change a value. false is the value of smt.macro_finder also when the setup turned the macro finder on
    for (std::string option : { "(set-option :rlimit 1000000)", "(set-option :smt.mbqi true)", "(set-option :smt.macro_finder false)" }) {
        for (std::string logic : { "(set-logic AUFLIRA)", "(set-logic AUFNIRA)" }) {
            check(logic + f + "(push)" + option + not_f0, "unsat\n");
            check(logic + f + "(check-sat)(push)" + option + not_f0 + "(pop)" + option + not_f0, "sat\nunsat\nunsat\n");
            // the macro is found in a scope that is popped: f is free again
            check(logic + decl_f + "(push)(push)" + def_f + "(check-sat)" + option + "(pop)" + not_f0, "sat\nsat\n");
            // the definition of f3 contains f2 and the one of f2 contains f1, which are defined later
            check(logic + "(declare-fun f0 (Int) Int)(declare-fun f1 (Int) Int)(declare-fun f2 (Int) Int)(declare-fun f3 (Int) Int)"
                  "(assert (forall ((x Int)) (= (f3 x) (+ (f2 (* 2 x)) (f2 (+ (* 2 x) 1))))))"
                  "(assert (forall ((x Int)) (= (f2 x) (+ (f1 (* 2 x)) (f1 (+ (* 2 x) 1))))))"
                  "(assert (forall ((x Int)) (= (f1 x) (+ (f0 (* 2 x)) (f0 (+ (* 2 x) 1))))))(push)" + option +
                  "(assert (= (f2 2) 3))(assert (= (f2 3) 4))(assert (not (= (f3 1) 7)))(check-sat)", "unsat\n");
        }
        check("(set-logic UFLRA)(declare-fun f (Real) Real)(assert (forall ((x Real)) (= (f x) (+ x 1.0))))(push)" + option +
              "(assert (not (= (f 0.0) 1.0)))(check-sat)", "unsat\n");
    }
    // with threads every copy of the solver expands the macros, too
    for (std::string option : { "", "(set-option :smt.mbqi true)" }) {
        check("(set-option :smt.threads 2)(set-logic AUFLIRA)" + f + option + "(push)" + not_f0, "unsat\n");
        check("(set-option :smt.threads 2)(set-logic AUFLIRA)" + decl_f + "(push)" + option + def_f + "(push)" + not_f0, "unsat\n");
    }
    // the setup of the logic also chooses how the if-then-else in the expanded pattern is treated
    for (std::string finder : { "", "(set-option :smt.macro_finder true)" })
      for (std::string option : { "(set-option :rlimit 1000000)", "(set-option :smt.mbqi true)" })
        check(finder + "(set-logic AUFLIRA)(declare-fun f (Int) Int)(declare-fun p (Int Int) Bool)(declare-fun q (Int Int) Bool)"
              "(declare-const a Int)(declare-const b Int)"
              "(assert (forall ((x Int)) (! (= (f x) (ite (> x 0) x (- x 1))) :pattern ((f x)))))(push)" + option +
              "(assert (forall ((x Int) (y Int)) (! (=> (p (f x) y) (q (f x) (f y))) :pattern ((p (f x) y)))))"
              "(assert (p (f a) b))(assert (not (q (f a) (f b))))(check-sat)", "unsat\n");

    // the user turned a macro finder on, another option does not change it
    check("(set-option :smt.macro_finder true)" + f + "(push)(set-option :smt.mbqi true)" + not_f0, "unsat\n");
    check("(set-option :smt.quasi_macros true)(declare-fun h (Int Int) Int)(assert (forall ((x Int)) (= (h x x) x)))"
          "(push)(set-option :smt.mbqi true)(assert (not (= (h 0 0) 0)))(check-sat)", "unsat\n");
}
