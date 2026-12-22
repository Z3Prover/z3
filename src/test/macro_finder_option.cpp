/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    macro_finder_option.cpp

Abstract:

    The macro finder removes the definition of a macro from the formulas and expands the macro
    in the formulas that are asserted later. An option that is set afterwards updates the
    parameters of the solver, and smt.macro_finder is read again: false, unless the user set it,
    also when the set-up of the logic (AUFLIRA, AUFNIRA, UFLRA) had turned the macro finder on.
    The macros found before must still be expanded in later formulas.

--*/
#include "api/z3.h"
#include "util/debug.h"
#include <iostream>
#include <string>

namespace {

    std::string get_param(char const* id) {
        Z3_string value = nullptr;
        Z3_global_param_get(id, &value);
        return value ? value : "false";
    }

    // smt.macro_finder and smt.quasi_macros are module parameters: set-option changes them for the process.
    void check(std::string const& script, char const* expected) {
        std::string macro_finder = get_param("smt.macro_finder"), quasi_macros = get_param("smt.quasi_macros");
        Z3_config cfg = Z3_mk_config();
        Z3_context ctx = Z3_mk_context(cfg);
        Z3_del_config(cfg);
        Z3_set_error_handler(ctx, nullptr);
        std::string response = Z3_eval_smtlib2_string(ctx, script.c_str());
        Z3_del_context(ctx);
        Z3_global_param_set("smt.macro_finder", macro_finder.c_str());
        Z3_global_param_set("smt.quasi_macros", quasi_macros.c_str());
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
    // options that do not change a value: rlimit is 0 and smt.mbqi is true by default
    for (std::string option : { "(set-option :rlimit 0)", "(set-option :smt.mbqi true)" }) {
        for (std::string logic : { "AUFLIRA", "AUFNIRA" }) {
            std::string decls = "(set-logic " + logic + ")" + f;
            check(decls + "(push)" + option + not_f0, "unsat\n");
            check(decls + "(push)" + option + not_f0 + "(pop)" + option + not_f0, "unsat\nunsat\n");
            check(decls + "(check-sat)(push)" + option + not_f0, "sat\nunsat\n");
            check(decls + "(check-sat-assuming (true))" + option + not_f0, "sat\nunsat\n");
            // the macro is found in a scope that is popped: f is free again
            check("(set-logic " + logic + ")" + decl_f + "(push)(push)" + def_f + "(check-sat)" + option + "(pop)" + not_f0,
                  "sat\nsat\n");
            // g is defined by f
            check(decls + "(declare-fun g (Int) Int)(assert (forall ((x Int)) (= (g x) (* 2 (f (f x))))))(push)" + option +
                  "(assert (not (= (g 0) 4)))(check-sat)", "unsat\n");
            // g is defined by f after the option
            check(decls + "(declare-fun g (Int) Int)(push)" + option + "(assert (forall ((x Int)) (= (g x) (* 2 (f (f x))))))" +
                  "(check-sat)(assert (not (= (g 0) 4)))(check-sat)", "sat\nunsat\n");
        }
        check("(set-logic UFLRA)(declare-fun f (Real) Real)(assert (forall ((x Real)) (= (f x) (+ x 1.0))))(push)" + option +
              "(assert (not (= (f 0.0) 1.0)))(check-sat)", "unsat\n");
    }
    // the user turns the macro finders off
    check("(set-option :smt.macro_finder true)" + f + "(push)(set-option :smt.macro_finder false)" + not_f0, "unsat\n");
    check("(set-option :smt.quasi_macros true)" + f + "(push)(set-option :smt.quasi_macros false)" + not_f0, "unsat\n");
    check("(set-option :smt.quasi_macros true)(declare-fun h (Int Int) Int)(assert (forall ((x Int)) (= (h x x) (+ x 1))))"
          "(push)(set-option :smt.quasi_macros false)(assert (not (= (h 0 0) 1)))(check-sat)", "unsat\n");
}
