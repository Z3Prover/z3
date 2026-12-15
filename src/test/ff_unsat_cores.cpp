/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    ff_unsat_cores.cpp

Abstract:

    Under QF_FF and QF_FFA the solver is a tactic solver. Its unsat cores and unsat
    assumptions must contain the assumptions and named assertions that the
    conflict uses, also when only :produce-unsat-assumptions is set and when
    :produce-unsat-cores is set after the first declaration.

--*/
#include "api/z3.h"
#include "util/debug.h"
#include <iostream>
#include <string>

namespace {

    std::string eval(std::string const& script) {
        Z3_config cfg = Z3_mk_config();
        Z3_context ctx = Z3_mk_context(cfg);
        Z3_del_config(cfg);
        Z3_set_error_handler(ctx, nullptr);
        std::string response = Z3_eval_smtlib2_string(ctx, script.c_str());
        Z3_del_context(ctx);
        return response;
    }

    void check(std::string const& script, char const* expected) {
        std::string response = eval(script);
        if (response != expected)
            std::cerr << script << "\nproduced: " << response << "expected: " << expected;
        ENSURE(response == expected);
    }

    void check_one_of(std::string const& script, char const* e1, char const* e2) {
        std::string response = eval(script);
        if (response != e1 && response != e2)
            std::cerr << script << "\nproduced: " << response << "expected: " << e1;
        ENSURE(response == e1 || response == e2);
    }

    char const* ff2 = "(as ff2 (_ FiniteField 3))";
    char const* ff1 = "(as ff1 (_ FiniteField 3))";
}

void tst_ff_unsat_cores() {
    for (char const* logic : { "QF_FF", "QF_FFA" }) {
        std::string head = std::string("(set-logic ") + logic + ")";
        std::string v = "(declare-const v (_ FiniteField 3))";
        // unsat assumptions with only :produce-unsat-assumptions
        check("(set-option :produce-unsat-assumptions true)" + head + "(declare-const a Bool)(declare-const b Bool)" + v +
              "(assert (=> a (= v " + ff2 + ")))(assert (=> a (= v " + ff1 + ")))(assert (=> b (= v " + ff1 + ")))"
              "(check-sat-assuming (a))(get-unsat-assumptions)(check-sat-assuming (b))(check-sat)",
              "unsat\n(a)\nsat\nsat\n");
        // unsat cores when :produce-unsat-cores is set after the first declaration
        check_one_of(head + v + "(set-option :produce-unsat-cores true)"
                     "(assert (! (= v " + ff2 + ") :named n1))(assert (! (= v " + ff1 + ") :named n2))(check-sat)(get-unsat-core)",
                     "unsat\n(n1 n2)\n", "unsat\n(n2 n1)\n");
        // and before it
        check_one_of("(set-option :produce-unsat-cores true)" + head + v +
                     "(assert (! (= v " + ff2 + ") :named n1))(assert (! (= v " + ff1 + ") :named n2))(check-sat)(get-unsat-core)",
                     "unsat\n(n1 n2)\n", "unsat\n(n2 n1)\n");
    }
}
