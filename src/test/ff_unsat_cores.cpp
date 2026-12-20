/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    ff_unsat_cores.cpp

Abstract:

    Assumption tracking through field tactics without core configuration.

--*/
#include "api/z3.h"
#include "ast/ff_decl_plugin.h"
#include "ast/reg_decl_plugins.h"
#include "solver/solver.h"
#include "solver/tactic2solver.h"
#include "tactic/ff/ff2bv_tactic.h"
#include "tactic/ff/ff_solve_tactic.h"
#include "tactic/portfolio/ff_tactic.h"
#include "tactic/smtlogics/smt_tactic.h"
#include "tactic/tactical.h"
#include "util/debug.h"
#include <iostream>
#include <string>

namespace {
    void check_script(std::string const& script, char const* expected, char const* alternative = nullptr) {
        Z3_config cfg = Z3_mk_config();
        Z3_context ctx = Z3_mk_context(cfg);
        Z3_del_config(cfg);
        Z3_set_error_handler(ctx, nullptr);
        std::string response = Z3_eval_smtlib2_string(ctx, script.c_str());
        Z3_del_context(ctx);
        if (response != expected && (!alternative || response != alternative))
            std::cerr << script << "\nproduced: " << response << "expected: " << expected;
        ENSURE(response == expected || (alternative && response == alternative));
    }

    void check_tactics(rational const& prime) {
        ast_manager m;
        reg_decl_plugins(m);
        scoped_rlimit limit(m.limit(), 10000000);
        ff_util ff(m);
        sort_ref field(ff.mk_sort(prime), m);
        expr_ref x(m.mk_const("x", field), m);
        expr_ref zero(ff.mk_numeral(rational(0), field), m);
        expr_ref one(ff.mk_numeral(rational(1), field), m);
        expr_ref a(m.mk_eq(x, zero), m), b(m.mk_eq(x, one), m);
        expr* assumptions[] = { a, b };
        params_ref p;
        tactic_ref_vector tactics;
        tactics.push_back(and_then(mk_ff_unique_tactic(m, p), mk_smt_tactic(m, p)));
        tactics.push_back(and_then(mk_ff_simplify_tactic(m, p), mk_smt_tactic(m, p)));
        tactics.push_back(mk_ff_solve_tactic(m, p));
        tactics.push_back(mk_ff_sat_tactic(m, p));
        tactics.push_back(and_then(mk_ff2bv_tactic(m, p), mk_smt_tactic(m, p)));
        tactics.push_back(mk_ff_smt_tactic(m, p));
        for (tactic* t : tactics) {
            std::cout << "Assumption tracking over F" << prime << ": " << t->name() << "\n";
            solver_ref s = mk_tactic2solver(m, t, p, false, true, false);
            ENSURE(s->check_sat(2, assumptions) == l_false);
            expr_ref_vector core(m);
            s->get_unsat_core(core);
            ENSURE(core.size() == 2 && core.contains(a) && core.contains(b));
            ENSURE(s->check_sat(1, assumptions) == l_true);
            ENSURE(s->check_sat(0, nullptr) == l_true);

            s->assert_expr(a);
            s->push();
            s->assert_expr(b);
            ENSURE(s->check_sat(0, nullptr) == l_false);
            core.reset();
            s->get_unsat_core(core);
            ENSURE(core.empty());
            s->pop(1);
            ENSURE(s->check_sat(0, nullptr) == l_true);
        }
    }
}

void tst_ff_unsat_cores() {
    for (unsigned prime : { 2u, 7u, 65537u })
        check_tactics(rational(prime));
    for (char const* logic : { "QF_FF", "QF_FFA" }) {
        std::string head = std::string("(set-logic ") + logic + ")";
        std::string v = "(declare-const v (_ FiniteField 3))";
        std::string ff2 = "(as ff2 (_ FiniteField 3))", ff1 = "(as ff1 (_ FiniteField 3))";
        check_script("(set-option :produce-unsat-assumptions true)" + head +
                     "(declare-const a Bool)(declare-const b Bool)" + v +
                     "(assert (=> a (= v " + ff2 + ")))(assert (=> a (= v " + ff1 + ")))"
                     "(assert (=> b (= v " + ff1 + ")))"
                     "(check-sat-assuming (a))(get-unsat-assumptions)(check-sat-assuming (b))(check-sat)",
                     "unsat\n(a)\nsat\nsat\n");
        check_script("(set-option :produce-unsat-assumptions true)" + head +
                     "(declare-const a Bool)" + v +
                     "(assert (= v " + ff1 + "))(assert (=> (not a) (= v " + ff2 + ")))"
                     "(check-sat-assuming ((not a)))(get-unsat-assumptions)"
                     "(check-sat-assuming (a))(check-sat)",
                     "unsat\n((not a))\nsat\nsat\n");
        for (bool early : { false, true }) {
            std::string option = "(set-option :produce-unsat-cores true)";
            check_script((early ? option + head + v : head + v + option) +
                         "(assert (! (= v " + ff2 + ") :named n1))"
                         "(push)(assert (! (= v " + ff1 + ") :named n2))"
                         "(check-sat)(get-unsat-core)(pop)(check-sat)",
                         "unsat\n(n1 n2)\nsat\n", "unsat\n(n2 n1)\nsat\n");
        }
    }
}
