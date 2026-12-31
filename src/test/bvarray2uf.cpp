/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    bvarray2uf.cpp

Abstract:

    bvarray2uf gives each array term its own fresh function. Array-valued
    applications with arguments would lose congruence that way, so the tactic
    must give up on them instead of answering sat on an unsat formula.

--*/
#include "api/z3.h"
#include "util/debug.h"
#include <iostream>
#include <string>

static std::string eval(char const* script) {
    Z3_config cfg = Z3_mk_config();
    Z3_context ctx = Z3_mk_context(cfg);
    Z3_del_config(cfg);
    std::string r = Z3_eval_smtlib2_string(ctx, script);
    Z3_del_context(ctx);
    return r;
}

static void check_not_sat(char const* script) {
    std::string r = eval(script);
    std::cout << r;
    ENSURE(r.rfind("sat", 0) != 0);
}

void tst_bvarray2uf() {
    // x = y forces (F x) = (F y), so both formulas are unsat.
    check_not_sat(R"(
        (declare-fun F ((_ BitVec 1)) (Array (_ BitVec 1) (_ BitVec 1)))
        (declare-const x (_ BitVec 1))
        (declare-const y (_ BitVec 1))
        (assert (= x y))
        (assert (distinct (select (F y) #b0) (select (F x) #b0)))
        (check-sat-using (then bvarray2uf smt))
    )");
    check_not_sat(R"(
        (declare-fun F ((_ BitVec 1)) (Array (_ BitVec 1) (_ BitVec 1)))
        (declare-const x (_ BitVec 1))
        (declare-const y (_ BitVec 1))
        (declare-const c Bool)
        (assert (= x y))
        (assert (distinct (select (F y) #b0) (select (ite c (F x) (F x)) #b0)))
        (check-sat-using (then bvarray2uf smt))
    )");
    check_not_sat(R"(
        (set-simplifier bvarray2uf)
        (declare-fun F ((_ BitVec 1)) (Array (_ BitVec 1) (_ BitVec 1)))
        (declare-const x (_ BitVec 1))
        (declare-const y (_ BitVec 1))
        (assert (= x y))
        (assert (distinct (select (F y) #b0) (select (F x) #b0)))
        (check-sat)
    )");

    // Array constants are still handled.
    std::string r = eval(R"(
        (set-option :model_validate true)
        (declare-const a0 (Array (_ BitVec 1) (_ BitVec 1)))
        (declare-const a1 (Array (_ BitVec 1) (_ BitVec 1)))
        (assert (= a0 a1))
        (assert (= (select a0 #b0) #b1))
        (check-sat-using (then bvarray2uf smt))
    )");
    std::cout << r;
    ENSURE(r == "sat\n");
}
