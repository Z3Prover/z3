/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    seq_sat.cpp

Abstract:

    Sequence theory integration with the EUF/SAT solver.

--*/
#include "ast/reg_decl_plugins.h"
#include "cmd_context/cmd_context.h"
#include "parsers/smt2/smt2parser.h"
#include "solver/solver.h"
#include "model/model.h"
#include "ast/ast_pp.h"
#include "ast/rewriter/th_rewriter.h"
#include "tactic/smtlogics/smt_tactic.h"
#include "util/gparams.h"
#include <iostream>
#include <sstream>

namespace {
    struct scoped_model_validation {
        std::string saved = gparams::get_value("model_validate");
        scoped_model_validation() { gparams::set("model_validate", "true"); }
        ~scoped_model_validation() { gparams::set("model_validate", saved.c_str()); }
    };

    void check(char const* input, lbool expected, bool incremental = false, unsigned budget = 4000000) {
        ast_manager m;
        reg_decl_plugins(m);
        scoped_rlimit limit(m.limit(), budget);
        cmd_context cmd(false, &m);
        std::istringstream stream(input);
        ENSURE(parse_smt2_commands(cmd, stream));
        params_ref params;
        params.set_bool("smt", true);
        ref<solver> s = mk_smt2_solver(m, params, symbol::null);
        for (expr* e : cmd.assertions()) s->assert_expr(e);
        auto validate = [&]() {
            lbool result = s->check_sat(0, nullptr);
            if (result != expected)
                std::cerr << input << "\nresult: " << result << " " << s->reason_unknown() << "\n";
            ENSURE(result == expected);
            if (result == l_true) {
                model_ref model;
                s->get_model(model);
                ENSURE(model);
                th_rewriter rewrite(m);
                for (expr* e : cmd.assertions()) {
                    expr_ref value((*model)(e));
                    rewrite(value);
                    if (!m.is_true(value)) std::cerr << "invalid model: " << mk_pp(e, m) << " -> " << mk_pp(value, m) << "\n" << *model;
                    ENSURE(m.is_true(value));
                }
            }
        };
        validate();
        if (incremental) {
            for (unsigned i = 0; i < 2; ++i) {
                s->push();
                seq_util seq(m);
                arith_util arith(m);
                expr_ref fresh(m.mk_fresh_const("scoped", seq.str.mk_string_sort()), m);
                expr_ref length(seq.str.mk_length(fresh), m), two(arith.mk_int(2), m);
                expr_ref size(m.mk_eq(length, two), m), letter(seq.str.mk_string("a"), m);
                expr_ref contains(seq.str.mk_contains(fresh, letter), m);
                s->assert_expr(size);
                s->assert_expr(contains);
                validate();
                model_ref scoped_model;
                s->get_model(scoped_model);
                ENSURE(m.is_true((*scoped_model)(size)) && m.is_true((*scoped_model)(contains)));
                expr_ref guard(m.mk_fresh_const("guard", m.mk_bool_sort()), m);
                s->assert_expr(m.mk_not(guard));
                expr* assumptions[] = {guard};
                ENSURE(s->check_sat(1, assumptions) == l_false);
                expr_ref_vector core(m);
                s->get_unsat_core(core);
                ENSURE(core.size() == 1 && core.get(0) == guard);
                s->pop(1);
                validate();
            }
        }
    }
}

void tst_seq_sat() {
    scoped_model_validation validation;
    check(R"(
        (declare-sort Obj 0)
        (declare-sort Pattern 0)
        (declare-const o Obj)
        (declare-const a Obj)
        (declare-const b Obj)
        (declare-fun get (Obj String) String)
        (declare-fun typed (Obj) Bool)
        (declare-fun fmt (Obj) String)
        (declare-fun pattern (Obj) Pattern)
        (declare-fun compile (String) Pattern)
        (assert (= (typed a) (str.in_re (get o "type")
            (re.++ (re.union (str.to_re "s") (str.to_re "S"))
                   (re.union (str.to_re "t") (str.to_re "T"))
                   (re.union (str.to_re "r") (str.to_re "R"))
                   (re.union (str.to_re "i") (str.to_re "I"))
                   (re.union (str.to_re "n") (str.to_re "N"))
                   (re.union (str.to_re "g") (str.to_re "G"))))))
        (assert (= (fmt a) (get o "pattern")))
        (assert (= (pattern b) (compile (fmt a))))
    )", l_true, true);
    check(R"(
        (declare-const n Int)
        (declare-const s String)
        (assert (and (> n 15) (< n 38)))
        (assert (str.prefixof (str.++ "a" (str.from_int n) "b") s))
    )", l_true, true);
    check(R"(
        (declare-const X Int)
        (assert (not (str.< (str.++ (str.from_int X) "x") "3lA")))
    )", l_true);
    check(R"(
        (declare-const v String)
        (declare-const X Int)
        (assert (and (>= X 0) (<= X 3)))
        (assert (not (str.< (str.++ (str.from_int X) "16" v) "3lA")))
    )", l_false);
    check(R"(
        (declare-const n Int)
        (declare-const s String)
        (assert (and (> n 15) (< n 38)))
        (assert (str.in_re (str.from_int n)
            (re.union (str.to_re "10") (str.to_re "20"))))
        (assert (str.prefixof (str.++ "a" (str.from_int n) "b") s))
    )", l_true);
    check(R"(
        (declare-const x String)
        (assert (str.contains x "request"))
    )", l_true, false, 50000);
    check(R"(
        (declare-const x String)
        (declare-const y String)
        (assert (= (str.len x) 1))
        (assert (str.in_re y (re.* (re.range "a" "z"))))
        (assert (str.in_re (str.++ x y)
            (re.++ (re.range "a" "c") (re.+ (re.range "d" "f")))))
    )", l_true, true, 100000);
    check(R"(
        (declare-const x String)
        (declare-const n Int)
        (declare-const alias Int)
        (assert (= n alias))
        (assert (>= (* 10 alias) 120))
        (assert (<= (* 10 alias) 120))
        (assert (= x (str.from_int n)))
        (assert (= (str.to_int x) n))
    )", l_true, true, 50000);
    check(R"(
        (declare-const x String)
        (declare-const y String)
        (assert (distinct x y))
        (assert (= (str.len x) (str.len y)))
    )", l_true, true);
    check(R"(
        (declare-const x String)
        (declare-const y String)
        (assert (not (str.contains x y)))
    )", l_true);
    check(R"(
        (assert (forall ((x String))
            (=> (str.contains x ":") (str.contains x "://"))))
    )", l_false);
    check(R"(
        (declare-const x String)
        (assert (str.in_re x (re.++ (str.to_re "a") (re.* (str.to_re "b")))))
        (assert (= (str.len x) 3))
    )", l_true, true);
    check(R"(
        (declare-const x String)
        (assert (= (str.++ "a" x) (str.++ "b" x)))
    )", l_false);
    check(R"(
        (declare-const x String)
        (assert (str.in_re x (re.* (str.to_re "ab"))))
        (assert (= (str.len x) 3))
    )", l_false);
    check(R"(
        (declare-const x String)
        (assert (str.contains x "ab"))
        (assert (= (str.len x) 2))
    )", l_true, true);
    check(R"(
        (declare-const x String)
        (declare-const i Int)
        (assert (= x (str.from_int i)))
        (assert (>= i 12)) (assert (<= i 12))
    )", l_true);
    check(R"(
        (declare-const s (Seq Int))
        (assert (= (seq.len s) 2))
        (assert (= (seq.map (lambda ((x Int)) (+ x 1)) s)
                   (seq.++ (seq.unit 2) (seq.unit 3))))
    )", l_true);
    check(R"(
        (declare-const x String)
        (declare-fun f (String) Int)
        (assert (= x "a"))
        (assert (distinct (f x) (f "a")))
    )", l_false);
    check(R"(
        (declare-const x String)
        (assert (= (str.len x) 1))
        (assert (str.<= "cba" x))
    )", l_true, true);
    check(R"(
        (declare-const a Unicode)
        (declare-const b Unicode)
        (assert (distinct a b))
        (assert (= (char.to_int a) (char.to_int b)))
    )", l_false);
    check(R"(
        (declare-const a Unicode)
        (assert (char.is_digit a))
        (assert (> (char.to_int a) 56))
    )", l_true, true);
    check(R"(
        (declare-const x String)
        (assert (= (str.to_code x) 65))
    )", l_true);
    check(R"(
        (declare-const a Unicode)
        (assert (= (char.to_bv a) (_ bv65 18)))
        (assert (distinct (char.to_int a) 65))
    )", l_false);
    check(R"(
        (declare-const a Unicode)
        (assert (= a (char.from_bv (_ bv65 18))))
        (assert (distinct (char.to_int a) 65))
    )", l_false);
    check(R"(
        (declare-const x String)
        (assert (str.in_re x (re.union (str.to_re "12") (str.to_re "13"))))
        (assert (= (str.to_int x) 13))
    )", l_true);
    check(R"(
        (declare-const a String)
        (assert (= "" (str.replace "" a "B")))
    )", l_true);
    check(R"(
        (declare-const s (Seq Int))
        (assert (= (seq.len s) 2))
        (assert (= (seq.map (lambda ((x Int)) (+ x 1)) s)
                   (seq.++ (seq.unit 2) (seq.unit 3))))
        (assert (= (seq.foldl (lambda ((acc Int) (x Int)) (+ acc x)) 0 s) 3))
    )", l_true);
}
