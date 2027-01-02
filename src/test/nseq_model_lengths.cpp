/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    nseq_model_lengths.cpp

Abstract:

    The satisfying leaf of nseq and arithmetic have to use the same lengths, also for terms
    that the model of the leaf cannot evaluate, such as a datatype field. Otherwise the
    asserted formula can be false in the model.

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

    // the assertion from the issue
    char const* fml =
        "(let ((l1 (str.len f0))) (let ((l2 (str.len f1))) (let ((l3 (+ l1 (* (- 1) l2))))"
        " (let ((l4 (ite (>= l3 1) (str.substr f0 0 l3) (str.substr f1 0 (+ (* (- 1) l1) l2)))))"
        " (let ((l5 (str.len l4))) (let ((l6 (str.len f2))) (let ((l7 (+ l6 (* (- 1) l5))))"
        " (let ((l8 (ite (>= l7 0) (str.substr f2 l5 l7) (str.substr l4 l6 (+ (* (- 1) l6) l5)))))"
        " (let ((l9 (str.len l8))) (let ((l10 (ite (>= l1 l9) (str.substr f0 l9 (- l1 l9)) (str.substr l8 l1 (- l9 l1)))))"
        " (and (= l8 (str.++ f0 l10)) (>= (str.len l10) 1))))))))))))";

    void check_model(std::string const& decls, std::string const& fml) {
        check(decls + "(assert " + fml + ")(check-sat)(eval " + fml + ")", "sat\ntrue\n");
        check(decls + "(push 1)(assert " + fml + ")(check-sat)(eval " + fml + ")", "sat\ntrue\n");
    }

    // The leaf can separate two fields by their lengths.
    void check_fields(std::string const& sort, std::string const& len) {
        std::string decls = "(declare-datatype R ((mk (a " + sort + ") (b " + sort + ") (c " + sort + "))))(declare-const r R)"
            "(declare-fun f (" + sort + ") Int)(declare-const n Int)";
        std::string a = "(" + len + " (a r))", b = "(" + len + " (b r))", c = "(" + len + " (c r))";
        for (std::string k : { "2", "20" }) {
            std::string bounds = "(<= " + a + " " + k + ") (<= " + b + " " + k + ") (<= " + c + " " + k + ")";
            check_model(decls, "(and (not (= (a r) (b r))) " + bounds + ")");
            check_model(decls, "(and (not (= (a r) (b r))) (not (= (a r) (c r))) (not (= (b r) (c r))) " + bounds + ")");
            check_model(decls, "(and (not (= (f (a r)) (f (b r)))) " + bounds + ")");
        }
        check_model(decls, "(and (not (= (a r) (b r))) (<= " + a + " " + b + ") (>= " + b + " 1))");
        check_model(decls, "(< " + a + " " + b + ")");
        check_model(decls, "(= " + a + " (+ n 1))");
    }

    // With an objective, the fields take the lengths that arithmetic has found.
    void check_lengths_with_objective(std::string const& sort, std::string const& len) {
        std::string decls = "(declare-datatype User ((user (name " + sort + ") (mail " + sort + ") (age Int))))(declare-const u User)";
        std::string name = "(" + len + " (name u))", mail = "(" + len + " (mail u))";
        for (std::string fml : { "(= " + name + " 5)", "(= " + name + " (+ (age u) 1))", "(and (= " + name + " 2) (< " + name + " " + mail + "))" })
            check(decls + "(assert " + fml + ")(assert (<= 18 (age u) 99))(minimize (age u))(check-sat)(eval (and (= (age u) 18) " + fml + "))",
                  "sat\ntrue\n");
    }
}

void tst_nseq_model_lengths() {
    std::string decls = "(declare-fun f0 () String)(declare-fun f1 () String)(declare-fun f2 () String)";
    std::string a = std::string("(assert ") + fml + ")";
    std::string e = std::string("(eval ") + fml + ")";
    // the incremental solver (any scope or assumption selects it)
    check(decls + "(push 1)" + a + "(check-sat)" + e, "sat\ntrue\n");
    check(decls + a + "(push 1)(check-sat)" + e, "sat\ntrue\n");
    check(decls + "(declare-const p Bool)(assert (=> p " + fml + "))(check-sat-assuming (p))" + e, "sat\ntrue\n");
    // the same problem without a scope
    check(decls + a + "(check-sat)" + e, "sat\ntrue\n");
    // A length that the search has proposed itself is a fact when an instance brings it.
    check("(declare-datatype P ((mk (a String) (b String)))) (declare-const p P) "
          "(assert (forall ((x Int)) (=> (and (<= 0 x) (< x 4)) (not (<= (str.len (b p)) x))))) "
          "(assert (str.in_re (b p) (re.* (str.to_re \"abc\")))) (assert (<= (str.len (b p)) 5)) "
          "(assert (<= (str.len (a p)) 2))\n(check-sat)", "unsat\n");
    // Arithmetic takes the length of one field, and has to leave the position of "a" alone.
    check_model("(declare-datatype User ((user (name String) (mail String) (age Int))))"
                "(declare-const u User)(declare-const v User)(declare-const b Bool)(declare-const n Int)",
                "(and (= (str.at (mail u) n) \"a\") (not (= (name u) (mail v))) (str.suffixof \"id=\" (name v)))");
    // Arithmetic finds the bound for an objective at once. The length of a leaf must not pull it
    // back, or the objective rises by one at a time (this takes about 0.6 million steps).
    check("(set-option :rlimit 20000000)(declare-datatype P ((mk (a String) (b String))))(declare-const p P)"
          "(assert (= (str.substr (a p) 0 4) \"@\"))(assert (distinct (str.substr (a p) 0 4) (str.substr (b p) 0 4)))"
          "(assert (<= (str.len (b p)) 1000))(maximize (str.len (b p)))(check-sat)(get-objectives)",
          "sat\n(objectives\n ((str.len (b p)) 1000)\n)\n");
    check("(declare-datatype P ((mk (a String) (b String))))(declare-const p P)(assert (distinct (a p) (b p)))"
          "(assert (str.prefixof \"x\" (b p)))(assert (<= (str.len (a p)) 32))(assert (<= (str.len (b p)) 32))"
          "(maximize (str.len (a p)))(minimize (str.len (b p)))(check-sat)(get-objectives)",
          "sat\n(objectives\n ((str.len (a p)) 32)\n ((str.len (b p)) 1)\n)\n");
    check_fields("String", "str.len");
    check_fields("(Seq Int)", "seq.len");
    check_lengths_with_objective("String", "str.len");
    check_lengths_with_objective("(Seq Int)", "seq.len");
    // the last elements of two sequences of records
    check_model("(declare-datatype P ((mk (nm String) (id Int))))(declare-const s (Seq P))(declare-const t (Seq P))"
                "(define-fun last ((u (Seq P))) String (seq.foldl (lambda ((acc String) (x P)) (nm x)) \"\" u))",
                "(and (= (seq.len s) 1) (= (seq.len t) 1) (not (= (last s) (last t))) (<= (str.len (last s)) 20) (<= (str.len (last t)) 20))");
}
