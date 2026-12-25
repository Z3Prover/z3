/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    nseq_model_lengths.cpp

Abstract:

    The model of a sequence token that the satisfying leaf of nseq leaves unconstrained has to
    have the length that arithmetic assigned to it. Otherwise the model can evaluate the
    offsets and lengths of str.substr and the conditions of ite terms differently from the
    search, and the asserted formula is false in the model.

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

    std::string replace(std::string s, std::string const& from, std::string const& to) {
        size_t pos = s.find(from);
        ENSURE(pos != std::string::npos);
        return s.replace(pos, from.length(), to);
    }

    // the assertion from the issue
    char const* fml =
        "(let ((l1 (str.len f0))) (let ((l2 (str.len f1))) (let ((l3 (+ l1 (* (- 1) l2))))"
        " (let ((l4 (ite (>= l3 1) (str.substr f0 0 l3) (str.substr f1 0 (+ (* (- 1) l1) l2)))))"
        " (let ((l5 (str.len l4))) (let ((l6 (str.len f2))) (let ((l7 (+ l6 (* (- 1) l5))))"
        " (let ((l8 (ite (>= l7 0) (str.substr f2 l5 l7) (str.substr l4 l6 (+ (* (- 1) l6) l5)))))"
        " (let ((l9 (str.len l8))) (let ((l10 (ite (>= l1 l9) (str.substr f0 l9 (- l1 l9)) (str.substr l8 l1 (- l9 l1)))))"
        " (and (= l8 (str.++ f0 l10)) (>= (str.len l10) 1))))))))))))";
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
    // a variant in which arithmetic has the length of a token only under an equal term
    std::string f = replace(replace(fml, "(>= l7 0)", "(>= l1 0)"), "(>= (str.len l10) 1)", "true");
    check(decls + "(push 1)(assert " + f + ")(check-sat)(eval " + f + ")", "sat\ntrue\n");
}
