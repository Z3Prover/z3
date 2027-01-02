/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    macro_decl_parameter.cpp

Abstract:

    A function that is defined by a quantifier can also be referenced through a parameter of
    a declaration, as r in (_ transitive-closure r), f in (_ as-array f) and (_ map f).
    The macro finders replace the applications of the function by its definition, but not such
    a reference, so the definition has to stay asserted, see issue #12057.

--*/
#include "api/z3.h"
#include "util/debug.h"
#include <iostream>
#include <string>

namespace {

    // smt.macro_finder, smt.quasi_macros and sat.smt are module parameters: set-option changes them for the process.
    // Their values are restored. The other global parameters, as the ones of the command line of test-z3, are kept.
    struct scoped_macro_params {
        std::string m_macro_finder = get("smt.macro_finder");
        std::string m_quasi_macros = get("smt.quasi_macros");
        std::string m_sat_smt = get("sat.smt");
        static std::string get(char const* id) {
            Z3_string value = nullptr;
            Z3_global_param_get(id, &value);
            return value ? value : "false";
        }
        ~scoped_macro_params() {
            Z3_global_param_set("smt.macro_finder", m_macro_finder.c_str());
            Z3_global_param_set("smt.quasi_macros", m_quasi_macros.c_str());
            Z3_global_param_set("sat.smt", m_sat_smt.c_str());
        }
    };

    // The scripts have a resource limit. It does not stop a simplifier that loops without counting resources:
    // the memory of the process is bounded for the time of the test, which needs less than 100 MB.
    struct scoped_memory_max_size {
        std::string m_megabytes = scoped_macro_params::get("memory_max_size");
        scoped_memory_max_size(char const* megabytes) { Z3_global_param_set("memory_max_size", megabytes); }
        ~scoped_memory_max_size() { Z3_global_param_set("memory_max_size", m_megabytes.c_str()); }
    };

    std::string eval(std::string const& script) {
        scoped_macro_params _restore;
        Z3_config cfg = Z3_mk_config();
        Z3_context ctx = Z3_mk_context(cfg);
        Z3_del_config(cfg);
        Z3_set_error_handler(ctx, nullptr);
        std::string response = Z3_eval_smtlib2_string(ctx, script.c_str());
        Z3_del_context(ctx);
        // The scripts set rlimit. It is a global parameter: do not leave it to the tests that run later in this process.
        Z3_global_param_set("rlimit", "0");
        return response;
    }

    void check(std::string const& script, char const* expected) {
        std::string response = eval("(set-option :rlimit 100000)" + script);
        if (response != expected)
            std::cerr << script << "\nproduced: " << response << "expected: " << expected;
        ENSURE(response == expected);
    }

    char const* macro_finder = "(set-option :smt.macro_finder true)";
    char const* quasi_macros = "(set-option :smt.quasi_macros true)";
    char const* proofs = "(set-option :produce-proofs true)";
    char const* tactics[] = { "macro-finder", "quasi-macros", "elim-predicates" };

    std::string decls = "(declare-datatypes () ((N A B C)))(declare-fun r (N N) Bool)(declare-fun g (N N) Bool)";
    std::string def_r = "(assert (forall ((a N) (b N)) (= (r a b) (and (= a A) (= b B)))))";
    std::string tc_ac = "(assert ((_ transitive-closure r) A C))";

    // the only edge of r is A -> B: C is not reachable from A
    std::string tc_macro = decls + def_r + tc_ac;
    // the edges of r are A -> B and B -> C: C is reachable from A. The theory of special relations knows the edges
    // from the atoms of r only: r has to be a function with a definition, not a macro
    std::string def_r2 = "(assert (forall ((a N) (b N)) (= (r a b) (or (and (= a A) (= b B)) (and (= a B) (= b C))))))";
    std::string not_tc_ac = "(assert (not ((_ transitive-closure r) A C)))";
    std::string tc_neg = decls + def_r2 + not_tc_ac;
    // no edge of r enters C
    std::string tc_quasi_macro = decls + "(assert (forall ((a N)) (not (r a C))))" + tc_ac;
    // r is defined by g, and g is a macro: the definition of r stays, with g expanded
    std::string def_g = "(assert (forall ((a N) (b N)) (= (g a b) (and (= a A) (= b B)))))";
    std::string tc_chain1 = decls + "(assert (forall ((a N) (b N)) (= (r a b) (g a b))))" + def_g + tc_ac;
    std::string tc_chain2 = decls + def_g + tc_ac + "(assert (forall ((a N) (b N)) (= (r a b) (g b a))))";
    // the definition of r refers to g through a parameter
    std::string tc_chain3 = decls + "(assert (forall ((a N) (b N)) (= (r a b) ((_ transitive-closure g) b a))))" + def_g + tc_ac;
    std::string as_array =
        "(declare-fun f (Int) Int)(assert (forall ((i Int)) (= (f i) (+ i 1))))"
        "(assert (= (select (_ as-array f) 0) 5))";
    std::string as_array_chain =
        "(declare-fun f (Int) Int)(declare-fun h (Int) Int)(assert (forall ((i Int)) (= (f i) (h i))))"
        "(assert (forall ((i Int)) (= (h i) (+ i 1))))(assert (= (select (_ as-array f) 0) 5))";
    std::string map =
        "(declare-fun f (Int) Int)(declare-const a (Array Int Int))(assert (forall ((i Int)) (= (f i) (+ i 1))))"
        "(assert (= (select a 0) 7))(assert (= (select ((_ map f) a) 0) 5))";
    // The solver simplifies the select of the arrays above to an application of f before it searches for macros,
    // so they do not refer to f through a parameter any more. Here the array is an argument of P and the reference stays.
    std::string array_arg(char const* def_f, char const* array) {
        return std::string("(declare-fun f (Int) Int)(declare-fun h (Int) Int)(declare-fun P ((Array Int Int)) Bool)"
            "(declare-const j Int)(declare-const a (Array Int Int))") + def_f + "(assert (P " + array + "))(assert (= (select a 0) 7))"
            "(assert (forall ((b (Array Int Int))) (=> (P b) (= (select b j) 5))))(assert (= j 0))";
    }
    char const* def_f = "(assert (forall ((i Int)) (= (f i) (+ i 1))))";
    std::string as_array_arg = array_arg(def_f, "(_ as-array f)");
    std::string as_array_arg_chain =
        array_arg("(assert (forall ((i Int)) (= (f i) (h i))))(assert (forall ((i Int)) (= (h i) (+ i 1))))", "(_ as-array f)");
    std::string map_arg = array_arg(def_f, "((_ map f) a)");
    // k is a quasi macro
    std::string quasi_k = "(declare-fun k (Int Int) Int)(assert (forall ((i Int)) (= (k i 0) 3)))(assert (= (k 7 0) 3))";
    // f is a quasi macro
    std::string as_array_arg_quasi =
        "(declare-fun f (Int Int) Int)(declare-fun P ((Array Int Int Int)) Bool)(declare-const j Int)"
        "(assert (forall ((x Int)) (= (f x 0) 3)))(assert (P (_ as-array f)))"
        "(assert (forall ((b (Array Int Int Int))) (=> (P b) (= (select b j 0) 5))))(assert (= j 7))";
    // The reference is in the body of a recursive function. The body is not an asserted formula: the macros are not
    // expanded in it and no quantifier is asserted again for it. The referenced function is not a macro,
    // also when the reference is an array. The call has an argument that is not a value,
    // a call with values is unfolded when it is asserted.
    std::string reach(char const* target) {
        return std::string("(define-fun-rec reach ((x N) (n Int)) Bool (ite (<= n 0) ((_ transitive-closure r) x ") + target +
            ") (reach x (- n 1))))(declare-const n Int)(declare-const x N)"
            "(assert (= x A))(assert (and (>= n 0) (<= n 2)))(assert (reach x n))";
    }
    std::string recfun_tc = decls + reach("C") + def_r;
    std::string recfun_tc_quasi = decls + reach("C") + "(assert (forall ((a N)) (not (r a C))))";
    std::string recfun_array(char const* array, char const* value) {
        return std::string("(declare-fun f (Int) Int)(declare-const a (Array Int Int))(define-fun-rec h ((n Int)) Int "
            "(ite (<= n 0) (select ") + array + " 0) (h (- n 1))))(declare-const n Int)(assert (and (>= n 0) (<= n 2)))"
            "(assert (forall ((i Int)) (= (f i) (+ i 1))))(assert (= (select a 0) 7))(assert (= (h n) " + value + "))";
    }
    std::string recfun_as_array = recfun_array("(_ as-array f)", "5");
    std::string recfun_map = recfun_array("((_ map f) a)", "5");

    void tst_smt() {
        std::string check_sat = "(check-sat)";
        std::string const incremental_macro =
            std::string("(set-logic AUFLIRA)(declare-fun f (Int) Int)") + def_f + "(push 1)";
        check(incremental_macro + "(set-option :rlimit 200000)(assert (not (= (f 0) 1)))" + check_sat,
              "unsat\n");
        for (std::string const& fmls : { tc_macro, tc_neg, tc_chain1, tc_chain2, tc_chain3, as_array_chain, map,
                                         recfun_tc, recfun_as_array, recfun_map }) {
            check(macro_finder + fmls + check_sat, "unsat\n");
            check(proofs + (macro_finder + fmls) + check_sat, "unsat\n");
        }
        for (std::string const& fmls : { tc_macro, tc_neg, tc_quasi_macro, tc_chain1, tc_chain2,
                                         recfun_tc, recfun_tc_quasi, recfun_as_array, recfun_map }) {
            check(quasi_macros + fmls + check_sat, "unsat\n");
            check(proofs + (quasi_macros + fmls) + check_sat, "unsat\n");
        }
        // both passes: r is not a macro of either pass, k is a quasi macro
        check(std::string(macro_finder) + quasi_macros + tc_macro + quasi_k + check_sat, "unsat\n");
        // The solver keeps the macro of a function that is referenced by an array, and asserts its quantifier again:
        // with its proof, and with the other macros expanded, as h in the quantifier of f
        for (std::string const& fmls : { as_array_arg, as_array_arg_chain, map_arg }) {
            check(macro_finder + fmls + check_sat, "unsat\n");
            check(proofs + (macro_finder + fmls) + check_sat, "unsat\n");
        }
        // The quasi macro pass asserts the quantifier again too: for its own macros, and for the macro f of
        // the macro finder when the pass expands the macros again because it found the quasi macro k
        for (std::string const& fmls : { as_array_arg + quasi_k, as_array_arg_chain + quasi_k, map_arg + quasi_k, as_array_arg_quasi }) {
            check(quasi_macros + fmls + check_sat, "unsat\n");
            check(proofs + (quasi_macros + fmls) + check_sat, "unsat\n");
            check(std::string(macro_finder) + quasi_macros + fmls + check_sat, "unsat\n");
            check(proofs + (std::string(macro_finder) + quasi_macros + fmls) + check_sat, "unsat\n");
        }
        // the default configuration turns the macro finder on for quantified problems with reals
        for (std::string const& fmls : { tc_macro, recfun_tc })
            check(fmls + "(declare-const e Real)(declare-const d Real)(assert (= (/ e d) 2.0))(check-sat)", "unsat\n");
        // the definition does not exclude the edge A -> B
        check(macro_finder + decls + def_r + "(assert ((_ transitive-closure r) A B))(check-sat)", "sat\n");
        check(quasi_macros + decls + "(assert (forall ((a N)) (not (r a C))))(assert ((_ transitive-closure r) A B))(check-sat)", "sat\n");
        check(macro_finder + decls + reach("B") + def_r + check_sat, "sat\n");
        check(macro_finder + recfun_array("(_ as-array f)", "1") + check_sat, "sat\n");
        check(macro_finder + recfun_array("((_ map f) a)", "8") + check_sat, "sat\n");
        // f stays a macro when it is referenced by an array: the macro is the interpretation of f in the model.
        // Without the macro the solver does not find a model of the quantifier.
        check(macro_finder + std::string("(declare-fun f (Int) Int)(declare-const a (Array Int Int))(declare-const b (Array Int Int))"
              "(assert (forall ((i Int)) (= (f i) (ite (> i 0) 7 i))))(assert (= (store b 0 0) ((_ map f) a)))"
              "(assert (= (select a 3) 5))(assert (= (select b 3) 7))(check-sat)"), "sat\n");
        // the closure in the model is the closure of r in the model
        check(macro_finder + decls + def_r2 + "(assert ((_ transitive-closure r) A B))(check-sat)"
              "(eval ((_ transitive-closure r) A C))(eval ((_ transitive-closure r) C A))(eval (r B C))", "sat\ntrue\nfalse\ntrue\n");
    }

    void tst_tactics() {
        for (char const* t : tactics) {
            std::string check_sat = std::string("(check-sat-using (then ") + t + " smt))";
            for (std::string const& fmls : { tc_macro, tc_neg, tc_quasi_macro, tc_chain1, tc_chain2, tc_chain3, as_array, as_array_chain, map,
                                             recfun_tc, recfun_tc_quasi }) {
                check(fmls + check_sat, "unsat\n");
                check(proofs + fmls + check_sat, "unsat\n");
            }
            check(decls + def_r + "(assert ((_ transitive-closure r) A B))" + check_sat, "sat\n");
        }
    }

    // reduce-args specializes a function for the values of its arguments, as r for (r A B) and (r A C).
    // A function that is referenced through a parameter of a declaration keeps its arguments.
    // ufbv runs reduce-args and the macro tactics.
    void tst_reduce_args() {
        std::string values = decls + "(assert (not (r A B)))(assert (not (r A C)))(assert (not (r A A)))" + tc_ac;
        std::string neg = decls + "(assert (r A B))(assert (not (r A C)))(assert (not ((_ transitive-closure r) A B)))";
        std::string map_values =
            "(declare-fun f (Int Int) Int)(declare-const a (Array Int Int))(declare-const b (Array Int Int))"
            "(assert (= (f 1 2) 3))(assert (= (f 1 4) 5))(assert (= (select a 0) 1))(assert (= (select b 0) 2))"
            "(assert (not (= (select ((_ map f) a b) 0) 3)))";
        for (char const* t : { "reduce-args", "reduce-args2", "ufbv" }) {
            std::string check_sat = std::string("(check-sat-using (then ") + t + " smt))";
            for (std::string const& fmls : { tc_quasi_macro, values, neg, map_values })
                check(fmls + check_sat, "unsat\n");
            check(decls + "(assert (r A B))(assert (r B C))" + tc_ac + check_sat, "sat\n");
            check(decls + "(assert (r A B))(assert (not (r A C)))" + tc_ac + check_sat, "sat\n");
        }
        // the rewriter drops the only application of p, so no function is specialized
        for (char const* t : { "reduce-args", "reduce-args2" })
            check(std::string("(declare-fun p (Int) Bool)(assert (ite true true (p 1)))(check-sat-using (then ") + t + " smt))", "sat\n");
        // r is still specialized when nothing refers to it through a parameter
        std::string applied = decls + "(assert (r A B))(assert (not (r A C)))";
        ENSURE(eval(applied + "(apply reduce-args)").find("(r A B)") == std::string::npos);
        ENSURE(eval(applied + tc_ac + "(apply reduce-args)").find("(r A B)") != std::string::npos);
    }

    // The reference and the definition are asserted in different rounds. push/pop makes the solver incremental
    // from the start. A function that is referenced by an earlier round cannot become a macro, and a reference
    // to a macro of an earlier round asserts the quantifier of the macro again, until the reference is popped.
    void tst_incremental() {
        std::string init = macro_finder + decls + "(push)(pop)";
        check(init + tc_ac + "(check-sat)" + def_r + "(check-sat)", "sat\nunsat\n");
        check(init + def_r + "(check-sat)" + tc_ac + "(check-sat)", "sat\nunsat\n");
        check(init + tc_ac + "(check-sat)(push)" + def_r + "(check-sat)(pop)(check-sat)(push)" + def_r + "(check-sat)(pop)(check-sat)",
              "sat\nunsat\nsat\nunsat\nsat\n");
        check(init + def_r + "(check-sat)(push)" + tc_ac + "(check-sat)(pop)(check-sat)(push)" + tc_ac + "(check-sat)(pop)(check-sat)",
              "sat\nunsat\nsat\nunsat\nsat\n");
        // the quantifier of r is asserted again with its proof, and with the macro g expanded
        check(proofs + init + def_r + "(check-sat)" + tc_ac + "(check-sat)", "sat\nunsat\n");
        check(init + "(assert (forall ((a N) (b N)) (= (r a b) (g a b))))" + def_g + "(check-sat)" + tc_ac + "(check-sat)", "sat\nunsat\n");
        check(proofs + init + "(assert (forall ((a N) (b N)) (= (r a b) (g a b))))" + def_g + "(check-sat)" + tc_ac + "(check-sat)", "sat\nunsat\n");
        check(init + not_tc_ac + "(check-sat)" + def_r2 + "(check-sat)", "sat\nunsat\n");
        check(init + def_r2 + "(check-sat)" + not_tc_ac + "(check-sat)", "sat\nunsat\n");
        // r is applied while it is referenced by the closure, and after the reference is popped
        check(init + def_r + "(check-sat)(push)(assert ((_ transitive-closure r) A B))(check-sat)(assert (r A C))(check-sat)(pop)"
              "(check-sat)(assert (r A C))(check-sat)", "sat\nsat\nunsat\nsat\nunsat\n");
    }

    // A solver with a simplifier is incremental. A round of the simplifier eliminates a function and records what
    // defines it in the model reconstruction trail: a formula of a later round that applies the function is
    // rewritten by the definition. A reference through a parameter is not an application. The trail asserts
    // what defines the function again and freezes the function, until the reference is popped.
    void tst_simplifier() {
        std::string decls_f = "(declare-fun f (Int) Int)(declare-const a (Array Int Int))";
        std::string tc_ab = "(assert ((_ transitive-closure r) A B))";
        for (char const* s : { "elim-predicates", "(and-then simplify elim-predicates)",
                               "(and-then simplify propagate-values solve-eqs elim-unconstrained elim-predicates reduce-args)" }) {
            std::string init = std::string("(set-simplifier ") + s + ")";
            // r is a macro of the first round
            check(init + decls + def_r + "(push)" + tc_ac + "(check-sat)(pop)(check-sat)", "unsat\nsat\n");
            check(init + decls + def_r + "(check-sat)" + tc_ac + "(check-sat)", "sat\nunsat\n");
            check(init + decls + def_r2 + "(check-sat)" + not_tc_ac + "(check-sat)", "sat\nunsat\n");
            // the reference is popped and asserted again, also in a nested scope and without a scope
            check(init + decls + def_r + "(check-sat)(push)" + tc_ac + "(check-sat)(pop)(check-sat)(push)(push)" + tc_ac +
                  "(check-sat)(pop)(check-sat)(pop)" + tc_ac + "(check-sat)", "sat\nunsat\nsat\nunsat\nsat\nunsat\n");
            // the definition is asserted in a scope
            check(init + decls + "(push)" + def_r + "(push)" + tc_ac + "(check-sat)(pop)(check-sat)(pop)" + tc_ac + "(check-sat)",
                  "unsat\nsat\nsat\n");
            // the reference is an assumption
            check(init + decls + def_r + "(check-sat)(check-sat-assuming (((_ transitive-closure r) A C)))(check-sat)"
                  "(check-sat-assuming (((_ transitive-closure r) A B)))", "sat\nunsat\nsat\nsat\n");
            // r is applied while it is referenced, and after the reference is popped. The model has the definition of r.
            check(init + decls + def_r + "(push)" + tc_ab + "(check-sat)(eval (r A B))(eval (r B A))(assert (r A C))(check-sat)(pop)"
                  "(check-sat)(eval (r A B))(assert (r A C))(check-sat)", "sat\ntrue\nfalse\nunsat\nsat\ntrue\nunsat\n");
            // r is defined by the macro g
            check(init + decls + "(assert (forall ((a N) (b N)) (= (r a b) (g a b))))" + def_g + "(check-sat)" + tc_ac + "(check-sat)",
                  "sat\nunsat\n");
            // the reference of the first round keeps r, as before
            check(init + decls + tc_ac + "(check-sat)(push)" + def_r + "(check-sat)(pop)(check-sat)", "sat\nunsat\nsat\n");
            // f is a macro of the first round: (f 0) is 1 and (f 7) is 8
            for (char const* ref : { "(assert (= (select (_ as-array f) 0) 5))",
                                     "(assert (= (select a 0) 7))(assert (= (select ((_ map f) a) 0) 5))" }) {
                check(init + decls_f + def_f + "(push)" + ref + "(check-sat)(pop)(check-sat)", "unsat\nsat\n");
                check(init + decls_f + def_f + "(check-sat)" + ref + "(check-sat)", "sat\nunsat\n");
            }
            // the model of the array has the definition of f
            check(init + decls_f + def_f + "(check-sat)(assert (= a (_ as-array f)))(assert (= (select a 0) 1))(check-sat)"
                  "(eval (select a 3))", "sat\nsat\n4\n");
        }
        std::string ep = "(set-simplifier elim-predicates)";
        // the arguments of the definition that is asserted again are in the order of the arguments of r
        check(ep + decls + def_r + "(check-sat)(assert ((_ transitive-closure r) B A))(check-sat)", "sat\nunsat\n");
        check(ep + decls + def_r + "(check-sat)" + tc_ab + "(check-sat)", "sat\nsat\n");
        // r is a quasi macro: (r x y) is (ite (= x y) true (r' x y)) for a fresh r'
        std::string refl = ep + decls + "(assert (forall ((x N)) (r x x)))(assert (r A B))";
        check(refl + "(push)(assert (not ((_ transitive-closure r) A B)))(check-sat)(pop)(check-sat)", "unsat\nsat\n");
        check(refl + "(check-sat)(assert (not ((_ transitive-closure r) C C)))(check-sat)", "sat\nunsat\n");
        // the definition that is asserted again depends on what the macro depends on
        std::string core = eval("(set-option :rlimit 100000)(set-option :produce-unsat-cores true)" + ep + decls +
            "(assert (! (forall ((a N) (b N)) (= (r a b) (and (= a A) (= b B)))) :named d1))(assert (! (= A A) :named d2))(check-sat)"
            "(assert (! ((_ transitive-closure r) A C) :named d3))(check-sat)(get-unsat-core)");
        ENSURE(core.find("sat\nunsat\n") == 0);
        ENSURE(core.find("d1") != std::string::npos && core.find("d3") != std::string::npos && core.find("d2") == std::string::npos);
        // A predicate that is eliminated by resolution has an interpretation in the trail, not a definition:
        // r is true everywhere. Its clauses are asserted again.
        std::string res = ep + decls + "(declare-const q Bool)(assert (or (r A B) q))";
        check(res + "(assert (or (r B C) q))(assert (not q))(push)" + not_tc_ac + "(check-sat)(pop)(check-sat)", "unsat\nsat\n");
        check(res + "(push)" + not_tc_ac + "(assert q)(check-sat)(pop)(check-sat)", "sat\nsat\n");
        // the entry of r is retired: the model has the value of r of the solver, not the interpretation
        check(res + "(push)(assert (not ((_ transitive-closure r) A B)))(check-sat)(eval (r A B))(pop)(check-sat)", "sat\nfalse\nsat\n");
        check(res + "(check-sat)(assert (not ((_ transitive-closure r) A B)))(check-sat)(eval q)", "sat\nsat\ntrue\n");
        // r is applied next to the reference: the application is not rewritten by the interpretation
        check(res + "(push)(assert (not ((_ transitive-closure r) A B)))(assert (not (r A B)))(check-sat)(eval q)(pop)(check-sat)",
              "sat\ntrue\nsat\n");
        // r is applied in the round before the reference: (r A B) is asserted when the reference comes
        std::string b_r = ep + decls + "(declare-const b Bool)(assert (or b (r B C)))(check-sat)(assert (r A B))(check-sat)";
        check(b_r + "(assert (not ((_ transitive-closure r) A B)))(check-sat)", "sat\nsat\nunsat\n");
        check(b_r + "(push)(assert ((_ transitive-closure r) A A))(check-sat)(assert (not (r A B)))(check-sat)(pop)(check-sat)",
              "sat\nsat\nsat\nunsat\nsat\n");
        // The clause of p that is asserted again applies q, which has an interpretation too:
        // the clause is not rewritten by the interpretation of q
        check(ep + "(declare-fun p (Int) Bool)(declare-fun q (Int) Bool)(assert (or (not (q 0)) (p 0)))(check-sat)"
              "(assert (not (select (_ as-array p) 0)))(check-sat)", "sat\nsat\n");
        // r is a conditioned macro, (r x y) is (ite (= y B) false (r' x y)), and the fresh r' has an interpretation:
        // the definition of r that is asserted again is not rewritten by it. c1 can be B.
        check(ep + decls + "(declare-const c1 N)(assert (forall ((x N)) (not (r x B))))(assert (r A A))(check-sat)"
              "(assert (not ((_ transitive-closure r) c1 A)))(check-sat)", "sat\nsat\n");
        // The binder of the definition that is asserted again has the sorts of the arguments in their order
        std::string mixed = ep + "(declare-fun f (Int Bool (_ BitVec 4)) Int)(declare-const h (Array Int Bool (_ BitVec 4) Int))"
            "(assert (forall ((i Int) (b Bool) (v (_ BitVec 4))) (= (f i b v) (ite b (+ i (bv2nat v)) (- i (bv2nat v))))))(check-sat)"
            "(assert (= h (_ as-array f)))(assert (= (select h 10 true #x3) 13))";
        check(mixed + "(assert (= (select h 10 false #x3) 7))(check-sat)(eval (f 1 true #x2))", "sat\nsat\n3\n");
        check(mixed + "(assert (= (select h 10 false #x3) 13))(check-sat)", "sat\nunsat\n");
        // randomizer renames r to a fresh function, it keeps r where the definition is asserted again
        std::string rnd = "(set-simplifier randomizer)" + decls + def_r;
        check(rnd + tc_ac + "(check-sat)", "unsat\n");
        check(rnd + "(push)" + tc_ac + "(check-sat)(pop)(check-sat)", "unsat\nsat\n");
        check(rnd + "(check-sat)(push)" + tc_ab + "(assert (r A B))(check-sat)(eval (r A B))(eval (r B A))(pop)" + tc_ac + "(check-sat)",
              "sat\nsat\ntrue\nfalse\nunsat\n");
        // it does not reuse the renaming of (f i) of the first round in the definition that is asserted again
        check("(set-simplifier randomizer)" + decls_f + def_f + "(push)(assert (= (select (_ as-array f) 0) 5))(check-sat)(pop)(check-sat)",
              "unsat\nsat\n");
        // The definition of f by its new name stays in the model converter: the new name is hidden from the model
        check("(set-simplifier randomizer)" + decls_f + def_f + "(check-sat)(assert (= (select (_ as-array f) 5) 6))(check-sat)"
              "(eval (f 5))(eval (f 7))", "sat\nsat\n6\n8\n");
        // f is referenced in the round that would rename it: it keeps its name
        std::string same_round = decls_f + "(declare-const c Int)(assert (= (select (_ as-array f) 5) c))" + def_f + "(check-sat)";
        check("(set-simplifier randomizer)" + same_round + "(eval c)(eval (f 7))", "sat\n6\n8\n");
        // and the definition of c by the reference is evaluated with the definition of f
        check("(set-simplifier (and-then randomizer elim-predicates))" + same_round + "(eval c)(eval (f 7))(assert (= c 7))(check-sat)",
              "sat\n6\n8\nunsat\n");
        // reduce-args: the entry of k has the formulas that were rewritten, they are asserted again
        std::string k = "(set-simplifier reduce-args)(declare-fun k (Int Int) Int)(declare-const x Int)(declare-const y Int)"
            "(declare-const h (Array Int Int Int))(assert (= (k 0 x) 1))(assert (= (k 0 y) 2))";
        std::string h = "(assert (= h (_ as-array k)))";
        check(k + "(push)" + h + "(assert (= (select h 0 x) 5))(check-sat)(pop)(check-sat)", "unsat\nsat\n");
        check(k + "(check-sat)" + h + "(assert (= (select h 0 x) 5))(check-sat)", "sat\nunsat\n");
        check(k + "(push)" + h + "(assert (= (select h 0 x) 1))(check-sat)(eval (k 0 x))(eval (select h 0 y))(pop)(check-sat)",
              "sat\n1\n2\nsat\n");
        check("(set-simplifier reduce-args)" + decls + "(assert (r A B))(assert (not (r A C)))"
              "(push)(assert (not ((_ transitive-closure r) A B)))(check-sat)(pop)(check-sat)", "unsat\nsat\n");
        // recfun-finder keeps a function that is referenced in the round of its definition
        std::string rf_decls = "(declare-fun f (Int) Int)(declare-const a (Array Int Int))(declare-const y Int)";
        std::string rf_def = "(assert (forall ((i Int)) (= (f i) (ite (<= i 0) 0 (+ 1 (f (- i 1)))))))";
        std::string rf = "(set-simplifier recfun-finder)" + rf_decls + rf_def;
        std::string a_5 = "(assert (= a (_ as-array f)))(assert (= (select a 2) 5))";
        check(rf + a_5 + "(check-sat)", "unsat\n");
        check("(set-simplifier (and-then recfun-finder elim-predicates))" + rf_decls + rf_def +
              "(assert (= y (select (_ as-array f) 2)))(assert (= y 5))(check-sat)", "unsat\n");
        // u is referenced: it keeps its definition by r, and r is defined by u. As recursive functions
        // with the definition of u asserted again the solver does not find the model.
        check("(set-simplifier recfun-finder)" + decls + "(declare-fun u (N) Bool)(declare-const b Bool)(declare-const c N)"
              "(assert (forall ((x N) (y N)) (= (r x y) (or b (u x)))))(assert (forall ((x N)) (= (u x) (r A x))))"
              "(assert (select (_ as-array u) c))(check-sat)(eval (u c))", "sat\ntrue\n");
        // The reference comes in a later round: the definition of f by the recursive function is asserted again,
        // and the simplifier does not rename f in it
        check(rf + "(push)" + a_5 + "(check-sat)(pop)(check-sat)", "unsat\nsat\n");
        // the definition of the trail has the arguments of g in their order: (g 5 1) is 51
        std::string rg = "(set-simplifier recfun-finder)(declare-fun g (Int Int) Int)(declare-const h (Array Int Int Int))"
            "(assert (forall ((i Int) (j Int)) (= (g i j) (ite (<= i 0) j (g (- i 1) (+ j 10))))))";
        check(rg + "(push)(assert (= h (_ as-array g)))(assert (= (select h 5 1) 15))(check-sat)(pop)(check-sat)", "unsat\nsat\n");
        // The pre-processing of the sat.smt solver eliminates macros with smt.macro_finder.
        // The solver and its pre-processing are set up when the script starts: the parameters are set before.
        scoped_macro_params _restore;
        Z3_global_param_set("sat.smt", "true");
        Z3_global_param_set("smt.macro_finder", "true");
        std::string guarded = decls_f + "(declare-const p Bool)" + def_f;
        check(guarded + "(push)(assert (=> p (= (select (_ as-array f) 0) 5)))(check-sat-assuming (p))(check-sat)(pop)(check-sat)",
              "unsat\nsat\nsat\n");
        check(guarded + "(push)(assert (= (select a 0) 7))(assert (=> p (= (select ((_ map f) a) 0) 5)))(check-sat-assuming (p))"
              "(check-sat)(pop)(check-sat)", "unsat\nsat\nsat\n");
    }

    // A solver that the API extends by a simplifier. The reference to r comes in a scope, after r is eliminated,
    // and it is the parameter of a parameter: tc is the closure of the closure of r.
    void tst_api_simplifier() {
        Z3_config cfg = Z3_mk_config();
        Z3_set_param_value(cfg, "rlimit", "1000000");
        Z3_context ctx = Z3_mk_context(cfg);
        Z3_del_config(cfg);
        Z3_set_error_handler(ctx, nullptr);
        Z3_symbol s_name = Z3_mk_string_symbol(ctx, "S");
        Z3_sort S = Z3_mk_uninterpreted_sort(ctx, s_name);
        Z3_sort dom[2] = { S, S };
        Z3_func_decl r = Z3_mk_func_decl(ctx, Z3_mk_string_symbol(ctx, "r"), 2, dom, Z3_mk_bool_sort(ctx));
        Z3_symbol decl_names[2] = { Z3_mk_string_symbol(ctx, "r"), Z3_mk_string_symbol(ctx, "tc") };
        Z3_func_decl parser_decls[2] = { r, Z3_mk_transitive_closure(ctx, Z3_mk_transitive_closure(ctx, r)) };
        // the only edge of r is x -> x
        Z3_ast_vector fmls = Z3_parse_smtlib2_string(ctx,
            "(declare-const x S)(declare-const y S)"
            "(assert (forall ((a S) (b S)) (= (r a b) (and (= a x) (= b x)))))(assert (distinct x y))(assert (tc x y))",
            1, &s_name, &S, 2, decl_names, parser_decls);
        Z3_ast_vector_inc_ref(ctx, fmls);
        ENSURE(Z3_get_error_code(ctx) == Z3_OK);
        ENSURE(Z3_ast_vector_size(ctx, fmls) == 3);
        Z3_solver s0 = Z3_mk_simple_solver(ctx);
        Z3_solver_inc_ref(ctx, s0);
        Z3_simplifier simp = Z3_mk_simplifier(ctx, "elim-predicates");
        Z3_simplifier_inc_ref(ctx, simp);
        Z3_solver s = Z3_solver_add_simplifier(ctx, s0, simp);
        Z3_solver_inc_ref(ctx, s);
        Z3_solver_assert(ctx, s, Z3_ast_vector_get(ctx, fmls, 0));
        Z3_solver_assert(ctx, s, Z3_ast_vector_get(ctx, fmls, 1));
        ENSURE(Z3_solver_check(ctx, s) == Z3_L_TRUE);
        Z3_solver_push(ctx, s);
        Z3_solver_assert(ctx, s, Z3_ast_vector_get(ctx, fmls, 2));
        ENSURE(Z3_solver_check(ctx, s) == Z3_L_FALSE);
        Z3_solver_pop(ctx, s, 1);
        ENSURE(Z3_solver_check(ctx, s) == Z3_L_TRUE);
        Z3_solver_dec_ref(ctx, s);
        Z3_simplifier_dec_ref(ctx, simp);
        Z3_solver_dec_ref(ctx, s0);
        Z3_ast_vector_dec_ref(ctx, fmls);
        Z3_del_context(ctx);
    }

    // The formulas are built by the API: the closure of a closure refers to r through the parameter of a parameter,
    // it has no SMT-LIB syntax. ref is the formula that refers to r, tc is the closure of the closure of r.
    // tracked: the assertions are tracked by the Booleans p and q. The simplifier replaces the tracked implications
    // by their consequences, so the definition of r reaches the tactic with a dependency on p,
    // and the unsat core has to contain p and q.
    // decls: further declarations, they precede the definition of r.
    void tst_api(char const* tactic, bool tracked, char const* ref_fml, char const* decls = "") {
        scoped_macro_params _restore;
        if (!tactic)
            Z3_global_param_set("smt.macro_finder", "true");
        Z3_config cfg = Z3_mk_config();
        if (tracked)
            Z3_set_param_value(cfg, "unsat_core", "true");
        Z3_context ctx = Z3_mk_context(cfg);
        Z3_del_config(cfg);
        Z3_set_error_handler(ctx, nullptr);
        Z3_symbol s_name = Z3_mk_string_symbol(ctx, "S");
        Z3_sort S = Z3_mk_uninterpreted_sort(ctx, s_name);
        Z3_sort B = Z3_mk_bool_sort(ctx);
        Z3_sort dom[2] = { S, S };
        Z3_func_decl r = Z3_mk_func_decl(ctx, Z3_mk_string_symbol(ctx, "r"), 2, dom, B);
        Z3_symbol decl_names[2] = { Z3_mk_string_symbol(ctx, "r"), Z3_mk_string_symbol(ctx, "tc") };
        Z3_func_decl parser_decls[2] = { r, Z3_mk_transitive_closure(ctx, Z3_mk_transitive_closure(ctx, r)) };
        // the only edge of r is x -> x
        std::string script = "(declare-const x S)(declare-const y S)";
        script += decls;
        script += "(assert (forall ((a S) (b S)) (= (r a b) (and (= a x) (= b x)))))(assert (and (distinct x y) ";
        script += ref_fml;
        script += "))";
        Z3_ast_vector fmls = Z3_parse_smtlib2_string(ctx, script.c_str(), 1, &s_name, &S, 2, decl_names, parser_decls);
        Z3_ast_vector_inc_ref(ctx, fmls);
        ENSURE(Z3_get_error_code(ctx) == Z3_OK);
        ENSURE(Z3_ast_vector_size(ctx, fmls) == 2);
        Z3_ast def = Z3_ast_vector_get(ctx, fmls, 0);
        Z3_ast ref = Z3_ast_vector_get(ctx, fmls, 1);
        Z3_solver s = nullptr;
        if (tactic) {
            // (then simplify propagate-values <tactic> smt)
            Z3_tactic t = nullptr;
            for (char const* name : { "smt", tactic, "propagate-values", "simplify" }) {
                Z3_tactic t1 = Z3_mk_tactic(ctx, name);
                Z3_tactic_inc_ref(ctx, t1);
                if (t) {
                    Z3_tactic t2 = Z3_tactic_and_then(ctx, t1, t);
                    Z3_tactic_inc_ref(ctx, t2);
                    Z3_tactic_dec_ref(ctx, t1);
                    Z3_tactic_dec_ref(ctx, t);
                    t1 = t2;
                }
                t = t1;
            }
            s = Z3_mk_solver_from_tactic(ctx, t);
            Z3_solver_inc_ref(ctx, s);
            Z3_tactic_dec_ref(ctx, t);
        }
        else {
            s = Z3_mk_simple_solver(ctx);
            Z3_solver_inc_ref(ctx, s);
        }
        if (tracked) {
            Z3_solver_assert_and_track(ctx, s, def, Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, "p"), B));
            Z3_solver_assert_and_track(ctx, s, ref, Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, "q"), B));
        }
        else {
            Z3_solver_assert(ctx, s, def);
            Z3_solver_assert(ctx, s, ref);
        }
        Z3_lbool res = Z3_solver_check(ctx, s);
        unsigned core_size = 0;
        if (tracked && res == Z3_L_FALSE) {
            Z3_ast_vector core = Z3_solver_get_unsat_core(ctx, s);
            Z3_ast_vector_inc_ref(ctx, core);
            core_size = Z3_ast_vector_size(ctx, core);
            Z3_ast_vector_dec_ref(ctx, core);
        }
        bool ok = res == Z3_L_FALSE && (!tracked || core_size == 2);
        if (!ok)
            std::cerr << (tactic ? tactic : "smt.macro_finder") << (tracked ? " tracked " : " ") << ref_fml
                      << ": result " << res << ", core size " << core_size << std::endl;
        ENSURE(ok);
        Z3_solver_dec_ref(ctx, s);
        Z3_ast_vector_dec_ref(ctx, fmls);
        Z3_del_context(ctx);
    }
}

void tst_macro_decl_parameter() {
    scoped_memory_max_size _memory("1024");
    tst_smt();
    tst_tactics();
    tst_reduce_args();
    tst_incremental();
    tst_simplifier();
    tst_api_simplifier();
    tst_api(nullptr, false, "(tc x y)");
    // the body of a recursive function refers to r through the parameter of a parameter
    tst_api(nullptr, false, "(>= n 0) (<= n 2) (reach x n)",
            "(declare-const n Int)(define-fun-rec reach ((a S) (k Int)) Bool (ite (<= k 0) (tc a y) (reach a (- k 1))))");
    for (char const* t : tactics) {
        tst_api(t, false, "(tc x y)");
        tst_api(t, true, "(tc x y)");
        // the expansion of a macro depends on its definition
        tst_api(t, true, "(r x y)");
    }
}
