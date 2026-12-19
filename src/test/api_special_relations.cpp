/*++
Copyright (c) 2025 Daily Test Coverage Improver

Module Name:

    api_special_relations.cpp

Abstract:

    Test API special relations functions

Author:

    Daily Test Coverage Improver 2025-09-17

Notes:

--*/
#include "api/z3.h"
#include "util/trace.h"
#include "util/debug.h"
#include <algorithm>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

// Quantified least and greatest elements of a partial order (#7592).
// The resource limit turns a diverging check into "unknown".
static void tst_quantified_partial_order() {
    Z3_config cfg = Z3_mk_config();
    Z3_context ctx = Z3_mk_context(cfg);
    Z3_del_config(cfg);

    std::string result = Z3_eval_smtlib2_string(ctx, R"(
        (set-option :rlimit 200000)
        (declare-sort T 0)
        (declare-const bot T)
        (declare-const top T)
        (declare-const x T)
        (declare-const y T)
        (define-fun leq ((a T) (b T)) Bool ((_ partial-order 0) a b))
        (assert (forall ((z T)) (leq bot z)))
        (push)
        (assert (leq bot x))
        (check-sat)
        (eval (leq bot x))
        (eval (leq x bot))
        (pop)
        (push)
        (assert (not (leq bot x)))
        (check-sat)
        (pop)
        (push)
        (assert (leq x bot))
        (assert (not (= x bot)))
        (check-sat)
        (pop)
        (assert (forall ((z T)) (leq z top)))
        (push)
        (assert (not (leq x y)))
        (assert (not (leq y x)))
        (check-sat)
        (eval (leq bot top))
        (eval (leq x top))
        (eval (leq top y))
        (eval (leq x y))
        (pop)
        (push)
        (assert (leq top x))
        (assert (leq y bot))
        (assert (not (leq x y)))
        (check-sat)
        (eval (= x top))
        (eval (= y bot))
        (pop)
        (assert (not (leq bot top)))
        (check-sat)
    )");
    ENSURE(result == "sat\ntrue\nfalse\nunsat\nunsat\nsat\ntrue\ntrue\nfalse\nfalse\nsat\ntrue\ntrue\nunsat\n");
    Z3_del_context(ctx);
}

static void tst_order_scopes(char const* order, bool combined_pop) {
    Z3_config cfg = Z3_mk_config();
    Z3_context ctx = Z3_mk_context(cfg);
    Z3_del_config(cfg);

    std::string input = R"(
        (declare-const f0 Bool)
        (declare-sort A 0)
        (define-fun f1 ((x A) (y A)) Bool ((_ )";
    input += order;
    input += R"( 0) x y))
        (assert (=> f0 (forall ((x A) (y A) (z A)) (f1 x y))))
        (push 1)
        (assert (not (forall ((x A) (y A) (z A)) (and (f1 x y) (f1 x z)))))
        (push 1)
        (check-sat)
    )";
    input += combined_pop ? "(pop 2)" : "(pop 1)(pop 1)";
    input += "(check-sat)";
    std::string result = Z3_eval_smtlib2_string(ctx, input.c_str());
    ENSURE(result == "sat\nsat\n");
    result = Z3_eval_smtlib2_string(ctx, R"(
        (declare-const a A)
        (declare-const b A)
        (assert ((_ linear-order 1) a b))
        (check-sat)
    )");
    ENSURE(result == "sat\n");
    Z3_del_context(ctx);
}

// (_ transitive-closure R) is the transitive (not reflexive) closure of R.
// TC abbreviates the closure of R in the scripts. The resource limit turns a diverging search into a failure.
static void tst_tc_script(char const* decls, char const* script, char const* expected) {
    Z3_config cfg = Z3_mk_config();
    Z3_context ctx = Z3_mk_context(cfg);
    Z3_del_config(cfg);
    // a command that needs a model after an answer other than sat is an error: it is part of the result.
    Z3_set_error_handler(ctx, [](Z3_context, Z3_error_code) {});
    std::string input = "(set-option :rlimit 500000)\n";
    input += decls;
    input += R"(
        (declare-fun R (S S) Bool)
        (define-fun TC ((x S) (y S)) Bool ((_ transitive-closure R) x y))
    )";
    input += script;
    std::string result = Z3_eval_smtlib2_string(ctx, input.c_str());
    if (result != expected)
        std::cout << input << "\nproduced: " << result << "expected: " << expected;
    ENSURE(result == expected);
    Z3_del_context(ctx);
}

// Z3Prover/z3#7167: forall x, y . TC(R)(x, y) over a finite domain sort with n elements.
static void tst_tc_finite_domain(unsigned n, bool empty_relation) {
    Z3_config cfg = Z3_mk_config();
    Z3_context ctx = Z3_mk_context(cfg);
    Z3_del_config(cfg);
    Z3_sort S = Z3_mk_finite_domain_sort(ctx, Z3_mk_string_symbol(ctx, "S"), n);
    Z3_sort domain[2] = { S, S };
    Z3_func_decl R = Z3_mk_func_decl(ctx, Z3_mk_string_symbol(ctx, "R"), 2, domain, Z3_mk_bool_sort(ctx));
    Z3_func_decl TC = Z3_mk_transitive_closure(ctx, R);
    Z3_ast x = Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, "x"), S);
    Z3_ast y = Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, "y"), S);
    Z3_app bound[2] = { Z3_to_app(ctx, x), Z3_to_app(ctx, y) };
    Z3_ast xy[2] = { x, y };
    Z3_solver s = Z3_mk_solver(ctx);
    Z3_solver_inc_ref(ctx, s);
    Z3_params p = Z3_mk_params(ctx);
    Z3_params_inc_ref(ctx, p);
    Z3_params_set_uint(ctx, p, Z3_mk_string_symbol(ctx, "rlimit"), 500000);
    Z3_solver_set_params(ctx, s, p);
    Z3_params_dec_ref(ctx, p);
    Z3_solver_assert(ctx, s, Z3_mk_forall_const(ctx, 0, 2, bound, 0, nullptr, Z3_mk_app(ctx, TC, 2, xy)));
    if (empty_relation)
        Z3_solver_assert(ctx, s, Z3_mk_forall_const(ctx, 0, 2, bound, 0, nullptr, Z3_mk_not(ctx, Z3_mk_app(ctx, R, 2, xy))));
    Z3_lbool r = Z3_solver_check(ctx, s);
    if (empty_relation) {
        ENSURE(r == Z3_L_FALSE);
    }
    else {
        ENSURE(r == Z3_L_TRUE);
        Z3_model m = Z3_solver_get_model(ctx, s);
        Z3_model_inc_ref(ctx, m);
        // the model of TC(R) is total and it is the transitive closure of the model of R.
        std::vector<bool> reach(n * n, false);
        for (unsigned i = 0; i < n; ++i) {
            for (unsigned j = 0; j < n; ++j) {
                Z3_ast ij[2] = { Z3_mk_unsigned_int64(ctx, i, S), Z3_mk_unsigned_int64(ctx, j, S) };
                Z3_ast v = nullptr;
                ENSURE(Z3_model_eval(ctx, m, Z3_mk_app(ctx, TC, 2, ij), true, &v));
                ENSURE(Z3_get_bool_value(ctx, v) == Z3_L_TRUE);
                ENSURE(Z3_model_eval(ctx, m, Z3_mk_app(ctx, R, 2, ij), true, &v));
                ENSURE(Z3_get_bool_value(ctx, v) != Z3_L_UNDEF);
                reach[i * n + j] = Z3_get_bool_value(ctx, v) == Z3_L_TRUE;
            }
        }
        for (unsigned k = 0; k < n; ++k)
            for (unsigned i = 0; i < n; ++i)
                for (unsigned j = 0; j < n; ++j)
                    if (reach[i * n + k] && reach[k * n + j])
                        reach[i * n + j] = true;
        for (bool b : reach)
            ENSURE(b);
        Z3_model_dec_ref(ctx, m);
    }
    Z3_solver_dec_ref(ctx, s);
    Z3_del_context(ctx);
}

// Closures with a base relation that is not uninterpreted: TC(TC(R)) and TC(P) for a partial order P.
// They cannot be written in SMT-LIB.
static void tst_tc_bases() {
    Z3_config cfg = Z3_mk_config();
    Z3_context ctx = Z3_mk_context(cfg);
    Z3_del_config(cfg);
    Z3_sort S = Z3_mk_uninterpreted_sort(ctx, Z3_mk_string_symbol(ctx, "S"));
    Z3_sort domain[2] = { S, S };
    Z3_func_decl R = Z3_mk_func_decl(ctx, Z3_mk_string_symbol(ctx, "R"), 2, domain, Z3_mk_bool_sort(ctx));
    Z3_func_decl TC = Z3_mk_transitive_closure(ctx, R);
    Z3_func_decl TC2 = Z3_mk_transitive_closure(ctx, TC);
    Z3_func_decl P = Z3_mk_partial_order(ctx, S, 0);
    Z3_func_decl TCP = Z3_mk_transitive_closure(ctx, P);
    Z3_ast a = Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, "a"), S);
    Z3_ast b = Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, "b"), S);
    Z3_ast c = Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, "c"), S);
    Z3_ast x = Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, "x"), S);
    Z3_ast y = Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, "y"), S);
    auto app = [&](Z3_func_decl f, Z3_ast u, Z3_ast v) { Z3_ast args[2] = { u, v }; return Z3_mk_app(ctx, f, 2, args); };
    auto forall_xy = [&](Z3_ast body) {
        Z3_app bound[2] = { Z3_to_app(ctx, x), Z3_to_app(ctx, y) };
        return Z3_mk_forall_const(ctx, 0, 2, bound, 0, nullptr, body);
    };
    // check the assertions, and that they evaluate to true in the model.
    auto check = [&](std::vector<Z3_ast> const& fmls, Z3_lbool expected) {
        Z3_solver s = Z3_mk_solver(ctx);
        Z3_solver_inc_ref(ctx, s);
        Z3_params p = Z3_mk_params(ctx);
        Z3_params_inc_ref(ctx, p);
        Z3_params_set_uint(ctx, p, Z3_mk_string_symbol(ctx, "rlimit"), 500000);
        Z3_solver_set_params(ctx, s, p);
        Z3_params_dec_ref(ctx, p);
        for (Z3_ast f : fmls)
            Z3_solver_assert(ctx, s, f);
        Z3_lbool r = Z3_solver_check(ctx, s);
        if (r != expected)
            std::cout << Z3_solver_to_string(ctx, s) << "\nproduced: " << r << " expected: " << expected
                      << " " << (r == Z3_L_UNDEF ? Z3_solver_get_reason_unknown(ctx, s) : "") << "\n";
        ENSURE(r == expected);
        if (r == Z3_L_TRUE) {
            Z3_model m = Z3_solver_get_model(ctx, s);
            Z3_model_inc_ref(ctx, m);
            for (Z3_ast f : fmls) {
                if (Z3_is_quantifier_forall(ctx, f))
                    continue;
                Z3_ast v = nullptr;
                ENSURE(Z3_model_eval(ctx, m, f, true, &v));
                if (Z3_get_bool_value(ctx, v) != Z3_L_TRUE)
                    std::cout << Z3_model_to_string(ctx, m) << "\n" << Z3_ast_to_string(ctx, f) << " evaluates to " << Z3_ast_to_string(ctx, v) << "\n";
                ENSURE(Z3_get_bool_value(ctx, v) == Z3_L_TRUE);
            }
            Z3_model_dec_ref(ctx, m);
        }
        Z3_solver_dec_ref(ctx, s);
    };

    // the closure is transitive: TC(TC(R)) = TC(R).
    check({ app(R, a, b), app(R, b, c), app(TC2, a, c), Z3_mk_not(ctx, app(TC2, c, a)), Z3_mk_not(ctx, app(TC2, a, a)) }, Z3_L_TRUE);
    check({ app(TC2, a, b), app(TC2, b, c), Z3_mk_not(ctx, app(TC, a, c)) }, Z3_L_FALSE);
    check({ app(TC2, a, b), Z3_mk_not(ctx, app(TC, a, b)) }, Z3_L_FALSE);
    check({ app(TC2, a, b), Z3_mk_not(ctx, app(TC2, b, a)), Z3_mk_not(ctx, app(TC, b, a)) }, Z3_L_TRUE);
    check({ app(TC2, a, b), forall_xy(Z3_mk_not(ctx, app(R, x, y))) }, Z3_L_FALSE);
    check({ app(TC2, a, b), app(TC, b, c), forall_xy(Z3_mk_implies(ctx, app(TC2, x, y), app(TC, x, y))) }, Z3_L_TRUE);

    // the closure of a partial order is the partial order, it is reflexive.
    check({ Z3_mk_not(ctx, app(TCP, a, a)) }, Z3_L_FALSE);
    check({ Z3_mk_not(ctx, app(TCP, a, b)), Z3_mk_eq(ctx, a, b) }, Z3_L_FALSE);
    check({ app(TCP, a, a), app(TCP, a, b) }, Z3_L_TRUE);
    check({ app(P, a, b), app(P, b, c), Z3_mk_not(ctx, app(TCP, a, c)) }, Z3_L_FALSE);
    check({ app(P, a, b), app(P, b, c), app(TCP, a, c), Z3_mk_not(ctx, app(TCP, c, a)) }, Z3_L_TRUE);
    check({ forall_xy(Z3_mk_not(ctx, app(TCP, x, y))) }, Z3_L_FALSE);
    // the atoms of P are created after b = a is asserted, the equality is added to P.
    check({ Z3_mk_not(ctx, app(TCP, b, a)), Z3_mk_or(ctx, 2, std::vector<Z3_ast>{ Z3_mk_eq(ctx, b, a), app(TCP, a, c) }.data()) }, Z3_L_TRUE);

    Z3_del_context(ctx);
}

// Z3Prover/z3#12070: the relation under the closure is defined by a quantifier.
// Over an infinite sort the relation has no finite table, and model-based instantiation of the definition
// does not terminate. The definition is solved as a macro when
// - no negative atom of a closure over the relation is assigned,
// - no quantifier mentions a closure over the relation,
// - the closure of the table together with the pairs of the macro is the closure of the relation in the model.
// Otherwise the table is searched by instantiation, as without a macro.
static void tst_tc_defined_relation() {
    char const* ints  = "(define-sort S () Int) (declare-const a S) (declare-const b S) (declare-const c S)";
    char const* reals = "(define-sort S () Real) (declare-const a S) (declare-const b S) (declare-const c S)";
    char const* bv32  = "(define-sort S () (_ BitVec 32)) (declare-const a S) (declare-const b S)";
    char const* enum3 = "(declare-datatypes ((S 0)) (((a) (b) (c)))) (declare-const d S)";
    char const* usort = "(declare-sort S 0) (declare-const a S) (declare-const b S) (declare-const c S)";
    auto def = [](char const* body) { return std::string("(assert (forall ((x S) (y S)) (= (R x y) ") + body + ")))"; };
    std::string lt = def("(< x y)"), succ = def("(= y (+ x 1))"), edge = def("(and (= x 0) (= y 1))");
    std::string ab_bc = def("(or (and (= x a) (= y b)) (and (= x b) (= y c)))");
    auto check = [](char const* decls, std::string const& script, char const* expected) { tst_tc_script(decls, script.c_str(), expected); };

    // the input of the issue: a tree order next to the closure of x < y.
    check(ints, lt + "(assert (TC 1 b)) (assert (not ((_ tree-order 0) 0 a))) (check-sat)", "sat\n");
    // a transitive relation is its closure, also on the pairs that are not asserted.
    check(ints, lt + "(assert (TC 1 b)) (check-sat) (eval (TC 1 b)) (eval (< 1 b)) (eval (TC 1 5)) (eval (TC 5 1))", "sat\ntrue\ntrue\ntrue\nfalse\n");
    check(reals, lt + "(assert (TC a b)) (assert (TC b c)) (check-sat) (eval (and (< a b) (< b c) (TC a c)))", "sat\ntrue\n");
    // the sort is finite, the relation has 2^63 - 2^31 pairs.
    check(bv32, def("(bvult x y)") + "(assert (TC a #x00000005)) (check-sat) (eval (TC #x00000001 #x00000007)) (eval (TC #x00000007 #x00000001))",
          "sat\ntrue\nfalse\n");
    check(ints, edge + "(assert (TC a b)) (check-sat) (eval (and (= a 0) (= b 1)))", "sat\ntrue\n");
    // the atoms of R that the search assigns have to agree with the definition.
    check(ints, edge + "(assert (TC a b)) (assert (not (= a 0))) (check-sat)", "unsat\n");
    // a negative atom of the closure: the definition is instantiated.
    check(ints, edge + "(assert (not (TC 0 1))) (check-sat)", "unsat\n");
    check(ints, edge + "(assert (not (TC 1 0))) (assert (TC a b)) (check-sat) (eval (TC 1 0))", "sat\nfalse\n");
    check(ints, edge + "(assert (TC a b)) (check-sat) (assert (not (TC 0 1))) (check-sat)", "sat\nunsat\n");
    // a quantifier over the closure
    check(ints, edge + "(assert (forall ((x S)) (not (TC x 1)))) (check-sat)", "unsat\n");
    check(ints, edge + "(assert (forall ((x S)) (not (TC x 0)))) (assert (TC a b)) (check-sat) (eval (TC 0 1))", "sat\ntrue\n");
    // the relation is not transitive and the closure of the table lacks (a, c): the table is searched.
    check(enum3, ab_bc + "(assert (TC a d)) (check-sat) (eval (TC a c)) (eval (TC c a))", "sat\ntrue\nfalse\n");
    check(usort, "(assert (distinct a b c))" + ab_bc + "(assert (TC a b)) (check-sat) (eval (TC a c)) (eval (TC c a))", "sat\ntrue\nfalse\n");
    // The pairs of the elements other than a and b are not closed: the macro is taken back and the table is searched.
    // The macro solvers then start again from all quantifiers, also from those that do not mention R.
    std::string rest = def("(or (and (= x a) (= y b)) (and (distinct x a) (distinct x b) (distinct y a) (distinct y b) (distinct x y)))");
    check(usort, "(assert (distinct a b c))" + rest + "(assert (TC a b)) (check-sat) (eval (TC a b)) (eval (TC b a))", "sat\ntrue\nfalse\n");
    check(usort, "(assert (distinct a b c))" + rest + "(assert (TC a b)) (declare-fun k (Int) Int) (declare-const n Int)"
          "(assert (forall ((x Int)) (= (k x) (* 2 x)))) (assert (forall ((x Int)) (= (+ (k x) (k (- x))) 0))) (assert (> (k n) 1000))"
          "(check-sat) (eval (TC a b)) (eval (k 7))", "sat\ntrue\n14\n");
    // A function of the definition that has no else case in the candidate model: the test of the closure
    // knows its entries only, and it leaves the function as it is, the quantifier of h still defines it.
    std::string h_def = "(declare-fun h (S) S) (assert (forall ((x S)) (= (h x) (ite (= x 0) 5 (ite (= x 1) 7 9)))))";
    check(ints, h_def + def("(and (= x 0) (= y 1) (< (h x) (h y)))") + "(assert (TC 0 b)) (check-sat) (eval (and (= b 1) (= (h 3) 9)))", "sat\ntrue\n");
    check(ints, h_def + def("(< (h x) (h y))") + "(assert (TC 0 b)) (assert (= a (ite (TC 0 1) 1 2))) (assert (= c (ite (TC 1 0) 1 2)))"
          "(check-sat) (eval (and (= a 1) (= c 2) (= (h 3) 9)))", "sat\ntrue\n");

    // y = x + 1 is not transitive. The table { (0, 1) } with the pairs of the macro lacks (0, 5):
    // a model with this closure gives a the value 2, and a = 2 is unsat. There is no answer, or a is 1.
    // The same next to a relation that is its own closure, in both orders: each closure is checked on its own.
    char const* decls2 = "(declare-fun R (S S) Bool) (define-fun TC ((x S) (y S)) Bool ((_ transitive-closure R) x y))"
                         "(declare-fun Q (S S) Bool) (define-fun TCQ ((x S) (y S)) Bool ((_ transitive-closure Q) x y))";
    char const* lt_q = "(assert (forall ((x S) (y S)) (= (Q x y) (< x y))))";
    char const* succ_q = "(assert (forall ((x S) (y S)) (= (Q x y) (= y (+ x 1)))))";
    std::string inputs[3] = {
        succ + "(assert (TC 0 1)) (assert (= a (ite (TC 0 5) 1 2)))",
        succ + lt_q + "(assert (TCQ 0 1)) (assert (TC 0 1)) (assert (= a (ite (TC 0 5) 1 2)))",
        lt + succ_q + "(assert (TC 0 1)) (assert (TCQ 0 1)) (assert (= a (ite (TCQ 0 5) 1 2)))"
    };
    for (std::string const& fmls : inputs) {
        Z3_config cfg = Z3_mk_config();
        Z3_context ctx = Z3_mk_context(cfg);
        Z3_del_config(cfg);
        // get-value is an error when there is no model.
        Z3_set_error_handler(ctx, [](Z3_context, Z3_error_code) {});
        std::string input = std::string("(set-option :rlimit 500000)") + ints + decls2 + fmls + "(check-sat) (get-value (a))";
        std::string result = Z3_eval_smtlib2_string(ctx, input.c_str());
        bool ok = result.find("unknown\n") == 0 || result == "sat\n((a 1))\n";
        if (!ok)
            std::cout << input << "\nproduced: " << result;
        ENSURE(ok);
        Z3_del_context(ctx);
    }

    // A test of the closure that is not decided counts as a failed test. R x y = (x * y = #x3b) over 8 bits has
    // the pairs (1, #x3b) and (#x3b, 1): (1, 1) is in the closure and a = 1 in every model. The table { (1, #x3b) }
    // with the pairs of the macro lacks (1, 1), and the limit of one conflict leaves the test without an answer.
    {
        Z3_config cfg = Z3_mk_config();
        Z3_context ctx = Z3_mk_context(cfg);
        Z3_del_config(cfg);
        Z3_solver s = Z3_mk_solver(ctx);
        Z3_solver_inc_ref(ctx, s);
        Z3_params p = Z3_mk_params(ctx);
        Z3_params_inc_ref(ctx, p);
        Z3_params_set_uint(ctx, p, Z3_mk_string_symbol(ctx, "max_conflicts"), 1);
        Z3_params_set_uint(ctx, p, Z3_mk_string_symbol(ctx, "rlimit"), 500000);
        Z3_solver_set_params(ctx, s, p);
        Z3_params_dec_ref(ctx, p);
        Z3_solver_from_string(ctx, s, R"(
            (define-sort S () (_ BitVec 8))
            (declare-fun R (S S) Bool)
            (declare-const a Int)
            (assert (forall ((x S) (y S)) (= (R x y) (= (bvmul x y) #x3b))))
            (assert ((_ transitive-closure R) #x01 #x3b))
            (assert (= a (ite ((_ transitive-closure R) #x01 #x01) 1 2)))
        )");
        Z3_lbool r = Z3_solver_check(ctx, s);
        if (r == Z3_L_TRUE) {
            Z3_model m = Z3_solver_get_model(ctx, s);
            Z3_model_inc_ref(ctx, m);
            Z3_ast v = nullptr;
            int val = 0;
            ENSURE(Z3_model_eval(ctx, m, Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, "a"), Z3_mk_int_sort(ctx)), true, &v));
            ENSURE(Z3_get_numeral_int(ctx, v, &val));
            if (val != 1)
                std::cout << Z3_solver_to_string(ctx, s) << "\n" << Z3_model_to_string(ctx, m) << "\n";
            ENSURE(val == 1);
            Z3_model_dec_ref(ctx, m);
        }
        ENSURE(r != Z3_L_FALSE);
        Z3_solver_dec_ref(ctx, s);
        Z3_del_context(ctx);
    }

    Z3_config cfg = Z3_mk_config();
    Z3_context ctx = Z3_mk_context(cfg);
    Z3_del_config(cfg);

    // TC(TC(R)) next to TC(R), with R x y = x < y. They cannot be written in SMT-LIB.
    Z3_sort I = Z3_mk_int_sort(ctx);
    Z3_sort domain[2] = { I, I };
    Z3_func_decl R = Z3_mk_func_decl(ctx, Z3_mk_string_symbol(ctx, "R"), 2, domain, Z3_mk_bool_sort(ctx));
    Z3_func_decl TC = Z3_mk_transitive_closure(ctx, R);
    Z3_func_decl TC2 = Z3_mk_transitive_closure(ctx, TC);
    Z3_ast x = Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, "x"), I);
    Z3_ast y = Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, "y"), I);
    auto num = [&](int i) { return Z3_mk_int(ctx, i, I); };
    auto app = [&](Z3_func_decl f, Z3_ast u, Z3_ast v) { Z3_ast args[2] = { u, v }; return Z3_mk_app(ctx, f, 2, args); };
    Z3_app bound[2] = { Z3_to_app(ctx, x), Z3_to_app(ctx, y) };
    Z3_ast lt_def = Z3_mk_forall_const(ctx, 0, 2, bound, 0, nullptr, Z3_mk_iff(ctx, app(R, x, y), Z3_mk_lt(ctx, x, y)));
    // check the assertions, and that the formulas of evals are true in the model.
    auto check_api = [&](std::vector<Z3_ast> const& fmls, Z3_lbool expected, std::vector<Z3_ast> const& evals) {
        Z3_solver s = Z3_mk_solver(ctx);
        Z3_solver_inc_ref(ctx, s);
        Z3_params p = Z3_mk_params(ctx);
        Z3_params_inc_ref(ctx, p);
        Z3_params_set_uint(ctx, p, Z3_mk_string_symbol(ctx, "rlimit"), 500000);
        Z3_solver_set_params(ctx, s, p);
        Z3_params_dec_ref(ctx, p);
        for (Z3_ast f : fmls)
            Z3_solver_assert(ctx, s, f);
        Z3_lbool r = Z3_solver_check(ctx, s);
        if (r != expected)
            std::cout << Z3_solver_to_string(ctx, s) << "\nproduced: " << r << " expected: " << expected << "\n";
        ENSURE(r == expected);
        if (r == Z3_L_TRUE) {
            Z3_model m = Z3_solver_get_model(ctx, s);
            Z3_model_inc_ref(ctx, m);
            for (Z3_ast f : evals) {
                Z3_ast v = nullptr;
                ENSURE(Z3_model_eval(ctx, m, f, true, &v));
                if (Z3_get_bool_value(ctx, v) != Z3_L_TRUE)
                    std::cout << Z3_model_to_string(ctx, m) << "\n" << Z3_ast_to_string(ctx, f) << " evaluates to " << Z3_ast_to_string(ctx, v) << "\n";
                ENSURE(Z3_get_bool_value(ctx, v) == Z3_L_TRUE);
            }
            Z3_model_dec_ref(ctx, m);
        }
        Z3_solver_dec_ref(ctx, s);
    };
    // both closures are extended with R.
    check_api({ lt_def, app(TC2, num(0), num(1)), app(TC, num(1), num(3)) }, Z3_L_TRUE,
              { app(TC2, num(0), num(3)), app(TC2, num(5), num(7)), app(TC, num(5), num(7)), Z3_mk_not(ctx, app(TC2, num(3), num(0))) });
    // R has the pairs (0, 1) and (2, 3), it is its closure.
    Z3_ast a = Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, "a"), I);
    Z3_ast b = Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, "b"), I);
    auto pair = [&](int i, int j) { Z3_ast args[2] = { Z3_mk_eq(ctx, x, num(i)), Z3_mk_eq(ctx, y, num(j)) }; return Z3_mk_and(ctx, 2, args); };
    Z3_ast pairs[2] = { pair(0, 1), pair(2, 3) };
    Z3_ast edges_def = Z3_mk_forall_const(ctx, 0, 2, bound, 0, nullptr, Z3_mk_iff(ctx, app(R, x, y), Z3_mk_or(ctx, 2, pairs)));
    // a negative atom of one closure fixes R for the other closure as well.
    check_api({ edges_def, app(TC2, num(0), num(1)), Z3_mk_not(ctx, app(TC, num(2), num(3))) }, Z3_L_FALSE, {});
    check_api({ edges_def, app(TC, num(0), num(1)), Z3_mk_not(ctx, app(TC2, num(2), num(3))) }, Z3_L_FALSE, {});
    check_api({ edges_def, app(TC2, a, b), Z3_mk_not(ctx, app(TC, num(1), num(0))) }, Z3_L_TRUE,
              { app(TC2, a, b), app(TC, a, b), Z3_mk_not(ctx, app(TC, num(1), num(0))) });
    // a quantifier over the closure of the closure fixes R.
    Z3_ast no_pred_of_0 = Z3_mk_forall_const(ctx, 0, 1, bound, 0, nullptr, Z3_mk_not(ctx, app(TC2, x, num(0))));
    check_api({ edges_def, no_pred_of_0, app(TC, a, b) }, Z3_L_TRUE, { app(TC2, a, b), app(TC, a, b) });
    // a partial order under a closure is not defined by a macro: x < y is not reflexive.
    Z3_func_decl P = Z3_mk_partial_order(ctx, I, 0);
    Z3_func_decl TCP = Z3_mk_transitive_closure(ctx, P);
    Z3_ast lt_def_p = Z3_mk_forall_const(ctx, 0, 2, bound, 0, nullptr, Z3_mk_iff(ctx, app(P, x, y), Z3_mk_lt(ctx, x, y)));
    check_api({ lt_def_p, app(TCP, num(0), num(1)) }, Z3_L_FALSE, {});

    Z3_del_context(ctx);
}

static void tst_transitive_closure() {
    tst_tc_bases();
    tst_tc_defined_relation();

    for (unsigned n = 1; n <= 4; ++n) {
        tst_tc_finite_domain(n, false);
        tst_tc_finite_domain(n, true);
    }

    char const* usort = "(declare-sort S 0) (declare-const a S) (declare-const b S) (declare-const c S)";
    char const* enum1 = "(declare-datatypes ((S 0)) (((a)))) (declare-const c S)";
    char const* enum3 = "(declare-datatypes ((S 0)) (((a) (b) (c)))) (declare-const d S)";
    char const* bv1   = "(define-sort S () (_ BitVec 1))";

    // quantified closures are solved by model-based instantiation: the model of TC is the closure of the model of R.
    char const* total = "(assert (forall ((x S) (y S)) (TC x y))) (check-sat)";
    char const* total_empty = "(assert (forall ((x S) (y S)) (TC x y))) (assert (forall ((x S) (y S)) (not (R x y)))) (check-sat)";
    for (char const* decls : { usort, enum1, enum3, bv1 }) {
        tst_tc_script(decls, total, "sat\n");
        tst_tc_script(decls, total_empty, "unsat\n");
    }
    tst_tc_script(enum3, "(assert (forall ((x S) (y S)) (TC x y))) (check-sat) (eval (and (TC a a) (TC a b) (TC c a)))", "sat\ntrue\n");
    tst_tc_script(usort, "(assert (R a b)) (assert (R b c)) (assert (forall ((x S)) (not (TC x x)))) (check-sat) (eval (TC a c)) (eval (TC c a))", "sat\ntrue\nfalse\n");
    tst_tc_script(usort, "(assert (R a b)) (assert (R b c)) (assert (R c a)) (assert (forall ((x S)) (not (TC x x)))) (check-sat)", "unsat\n");
    tst_tc_script(usort, "(assert (not (TC c a))) (assert (= c a)) (assert (forall ((x S) (y S)) (TC x y))) (check-sat)", "unsat\n");
    // R cannot be completed to the total relation by a macro: TC a b is false.
    tst_tc_script(usort, "(assert (not (TC a b))) (assert (forall ((x S) (y S)) (R x y))) (check-sat)", "unsat\n");

    // the closure is not reflexive
    tst_tc_script(usort, "(assert (not (TC a a))) (check-sat) (eval (TC a a))", "sat\nfalse\n");
    tst_tc_script(usort, "(assert (not (TC a b))) (assert (= a b)) (check-sat)", "sat\n");
    tst_tc_script(usort, "(assert (TC a a)) (assert (forall ((x S) (y S)) (not (R x y)))) (check-sat)", "unsat\n");
    tst_tc_script(usort, "(assert (TC a b)) (assert (TC b c)) (assert (not (TC a c))) (check-sat)", "unsat\n");
    tst_tc_script(usort, "(assert (R a b)) (assert (not (TC b a))) (check-sat) (eval (R b a)) (eval (TC a b)) (eval (TC a a))", "sat\nfalse\ntrue\nfalse\n");

    // d is merged with a during search: a does not get to use the theory variable of d.
    tst_tc_script(enum3, "(assert (R a b)) (assert (not (TC d b))) (check-sat)", "sat\n");
    // next(a, a) cannot be different from a, but only if TC a a is true.
    tst_tc_script(enum1, "(assert (forall ((x S) (y S)) (or (not (TC x y)) (and (not (R c x)) (TC x y))))) (check-sat)", "sat\n");
    tst_tc_script(enum1, "(assert (not (R c a))) (assert (TC a a)) (check-sat)", "unsat\n");
}

// Tree orders (#12070): partial orders where the predecessors of an element are linearly ordered,
//    R(x,z) & R(y,z) => R(x,y) | R(y,x).
// R abbreviates the tree order with index 0 over S. The script ends with a check-sat and evaluations.
// With check_model, R is then evaluated on all pairs of the terms and the result is checked to be
// a tree order on the values of the terms. The resource limit turns a diverging search into a failure.
static void tst_tree_order_script(char const* decls, std::vector<std::string> const& terms, char const* script, char const* expected, bool check_model) {
    Z3_config cfg = Z3_mk_config();
    Z3_context ctx = Z3_mk_context(cfg);
    Z3_del_config(cfg);
    std::string input = "(set-option :rlimit 500000)\n";
    input += decls;
    input += "(define-fun R ((x S) (y S)) Bool ((_ tree-order 0) x y))\n";
    input += script;
    unsigned n = terms.size();
    if (check_model)
        for (unsigned i = 0; i < n; ++i)
            for (unsigned j = 0; j < n; ++j)
                input += "(eval (R " + terms[i] + " " + terms[j] + ") :completion true)(eval (= " + terms[i] + " " + terms[j] + ") :completion true)\n";
    std::string result = Z3_eval_smtlib2_string(ctx, input.c_str());
    std::string prefix(expected);
    bool ok = result.compare(0, prefix.size(), prefix) == 0 && (check_model || result.size() == prefix.size());
    std::vector<bool> leq, eq;
    if (ok && check_model) {
        size_t pos = prefix.size();
        for (unsigned i = 0; ok && i < 2 * n * n; ++i) {
            size_t end = result.find('\n', pos);
            std::string v = result.substr(pos, end == std::string::npos ? end : end - pos);
            ok = end != std::string::npos && (v == "true" || v == "false");
            (i % 2 == 0 ? leq : eq).push_back(v == "true");
            pos = end + 1;
        }
        ok = ok && pos == result.size();
        auto R = [&](unsigned i, unsigned j) { return leq[i * n + j]; };
        auto E = [&](unsigned i, unsigned j) { return eq[i * n + j]; };
        for (unsigned i = 0; ok && i < n; ++i) {
            for (unsigned j = 0; ok && j < n; ++j) {
                ok = (!E(i, j) || R(i, j)) && (!R(i, j) || !R(j, i) || E(i, j));
                for (unsigned k = 0; ok && k < n; ++k)
                    ok = (!R(i, j) || !R(j, k) || R(i, k)) && (!R(i, k) || !R(j, k) || R(i, j) || R(j, i));
            }
        }
    }
    if (!ok)
        std::cout << input << "\nproduced: " << result << "expected: " << expected << "\n";
    ENSURE(ok);
    Z3_del_context(ctx);
}

// The script is unsatisfiable and the unsat core is the given set of names.
// Every proper subset of the core is satisfiable in the scripts: the core does not depend on the search.
static void tst_special_relations_core(std::string const& script, std::vector<std::string> core) {
    Z3_config cfg = Z3_mk_config();
    Z3_context ctx = Z3_mk_context(cfg);
    Z3_del_config(cfg);
    std::string input = "(set-option :rlimit 500000)\n(set-option :produce-unsat-cores true)\n" + script + "(check-sat) (get-unsat-core)\n";
    std::string result = Z3_eval_smtlib2_string(ctx, input.c_str());
    std::string prefix = "unsat\n(";
    bool ok = result.compare(0, prefix.size(), prefix) == 0 && result.size() >= prefix.size() + 2 && result.compare(result.size() - 2, 2, ")\n") == 0;
    std::vector<std::string> names;
    if (ok) {
        std::istringstream is(result.substr(prefix.size(), result.size() - prefix.size() - 2));
        for (std::string name; is >> name; )
            names.push_back(name);
        std::sort(names.begin(), names.end());
        std::sort(core.begin(), core.end());
        ok = names == core;
    }
    if (!ok)
        std::cout << input << "\nproduced: " << result << "\n";
    ENSURE(ok);
    Z3_del_context(ctx);
}

static void tst_tree_order() {
    char const* usort = "(declare-sort S 0) (declare-const a S) (declare-const b S) (declare-const c S) (declare-const d S)"
                        "(declare-const e S) (declare-const g S) (declare-const h S) (declare-fun f (S) S) (declare-const p Bool)\n";
    char const* enum4 = "(declare-datatypes ((S 0)) (((e0) (e1) (e2) (e3)))) (declare-const a S) (declare-const b S) (declare-fun f (S) S)\n";
    std::vector<std::string> uterms = { "a", "b", "c", "d", "e", "g", "h", "(f a)", "(f b)" };
    char const* ints  = "(define-sort S () Int) (declare-const a S) (declare-const b S) (declare-const c S)\n";
    std::vector<std::string> eterms = { "e0", "e1", "e2", "e3", "a", "b", "(f a)", "(f e0)" };
    std::vector<std::string> iterms = { "0", "1", "a", "b", "c", "(- b a)", "(+ c 1)" };
    auto usat = [&](char const* script, char const* expected) { tst_tree_order_script(usort, uterms, script, expected, true); };
    auto uunsat = [&](char const* script) { tst_tree_order_script(usort, uterms, script, "unsat\n", false); };
    auto esat = [&](char const* script, char const* expected) { tst_tree_order_script(enum4, eterms, script, expected, true); };
    auto eunsat = [&](char const* script) { tst_tree_order_script(enum4, eterms, script, "unsat\n", false); };
    auto isat = [&](char const* script, char const* expected) { tst_tree_order_script(ints, iterms, script, expected, true); };
    auto iunsat = [&](char const* script) { tst_tree_order_script(ints, iterms, script, "unsat\n", false); };

    // a = c by antisymmetry, d is a second predecessor of the class: the model builder failed to verify an edge.
    usat("(assert (R c a)) (assert (R d a)) (assert (R a c)) (check-sat) (eval (R d c)) (eval (= a c))", "sat\ntrue\ntrue\n");
    esat("(assert (R e2 a)) (assert (R e0 a)) (assert (R a e2)) (check-sat) (eval (R e0 e2)) (eval (R e2 e0))", "sat\ntrue\nfalse\n");
    usat("(assert (not (R c a))) (assert (R a b)) (assert (R a c)) (assert (R b a)) (assert (R d a)) (check-sat) (eval (R d c)) (eval (R c d))",
         "sat\ntrue\nfalse\n");
    // predecessors that are attached to different members of a class
    usat("(assert (R a (f c))) (assert (R d (f b))) (assert (= (f b) (f c))) (assert (not (R a d))) (check-sat) (eval (R d a))", "sat\ntrue\n");

    // reflexivity and transitivity, modulo equalities
    uunsat("(assert (not (R a a))) (check-sat)");
    uunsat("(assert (= (f a) (f b))) (assert (not (R (f a) (f b)))) (check-sat)");
    uunsat("(assert (R a b)) (assert (R b c)) (assert (not (R a c))) (check-sat)");
    uunsat("(assert (R a (f c))) (assert (R (f b) d)) (assert (= (f b) (f c))) (assert (not (R a d))) (check-sat)");
    // a = b = c by antisymmetry
    uunsat("(assert (R a c)) (assert (R c b)) (assert (R b a)) (assert (not (R a b))) (check-sat)");
    uunsat("(assert (R a b)) (assert (R b a)) (assert (distinct a b)) (check-sat)");
    eunsat("(assert (R e0 a)) (assert (R a e1)) (assert (R e1 e0)) (check-sat)");
    // b is one of the constructors: e1 is excluded by reflexivity, e0 by the asserted atom.
    esat("(assert (R e0 e1)) (assert (not (R b e1))) (check-sat) (eval (R b e1)) (eval (or (= b e2) (= b e3)))", "sat\nfalse\ntrue\n");

    // elements without a common successor are not ordered
    usat("(assert (R b c)) (assert (not (R a b))) (assert (not (R b a))) (check-sat) (eval (R a b)) (eval (R b a)) (eval (R b c))",
         "sat\nfalse\nfalse\ntrue\n");
    usat("(assert (R a b)) (assert (R a c)) (assert (not (R b c))) (assert (not (R c b))) (check-sat) (eval (or (R b c) (R c b)))", "sat\nfalse\n");
    // elements with a common successor are ordered
    uunsat("(assert (R b a)) (assert (R c a)) (assert (not (R b c))) (assert (not (R c b))) (check-sat)");
    uunsat("(assert (R b a)) (assert (R c d)) (assert (R a e)) (assert (R d e)) (assert (not (R b c))) (assert (not (R c b))) (check-sat)");
    // c <= b follows from (not (R b c)), then d is a common successor of c and e
    uunsat("(assert (R b a)) (assert (R c a)) (assert (R b d)) (assert (R e d)) (assert (not (R c e))) (assert (not (R e c))) (assert (not (R b c))) (check-sat)");
    uunsat("(assert (R b a)) (assert (R c a)) (assert (R b d)) (assert (R e d)) (assert (not (R b c))) (assert (not (R c e))) (assert (not (R e c))) (check-sat)");
    usat("(assert (R b a)) (assert (R c a)) (assert (R b d)) (assert (R e d)) (assert (not (R c e))) (assert (not (R b c))) (check-sat)"
         "(eval (R c b)) (eval (R e c))", "sat\ntrue\ntrue\n");

    // the predecessors c, d of e are ordered, c <= d is excluded by (not (R a b)): d <= c, and then d <= a <= c.
    usat("(assert (R a c)) (assert (R d b)) (assert (not (R a b))) (assert (R c e)) (assert (R d e)) (check-sat)"
         "(eval (R a b)) (eval (R d c)) (eval (R d a))", "sat\nfalse\ntrue\ntrue\n");
    // two chained copies: the predecessors h, (f a) of (f b) are ordered as well, (f a) <= h, and then (f a) <= g.
    usat("(assert (R a c)) (assert (R d b)) (assert (not (R a b))) (assert (R c e)) (assert (R d e)) (assert (R e g))"
         "(assert (R g h)) (assert (R (f a) (f h))) (assert (not (R g (f h)))) (assert (R h (f b))) (assert (R (f a) (f b)))"
         "(check-sat) (eval (R d c)) (eval (R (f a) h)) (eval (R (f a) g))", "sat\ntrue\ntrue\ntrue\n");
    // both orders of c and d are excluded
    uunsat("(assert (R a c)) (assert (R d b)) (assert (not (R a b))) (assert (R g d)) (assert (R c h)) (assert (not (R g h)))"
           "(assert (R c e)) (assert (R d e)) (check-sat)");

    // b <= a follows from (not (R a b)), then d <= (f b) follows from (not (R (f b) e)): g <= b <= a <= d <= (f b) <= h.
    // The first atom is checked again after the edges of the other two are added.
    // The context repeats the final check if a theory has a second level. The old arithmetic solver has one level.
    for (char const* arith : { "2", "6" }) {
        std::string decls = std::string("(set-option :smt.arith.solver ") + arith + ")\n" + usort;
        tst_tree_order_script(decls.c_str(), uterms, "(assert (not (R g h))) (assert (R g b)) (assert (R a d)) (assert (R a c)) (assert (R b c))"
                              "(assert (R d e)) (assert (R d (f a))) (assert (R (f b) (f a))) (assert (R (f b) h)) (assert (not (R a b)))"
                              "(assert (not (R (f b) e))) (check-sat)", "unsat\n", false);
    }

    // The explanations of the conflict with a path, of the edge c <= b that is added for (not (R b c)),
    // and of the edges d <= a and c <= g that are added for the predecessors d of b and c of h.
    std::string named = usort;
    auto core = [&](char const* script, std::vector<std::string> const& names) { tst_special_relations_core(named + script, names); };
    named += "(define-fun R ((x S) (y S)) Bool ((_ tree-order 0) x y))\n";
    core("(assert (! (R a b) :named h1)) (assert (! (R b c) :named h2)) (assert (! (not (R a c)) :named n1)) (assert (! (R d a) :named h3))",
         { "h1", "h2", "n1" });
    core("(assert (! (R b a) :named h1)) (assert (! (R c a) :named h2)) (assert (! (not (R b c)) :named n1)) (assert (! (not (R c b)) :named n2))",
         { "h1", "h2", "n1", "n2" });
    core("(assert (! (R c e) :named h1)) (assert (! (R d e) :named h2)) (assert (! (R a c) :named h3)) (assert (! (R d b) :named h4))"
         "(assert (! (not (R a b)) :named n1)) (assert (! (R g d) :named h5)) (assert (! (R c h) :named h6)) (assert (! (not (R g h)) :named n2))",
         { "h1", "h2", "h3", "h4", "n1", "h5", "h6", "n2" });
    // The explanation of the instances of the tree axiom: b, c and c, d and d, a have a common successor,
    // a, c and b, d are not ordered. No order of a pair follows from the atoms, every order of the three pairs fails.
    core("(assert (! (R b e) :named h1)) (assert (! (R c e) :named h2)) (assert (! (R c g) :named h3)) (assert (! (R d g) :named h4))"
         "(assert (! (R d h) :named h5)) (assert (! (R a h) :named h6)) (assert (! (R a (f a)) :named h7)) (assert (! (R b (f b)) :named h8))"
         "(assert (! (R c (f c)) :named h9)) (assert (! (R d (f d)) :named h10)) (assert (! (not (R a (f c))) :named n1))"
         "(assert (! (not (R c (f a))) :named n2)) (assert (! (not (R b (f d))) :named n3)) (assert (! (not (R d (f b))) :named n4))",
         { "h1", "h2", "h3", "h4", "h5", "h6", "h7", "h8", "h9", "h10", "n1", "n2", "n3", "n4" });

    // equalities are edges in both directions: b is not a common successor of 0 and a.
    isat("(assert (not (R 0 a))) (assert (not (R a 0))) (assert (= a b)) (assert (R b b)) (check-sat) (eval (R 0 b))", "sat\nfalse\n");
    // 0 = b - a is in the class of 0, with a theory variable of its own
    isat("(assert (not (R 0 a))) (assert (= a b)) (assert (R b b)) (assert (R (- b a) (- b a))) (check-sat) (eval (R (- b a) a))", "sat\nfalse\n");
    isat("(assert (R a (+ c 1))) (assert (R b (+ c 1))) (assert (not (R a b))) (assert (< c a)) (check-sat) (eval (R b a))", "sat\ntrue\n");
    iunsat("(assert (R a b)) (assert (R b (+ c 1))) (assert (R (+ c 1) a)) (assert (< a b)) (check-sat)");
    iunsat("(assert (not (R (+ a 1) (+ 1 b)))) (assert (R a b)) (assert (R b a)) (check-sat)");
    // the intervals of the model are attached to the values of the classes, not to their terms.
    isat("(assert (R a (+ b 1))) (check-sat) (eval (R a (+ b 1)))", "sat\ntrue\n");

    // the closure of the tree order is the tree order, also on the pairs that are not asserted.
    usat("(define-fun T ((x S) (y S)) Bool ((_ transitive-closure ((_ tree-order 0) (S S) Bool)) x y))"
         "(assert (R a b)) (assert (R b c)) (assert (not (T c a))) (check-sat) (eval (T a c)) (eval (T c a)) (eval (T d d))", "sat\ntrue\nfalse\ntrue\n");

    // the model is a tree order on the elements that do not occur in the atoms
    esat("(assert (R e0 e1)) (check-sat) (eval (R e0 e1))", "sat\ntrue\n");

    // models are built repeatedly
    usat("(assert (R a b)) (check-sat) (assert (or p (R b c))) (assert (not (R a c))) (check-sat) (eval (R a c))"
         "(push) (assert (not p)) (check-sat) (pop) (assert (R c a)) (assert (R d a)) (check-sat) (eval (R c b)) (eval (R d b))",
         "sat\nsat\nfalse\nunsat\nsat\ntrue\ntrue\n");
    esat("(assert (R e2 a)) (assert (R e0 a)) (assert (R a e2)) (check-sat) (assert (or (R a e1) (= a e1))) (check-sat) (eval (R e0 e1))"
         "(push) (assert (not (R e2 e1))) (check-sat) (pop) (assert (R e3 a)) (check-sat) (eval (or (R e0 e3) (R e3 e0)))",
         "sat\nsat\ntrue\nunsat\nsat\ntrue\n");
}

// An equality that follows from the antisymmetry of one relation is an equality for the other relations.
// R0 and R1 are tree orders, P is a partial order and L is a linear order over S.
static void tst_tree_order_relations() {
    char const* decls = "(declare-sort S 0) (declare-const a S) (declare-const b S) (declare-const c S) (declare-const d S)"
                        "(define-fun R0 ((x S) (y S)) Bool ((_ tree-order 0) x y))\n"
                        "(define-fun R1 ((x S) (y S)) Bool ((_ tree-order 1) x y))\n"
                        "(define-fun P ((x S) (y S)) Bool ((_ partial-order 2) x y))\n"
                        "(define-fun L ((x S) (y S)) Bool ((_ linear-order 3) x y))\n";
    auto check = [&](char const* script, char const* expected) { tst_tc_script(decls, script, expected); };
    // c = d in R1: d is a common successor of a and b in R0.
    check("(assert (R1 c d)) (assert (R1 d c)) (assert (R0 a c)) (assert (R0 b d)) (assert (not (R0 a b)))"
          "(check-sat) (eval (R0 b a)) (eval (= c d))", "sat\ntrue\ntrue\n");
    check("(assert (R1 c d)) (assert (R1 d c)) (assert (R0 a c)) (assert (R0 b d)) (assert (not (R0 a b))) (assert (not (R0 b a))) (check-sat)", "unsat\n");
    check("(assert (R1 a b)) (assert (R1 b a)) (assert (not (R0 a b))) (check-sat)", "unsat\n");
    check("(assert (R1 a b)) (assert (R1 b a)) (assert (R0 c a)) (assert (not (R0 c b))) (check-sat)", "unsat\n");
    check("(assert (R0 a b)) (assert (R0 b a)) (assert (not (P a b))) (check-sat)", "unsat\n");
    check("(assert (P a b)) (assert (P b a)) (assert (not (R0 a b))) (check-sat)", "unsat\n");
    check("(assert (L a b)) (assert (L b a)) (assert (not (R0 a b))) (check-sat)", "unsat\n");
    check("(assert (R0 a b)) (assert (R0 b a)) (assert (not (L a b))) (check-sat)", "unsat\n");
    // the equality is justified by the atoms of the cycle
    tst_special_relations_core(std::string(decls) + "(assert (! (R1 a b) :named h1)) (assert (! (R1 b a) :named h2)) (assert (! (R1 c a) :named h3))"
                               "(assert (! (not (R0 a b)) :named n1)) (assert (! (L c d) :named h4))", { "h1", "h2", "n1" });
    // R0 is created by an instance of the quantifier: (k c d) matches the pattern after c = d was derived.
    check("(declare-fun k (S S) S) (declare-fun q (S) Bool) (assert (R1 c d)) (assert (R1 d c)) (assert (= (k c d) a)) (assert (q c)) (assert (q d))"
          "(assert (forall ((x S)) (! (=> (q x) (and (R0 a c) (R0 b d) (not (R0 a b)) (not (R0 b a)))) :pattern ((k x x))))) (check-sat)", "unsat\n");
    // R0 gets its first atom in the second check
    check("(push) (assert (R1 c d)) (assert (R1 d c)) (check-sat) (assert (R0 a c)) (assert (R0 b d)) (assert (not (R0 a b)))"
          "(check-sat) (eval (R0 b a)) (assert (not (R0 b a))) (check-sat)", "sat\nsat\ntrue\nunsat\n");
    // the equality is removed by the pop
    check("(push) (assert (R1 c d)) (assert (R1 d c)) (assert (R0 a c)) (check-sat) (pop) (assert (R0 a c)) (assert (R0 b d))"
          "(assert (not (R0 a b))) (assert (not (R0 b a))) (check-sat) (assert (R1 c d)) (assert (R1 d c)) (check-sat)",
          "sat\nsat\nunsat\n");
    // and so is its record: it is not replayed for P, which gets its first atom after the pop
    check("(assert (R0 a c)) (assert (R0 b c)) (push) (assert (R0 a b)) (assert (R0 b a)) (check-sat) (pop)"
          "(check-sat) (assert (P a c)) (assert (not (P b c))) (check-sat) (eval (P a c)) (eval (P b c))",
          "sat\nsat\nsat\ntrue\nfalse\n");

    // tree orders over two sorts: the model of a tree order has entries for the values of its own sort only.
    Z3_config cfg = Z3_mk_config();
    Z3_context ctx = Z3_mk_context(cfg);
    Z3_del_config(cfg);
    std::string result = Z3_eval_smtlib2_string(ctx, R"(
        (declare-sort S 0) (declare-sort T 0)
        (declare-const a S) (declare-const b S) (declare-const u T) (declare-const v T) (declare-const w T)
        (assert ((_ tree-order 1) u v)) (assert (not ((_ tree-order 1) v u))) (assert ((_ tree-order 1) w v)) (assert (not ((_ tree-order 1) u w)))
        (assert ((_ tree-order 0) a b)) (assert (not ((_ tree-order 0) b a)))
        (check-sat)
        (eval ((_ tree-order 1) w u)) (eval ((_ tree-order 0) a b))
        (get-model)
    )");
    std::string prefix = "sat\ntrue\ntrue\n(";
    if (result.compare(0, prefix.size(), prefix) != 0 || result.find("error") != std::string::npos)
        std::cout << result << "\n";
    ENSURE(result.compare(0, prefix.size(), prefix) == 0);
    ENSURE(result.find("error") == std::string::npos);
    Z3_del_context(ctx);
}

// Z3Prover/z3#12070: a tree order over integers with a transitive closure of a quantified relation.
// Arithmetic terms join the equivalence classes of the tree order during model-based quantifier instantiation,
// and the model builder of the tree order failed an assertion. The test only guards against that:
// the search does not terminate, because r has no finite table. The resource limit ends it.
static void tst_tree_order_closure() {
    Z3_config cfg = Z3_mk_config();
    Z3_context ctx = Z3_mk_context(cfg);
    Z3_del_config(cfg);
    std::string result = Z3_eval_smtlib2_string(ctx, R"(
        (set-option :rlimit 100000)
        (declare-const a Int)
        (declare-const b Int)
        (declare-fun r (Int Int) Bool)
        (assert (forall ((x Int) (y Int)) (= (r x y) (< x y))))
        (assert ((_ transitive-closure r) 1 b))
        (assert (not ((_ tree-order 0) 0 a)))
        (check-sat)
    )");
    ENSURE(result == "sat\n" || result == "unknown\n");
    Z3_del_context(ctx);
}

// The model of a partial order is built with helper datatypes: a list of elements and a pair of lists.
// They must not replace the built-in List, a user datatype named pair, or the helpers of a partial
// order over another sort (#12120). The scripts run with model validation.
static void tst_partial_order_model_datatypes() {
    bool ok = true;
    auto eval = [](char const* script) {
        Z3_config cfg = Z3_mk_config();
        Z3_context ctx = Z3_mk_context(cfg);
        Z3_del_config(cfg);
        Z3_set_error_handler(ctx, nullptr);
        std::string result = Z3_eval_smtlib2_string(ctx, script);
        Z3_del_context(ctx);
        return result;
    };
    auto check = [&](char const* script, char const* expected) {
        std::string result = eval(script);
        // a cancelled worker of a parallel solver reports its exception in the output of the commands
        std::string const cancelled = "Exception in parallel solver: canceled\n";
        for (size_t pos; (pos = result.find(cancelled)) != std::string::npos; )
            result.erase(pos, cancelled.size());
        if (result != expected) {
            std::cout << script << "\nproduced: " << result << "expected: " << expected << "\n";
            ok = false;
        }
    };
    Z3_global_param_set("model_validate", "true");
    // a user datatype named pair
    check(R"(
        (declare-datatypes ((pair 0)) (((mk (p1 Int) (p2 Int)))))
        (declare-const q pair)
        (declare-sort U 0)
        (declare-const a U)
        (declare-const b U)
        (assert ((_ partial-order 0) a b))
        (assert (= q (mk 5 6)))
        (check-sat)
        (eval (p1 q))
        (eval ((_ partial-order 0) a b))
    )", "sat\n5\ntrue\n");
    // the built-in List
    check(R"(
        (declare-const l (List Int))
        (declare-sort U 0)
        (declare-const a U)
        (declare-const b U)
        (assert ((_ partial-order 0) a b))
        (assert (= l (insert 1 nil)))
        (check-sat)
        (eval (head l))
        (eval ((_ partial-order 0) a b))
    )", "sat\n1\ntrue\n");
    // user datatypes with the constructor and accessor names of the helper datatypes
    check(R"(
        (declare-datatypes ((L 0)) (((nil) (cons (head Int) (tail L)))))
        (declare-datatypes ((pair 0)) (((pair (fst L) (snd L)))))
        (declare-const p pair)
        (declare-sort U 0)
        (declare-const a U)
        (declare-const b U)
        (declare-const c U)
        (assert ((_ partial-order 0) a b))
        (assert ((_ partial-order 0) b c))
        (assert (not ((_ partial-order 0) c a)))
        (assert (= p (pair (cons 1 (cons 2 nil)) (cons 3 nil))))
        (check-sat)
        (eval (head (tail (fst p))))
        (eval (head (snd p)))
        (eval ((_ partial-order 0) a c))
        (eval ((_ partial-order 0) c a))
    )", "sat\n2\n3\ntrue\nfalse\n");
    // partial orders with the same index over two sorts, and after the atoms of one of them are popped
    char const* two_sorts = R"(
        (declare-sort U 0)
        (declare-sort V 0)
        (declare-const a U)
        (declare-const b U)
        (declare-const c V)
        (declare-const d V)
        (assert ((_ partial-order 0) a b))
        (assert (not ((_ partial-order 0) b a)))
        (push)
        (assert ((_ partial-order 0) c d))
        (assert (not ((_ partial-order 0) d c)))
        (check-sat)
        (eval ((_ partial-order 0) a b))
        (eval ((_ partial-order 0) b a))
        (eval ((_ partial-order 0) c d))
        (eval ((_ partial-order 0) d c))
        (pop)
        (check-sat)
        (eval ((_ partial-order 0) a b))
        (eval ((_ partial-order 0) b a))
    )";
    char const* two_sorts_expected = "sat\ntrue\nfalse\ntrue\nfalse\nsat\ntrue\nfalse\n";
    check(two_sorts, two_sorts_expected);
    // The closure of a function named 0 and the partial order with index 0, over one sort: the recursive
    // functions of the two models have the same names, they differ in the sort of the helper list.
    check(R"(
        (define-fun-rec |0| ((x Int) (y Int)) Bool (= y (+ x 1)))
        (declare-const a Int)
        (declare-const b Int)
        (declare-const c Int)
        (declare-const d Int)
        (assert (|0| a b))
        (assert ((_ transitive-closure |0|) a b))
        (assert (not ((_ transitive-closure |0|) c d)))
        (assert ((_ partial-order 0) c d))
        (assert (not ((_ partial-order 0) a b)))
        (check-sat)
        (eval ((_ transitive-closure |0|) a b))
        (eval ((_ transitive-closure |0|) c d))
        (eval ((_ partial-order 0) c d))
        (eval ((_ partial-order 0) a b))
    )", "sat\ntrue\nfalse\ntrue\nfalse\n");
    // relations that differ in their second parameter only
    check(R"(
        (declare-sort U 0)
        (declare-const a U)
        (declare-const b U)
        (assert ((_ partial-order 0 1) a b))
        (assert (not ((_ partial-order 0 1) b a)))
        (assert ((_ partial-order 0 2) b a))
        (assert (not ((_ partial-order 0 2) a b)))
        (check-sat)
        (eval ((_ partial-order 0 1) a b))
        (eval ((_ partial-order 0 1) b a))
        (eval ((_ partial-order 0 2) b a))
        (eval ((_ partial-order 0 2) a b))
    )", "sat\ntrue\nfalse\ntrue\nfalse\n");
    // The closures of |f!U| over V and of f over |U!V|: the names of the function and of the sort
    // have to be told apart in the names of the helper datatypes.
    check(R"(
        (declare-sort V 0)
        (declare-sort |U!V| 0)
        (declare-const v1 V)
        (declare-const v2 V)
        (declare-const u1 |U!V|)
        (declare-const u2 |U!V|)
        (define-fun-rec |f!U| ((x V) (y V)) Bool (and (= x v1) (= y v2)))
        (define-fun-rec f ((x |U!V|) (y |U!V|)) Bool (and (= x u1) (= y u2)))
        (assert (distinct v1 v2))
        (assert (distinct u1 u2))
        (assert ((_ transitive-closure |f!U|) v1 v2))
        (assert ((_ transitive-closure f) u1 u2))
        (assert (not ((_ transitive-closure |f!U|) v2 v1)))
        (assert (not ((_ transitive-closure f) u2 u1)))
        (check-sat)
        (eval ((_ transitive-closure |f!U|) v1 v2))
        (eval ((_ transitive-closure |f!U|) v2 v1))
        (eval ((_ transitive-closure f) u1 u2))
        (eval ((_ transitive-closure f) u2 u1))
    )", "sat\ntrue\nfalse\ntrue\nfalse\n");
    // User datatypes that have the names of the helper datatypes are kept. The first one has a parameter,
    // the second one has the constructors of the helper list over another sort.
    char const* user_parametric = R"(
        (declare-datatypes ((|List!(partial-order 0)!U| 1)) ((par (T) ((mk (p1 T) (p2 Int))))))
        (declare-const q (|List!(partial-order 0)!U| Int))
        (declare-sort U 0)
        (declare-const a U)
        (declare-const b U)
        (assert ((_ partial-order 0) a b))
        (assert (not ((_ partial-order 0) b a)))
        (assert (= q (mk 5 6)))
        (check-sat)
        (eval (p1 q))
        (eval ((_ partial-order 0) a b))
        (eval ((_ partial-order 0) b a))
    )";
    char const* user_parametric_expected = "sat\n5\ntrue\nfalse\n";
    check(user_parametric, user_parametric_expected);
    char const* user_helpers = R"(
        (declare-sort U 0)
        (declare-datatypes ((|List!(partial-order 0)!U| 0)) (((nil) (cons (head Int) (tail |List!(partial-order 0)!U|)))))
        (declare-datatypes ((|pair!(partial-order 0)!U| 0)) (((mk (p1 Int) (p2 Int)))))
        (declare-datatypes ((|pair!1!(partial-order 0)!U| 0)) (((mk1 (q1 Int)))))
        (declare-const l |List!(partial-order 0)!U|)
        (declare-const q |pair!(partial-order 0)!U|)
        (declare-const r |pair!1!(partial-order 0)!U|)
        (declare-const a U)
        (declare-const b U)
        (assert ((_ partial-order 0) a b))
        (assert (not ((_ partial-order 0) b a)))
        (assert (= l (cons 7 nil)))
        (assert (= q (mk 5 6)))
        (assert (= r (mk1 4)))
        (check-sat)
        (eval (head l))
        (eval (p1 q))
        (eval (q1 r))
        (eval ((_ partial-order 0) a b))
        (eval ((_ partial-order 0) b a))
        (check-sat)
        (eval (head l))
        (eval ((_ partial-order 0) a b))
        (eval ((_ partial-order 0) b a))
    )";
    char const* user_helpers_expected = "sat\n7\n5\n4\ntrue\nfalse\nsat\n7\ntrue\nfalse\n";
    check(user_helpers, user_helpers_expected);

    // The parallel solvers and the parallel tacticals build the model in the ast_manager of a worker and
    // translate it. The helper datatypes have to be defined in the ast_manager of the context, too, and
    // the recursive functions of the model must not keep the definitions of an earlier model.
    // parallel.enable is used for a check-sat that is not incremental: no push before it.
    char const* two_sorts_flat = R"(
        (declare-sort U 0)
        (declare-sort V 0)
        (declare-const a U)
        (declare-const b U)
        (declare-const c V)
        (declare-const d V)
        (assert ((_ partial-order 0) a b))
        (assert (not ((_ partial-order 0) b a)))
        (assert ((_ partial-order 0) c d))
        (assert (not ((_ partial-order 0) d c)))
        (check-sat)
        (eval ((_ partial-order 0) a b))
        (eval ((_ partial-order 0) b a))
        (eval ((_ partial-order 0) c d))
        (eval ((_ partial-order 0) d c))
    )";
    char const* two_sorts_flat_expected = "sat\ntrue\nfalse\ntrue\nfalse\n";
    // a second model of a relation that has other atoms than the first model
    char const* two_checks = R"(
        (declare-sort U 0)
        (declare-const a U)
        (declare-const b U)
        (declare-const c U)
        (assert (distinct a b c))
        (assert (not ((_ partial-order 0) a b)))
        (check-sat)
        (eval ((_ partial-order 0) a b))
        (assert ((_ partial-order 0) b c))
        (check-sat)
        (eval ((_ partial-order 0) b c))
        (eval ((_ partial-order 0) c b))
        (eval ((_ partial-order 0) a b))
    )";
    char const* two_checks_expected = "sat\nfalse\nsat\ntrue\nfalse\nfalse\n";
    // the same with checks that are not incremental; CHECK stands for the check-sat command
    auto two_models = [&](char const* check_sat) {
        std::string script = R"(
            (declare-sort U 0)
            (declare-const a U)
            (declare-const b U)
            (declare-const c U)
            (declare-const p Bool)
            (assert (or p (not p)))
            (assert (not ((_ partial-order 1) a b)))
            CHECK
            (eval ((_ partial-order 1) a b))
            (reset-assertions)
            (assert (or p (not p)))
            (assert ((_ partial-order 1) b c))
            (assert (not (= b c)))
            CHECK
            (eval ((_ partial-order 1) b c))
            (eval ((_ partial-order 1) c b))
        )";
        for (size_t pos; (pos = script.find("CHECK")) != std::string::npos; )
            script.replace(pos, 5, check_sat);
        check(script.c_str(), "sat\nfalse\nsat\ntrue\nfalse\n");
    };
    two_models("(check-sat)");
    Z3_global_param_set("smt.threads", "2");
    check(two_sorts, two_sorts_expected);
    check(two_sorts_flat, two_sorts_flat_expected);
    check(two_checks, two_checks_expected);
    two_models("(check-sat)");
    check(user_parametric, user_parametric_expected);
    check(user_helpers, user_helpers_expected);
    Z3_global_param_set("smt.threads", "1");
    Z3_global_param_set("parallel.enable", "true");
    check(two_sorts_flat, two_sorts_flat_expected);
    two_models("(check-sat)");
    check(user_parametric, user_parametric_expected);
    Z3_global_param_set("parallel.enable", "false");
    two_models("(check-sat-using (par-or smt smt))");
    // split-clause makes two subgoals of (or p (not p)), par-then solves them in two threads
    two_models("(check-sat-using (par-then split-clause smt))");
    Z3_global_param_set("model_validate", "false");

    auto mk_context = []() {
        Z3_config cfg = Z3_mk_config();
        Z3_context ctx = Z3_mk_context(cfg);
        Z3_del_config(cfg);
        Z3_set_error_handler(ctx, nullptr);
        return ctx;
    };
    // With keep_sat_subgoals, par-then translates the satisfiable subgoals and their models after its
    // workers have finished.
    {
        Z3_context ctx = mk_context();
        Z3_sort s = Z3_mk_uninterpreted_sort(ctx, Z3_mk_string_symbol(ctx, "U"));
        Z3_ast ab[2] = { Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, "a"), s), Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, "b"), s) };
        Z3_ast ba[2] = { ab[1], ab[0] };
        Z3_func_decl po = Z3_mk_partial_order(ctx, s, 0);
        Z3_ast leq = Z3_mk_app(ctx, po, 2, ab), geq = Z3_mk_app(ctx, po, 2, ba);
        Z3_ast p = Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, "p"), Z3_mk_bool_sort(ctx));
        Z3_ast cases[2] = { p, Z3_mk_not(ctx, p) };
        Z3_goal goal = Z3_mk_goal(ctx, true, false, false);
        Z3_goal_inc_ref(ctx, goal);
        Z3_goal_assert(ctx, goal, Z3_mk_or(ctx, 2, cases));
        Z3_goal_assert(ctx, goal, leq);
        Z3_goal_assert(ctx, goal, Z3_mk_not(ctx, geq));
        Z3_tactic split = Z3_mk_tactic(ctx, "split-clause");
        Z3_tactic_inc_ref(ctx, split);
        Z3_tactic smt = Z3_mk_tactic(ctx, "smt");
        Z3_tactic_inc_ref(ctx, smt);
        Z3_tactic tactic = Z3_tactic_par_and_then(ctx, split, smt);
        Z3_tactic_inc_ref(ctx, tactic);
        Z3_params params = Z3_mk_params(ctx);
        Z3_params_inc_ref(ctx, params);
        Z3_params_set_bool(ctx, params, Z3_mk_string_symbol(ctx, "keep_sat_subgoals"), true);
        Z3_apply_result result = Z3_tactic_apply_ex(ctx, tactic, goal, params);
        Z3_apply_result_inc_ref(ctx, result);
        unsigned num_subgoals = Z3_apply_result_get_num_subgoals(ctx, result);
        bool subgoals_ok = num_subgoals == 2;
        for (unsigned i = 0; i < num_subgoals; ++i) {
            Z3_model mdl = Z3_goal_convert_model(ctx, Z3_apply_result_get_subgoal(ctx, result, i), nullptr);
            Z3_model_inc_ref(ctx, mdl);
            Z3_ast v = nullptr, w = nullptr;
            subgoals_ok &= Z3_model_eval(ctx, mdl, leq, true, &v) && v == Z3_mk_true(ctx);
            subgoals_ok &= Z3_model_eval(ctx, mdl, geq, true, &w) && w == Z3_mk_false(ctx);
            Z3_model_dec_ref(ctx, mdl);
        }
        if (!subgoals_ok) {
            std::cout << "par-then with keep_sat_subgoals: " << num_subgoals << " subgoals, or a model does not satisfy the goal\n";
            ok = false;
        }
        Z3_apply_result_dec_ref(ctx, result);
        Z3_params_dec_ref(ctx, params);
        Z3_tactic_dec_ref(ctx, tactic);
        Z3_tactic_dec_ref(ctx, smt);
        Z3_tactic_dec_ref(ctx, split);
        Z3_goal_dec_ref(ctx, goal);
        Z3_del_context(ctx);
    }

    // A model stays valid when another solver of its context builds the model of a partial order over another
    // sort, and when it is translated to a context that has built the model of a partial order over another sort.
    {
        // the model of a <= b for the partial order with index 0 over the sort
        auto mk_model = [](Z3_context ctx, char const* sort, Z3_ast& leq) {
            Z3_sort s = Z3_mk_uninterpreted_sort(ctx, Z3_mk_string_symbol(ctx, sort));
            Z3_ast ab[2] = { Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, "a"), s), Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, "b"), s) };
            leq = Z3_mk_app(ctx, Z3_mk_partial_order(ctx, s, 0), 2, ab);
            Z3_solver solver = Z3_mk_solver(ctx);
            Z3_solver_inc_ref(ctx, solver);
            Z3_solver_assert(ctx, solver, leq);
            ENSURE(Z3_solver_check(ctx, solver) == Z3_L_TRUE);
            Z3_model mdl = Z3_solver_get_model(ctx, solver);
            Z3_model_inc_ref(ctx, mdl);
            Z3_solver_dec_ref(ctx, solver);
            return mdl;
        };
        auto holds = [](Z3_context ctx, Z3_model mdl, Z3_ast atom) {
            Z3_ast v = nullptr;
            return Z3_model_eval(ctx, mdl, atom, true, &v) && v == Z3_mk_true(ctx);
        };
        Z3_context ctx1 = mk_context(), ctx2 = mk_context();
        Z3_ast leq_u = nullptr, leq_v = nullptr, leq_w = nullptr;
        Z3_model m_u = mk_model(ctx1, "U", leq_u);
        Z3_model m_v = mk_model(ctx1, "V", leq_v);
        // the declarations of the two contexts are made in the same order
        Z3_model m_w = mk_model(ctx2, "W", leq_w);
        Z3_model m_t = Z3_model_translate(ctx1, m_u, ctx2);
        Z3_model_inc_ref(ctx2, m_t);
        if (!holds(ctx1, m_u, leq_u) || !holds(ctx1, m_v, leq_v) || !holds(ctx2, m_w, leq_w) ||
            !holds(ctx2, m_t, Z3_translate(ctx1, leq_u, ctx2))) {
            std::cout << "models of partial orders over several sorts do not satisfy the asserted atoms\n";
            ok = false;
        }
        Z3_model_dec_ref(ctx1, m_u);
        Z3_model_dec_ref(ctx1, m_v);
        Z3_model_dec_ref(ctx2, m_w);
        Z3_model_dec_ref(ctx2, m_t);
        Z3_del_context(ctx2);
        Z3_del_context(ctx1);
    }

    // a partial order over lists, and a (List Int) constant that gets its value from the completion of the model
    check(R"(
        (declare-const k (List Int))
        (declare-const l (List Int))
        (declare-const u (List Int))
        (assert ((_ partial-order 0) k l))
        (assert (not ((_ partial-order 0) l k)))
        (assert (= k (insert 1 nil)))
        (check-sat)
        (eval (head k))
        (eval ((_ partial-order 0) k l))
        (eval ((_ partial-order 0) l k))
        (eval u :completion true)
    )", "sat\n1\ntrue\nfalse\nnil\n");
    std::string result = eval(R"(
        (declare-const l (List Int))
        (declare-sort U 0)
        (declare-const a U)
        (declare-const b U)
        (assert ((_ partial-order 0) a b))
        (check-sat)
        (get-model)
    )");
    if (result.find("sat\n(") != 0 || result.find("(define-fun l () (List Int)") == std::string::npos || result.find("error") != std::string::npos) {
        std::cout << "get-model with a (List Int) constant and a partial order produced: " << result << "\n";
        ok = false;
    }
    ENSURE(ok);
}

void tst_api_special_relations() {
    tst_tree_order();
    tst_tree_order_relations();
    tst_tree_order_closure();
    tst_quantified_partial_order();
    tst_partial_order_model_datatypes();
    for (char const* order : { "tree-order", "linear-order", "piecewise-linear-order" }) {
        tst_order_scopes(order, false);
        tst_order_scopes(order, true);
    }
    tst_transitive_closure();

    Z3_config cfg = Z3_mk_config();
    Z3_context ctx = Z3_mk_context(cfg);
    Z3_del_config(cfg);

    // Create a sort for testing
    Z3_sort int_sort = Z3_mk_int_sort(ctx);
    Z3_sort univ_sort = Z3_mk_uninterpreted_sort(ctx, Z3_mk_string_symbol(ctx, "U"));

    // Test Z3_mk_linear_order
    {
        Z3_func_decl linear_order = Z3_mk_linear_order(ctx, int_sort, 0);
        ENSURE(linear_order != nullptr);
        ENSURE(Z3_get_decl_name(ctx, linear_order) != nullptr);

        // Test with uninterpreted sort
        Z3_func_decl linear_order2 = Z3_mk_linear_order(ctx, univ_sort, 1);
        ENSURE(linear_order2 != nullptr);
        ENSURE(linear_order2 != linear_order); // Different indexes should create different functions
    }

    // Test Z3_mk_partial_order
    {
        Z3_func_decl partial_order = Z3_mk_partial_order(ctx, int_sort, 0);
        ENSURE(partial_order != nullptr);
        ENSURE(Z3_get_decl_name(ctx, partial_order) != nullptr);

        // Test with different index
        Z3_func_decl partial_order2 = Z3_mk_partial_order(ctx, int_sort, 2);
        ENSURE(partial_order2 != nullptr);
        ENSURE(partial_order2 != partial_order);
    }

    // Test Z3_mk_piecewise_linear_order
    {
        Z3_func_decl piecewise_linear_order = Z3_mk_piecewise_linear_order(ctx, int_sort, 0);
        ENSURE(piecewise_linear_order != nullptr);
        ENSURE(Z3_get_decl_name(ctx, piecewise_linear_order) != nullptr);

        // Test with uninterpreted sort
        Z3_func_decl piecewise_linear_order2 = Z3_mk_piecewise_linear_order(ctx, univ_sort, 3);
        ENSURE(piecewise_linear_order2 != nullptr);
        ENSURE(piecewise_linear_order2 != piecewise_linear_order);
    }

    // Test Z3_mk_tree_order
    {
        Z3_func_decl tree_order = Z3_mk_tree_order(ctx, int_sort, 0);
        ENSURE(tree_order != nullptr);
        ENSURE(Z3_get_decl_name(ctx, tree_order) != nullptr);

        // Test with different index
        Z3_func_decl tree_order2 = Z3_mk_tree_order(ctx, int_sort, 4);
        ENSURE(tree_order2 != nullptr);
        ENSURE(tree_order2 != tree_order);
    }

    // Test Z3_mk_transitive_closure
    {
        // First create a binary relation
        Z3_sort domain[2] = { int_sort, int_sort };
        Z3_func_decl relation = Z3_mk_func_decl(ctx,
            Z3_mk_string_symbol(ctx, "R"),
            2, domain,
            Z3_mk_bool_sort(ctx));

        Z3_func_decl transitive_closure = Z3_mk_transitive_closure(ctx, relation);
        ENSURE(transitive_closure != nullptr);
        ENSURE(Z3_get_decl_name(ctx, transitive_closure) != nullptr);

        // Test with another relation
        Z3_func_decl relation2 = Z3_mk_func_decl(ctx,
            Z3_mk_string_symbol(ctx, "S"),
            2, domain,
            Z3_mk_bool_sort(ctx));

        Z3_func_decl transitive_closure2 = Z3_mk_transitive_closure(ctx, relation2);
        ENSURE(transitive_closure2 != nullptr);
        ENSURE(transitive_closure2 != transitive_closure);
    }

    // Test integration: create expressions using the special relations
    {
        Z3_func_decl linear_order = Z3_mk_linear_order(ctx, int_sort, 0);

        // Create some integer constants
        Z3_ast x = Z3_mk_int(ctx, 1, int_sort);
        Z3_ast y = Z3_mk_int(ctx, 2, int_sort);

        Z3_ast args[2] = { x, y };
        Z3_ast expr = Z3_mk_app(ctx, linear_order, 2, args);
        ENSURE(expr != nullptr);
        ENSURE(Z3_get_sort(ctx, expr) == Z3_mk_bool_sort(ctx));
    }

    Z3_del_context(ctx);
}

// The sat.smt core (sat.euf=true) does not enforce the axioms of the special relations: it must
// not answer sat when the assignment of the relation atoms depends on them (unknown is acceptable),
// see issue #12023. Unsatisfiability that does not depend on the axioms, atoms that hold by
// reflexivity, and scopes without relation atoms, are not affected.
void tst_special_relations_sat_euf() {
    auto eval = [](std::string const& script) {
        Z3_config cfg = Z3_mk_config();
        Z3_context ctx = Z3_mk_context(cfg);
        Z3_del_config(cfg);
        Z3_set_error_handler(ctx, nullptr);
        std::string response = Z3_eval_smtlib2_string(ctx, script.c_str());
        ENSURE(Z3_get_error_code(ctx) == Z3_OK);
        Z3_del_context(ctx);
        return response;
    };
    auto not_sat = [&](std::string const& script) {
        std::string response = eval(script);
        ENSURE(response == "unknown\n" || response == "unsat\n");
    };
    Z3_global_param_set("sat.euf", "true");
    std::string decls = "(declare-datatypes () ((E C I)))(declare-const a E)(declare-const b E)(declare-const p Bool)";
    for (char const* order : { "partial-order", "linear-order", "tree-order", "piecewise-linear-order" }) {
        std::string r = decls + "(define-fun r ((x E) (y E)) Bool ((_ " + order + " 0) x y))";
        // antisymmetry, reflexivity, transitivity
        not_sat(r + "(assert (r I C))(assert (r C I))(assert (distinct I C))(check-sat)");
        not_sat(r + "(assert (not (r a a)))(check-sat)");
        not_sat(r + "(assert (r a b))(assert (r b C))(assert (not (r a C)))(check-sat)");
        not_sat(r + "(assert (r a a))(assert (r I C))(assert (r C I))(check-sat)");
        // reflexivity suffices
        ENSURE(eval(r + "(assert (r a a))(check-sat)") == "sat\n");
        ENSURE(eval(r + "(assert (or (= a b) p))(assert (not p))(assert (r a b))(assert (r b a))(check-sat)") == "sat\n");
        // congruence suffices
        ENSURE(eval(r + "(assert (or (= a b) p))(assert (not p))(assert (r a C))(assert (not (r b C)))(check-sat)") == "unsat\n");
        // the relation atom is removed by the pop
        std::string response = eval(r + "(assert p)(push)(assert (r a C))(check-sat)(pop)(check-sat)");
        ENSURE(response == "unknown\nsat\n" || response == "sat\nsat\n");
    }
    not_sat(decls + "(define-fun r ((x E) (y E)) Bool ((_ linear-order 0) x y))"
            "(assert (not (r a b)))(assert (not (r b a)))(check-sat)");
    not_sat("(declare-fun e (Int Int) Bool)(declare-const a Int)(declare-const b Int)(declare-const c Int)"
            "(assert (e a b))(assert (e b c))(assert (not ((_ transitive-closure e) a c)))(check-sat)");
    Z3_global_param_set("sat.euf", "false");
}
