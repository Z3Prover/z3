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
#include <iostream>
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

static void tst_transitive_closure() {
    tst_tc_bases();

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

void tst_api_special_relations() {
    tst_quantified_partial_order();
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
