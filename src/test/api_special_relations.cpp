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
#include <string>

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

void tst_api_special_relations() {
    for (char const* order : { "tree-order", "linear-order", "piecewise-linear-order" }) {
        tst_order_scopes(order, false);
        tst_order_scopes(order, true);
    }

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
