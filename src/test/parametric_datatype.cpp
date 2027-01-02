/*++
Copyright (c) 2025 Microsoft Corporation

Module Name:

    parametric_datatype.cpp

Abstract:

    Test parametric datatypes with type variables.

Author:

    Copilot 2025-10-12

--*/

#include "api/z3.h"
#include "ast/ast_translation.h"
#include "cmd_context/cmd_context.h"
#include "parsers/smt2/smt2parser.h"
#include "smt/smt_context.h"
#include "tactic/smtlogics/smt_tactic.h"
#include "util/util.h"
#include <iostream>
#include <set>
#include <sstream>
#include <string>


/**
 * Test Z3_mk_polymorphic_datatype API with explicit parameters.
 * 
 * This test demonstrates the API that explicitly accepts type parameters.
 */
static void test_polymorphic_datatype_api() {
    std::cout << "test_polymorphic_datatype_api\n";
    
    Z3_config cfg = Z3_mk_config();
    Z3_context ctx = Z3_mk_context(cfg);
    Z3_del_config(cfg);
    
    // Create type variables alpha and beta for polymorphic datatype
    Z3_symbol alpha_sym = Z3_mk_string_symbol(ctx, "alpha");
    Z3_symbol beta_sym = Z3_mk_string_symbol(ctx, "beta");
    Z3_sort alpha = Z3_mk_type_variable(ctx, alpha_sym);
    Z3_sort beta = Z3_mk_type_variable(ctx, beta_sym);
    
    // Define parametric triple datatype with constructor mk-triple(first: alpha, second: beta, third: alpha)
    Z3_symbol triple_name = Z3_mk_string_symbol(ctx, "triple");
    Z3_symbol mk_triple_name = Z3_mk_string_symbol(ctx, "mk-triple");
    Z3_symbol is_triple_name = Z3_mk_string_symbol(ctx, "is-triple");
    Z3_symbol first_name = Z3_mk_string_symbol(ctx, "first");
    Z3_symbol second_name = Z3_mk_string_symbol(ctx, "second");
    Z3_symbol third_name = Z3_mk_string_symbol(ctx, "third");
    
    Z3_symbol field_names[3] = {first_name, second_name, third_name};
    Z3_sort field_sorts[3] = {alpha, beta, alpha};  // Use type variables
    unsigned sort_refs[3] = {0, 0, 0};  // Not recursive references
    
    Z3_constructor mk_triple_con = Z3_mk_constructor(
        ctx, mk_triple_name, is_triple_name, 3, field_names, field_sorts, sort_refs
    );
    
    // Create the parametric datatype using Z3_mk_polymorphic_datatype
    Z3_constructor constructors[1] = {mk_triple_con};
    Z3_sort type_params[2] = {alpha, beta};
    Z3_sort triple = Z3_mk_polymorphic_datatype(ctx, triple_name, 2, type_params, 1, constructors);
    
    Z3_del_constructor(ctx, mk_triple_con);
    
    std::cout << "Created parametric triple datatype using Z3_mk_polymorphic_datatype\n";
    std::cout << "triple sort: " << Z3_sort_to_string(ctx, triple) << "\n";
    
    // Now instantiate the datatype with concrete types
    Z3_sort int_sort = Z3_mk_int_sort(ctx);
    Z3_sort bool_sort = Z3_mk_bool_sort(ctx);
    
    // Create (triple Int Bool)
    Z3_sort params_int_bool[2] = {int_sort, bool_sort};
    Z3_sort triple_int_bool = Z3_mk_datatype_sort(ctx, triple_name, 2, params_int_bool);
    
    std::cout << "Instantiated triple with Int and Bool\n";
    std::cout << "triple_int_bool: " << Z3_sort_to_string(ctx, triple_int_bool) << "\n";
    
    // Get constructors and accessors from the instantiated datatype
    [[maybe_unused]] Z3_func_decl mk_triple_int_bool = Z3_get_datatype_sort_constructor(ctx, triple_int_bool, 0);
    Z3_func_decl first_int_bool = Z3_get_datatype_sort_constructor_accessor(ctx, triple_int_bool, 0, 0);
    [[maybe_unused]] Z3_func_decl second_int_bool = Z3_get_datatype_sort_constructor_accessor(ctx, triple_int_bool, 0, 1);
    Z3_func_decl third_int_bool = Z3_get_datatype_sort_constructor_accessor(ctx, triple_int_bool, 0, 2);
    
    std::cout << "Got constructors and accessors from instantiated datatype\n";
    
    // Create a constant t : (triple Int Bool)
    Z3_symbol t_sym = Z3_mk_string_symbol(ctx, "t");
    Z3_ast t = Z3_mk_const(ctx, t_sym, triple_int_bool);
    
    // Create (first t) - should be Int
    Z3_ast first_t = Z3_mk_app(ctx, first_int_bool, 1, &t);
    
    // Create (third t) - should also be Int
    Z3_ast third_t = Z3_mk_app(ctx, third_int_bool, 1, &t);
    
    // Create the equality (= (first t) (third t))
    Z3_ast eq = Z3_mk_eq(ctx, first_t, third_t);
    
    std::cout << "Created term: " << Z3_ast_to_string(ctx, eq) << "\n";
    
    // Verify the term was created successfully
    ENSURE(eq != nullptr);
    
    // Check that first_t and third_t have the same sort (Int)
    Z3_sort first_t_sort = Z3_get_sort(ctx, first_t);
    Z3_sort third_t_sort = Z3_get_sort(ctx, third_t);
    
    std::cout << "Sort of (first t): " << Z3_sort_to_string(ctx, first_t_sort) << "\n";
    std::cout << "Sort of (third t): " << Z3_sort_to_string(ctx, third_t_sort) << "\n";
    
    // Both should be Int
    ENSURE(Z3_is_eq_sort(ctx, first_t_sort, int_sort));
    ENSURE(Z3_is_eq_sort(ctx, third_t_sort, int_sort));
    
    std::cout << "test_polymorphic_datatype_api passed!\n";
    
    Z3_del_context(ctx);
}

static void test_nested_datatype_declaration_printing() {
    std::cout << "test_nested_datatype_declaration_printing\n";

    Z3_config cfg = Z3_mk_config();
    Z3_context ctx = Z3_mk_context(cfg);
    Z3_del_config(cfg);

    Z3_symbol v_name = Z3_mk_string_symbol(ctx, "V");
    Z3_sort v_ref = Z3_mk_datatype_sort(ctx, v_name, 0, nullptr);
    Z3_sort string_sort = Z3_mk_string_sort(ctx);
    Z3_sort array_sort = Z3_mk_array_sort(ctx, string_sort, v_ref);
    Z3_sort int_sort = Z3_mk_int_sort(ctx);

    Z3_symbol num_fields[1] = { Z3_mk_string_symbol(ctx, "n") };
    Z3_sort num_sorts[1] = { int_sort };
    unsigned num_refs[1] = { 0 };
    Z3_constructor num = Z3_mk_constructor(
        ctx, Z3_mk_string_symbol(ctx, "num"), Z3_mk_string_symbol(ctx, "is_num"),
        1, num_fields, num_sorts, num_refs);

    Z3_symbol obj_fields[1] = { Z3_mk_string_symbol(ctx, "o") };
    Z3_sort obj_sorts[1] = { array_sort };
    unsigned obj_refs[1] = { 0 };
    Z3_constructor obj = Z3_mk_constructor(
        ctx, Z3_mk_string_symbol(ctx, "obj"), Z3_mk_string_symbol(ctx, "is_obj"),
        1, obj_fields, obj_sorts, obj_refs);

    Z3_constructor constructors[2] = { num, obj };
    Z3_sort v = Z3_mk_datatype(ctx, v_name, 2, constructors);
    Z3_del_constructor(ctx, num);
    Z3_del_constructor(ctx, obj);

    Z3_ast c = Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, "c"), v);
    Z3_ast formula = Z3_mk_eq(ctx, c, c);
    std::string benchmark = Z3_benchmark_to_smtlib_string(
        ctx, "nested-datatype", "ALL", "unknown", "", 0, nullptr, formula);
    ENSURE(benchmark.find("(declare-datatypes ((V 0))") != std::string::npos);
    ENSURE(benchmark.find("(Array String V)") != std::string::npos);

    Z3_solver solver = Z3_mk_solver(ctx);
    Z3_solver_inc_ref(ctx, solver);
    Z3_solver_assert(ctx, solver, formula);
    std::string solver_text = Z3_solver_to_string(ctx, solver);
    ENSURE(solver_text.find("(declare-datatypes ((V 0))") != std::string::npos);
    ENSURE(solver_text.find("(Array String V)") != std::string::npos);
    Z3_solver_dec_ref(ctx, solver);

    Z3_del_context(ctx);
}

static void test_smt2_parametric_datatype_is_constructor() {
    std::cout << "test_smt2_parametric_datatype_is_constructor\n";

    cmd_context ctx;
    std::stringstream smtlib_input;
    smtlib_input << "(set-logic ALL)\n"
                 << "(declare-datatypes ((Maybe 1)) ((par (a) ((Nothing) (Just (Just_sel a))))))\n"
                 << "(declare-const x Int)\n"
                 << "(assert ((_ is Just) (Just x)))\n"
                 << "(check-sat)\n";
    ENSURE(parse_smt2_commands(ctx, smtlib_input));
    smt_params params;
    smt::context smt_ctx(ctx.m(), params);
    for (expr* a : ctx.assertions())
        smt_ctx.assert_expr(a);
    ENSURE(l_true == smt_ctx.check());
}

// The accessor of a parametric datatype can have the same name as accessors of
// other datatypes. The argument decides which one is meant.
static void test_smt2_shared_accessor_name() {
    std::cout << "test_smt2_shared_accessor_name\n";

    cmd_context ctx;
    std::istringstream input(
        "(declare-datatypes ((Option 1)) ((par (T) ((none) (some (value T))))))\n"
        "(declare-datatypes ((Box 1)) ((par (T) ((mkBox (value T))))))\n"
        "(declare-datatype Config ((mkConfig (value Int))))\n"
        "(declare-const x Int)\n"
        "(assert (= (value (some x)) 1))\n"
        "(assert (= (value (mkBox x)) 1))\n"
        "(assert (= (value (mkConfig x)) 1))\n");
    ENSURE(parse_smt2_commands(ctx, input));
    ENSURE(ctx.assertions().size() == 3);
    smt_params params;
    smt::context smt_ctx(ctx.m(), params);
    for (expr* a : ctx.assertions())
        smt_ctx.assert_expr(a);
    ENSURE(l_true == smt_ctx.check());
}

static void test_failed_datatype_declarations() {
    char const* failures[] = {
        "(declare-datatypes ((A 0)) (((mkA (a X)))))",
        "(declare-datatypes ((A 0) (B 0)) (((mkA (a B))) ((mkB (b X)))))",
        "(declare-datatypes ((A 0) (B 0)) (((mkA))))",
        "(declare-datatypes ((A 0)) (((mkA)) ((mkB))))",
        "(declare-datatypes ((A 0) (B bad)) ())",
        "(declare-datatypes ((A 0 extra)) (((mkA))))",
        "(declare-datatypes ((A 0) (A 0)) ())",
        "(declare-datatypes ((A 0) (Existing 0)) ())",
        "(declare-datatypes ((A 0)) (((mkA (a A)))))",
        "(declare-datatypes ((A 0)) (((mkA (a Int) (a Bool)))))",
        "(declare-datatype A ((mkA (a X))))",
        "(declare-datatype A (par (T) ((mkA (a X)))))",
        "(declare-datatype A ((mkA)) extra)",
        "(declare-datatype Existing ((mkExisting (a X))))"
    };
    for (bool global : {false, true}) {
        for (char const* failure : failures) {
            std::ostringstream out;
            cmd_context ctx;
            ctx.set_global_decls(global);
            ctx.set_regular_stream(out);
            std::istringstream prelude("(declare-sort Existing 0) (push)");
            ENSURE(parse_smt2_commands(ctx, prelude));
            psort_decl* existing = ctx.find_psort_decl(symbol("Existing"));
            std::istringstream input(failure);
            ENSURE(!parse_smt2_commands(ctx, input));
            ENSURE(!ctx.find_psort_decl(symbol("A")));
            ENSURE(!ctx.find_psort_decl(symbol("B")));
            ENSURE(ctx.find_psort_decl(symbol("Existing")) == existing);

            std::istringstream retry(
                "(declare-datatypes ((A 0)) (((mkA))))\n"
                "(declare-datatypes ((B 0)) (((mkB (b A) (x Int) (y Int)))))\n"
                "(declare-const w B)\n"
                "(assert (<= (x w) (y w)))\n");
            ENSURE(parse_smt2_commands(ctx, retry));
            {
                smt_params params;
                smt::context smt_ctx(ctx.m(), params);
                for (expr* a : ctx.assertions())
                    smt_ctx.assert_expr(a);
                ENSURE(l_true == smt_ctx.check());
            }

            std::istringstream pop("(pop)");
            ENSURE(parse_smt2_commands(ctx, pop));
            ENSURE(bool(ctx.find_psort_decl(symbol("A"))) == global);
            ENSURE(bool(ctx.find_psort_decl(symbol("B"))) == global);
            ENSURE(ctx.find_psort_decl(symbol("Existing")) == existing);
        }
    }

    std::ostringstream out;
    cmd_context ctx;
    ctx.set_regular_stream(out);
    ctx.set_solver_factory(mk_smt_strategic_solver_factory());
    std::istringstream repro(
        "(declare-datatypes ((A 0)) (((mkA (a X)))))\n"
        "(declare-datatypes ((B 0)) (((mkB (b A) (x Int) (y Int)))))\n"
        "(declare-const w B)\n"
        "(assert (<= (x w) (y w)))\n"
        "(check-sat)\n");
    ENSURE(!parse_smt2_commands(ctx, repro));
    ENSURE(out.str().find("unknown sort 'X'") != std::string::npos);
    ENSURE(out.str().find("unknown sort 'A'") != std::string::npos);
    ENSURE(out.str().find("unknown sort 'B'") != std::string::npos);
    ENSURE(out.str().find("unknown constant w") != std::string::npos);
    ENSURE(out.str().ends_with("sat\n"));
}

static void test_subterm_declarations() {
    char const* prelude =
        "(declare-datatypes ((Lst 1)) ((par (X) ((lnil) (lcons (lh X) (lt (Lst X)))))))\n";
    for (char const* field : {"(Lst T)", "(Lst (Lst T))", "(Array Int T)", "(Seq T)"}) {
        cmd_context ctx;
        std::ostringstream out;
        ctx.set_regular_stream(out);
        std::istringstream input(std::string(prelude) +
            "(declare-datatype T ((leaf) (node (ch " + field + "))) :subterm sub)\n");
        ENSURE(!parse_smt2_commands(ctx, input));
        ENSURE(out.str().find("subterm predicates are not supported for nested or mutually recursive datatypes") != std::string::npos);
    }

    char const* controls[] = {
        "(declare-datatype T ((leaf) (node (ch T))) :subterm sub)\n"
        "(assert (sub leaf (node leaf)))",
        "(declare-datatype T ((leaf) (node (ch T) (data (Lst Int)))) :subterm sub)\n"
        "(assert (sub leaf (node leaf lnil)))",
        "(declare-datatype T (par (X) ((leaf) (node (ch (T X))))) :subterm sub)\n"
        "(declare-const t (T Int))\n"
        "(assert (sub (as leaf (T Int)) (node (as leaf (T Int)))))",
        "(declare-datatype T ((leaf) (node (ch (Lst T)))))\n"
        "(declare-const t T)\n"
        "(assert (= t (node (lcons leaf lnil))))"
    };
    for (char const* control : controls) {
        cmd_context ctx;
        std::istringstream input(std::string(prelude) + control);
        ENSURE(parse_smt2_commands(ctx, input));
        smt_params params;
        smt::context smt_ctx(ctx.m(), params);
        for (expr* a : ctx.assertions())
            smt_ctx.assert_expr(a);
        ENSURE(l_true == smt_ctx.check());
    }
}

static void test_array_field_cardinality() {
    struct test_case {
        char const* domain;
        char const* field;
        sort_size expected;
    };
    test_case cases[] = {
        {"Bool", "(Array T One)", sort_size(1)},
        {"Int", "(Array T One)", sort_size(1)},
        {"(_ BitVec 64)", "(Array T One)", sort_size(1)},
        {"Bool", "(Array T Bool One)", sort_size(1)},
        {"Int", "(Array T Bool One)", sort_size(1)},
        {"(_ BitVec 64)", "(Array T Bool One)", sort_size(1)},
        {"Bool", "(Array T Bool)", sort_size(4)},
        {"Bool", "(Array T Bool Bool)", sort_size(16)},
        {"Int", "(Array T Bool)", sort_size::mk_infinite()},
        {"(_ BitVec 64)", "(Array T Bool)", sort_size::mk_very_big()},
        {"Bool", "(Array T Int)", sort_size::mk_infinite()},
        {"Bool", "(Array T (_ BitVec 64))", sort_size::mk_very_big()}
    };
    for (auto const& test : cases) {
        std::string input =
            "(declare-datatypes () ((One one)))\n"
            "(declare-datatypes ((Box 1)) ((par (T) ((box (value " +
            std::string(test.field) + "))))))\n"
            "(declare-const b (Box " + test.domain + "))\n";
        cmd_context cmd;
        std::istringstream is(input);
        VERIFY(parse_smt2_commands(cmd, is));
        sort_size const& actual = cmd.find_func_decl(symbol("b"))->get_range()->get_num_elements();
        VERIFY(actual.is_finite() == test.expected.is_finite());
        VERIFY(actual.is_infinite() == test.expected.is_infinite());
        VERIFY(actual.is_very_big() == test.expected.is_very_big());
        if (test.expected.is_finite())
            VERIFY(actual.size() == test.expected.size());
    }
}

static std::string eval_datatype_commands(char const* input, char const* string_solver) {
    Z3_config cfg = Z3_mk_config();
    Z3_context ctx = Z3_mk_context(cfg);
    Z3_del_config(cfg);
    std::string commands;
    if (string_solver)
        commands = "(set-option :smt.string_solver " + std::string(string_solver) + ")\n";
    commands += input;
    std::string actual = Z3_eval_smtlib2_string(ctx, commands.c_str());
    Z3_del_context(ctx);
    return actual;
}

static void check_datatype_commands(char const* input, char const* expected, char const* string_solver = nullptr) {
    std::string actual = eval_datatype_commands(input, string_solver);
    if (actual != expected)
        std::cout << (string_solver ? string_solver : "default") << "\n" << input << "\n" << actual;
    ENSURE(actual == expected);
}

static void test_substituted_sort_cardinality() {
    struct test_case {
        char const* parameter;
        char const* field;
        char const* concrete;
        sort_size expected;
    };
    test_case cases[] = {
        {"E", "(Array Bool T)", "(Array Bool E)", sort_size(4)},
        {"One", "(Array Bool T)", "(Array Bool One)", sort_size(1)},
        {"Int", "(Array Bool T)", "(Array Bool Int)", sort_size::mk_infinite()},
        {"(_ BitVec 64)", "(Array Bool T)", "(Array Bool (_ BitVec 64))", sort_size::mk_very_big()},
        {"E", "(Array T Bool)", "(Array E Bool)", sort_size(4)},
        {"Int", "(Array T Bool)", "(Array Int Bool)", sort_size::mk_infinite()},
        {"E", "(Array Bool Bool T)", "(Array Bool Bool E)", sort_size(16)},
        {"E", "(Array Bool (Array Bool T))", "(Array Bool (Array Bool E))", sort_size(16)},
        {"E", "(FiniteSet T)", "(FiniteSet E)", sort_size(4)},
        {"Int", "(FiniteSet T)", "(FiniteSet Int)", sort_size::mk_infinite()},
        {"E", "(Array Bool (FiniteSet T))", "(Array Bool (FiniteSet E))", sort_size(16)},
        {"E", "(Box T)", "(Box E)", sort_size(2)},
        {"E", "(Array Bool (Box T))", "(Array Bool (Box E))", sort_size(4)},
        {"E", "(Seq T)", "(Seq E)", sort_size::mk_infinite()}
    };
    for (auto const& test : cases) {
        for (bool array_first : {false, true}) {
            std::string input =
                "(declare-datatype E ((e1) (e2)))\n"
                "(declare-datatype One ((one)))\n"
                "(declare-datatype Box (par (T) ((box (unbox T)))))\n"
                "(declare-datatype P (par (T) ((p (g " + std::string(test.field) + ")))))\n";
            std::string array = "(declare-const a " + std::string(test.concrete) + ")\n";
            std::string datatype = "(declare-const q (P " + std::string(test.parameter) + "))\n";
            input += array_first ? array + datatype : datatype + array;
            input += "(assert (= (g q) a))\n";
            cmd_context cmd;
            std::istringstream is(input);
            ENSURE(parse_smt2_commands(cmd, is));
            sort_size const& actual = cmd.find_func_decl(symbol("a"))->get_range()->get_num_elements();
            ENSURE(actual.is_finite() == test.expected.is_finite());
            ENSURE(actual.is_infinite() == test.expected.is_infinite());
            ENSURE(actual.is_very_big() == test.expected.is_very_big());
            if (test.expected.is_finite())
                ENSURE(actual.size() == test.expected.size());
        }
    }

    // #12220: the limit keeps the quantified query cheap, "unknown" is fine.
    std::string result = eval_datatype_commands(
        "(set-option :rlimit 200000)\n"
        "(declare-datatype E ((e1) (e2)))\n"
        "(declare-datatype P (par (T) ((p (g (Array Bool T))))))\n"
        "(declare-const q (P E))\n"
        "(declare-const a (Array Bool E))\n"
        "(declare-const b (Array Bool E))\n"
        "(declare-const c (Array Bool E))\n"
        "(declare-const d (Array Bool E))\n"
        "(assert (forall ((x (Array Bool E))) (or (= x a) (= x b) (= x c) (= x d))))\n"
        "(check-sat)\n", nullptr);
    ENSURE(result == "sat\n" || result == "unknown\n");
    check_datatype_commands(
        "(declare-datatype E ((e1) (e2)))\n"
        "(declare-datatype P (par (T) ((p (g (Array Bool T))))))\n"
        "(declare-const q (P E))\n"
        "(define-fun pair ((x E) (y E)) (Array Bool E) (store ((as const (Array Bool E)) x) true y))\n"
        "(define-sort A () (Array (Array Bool E) Int))\n"
        "(define-fun a1 () A (store ((as const A) 1) (pair e1 e1) 2))\n"
        "(define-fun a2 () A (store a1 (pair e1 e2) 2))\n"
        "(define-fun a3 () A (store a2 (pair e2 e1) 2))\n"
        "(define-fun a4 () A (store a3 (pair e2 e2) 2))\n"
        "(assert (= a4 ((as const A) 2)))\n"
        "(check-sat)\n",
        "sat\n");
}

static void test_substituted_datatype_check_sat() {
    // (Box E) is only created by instantiating the field of P, and has two values.
    std::string input =
        "(declare-datatype E ((e1) (e2)))\n"
        "(declare-datatype Box (par (T) ((box (unbox T)))))\n"
        "(declare-datatype P (par (T) ((p (g (Box T))))))\n"
        "(declare-const q1 (P E))\n"
        "(declare-const q2 (P E))\n"
        "(declare-const q3 (P E))\n";
    check_datatype_commands((input + "(assert (distinct (g q1) (g q2)))\n(check-sat)\n").c_str(), "sat\n");
    check_datatype_commands((input + "(assert (distinct (g q1) (g q2) (g q3)))\n(check-sat)\n").c_str(), "unsat\n");
}

static void test_scoped_sort_alias_datatype() {
    check_datatype_commands(
        "(declare-datatypes ((Option 1)) ((par (X) ((none) (some (val X))))))\n"
        "(define-sort OO () (Option (Option Bool)))\n"
        "(push 1)\n(declare-const y OO)\n(pop 1)\n"
        "(assert (distinct (as none OO) (as none OO)))\n"
        "(check-sat)\n", "unsat\n");
    check_datatype_commands(
        "(declare-datatype Lst (par (T) ((nil) (cons (head T) (tail (Lst T))))))\n"
        "(define-sort LI () (Lst Int))\n"
        "(push)\n(declare-const x LI)\n(pop)\n"
        "(assert (distinct (as nil LI) (as nil LI)))\n"
        "(check-sat)\n", "unsat\n");
    check_datatype_commands(
        "(declare-datatype Option (par (T) ((none) (some (val T)))))\n"
        "(define-sort OP (T) (Option T))\n"
        "(define-sort Wrapped (T) (Array Int (OP T)))\n"
        "(push)\n(declare-const x (Wrapped Int))\n"
        "(push)\n(declare-const y (OP Bool))\n(pop 2)\n"
        "(push)\n(declare-const z (Wrapped Int))\n(pop)\n"
        "(assert (distinct (as none (OP Int)) (as none (OP Int))))\n"
        "(check-sat)\n", "unsat\n");
    {
        cmd_context ctx;
        ctx.set_global_decls(true);
        std::istringstream input(
            "(declare-datatype Option (par (T) ((none) (some (val T)))))\n"
            "(define-sort OP (T) (Option T))\n"
            "(push)\n(declare-const x (OP Int))\n(pop)\n"
            "(assert (distinct (as none (OP Int)) (as none (OP Int))))\n");
        ENSURE(parse_smt2_commands(ctx, input));
        smt_params params;
        smt::context smt_ctx(ctx.m(), params);
        for (expr* a : ctx.assertions())
            smt_ctx.assert_expr(a);
        ENSURE(l_false == smt_ctx.check());
    }
    check_datatype_commands(
        "(declare-datatype Option (par (T) ((none) (some (val T)))))\n"
        "(define-sort OP (T) (Option T))\n"
        "(push)\n(declare-const x (OP Int))\n"
        "(declare-const y (OP Bool))\n(check-sat)\n", "sat\n");
    check_datatype_commands(
        "(declare-datatype Pair (par (A B) ((empty) (pair (first A) (second B)))))\n"
        "(define-sort P (A B) (Pair A B))\n"
        "(declare-const before (P Int Bool))\n"
        "(push)\n(declare-const x (P Bool Int))\n"
        "(declare-const y (P Int Int))\n"
        "(push)\n(declare-const z (P Bool Bool))\n(pop)\n"
        "(assert (= (as empty (P Bool Bool)) (as empty (P Bool Bool))))\n"
        "(pop)\n"
        "(assert (= before (pair 1 true)))\n"
        "(assert (= (first before) 1))\n"
        "(assert (distinct (as empty (P Bool Int)) (as empty (P Bool Int))))\n"
        "(check-sat)\n", "unsat\n");
    {
        cmd_context ctx;
        std::ostringstream out;
        ctx.set_regular_stream(out);
        std::istringstream input(
            "(declare-datatype Option (par (T) ((none) (some (val T)))))\n"
            "(push)\n(define-sort OP (T) (Option T))\n"
            "(declare-const x (OP Int))\n(pop)\n");
        ENSURE(parse_smt2_commands(ctx, input));
        ENSURE(!ctx.find_psort_decl(symbol("OP")));
        std::istringstream retry(
            "(define-sort OP (T) (Option T))\n"
            "(assert (distinct (as none (OP Int)) (as none (OP Int))))\n");
        ENSURE(parse_smt2_commands(ctx, retry));
        smt_params params;
        smt::context smt_ctx(ctx.m(), params);
        for (expr* a : ctx.assertions())
            smt_ctx.assert_expr(a);
        ENSURE(l_false == smt_ctx.check());
    }
}

static void check_sort_size(sort* s, sort_size const& expected) {
    sort_size const& actual = s->get_num_elements();
    ENSURE(actual.is_finite() == expected.is_finite());
    ENSURE(actual.is_infinite() == expected.is_infinite());
    ENSURE(actual.is_very_big() == expected.is_very_big());
    if (expected.is_finite())
        ENSURE(actual.size() == expected.size());
}

// Check the sizes of the sort of a field and of the datatype that has the field.
static void check_field_size(std::string const& input, char const* field, sort_size const& field_size, sort_size const& datatype_size) {
    cmd_context cmd;
    std::istringstream is(input);
    ENSURE(parse_smt2_commands(cmd, is));
    func_decl* f = cmd.find_func_decl(symbol(field));
    check_sort_size(f->get_range(), field_size);
    check_sort_size(f->get_domain(0), datatype_size);
}

static char const* const option_datatype =
    "(declare-datatypes ((Option 1)) ((par (T) ((none) (some (val T))))))\n";
// The size of a pointer does not depend on T.
static char const* const pointer_datatype =
    "(declare-datatypes ((Ptr 1)) ((par (T) ((ptr (addr Bool))))))\n";

// The sort of a field is created before the datatypes that are declared with it have a size.
static void test_datatype_block_cardinality() {
    struct test_case {
        char const* field;
        sort_size expected;
    };
    test_case cases[] = {
        {"(Option E)", sort_size(3)},
        {"(Array Bool E)", sort_size(4)},
        {"(Array Bool (Option E))", sort_size(9)},
        {"(Array (_ BitVec 64) E)", sort_size::mk_very_big()},
        {"(FiniteSet E)", sort_size(4)},
        {"(FiniteSet (Array Bool E))", sort_size(16)},
        {"(Option P)", sort_size::mk_infinite()},
        {"(Array Bool P)", sort_size::mk_infinite()},
        {"(Ptr P)", sort_size(2)}
    };
    std::string prelude = std::string(option_datatype) + pointer_datatype;
    std::string e = "((e1) (e2))";
    for (auto const& test : cases) {
        std::string p = "((nil) (p (g " + std::string(test.field) + ")))";
        // P has one more value, nil
        sort_size p_size = test.expected.is_finite() ? sort_size(test.expected.size() + 1) : test.expected;
        for (std::string const& block : {"((E 0) (P 0)) (" + e + " " + p + ")", "((P 0) (E 0)) (" + p + " " + e + ")"})
            check_field_size(prelude + "(declare-datatypes " + block + ")\n", "g", test.expected, p_size);
    }

    // Node and Edge refer to each other, but only through a pointer.
    for (char const* block : {
            "((Node 0) (Edge 0)) (((node (out Edge))) ((edge (to (Ptr Node)))))",
            "((Edge 0) (Node 0)) (((edge (to (Ptr Node)))) ((node (out Edge))))"})
        check_field_size(prelude + "(declare-datatypes " + block + ")\n", "out", sort_size(2), sort_size(2));
}

static void test_datatype_block_check_sat() {
    // P has three values
    std::string input = std::string(option_datatype) +
        "(declare-datatypes ((E 0) (P 0)) (((e1) (e2)) ((p (g (Option E))))))\n"
        "(declare-const a P)\n"
        "(declare-const b P)\n"
        "(declare-const c P)\n"
        "(declare-const d P)\n"
        "(assert (distinct a b c d))\n"
        "(check-sat)\n";
    check_datatype_commands(input.c_str(), "unsat\n");

    // (Array Bool U) has one value
    check_datatype_commands(
        "(declare-datatypes ((U 0) (P 0)) (((u)) ((p (g (Array Bool U))))))\n"
        "(define-sort A () (Array (Array Bool U) Int))\n"
        "(assert (= (store ((as const A) 1) ((as const (Array Bool U)) u) 2) ((as const A) 2)))\n"
        "(check-sat)\n",
        "sat\n");
}

// A sort can still exist with the size that it had before a pop.
static void test_datatype_cardinality_after_pop() {
    check_datatype_commands(
        "(push)\n"
        "(declare-datatypes ((E 0)) (((e1))))\n"
        "(declare-const a (Array Bool E))\n"
        "(pop)\n"
        "(declare-datatypes ((E 0)) (((e1) (e2))))\n"
        "(define-sort A () (Array (Array Bool E) Int))\n"
        "(assert (= (store ((as const A) 1) ((as const (Array Bool E)) e1) 2) ((as const A) 2)))\n"
        "(check-sat)\n",
        "unsat\n");

    check_field_size(
        "(push)\n"
        "(declare-datatypes ((P 0)) (((p1) (p2))))\n"
        "(declare-const a (Array Bool P))\n"
        "(pop)\n"
        "(declare-datatypes ((P 0)) (((nil) (p (g (Array Bool P))))))\n",
        "g", sort_size::mk_infinite(), sort_size::mk_infinite());
}

// A copy of a manager declares all datatypes together, in the order of a hash table.
static void test_datatype_cardinality_in_copy(std::string const& e, std::string const& p) {
    cmd_context cmd;
    std::istringstream is(option_datatype +
        ("(declare-datatypes ((" + e + " 0)) (((e1) (e2))))\n") +
        "(declare-datatypes ((" + p + " 0)) (((p (g (Option " + e + "))))))\n");
    ENSURE(parse_smt2_commands(cmd, is));
    ast_manager m;
    ast_translation tr(cmd.m(), m);
    sort* s = tr(cmd.find_func_decl(symbol("g"))->get_domain(0));
    // the copied sort has the original size, create it again to get the size from the copied declaration
    check_sort_size(m.mk_sort(s->get_family_id(), s->get_decl_kind(), s->get_num_parameters(), s->get_parameters()), sort_size(3));
}

static void test_inferred_match_constructor() {
    check_datatype_commands(
        "(declare-datatype O (par (X) ((none) (some (val X)))))\n"
        "(assert (= 1 (match (some 3) ((none 0) (z 1)))))\n"
        "(check-sat)\n", "sat\n");
    check_datatype_commands(
        "(declare-datatype O (par (X) ((none) (some (val X)))))\n"
        "(assert (forall ((x Int)) (= 1 (match (some x) ((none 0) (z 1))))))\n"
        "(check-sat)\n", "sat\n");
    check_datatype_commands(
        "(declare-datatype O (par (X) ((none) (some (val X)))))\n"
        "(declare-const b (O Bool))\n"
        "(assert (= 0 (match (some 3) ((none 0) ((some x) 1)))))\n"
        "(check-sat)\n", "unsat\n");
}

static void test_sequence_field_occurs_check() {
    char const* prelude =
        "(declare-datatype R ((rl) (rn (rc (Seq R)))))\n"
        "(declare-const x R)\n"
        "(declare-const s (Seq R))\n"
        "(declare-const t (Seq R))\n";
    for (char const* cycle : {
            "(assert (= x (rn (seq.++ (seq.unit x) t))))\n",
            "(assert (= x (rn s)))\n(assert (> (seq.len s) 0))\n"
            "(assert (= (seq.nth s 0) x))\n",
            "(assert (= s (seq.unit x)))\n"
            "(assert (= x (rn (seq.++ s t))))\n"}) {
        std::string input = std::string(prelude) + cycle + "(check-sat)\n";
        check_datatype_commands(input.c_str(), "unsat\n");
    }
    std::string input = std::string(prelude) +
        "(assert (= x (rn s)))\n"
        "(push)\n"
        "(assert (> (seq.len s) 0))\n"
        "(assert (= (seq.nth s 0) x))\n"
        "(check-sat)\n"
        "(pop)\n"
        "(assert (= (seq.len s) 0))\n"
        "(assert (= (seq.nth s 0) x))\n"
        "(check-sat)\n";
    check_datatype_commands(input.c_str(), "unsat\nsat\n");
}

static void test_sequence_field_occurs_check_terminates(char const* solver) {
    // The occurs check visits every sequence equivalence class once.
    // Here the sequence solver relates (stmts t) to a concatenation that contains it.
    char const* input =
        "(declare-sort E)\n"
        "(declare-datatypes ((S 0)) (((leaf (val E)) (block (stmts (Seq S))))))\n"
        "(declare-const s S)\n"
        "(declare-const t S)\n"
        "(assert ((_ is block) t))\n"
        "(assert ((_ is block) s))\n"
        "(assert (= s (seq.nth (stmts t) 2)))\n"
        "(assert (>= (seq.len (stmts s)) 5))\n"
        "(check-sat)\n"
        "(assert (= s (block (seq.unit s))))\n"
        "(check-sat)\n";
    check_datatype_commands(input, "sat\nunsat\n", solver);
}

static void test_nested_sequence_field_occurs_check(char const* solver) {
    for (unsigned depth : {2, 3}) {
        std::string field = "Tree", unit = "t", leaf = "leaf";
        for (unsigned i = 0; i < depth; ++i) {
            field = "(Seq " + field + ")";
            unit = "(seq.unit " + unit + ")";
            leaf = "(seq.unit " + leaf + ")";
        }
        std::string prelude =
            "(declare-datatype Tree ((leaf) (node (children " + field + "))))\n"
            "(declare-const t Tree)\n";
        std::string input = prelude +
            "(assert (= t (node " + unit + ")))\n(check-sat)\n";
        check_datatype_commands(input.c_str(), "unsat\n", solver);
        input = prelude +
            "(declare-const s " + field + ")\n"
            "(assert (= t (node s)))\n"
            "(push)\n(assert (= s " + unit + "))\n(check-sat)\n(pop)\n"
            "(assert (= s " + leaf + "))\n(check-sat)\n";
        check_datatype_commands(input.c_str(), "unsat\nsat\n", solver);
    }
    char const* prelude =
        "(declare-datatype Tree ((leaf) (node (children (Seq (Seq Tree))))))\n"
        "(declare-const t Tree)\n"
        "(declare-const s (Seq (Seq Tree)))\n"
        "(declare-const u (Seq Tree))\n";
    for (char const* cycle : {
            "(assert (= t (node (seq.++ s (seq.unit (seq.unit leaf))))))\n"
            "(assert (= s (seq.unit u)))\n"
            "(assert (= u (seq.++ (seq.unit leaf) (seq.unit t))))\n",
            "(assert (= t (node s)))\n"
            "(assert (> (seq.len s) 0))\n"
            "(assert (= u (seq.nth s 0)))\n"
            "(assert (> (seq.len u) 0))\n"
            "(assert (= t (seq.nth u 0)))\n",
            "(declare-const v Tree)\n"
            "(assert (= t (node (seq.unit (seq.unit v)))))\n"
            "(assert (= v (node (seq.unit (seq.unit t)))))\n"}) {
        std::string input = std::string(prelude) + cycle + "(check-sat)\n";
        check_datatype_commands(input.c_str(), "unsat\n", solver);
    }
}

// A datatype that contains itself through seq.contains, seq.prefixof or seq.suffixof has no value.
static void test_sequence_relation_occurs_check(char const* solver) {
    struct { char const* assertions; bool is_sat; } const tests[] = {
        {"(assert (seq.contains (kids x) (seq.unit x)))", false},
        {"(assert (seq.prefixof (seq.unit x) (kids x)))", false},
        {"(assert (seq.suffixof (seq.unit x) (kids x)))", false},
        {"(assert (= s (kids x)))(assert (seq.contains s (seq.unit x)))", false},
        {"(assert (seq.contains (kids x) (seq.unit y)))(assert (seq.contains (kids y) (seq.unit x)))", false},
        {"(assert (seq.prefixof (seq.unit y) (kids x)))(assert (seq.suffixof (seq.unit x) (kids y)))", false},
        {"(assert (seq.contains (kids x) s))(assert (seq.contains s (seq.unit x)))", false},
        {"(assert (seq.suffixof s (kids x)))(assert (seq.prefixof (seq.unit x) s))", false},
        {"(assert (seq.contains (kids x) (seq.unit y)))", true},
        {"(assert (not (seq.contains (kids x) (seq.unit x))))", true},
        {"(assert (or (seq.contains (kids x) (seq.unit x)) (= x y)))", true},
        // here x is an element of the larger sequence
        {"(assert (seq.contains s (kids x)))(assert (seq.contains s (seq.unit x)))", true},
        {"(assert (seq.prefixof (kids x) s))(assert (seq.suffixof (seq.unit x) s))", true},
        {"(assert (seq.contains (kids x) (seq.unit y)))(assert (seq.prefixof s (kids y)))(assert (seq.contains (kids x) s))", true}
    };
    std::string const prelude =
        "(declare-datatype T ((leaf (id Int)) (node (kids (Seq T)))))\n"
        "(declare-const x T)\n(declare-const y T)\n(declare-const s (Seq T))\n"
        "(assert ((_ is node) x))\n(assert ((_ is node) y))\n";
    for (auto const& t : tests) {
        std::string const assertions = std::string(t.assertions) + "\n", expected = t.is_sat ? "sat\n" : "unsat\n";
        check_datatype_commands((prelude + assertions + "(check-sat)\n").c_str(), expected.c_str(), solver);
        check_datatype_commands((prelude + assertions + "(push)\n(check-sat)\n").c_str(), expected.c_str(), solver);
        check_datatype_commands((prelude + "(push)\n" + assertions + "(check-sat)\n(pop)\n(check-sat)\n").c_str(),
                                (expected + "sat\n").c_str(), solver);
    }
}

static void test_later_field_occurs_check_core(char const* solver) {
    // The first field is acyclic. The second reaches t through an equality and two predicates.
    std::istringstream out(eval_datatype_commands(R"(
(set-option :produce-unsat-cores true)
(set-option :model_validate true)
(declare-datatype Tree ((leaf (val Int)) (node (other Tree) (kids (Seq Tree)))))
(declare-const t Tree)
(declare-const a (Seq Tree))
(declare-const b (Seq Tree))
(declare-const c (Seq Tree))
(declare-const g_node Bool)
(declare-const g_alias Bool)
(declare-const g_contains Bool)
(declare-const g_suffix Bool)
(assert (=> g_node (= t (node (leaf 0) a))))
(assert (seq.contains a (seq.unit (leaf 1))))
(assert (=> g_alias (= a b)))
(assert (=> g_contains (seq.contains b c)))
(assert (=> g_suffix (seq.suffixof (seq.unit t) c)))
(check-sat-assuming (g_node g_alias g_contains g_suffix))
(get-unsat-core)
(check-sat-assuming ((not g_node) g_alias g_contains g_suffix))
(check-sat-assuming (g_node (not g_alias) g_contains g_suffix))
(check-sat-assuming (g_node g_alias (not g_contains) g_suffix))
(check-sat-assuming (g_node g_alias g_contains (not g_suffix)))
)", solver));
    std::string line;
    ENSURE(std::getline(out, line) && line == "unsat");
    ENSURE(std::getline(out, line) && line.starts_with('(') && line.ends_with(')'));
    std::istringstream core(line.substr(1, line.size() - 2));
    std::set<std::string> guards;
    for (std::string guard; core >> guard;)
        guards.insert(guard);
    ENSURE((guards == std::set<std::string>{"g_node", "g_alias", "g_contains", "g_suffix"}));
    for (unsigned i = 0; i < 4; ++i)
        ENSURE(std::getline(out, line) && line == "sat");
}

static void test_mixed_container_occurs_check(char const* solver) {
    for (char const* schema : {"SS", "AA", "FF", "SA", "AS", "SF", "FS", "AF", "FA", "SAFAS"}) {
        std::string field = "Tree", cycle = "t", control = "leaf", declarations, cycles, controls;
        unsigned index = 0;
        for (char kind : std::string(schema)) {
            std::string name = "s" + std::to_string(index++);
            if (kind == 'S') {
                field = "(Seq " + field + ")";
                cycle = "(seq.unit " + cycle + ")";
                control = "(seq.unit " + control + ")";
            }
            else if (kind == 'A') {
                field = "(Array Int " + field + ")";
                cycle = "((as const " + field + ") " + cycle + ")";
                control = "((as const " + field + ") " + control + ")";
            }
            else {
                field = "(FiniteSet " + field + ")";
                cycle = "(set.singleton " + cycle + ")";
                control = "(set.singleton " + control + ")";
            }
            declarations += "(declare-const " + name + " " + field + ")\n";
            cycles += "(assert (= " + name + " " + cycle + "))\n";
            controls += "(assert (= " + name + " " + control + "))\n";
            cycle = control = name;
        }
        std::string input =
            "(declare-datatype Tree ((leaf) (node (children " + field + "))))\n"
            "(declare-const t Tree)\n" + declarations +
            "(assert (= t (node " + cycle + ")))\n"
            "(push)\n" + cycles + "(check-sat)\n(pop)\n" +
            controls + "(check-sat)\n";
        check_datatype_commands(input.c_str(), "unsat\nsat\n", solver);
    }
    check_datatype_commands(
        "(declare-datatypes ((A 0) (B 0))\n"
        " (((al) (an (af (Seq (Array Int B)))))\n"
        "  ((bl) (bn (bf (FiniteSet (Seq A)))))))\n"
        "(declare-const a A) (declare-const b B)\n"
        "(assert (= a (an (seq.unit ((as const (Array Int B)) b)))))\n"
        "(push)\n(assert (= b (bn (set.singleton (seq.unit a)))))\n"
        "(check-sat)\n(pop)\n(assert (= b bl))\n(check-sat)\n", "unsat\nsat\n", solver);
    check_datatype_commands(
        "(declare-datatype T ((leaf) (node (children (Seq (Array Int (FiniteSet T)))))))\n"
        "(declare-const t T) (declare-const a (Array Int (FiniteSet T)))\n"
        "(declare-const b Bool)\n"
        "(assert (= t (node (seq.unit a))))\n"
        "(assert (or (not b) (set.in t (select a 0))))\n"
        "(push)\n(assert b)\n(check-sat)\n(pop)\n"
        "(assert (not b))\n(check-sat)\n", "unsat\nsat\n", solver);
    check_datatype_commands(
        "(declare-datatype T ((leaf) (node (children (Seq (FiniteSet T))))))\n"
        "(declare-const t T) (declare-const s (Seq (FiniteSet T)))\n"
        "(assert (= t (node s)))\n"
        "(assert (= s (seq.++ s (as seq.empty (Seq (FiniteSet T))))))\n"
        "(assert (= s (seq.unit (set.difference (set.singleton t) (set.singleton t)))))\n"
        "(check-sat)\n", "sat\n", solver);
    check_datatype_commands(
        "(declare-datatype T ((leaf) (node (children (Seq (Array Bool (Seq T)))))))\n"
        "(declare-const t T) (declare-const a (Array Bool (Seq T)))\n"
        "(assert (= t (node (seq.unit a))))\n"
        "(push)\n"
        "(assert (= a (store (store ((as const (Array Bool (Seq T))) (seq.unit t))\n"
        " false (as seq.empty (Seq T))) true (as seq.empty (Seq T)))))\n"
        "(check-sat)\n", "sat\n", solver);
    check_datatype_commands(
        "(declare-datatype T ((leaf) (node (children (Seq (FiniteSet T))))))\n"
        "(declare-const t T) (declare-const u (FiniteSet T))\n"
        "(declare-const v (FiniteSet T))\n"
        "(assert (= t (node (seq.unit (set.difference u v)))))\n"
        "(check-sat)\n(push)\n"
        "(assert (= u (set.singleton t)))\n"
        "(assert (= v (set.singleton t)))\n(check-sat)\n", "sat\nsat\n", solver);
    check_datatype_commands(
        "(declare-datatype T ((leaf) (node (children (Seq (FiniteSet T))))))\n"
        "(declare-const t T) (declare-const u (FiniteSet T))\n"
        "(assert (= t (node (seq.unit (set.union u (set.singleton t))))))\n"
        "(check-sat)\n", "unsat\n", solver);
}

static void test_nested_container_covariance() {
    for (char const* field : {
            "(Array Tree Int)", "(Seq (Array Tree Int))", "(FiniteSet (Array Tree Int))",
            "(Array Int (Seq (Array Tree Int)))", "(Seq (Array (Seq Tree) Int))",
            "(Array Int Tree Int)"}) {
        Z3_config cfg = Z3_mk_config();
        Z3_context ctx = Z3_mk_context(cfg);
        Z3_del_config(cfg);
        Z3_set_error_handler(ctx, [](Z3_context, Z3_error_code) {});
        std::string input = std::string("(declare-datatype Tree ((leaf) (node (children ") + field + "))))\n";
        std::string actual = Z3_eval_smtlib2_string(ctx, input.c_str());
        ENSURE(Z3_get_error_code(ctx) == Z3_PARSER_ERROR);
        ENSURE(actual.find("datatype is not co-variant") != std::string::npos);
        Z3_del_context(ctx);
    }
}

static void test_subterm_recursive_polarity() {
    char const* declarations =
        "(declare-datatype L ((nil) (cons (hd Int) (tl L))) :subterm sub)\n"
        "(declare-const x L)\n"
        "(declare-const y L)\n";
    for (unsigned relevancy : {0, 2}) {
        std::string prelude = "(set-option :smt.relevancy " + std::to_string(relevancy) + ")\n" + declarations;
        std::string input = prelude +
            "(assert (sub x y))\n(assert (sub y x))\n(assert (distinct x y))\n(check-sat)\n";
        check_datatype_commands(input.c_str(), "unsat\n");
        input = prelude +
            "(assert (= y (cons 1 (cons 2 nil))))\n"
            "(assert ((_ is cons) x))\n(assert (= (hd x) 3))\n"
            "(assert (sub x y))\n(check-sat)\n";
        check_datatype_commands(input.c_str(), "unsat\n");
        input = prelude +
            "(assert (= y (cons 1 (cons 2 nil))))\n"
            "(assert (= x (cons 2 nil)))\n(assert (sub x y))\n(check-sat)\n";
        check_datatype_commands(input.c_str(), "sat\n");
        input = prelude +
            "(assert (= x (cons 2 nil)))\n(assert (sub x y))\n"
            "(push)\n(assert (= y nil))\n(check-sat)\n(pop)\n"
            "(assert (= y (cons 1 x)))\n(check-sat)\n";
        check_datatype_commands(input.c_str(), "unsat\nsat\n");
        input = prelude +
            "(assert (= x (cons 2 nil)))\n(assert (= y (cons 1 nil)))\n"
            "(assert (not (sub x y)))\n(check-sat)\n";
        check_datatype_commands(input.c_str(), "sat\n");
    }
}

static void test_subterm_merge() {
    char const* declarations =
        "(declare-datatype Nat ((Z) (S (pred Nat))) :subterm P)\n"
        "(declare-const a Nat)\n"
        "(declare-const b Nat)\n"
        "(declare-const x Nat)\n";
    std::string assertions =
        "(assert (P Z a))\n"
        "(assert (not (P x (S (S b)))))\n"
        "(assert (= b (S (S a))))\n";
    check_datatype_commands((declarations + assertions + "(check-sat)\n").c_str(), "sat\n");
    for (unsigned relevancy : {0, 2}) {
        std::string input =
            "(set-option :smt.relevancy " + std::to_string(relevancy) + ")\n" +
            declarations + assertions +
            "(push)\n"
            "(assert (= x Z))\n"
            "(check-sat)\n"
            "(pop)\n"
            "(assert (= x (S (S (S b)))))\n"
            "(check-sat)\n";
        check_datatype_commands(input.c_str(), "unsat\nsat\n");
    }
}

// Subterm predicates are enforced by the sat.smt core (sat.euf=true), issue #12023.
static void test_subterm_sat_euf() {
    Z3_global_param_set("sat.euf", "true");
    auto check = [](char const* declarations, char const* assertions, char const* expected) {
        check_datatype_commands((std::string(declarations) + assertions).c_str(), expected);
    };
    char const* list =
        "(declare-datatype L ((nil) (cons (hd Int) (tl L))) :subterm sub)\n"
        "(declare-const x L)\n"
        "(declare-const y L)\n"
        "(declare-const z L)\n";
    check(list, "(assert (= y (cons 1 (cons 2 nil))))\n(assert ((_ is cons) x))\n(assert (= (hd x) 3))\n"
                "(assert (sub x y))\n(check-sat)\n", "unsat\n");
    check(list, "(assert (= y (cons 1 (cons 2 nil))))\n(assert (= x (cons 2 nil)))\n(assert (sub x y))\n(check-sat)\n", "sat\n");
    check(list, "(assert (= y (cons 1 (cons 2 nil))))\n(assert (= x (cons 2 nil)))\n(assert (not (sub x y)))\n(check-sat)\n", "unsat\n");
    check(list, "(assert (= x (cons 2 nil)))\n(assert (= y (cons 1 nil)))\n(assert (not (sub x y)))\n(check-sat)\n", "sat\n");
    check(list, "(assert (not (sub x x)))\n(check-sat)\n", "unsat\n");
    check(list, "(assert (sub x y))\n(assert (sub y x))\n(assert (distinct x y))\n(check-sat)\n", "unsat\n");
    check(list, "(assert (sub x y))\n(assert (sub y z))\n(assert (not (sub x z)))\n(check-sat)\n", "unsat\n");
    check(list, "(assert (sub x y))\n(assert (sub y z))\n(assert (sub z x))\n(assert (distinct x z))\n(check-sat)\n", "unsat\n");
    check(list, "(assert (sub (cons 1 x) x))\n(check-sat)\n", "unsat\n");
    check(list, "(assert (not (sub nil x)))\n(check-sat)\n", "unsat\n");
    check(list, "(assert (sub x nil))\n(assert (distinct x nil))\n(check-sat)\n", "unsat\n");
    check(list, "(assert ((_ is cons) x))\n(assert (sub x y))\n(assert (distinct x y))\n"
                "(assert (distinct x (tl y)))\n(check-sat)\n", "sat\n");
    check(list, "(assert (= x (cons 2 nil)))\n(assert (sub x y))\n"
                "(push)\n(assert (= y nil))\n(check-sat)\n(pop)\n"
                "(assert (= y (cons 1 x)))\n(check-sat)\n", "unsat\nsat\n");
    char const* nat =
        "(declare-datatype Nat ((Z) (S (pred Nat))) :subterm P)\n"
        "(declare-const a Nat)\n"
        "(declare-const b Nat)\n"
        "(declare-const x Nat)\n"
        "(assert (P Z a))\n"
        "(assert (not (P x (S (S b)))))\n"
        "(assert (= b (S (S a))))\n";
    check(nat, "(check-sat)\n(push)\n(assert (= x Z))\n(check-sat)\n(pop)\n"
               "(assert (= x (S (S (S b)))))\n(check-sat)\n", "sat\nunsat\nsat\n");
    char const* tree =
        "(declare-datatype T ((leaf (val Int)) (node (left T) (right T))) :subterm sub)\n"
        "(declare-const t T)\n"
        "(declare-const u T)\n"
        "(assert (= t (node (leaf 1) (node (leaf 2) (leaf 3)))))\n";
    check(tree, "(assert (sub (leaf 3) t))\n(check-sat)\n", "sat\n");
    check(tree, "(assert (sub (leaf 4) t))\n(check-sat)\n", "unsat\n");
    check(tree, "(assert (not (sub (node (leaf 2) (leaf 3)) t)))\n(check-sat)\n", "unsat\n");
    check(tree, "(assert (sub u t))\n(assert ((_ is node) u))\n(assert (distinct u t))\n"
                "(assert (not (sub (leaf 2) u)))\n(check-sat)\n", "unsat\n");
    check(tree, "(assert (sub u t))\n(assert ((_ is leaf) u))\n(assert (> (val u) 2))\n(check-sat)\n", "sat\n");
    Z3_global_param_set("sat.euf", "false");
}

// Relevancy propagation of the sat.smt core (smt.relevancy=3), issue #12033:
// - the literals of datatype case splits are relevant, otherwise their assignment does not
//   reach the datatype solver and final check does not terminate;
// - a literal that is assigned before it is set relevant is asserted to the E-graph and the theories.
// The resource limit turns non-termination into "unknown".
static void test_relevancy_sat_euf() {
    Z3_global_param_set("sat.euf", "true");
    Z3_global_param_set("smt.relevancy", "3");
    // check-sat, and for sat the value of the conjunction of the assertions in the model
    auto check = [](char const* phase, unsigned seed, char const* declarations, std::initializer_list<char const*> assertions, bool is_sat) {
        Z3_global_param_set("sat.phase", phase);
        Z3_global_param_set("sat.random_seed", std::to_string(seed).c_str());
        std::string input = "(set-option :rlimit 2000000)\n";
        std::string conjunction = "(and";
        input += declarations;
        for (char const* a : assertions) {
            input += std::string("(assert ") + a + ")\n";
            conjunction += std::string(" ") + a;
        }
        input += "(check-sat)\n";
        if (is_sat)
            input += "(eval " + conjunction + ") :completion true)\n";
        check_datatype_commands(input.c_str(), is_sat ? "sat\ntrue\n" : "unsat\n");
    };
    char const* list =
        "(declare-datatype L ((nil) (cons (hd Int) (tl L))))\n"
        "(declare-const a L)\n"
        "(declare-const b L)\n"
        "(declare-const p Bool)\n";
    // the unfolding of (sub a b) is satisfied by a = b, which is assigned to true before it is relevant
    char const* subterm =
        "(declare-datatype L ((nil) (cons (hd Int) (tl L))) :subterm sub)\n"
        "(declare-const a L)\n"
        "(declare-const b L)\n"
        "(declare-const p Bool)\n"
        "(declare-const q Bool)\n"
        "(declare-const x Int)\n"
        "(assert (sub a b))\n"
        "(assert (is-cons b))\n(assert (= (hd b) 2))\n(assert (= (tl b) nil))\n"
        "(assert (is-cons a))\n(assert (= (tl a) nil))\n(assert (= (hd a) x))\n"
        "(assert (or p q))\n(assert (or (not p) (not q)))\n"
        "(assert (or p (= a b)))\n"
        "(assert (or q (= x 5)))\n(assert (or (not q) (= x 6)))\n";
    char const* tree =
        "(declare-datatype T ((leaf (val Int)) (node (left T) (right T))))\n"
        "(declare-const t T)\n";
    char const* color =
        "(declare-datatype C ((red) (green) (blue)))\n"
        "(declare-const c C)\n"
        "(declare-const d C)\n"
        "(declare-const p Bool)\n";
    // interface equalities: the theory sets (= x y), (= a b) relevant during final check,
    // where the literal is assigned already and p satisfies the clause
    char const* arith =
        "(declare-fun f (Int) Int)\n"
        "(declare-const x Int)\n"
        "(declare-const y Int)\n"
        "(declare-const z Int)\n"
        "(declare-const p Bool)\n";
    char const* array =
        "(declare-const a (Array Int Int))\n"
        "(declare-const b (Array Int Int))\n"
        "(declare-fun f ((Array Int Int)) Int)\n"
        "(declare-const p Bool)\n";
    for (unsigned seed = 0; seed < 4; ++seed) {
        for (char const* phase : { "caching", "always_true", "always_false", "random" }) {
            check(phase, seed, subterm, { "(not (sub a (tl b)))" }, false);
            check(phase, seed, subterm, {}, false);
            check(phase, seed, color, { "(or p (= c red))", "(not (= c d))", "(not (= d blue))" }, true);
            check(phase, seed, arith, { "(or p (= x y))", "(not (= (f x) (f y)))", "(not (= (f y) (f z)))", "(not (= (f x) (f z)))",
                                        "(<= 0 x)", "(<= x 1)", "(<= 0 y)", "(<= y 1)", "(<= 0 z)", "(<= z 1)" }, false);
            check(phase, seed, array, { "(or p (= a b))", "(= (f a) 1)", "(= (f b) 2)" }, true);
            // sat.phase=always_false does not terminate on the inputs below at any relevancy level:
            // every split literal (= (tl .. (tl a)) nil) is decided false.
            if (phase == std::string("always_false"))
                continue;
            check(phase, seed, list, { "(is-cons a)" }, true);
            check(phase, seed, list, { "(is-cons b)", "(= (hd b) 2)", "(is-cons a)", "(= (hd a) 3)", "(or p (= a b))" }, true);
            check(phase, seed, tree, { "(is-node t)", "(is-node (left t))", "(not (= (left (left t)) (right t)))" }, true);
        }
    }
    Z3_global_param_set("sat.phase", "caching");
    Z3_global_param_set("sat.random_seed", "0");
    Z3_global_param_set("smt.relevancy", "2");
    Z3_global_param_set("sat.euf", "false");
}

static void test_non_recursive_recognizer_phases() {
    cmd_context ctx;
    std::stringstream input(
        "(declare-datatype T ((nil) (leaf (value Int)) (cons (tail T))"
        " (seq-node (children (Seq T))) (array-node (entries (Array Int T)))))\n"
        "(declare-datatype E ((a) (b)))\n"
        "(declare-const x T)\n"
        "(declare-const e E)\n"
        "(assert ((_ is nil) x))\n"
        "(assert ((_ is leaf) x))\n"
        "(assert ((_ is cons) x))\n"
        "(assert ((_ is seq-node) x))\n"
        "(assert ((_ is array-node) x))\n"
        "(assert ((_ is a) e))\n");
    ENSURE(parse_smt2_commands(ctx, input));
    smt_params params;
    smt::context smt_ctx(ctx.m(), params);
    smt_ctx.push();
    unsigned i = 0;
    for (expr* a : ctx.assertions()) {
        smt_ctx.internalize(a, false);
        ENSURE(smt_ctx.try_true_first(smt_ctx.get_bool_var(a)) == (i < 2));
        ++i;
    }
}

static void test_datatype_fully_interpreted() {
    cmd_context ctx;
    std::istringstream input(R"(
(declare-sort U 0)
(declare-datatypes ((Tree 1) (Forest 1))
  ((par (A) ((leaf (value A)) (branch (children (Forest A)))))
   (par (A) ((empty) (nodes (items (Array Bool (Tree A))))))))
(declare-const partial (Forest U))
(declare-const total (Forest Int))
(declare-const nested (Forest (Forest Int)))
(declare-datatype Growing (par (A) ((zero) (step (next (Growing (Array Int A)))))))
(declare-const growing (Growing Int))
)");
    ENSURE(parse_smt2_commands(ctx, input));
    auto fully_interpreted = [&](char const* name) {
        return ctx.m().is_fully_interp(ctx.find_func_decl(symbol(name))->get_range());
    };
    ENSURE(!fully_interpreted("partial"));
    ENSURE(fully_interpreted("total"));
    ENSURE(fully_interpreted("nested"));
    ENSURE(!fully_interpreted("growing"));
}

void tst_parametric_datatype() {
    test_failed_datatype_declarations();
    test_scoped_sort_alias_datatype();
    test_non_recursive_recognizer_phases();
    test_inferred_match_constructor();
    test_sequence_field_occurs_check();
    for (char const* solver : {"seq", "nseq"}) {
        test_sequence_field_occurs_check_terminates(solver);
        test_nested_sequence_field_occurs_check(solver);
        test_sequence_relation_occurs_check(solver);
        test_later_field_occurs_check_core(solver);
        test_mixed_container_occurs_check(solver);
    }
    test_nested_container_covariance();
    test_subterm_recursive_polarity();
    test_subterm_merge();
    test_subterm_sat_euf();
    test_relevancy_sat_euf();
    test_polymorphic_datatype_api();
    test_nested_datatype_declaration_printing();
    test_smt2_parametric_datatype_is_constructor();
    test_smt2_shared_accessor_name();
    test_subterm_declarations();
    test_datatype_block_cardinality();
    test_datatype_block_check_sat();
    test_datatype_cardinality_after_pop();
    test_datatype_cardinality_in_copy("E", "P");
    test_datatype_cardinality_in_copy("P", "E");
    test_array_field_cardinality();
    test_substituted_sort_cardinality();
    test_substituted_datatype_check_sat();
    test_datatype_fully_interpreted();
}
