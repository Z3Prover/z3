
/*++
Copyright (c) 2015 Microsoft Corporation

--*/

// This is to test the print-parse facilities over the API
// for SMT-LIB2.

#include "api/z3.h"
#include "ast/ast_pp_util.h"
#include "ast/arith_decl_plugin.h"
#include "ast/ast_smt2_pp.h"
#include "ast/ast_smt_pp.h"
#include "ast/bv_decl_plugin.h"
#include "ast/reg_decl_plugins.h"
#include "cmd_context/cmd_context.h"
#include "parsers/smt2/smt2parser.h"
#include "util/debug.h"
#include <cstdio>
#include <fstream>
#include <iostream>
#include <sstream>

void test_print(Z3_context ctx, Z3_ast_vector av) {
    Z3_set_ast_print_mode(ctx, Z3_PRINT_SMTLIB2_COMPLIANT);
    Z3_ast* args = new Z3_ast[Z3_ast_vector_size(ctx, av)];
    for (unsigned i = 0; i < Z3_ast_vector_size(ctx, av); ++i) {
        args[i] = Z3_ast_vector_get(ctx, av, i);
    }
    Z3_ast a = Z3_mk_and(ctx, Z3_ast_vector_size(ctx, av), args);
    Z3_inc_ref(ctx, a);
    delete[] args;
    char const* spec1 = Z3_benchmark_to_smtlib_string(ctx, "test", nullptr, nullptr, nullptr, 0, nullptr, a);
    Z3_dec_ref(ctx, a);
    std::cout << "spec1: benchmark->string\n" << spec1 << "\n";

    std::cout << "attempting to parse spec1...\n";
    Z3_ast_vector b = 
        Z3_parse_smtlib2_string(ctx, 
                                spec1,
                                0,
                                nullptr,
                                nullptr,
                                0,
                                nullptr,
                                nullptr);
    std::cout << "parse successful, converting ast->string\n";
    Z3_ast_vector_inc_ref(ctx, b);
    char const* spec2 = Z3_ast_vector_to_string(ctx, b);
    std::cout << "spec2: string->ast->string\n" << spec2 << "\n";
    Z3_ast_vector_dec_ref(ctx, b);
}

void test_parseprint(char const* spec) {
    Z3_context ctx = Z3_mk_context(nullptr);
    std::cout << "spec:\n" << spec << "\n";

    Z3_ast_vector a = 
        Z3_parse_smtlib2_string(ctx, 
                                spec,
                                0,
                                nullptr,
                                nullptr,
                                0,
                                nullptr,
                                nullptr);
    
    std::cout << "done parsing\n";
    Z3_ast_vector_inc_ref(ctx, a);
    test_print(ctx, a);

    std::cout << "done printing\n";

    Z3_ast_vector_dec_ref(ctx, a);
    Z3_del_context(ctx);
}

static bool is_error = false;
void setError(Z3_context c, Z3_error_code e) {
    is_error = true;
}

void test_eval(Z3_context ctx, Z3_string spec, bool shouldFail) {
    std::cout << "spec:\n" << spec << "\n";

    std::string resp;
    is_error = false;
    resp = Z3_eval_smtlib2_string(ctx, spec);

    if (!is_error)
        std::cout << "response:\n" << resp << "\n";

    if (shouldFail != is_error) {
        if (shouldFail)
            throw std::runtime_error("should have failed");
        else
            throw std::runtime_error("should have succeeded");
    }
}


void test_repeated_eval() {
    // Z3_eval_smtlib2_string reuses the parser and the scanner
    // when called repeteadly on the same context.
    //
    // These tests rehearse that earlier calls do not interfere
    // with the result of later calls if the SMT queries are independent.

    char const* spec1 =
        "(push)\n"
        "(declare-datatypes (T) ((list (nil) (cons (car T) (cdr list)))))\n"
        "(declare-const x Int)\n"
        "(declare-const l (list Int))\n"
        "(declare-fun f ((list Int)) Bool)\n"
        "(assert (f (cons x l)))\n"
        "(check-sat)\n"
        "(pop)\n";

    char const* spec2 =
        "(push)\n"
        "(declare-const a (Array Int Int))\n"
        "(declare-const b (Array (Array Int Int) Bool))\n"
        "(assert (select b a))\n"
        "(assert (= b ((as const (Array (Array Int Int) Bool)) true)))\n"
        "(assert (= b (store b a true)))\n"
        "(declare-const b1 (Array Bool Bool))\n"
        "(declare-const b2 (Array Bool Bool))\n"
        "(assert (= ((as const (Array Bool Bool)) false) ((_ map and) b1 b2)))\n"
        "(check-sat)\n"
        "(pop)\n";

    char const* spec3 =
        "(push)\n"
        "(declare-const a@ (Array Int Int))\n"
        "(declare-const b (Array (Array Int Int) Bool))\n"
        "(assert (select b a))\n"
        "(check-sat)\n"
        "(pop)\n";

    char const* spec4 =
        "(push)\n"
        "(declare-const a (Array Int Int))\n"
        "(declare-const b# (Array (Array Int Int) Bool))\n"
        "(assert (select b a))\n"
        "(check-sat)\n"
        "(pop)\n";

    Z3_context ctx = Z3_mk_context(nullptr);
    Z3_set_error_handler(ctx, setError);
    std::cout << "testing Z3_eval_smtlib2_string\n";

    try {
        test_eval(ctx, spec1, false);
        std::cout << "successful call after successful call\n";
        test_eval(ctx, spec2, false);
        std::cout << "failing call after successful call\n";
        test_eval(ctx, spec3, true);
        std::cout << "failing call after failing call\n";
        test_eval(ctx, spec4, true);
        std::cout << "successful call after failing call\n";
        test_eval(ctx, spec1, false);
    }
    catch(...) {
        std::cout << "Error: uncaught exception\n";
        throw;
    }

    std::cout << "done evaluating\n";

    Z3_del_context(ctx);
}

void test_ho_curried_application() {
    char const* spec =
        "(set-logic HO_ALL)\n"
        "(declare-fun transfer () (-> (-> Int Bool) (-> Int Bool)))\n"
        "(assert (forall ((P (-> Int Bool))) (=> (P 0) ((transfer P) 0))))\n"
        "(declare-fun top () (-> Int Bool))\n"
        "(assert (forall ((x Int)) (top x)))\n"
        "(assert (not ((transfer top) 0)))\n"
        "(check-sat)\n";

    Z3_context ctx = Z3_mk_context(nullptr);
    Z3_set_error_handler(ctx, setError);
    test_eval(ctx, spec, false);
    Z3_del_context(ctx);
}

void test_ho_choice_expression() {
    char const* spec =
        "(set-logic HO_ALL)\n"
        "(declare-sort U 0)\n"
        "(declare-fun P () (-> U Bool))\n"
        "(assert (exists ((x U)) (P x)))\n"
        "(declare-fun witness () U)\n"
        "(assert (= witness (choice ((x U)) (P x))))\n"
        "(assert (not (P witness)))\n"
        "(check-sat)\n";

    Z3_context ctx = Z3_mk_context(nullptr);
    Z3_set_error_handler(ctx, setError);
    test_eval(ctx, spec, false);
    Z3_del_context(ctx);
}

void test_name(Z3_string spec, Z3_string expected_name) {
    Z3_context ctx = Z3_mk_context(nullptr);
    Z3_set_error_handler(ctx, setError);
    std::cout << "spec:\n" << spec << "\n";
    is_error = false;

    Z3_ast_vector a =
        Z3_parse_smtlib2_string(ctx,
                                spec,
                                0,
                                nullptr,
                                nullptr,
                                0,
                                nullptr,
                                nullptr);

    std::cout << "done parsing\n";
    ENSURE(is_error == (expected_name == nullptr));
    if (is_error) {
        Z3_del_context(ctx);
        return;
    }
    Z3_ast_vector_inc_ref(ctx, a);

    ENSURE(Z3_ast_vector_size(ctx, a) == 1)
    Z3_ast c = Z3_ast_vector_get(ctx, a, 0);
    Z3_inc_ref(ctx, c);
    Z3_app app = Z3_to_app(ctx, c);
    Z3_func_decl decl = Z3_get_app_decl(ctx, app);
    Z3_symbol symbol = Z3_get_decl_name(ctx, decl);
    Z3_string name = Z3_get_symbol_string(ctx, symbol);
    bool success = std::string(name) == std::string(expected_name);
    Z3_dec_ref(ctx, c);
    Z3_ast_vector_dec_ref(ctx, a);
    Z3_del_context(ctx);
    ENSURE(success);
}

void test_symbol_escape() {

#define SYMBOL_ASSERTION(N)            \
        "(declare-const " N " Bool)\n" \
        "(assert " N ")\n"             \
        "(check-sat)\n"

    std::cout << "testing Z3_eval_smtlib2_string\n";

    try {
        // Per the SMT-LIB 2.5+ standard, quoted symbols support no escape
        // mechanism: '|' always terminates the token and '\' is not a
        // legal character inside a quoted symbol (it must be rejected).
        test_name(SYMBOL_ASSERTION("|a|"), "a");
        test_name(SYMBOL_ASSERTION("|a\\|"), nullptr);
        test_name(SYMBOL_ASSERTION("|a\\||"), nullptr);
        test_name(SYMBOL_ASSERTION("|a\\\\|"), nullptr);
        test_name(SYMBOL_ASSERTION("|a\\\\||"), nullptr);
        test_name(SYMBOL_ASSERTION("|a\\a|"), nullptr);
        test_name(SYMBOL_ASSERTION("|a\\a"), nullptr);
    }
    catch(...) {
        std::cout << "Error: uncaught exception\n";
        throw;
    }

    std::cout << "done evaluating\n";
}

void test_builtin_signature_clash() {
    char const* rejected[] = {
        "(declare-fun and (Bool Bool) Int)",
        "(define-fun not ((a Bool)) Bool false)",
        "(declare-const true Bool)",
        "(define-fun = ((a Int) (b Int)) Bool true)",
        "(define-fun ite ((c Bool) (a Int) (b Int)) Int 0)",
        "(define-fun + ((a Int) (b Int)) Int 0)",
        "(define-fun-rec and ((a Bool) (b Bool)) Bool false)"
    };

    for (char const* spec : rejected) {
        Z3_context ctx = Z3_mk_context(nullptr);
        Z3_set_error_handler(ctx, setError);
        is_error = false;
        Z3_parse_smtlib2_string(ctx, spec, 0, nullptr, nullptr, 0, nullptr, nullptr);
        ENSURE(is_error);
        Z3_del_context(ctx);
    }

    Z3_context ctx = Z3_mk_context(nullptr);
    Z3_set_error_handler(ctx, setError);
    test_eval(ctx,
              "(declare-fun and (Int Int) Int)\n"
              "(assert (= (and 1 2) 0))\n"
              "(check-sat)\n",
              false);
    Z3_del_context(ctx);
}

void test_logic_sort_namespace() {
    struct test_case {
        char const* source;
        bool error;
    };
    for (auto const& test : {
            test_case{"(set-logic UF)(declare-sort Set 0)"
                      "(declare-const x Set)(assert (= x x))", false},
            test_case{"(set-logic QF_UF)(declare-sort Set 0)"
                      "(declare-const x Set)(assert (= x x))", false},
            test_case{"(set-logic UF)(declare-const x (Set Bool))", true},
            test_case{"(declare-const x (Set Bool))(assert (select x true))", false},
            test_case{"(set-logic ALL)(declare-const x (Set Bool))"
                      "(assert (select x true))", false},
            test_case{"(set-logic HORN)(declare-const x (Set Bool))"
                      "(assert (select x true))", false}}) {
        Z3_context ctx = Z3_mk_context(nullptr);
        Z3_set_error_handler(ctx, setError);
        is_error = false;
        Z3_ast_vector assertions = Z3_parse_smtlib2_string(
            ctx, test.source, 0, nullptr, nullptr, 0, nullptr, nullptr);
        ENSURE(is_error == test.error);
        if (!test.error)
            ENSURE(Z3_ast_vector_size(ctx, assertions) == 1);
        Z3_del_context(ctx);
    }

    Z3_context ctx = Z3_mk_context(nullptr);
    Z3_set_error_handler(ctx, setError);
    Z3_parser_context parser = Z3_mk_parser_context(ctx);
    Z3_parser_context_inc_ref(ctx, parser);
    Z3_sort kept = Z3_mk_uninterpreted_sort(ctx, Z3_mk_string_symbol(ctx, "Kept"));
    Z3_parser_context_add_sort(ctx, parser, kept);
    is_error = false;
    Z3_ast_vector assertions = Z3_parser_context_from_string(ctx, parser,
        "(push)(set-logic UF)(declare-sort Set 0)"
        "(declare-const x Set)(assert (= x x))");
    ENSURE(!is_error && Z3_ast_vector_size(ctx, assertions) == 1);
    assertions = Z3_parser_context_from_string(ctx, parser,
        "(pop)(declare-sort Set 0)(declare-const x Set)"
        "(declare-const y Kept)(assert (= x x))(assert (= y y))");
    ENSURE(!is_error && Z3_ast_vector_size(ctx, assertions) == 2);
    Z3_parser_context_dec_ref(ctx, parser);
    Z3_del_context(ctx);
}

void test_binary_concat_printing() {
    Z3_context ctx = Z3_mk_context(nullptr);
    Z3_set_ast_print_mode(ctx, Z3_PRINT_SMTLIB2_COMPLIANT);
    char const* declarations =
        "(declare-const x (_ BitVec 1))"
        "(declare-const y (_ BitVec 1))"
        "(declare-const z (_ BitVec 1))"
        "(declare-const w (_ BitVec 3))";
    Z3_ast_vector assertions = Z3_parse_smtlib2_string(
        ctx, (std::string(declarations) + "(assert (= (concat x y z) w))").c_str(),
        0, nullptr, nullptr, 0, nullptr, nullptr);
    Z3_ast_vector_inc_ref(ctx, assertions);
    ENSURE(Z3_ast_vector_size(ctx, assertions) == 1);
    std::string printed = Z3_ast_to_string(ctx, Z3_ast_vector_get(ctx, assertions, 0));
    ENSURE(printed.find("(concat (concat x y) z)") != std::string::npos);
    ENSURE(printed.find("(concat x y z)") == std::string::npos);

    Z3_ast_vector reparsed = Z3_parse_smtlib2_string(
        ctx, (std::string(declarations) + "(assert " + printed + ")").c_str(),
        0, nullptr, nullptr, 0, nullptr, nullptr);
    Z3_ast_vector_inc_ref(ctx, reparsed);
    ENSURE(Z3_ast_vector_size(ctx, reparsed) == 1);
    Z3_ast_vector_dec_ref(ctx, reparsed);
    Z3_ast_vector_dec_ref(ctx, assertions);
    Z3_del_context(ctx);
}



void test_quoted_symbol_printing() {
    // Names that are not simple symbols have to be quoted to be read back.
    for (char const* name : { "a b", "a'", "'a", "1a", "a.b?!", "forall", "_", "as", "check-sat",
                              "a|b", "|a|b|", "a\\b", "|a\\b|", "|a", "a|" }) {
        Z3_context ctx = Z3_mk_context(nullptr);
        Z3_set_error_handler(ctx, setError);
        is_error = false;
        Z3_sort s = Z3_mk_uninterpreted_sort(ctx, Z3_mk_string_symbol(ctx, name));
        Z3_ast x = Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, name), s);
        Z3_ast y = Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, "y"), s);
        Z3_ast eq = Z3_mk_eq(ctx, x, y);
        Z3_solver solver = Z3_mk_simple_solver(ctx);
        Z3_solver_inc_ref(ctx, solver);
        Z3_solver_assert(ctx, solver, eq);
        std::string const printed[] = {
            Z3_solver_to_string(ctx, solver),
            Z3_benchmark_to_smtlib_string(ctx, "", nullptr, nullptr, nullptr, 0, nullptr, eq) };
        for (std::string const& str : printed) {
            Z3_ast_vector parsed = Z3_parse_smtlib2_string(
                ctx, str.c_str(), 0, nullptr, nullptr, 0, nullptr, nullptr);
            ENSURE(!is_error && Z3_ast_vector_size(ctx, parsed) == 1);
        }
        Z3_solver_dec_ref(ctx, solver);
        Z3_del_context(ctx);
    }

    // Different symbols keep different names, and a suffix stays inside the bars.
    smt_renaming rn;
    ENSURE(rn.get_symbol(symbol("a b"), false) == symbol("|a b|"));
    ENSURE(rn.get_symbol(symbol("a b"), true) == symbol("|a b!1|"));
    ENSURE(rn.get_symbol(symbol("a b"), true) == symbol("|a b!1|"));
    ENSURE(rn.get_symbol(symbol("a b"), false) == symbol("|a b|"));
    ENSURE(rn.get_symbol(symbol("|a b|"), false) == symbol("|a b!2|"));
    ENSURE(rn.get_symbol(symbol("x"), false) == symbol("x"));
    ENSURE(rn.get_symbol(symbol("x"), true) == symbol("x!1"));
    ENSURE(rn.get_symbol(symbol("x!1"), false) == symbol("x!1!1"));

    // abc and |abc| denote the same SMT-LIB symbol and are named apart.
    ENSURE(rn.get_symbol(symbol("abc"), false) == symbol("abc"));
    ENSURE(rn.get_symbol(symbol("|abc|"), false) == symbol("|abc!1|"));
    // Reserved words are quoted; '|' and '\' cannot occur in any symbol.
    ENSURE(rn.get_symbol(symbol("forall"), false) == symbol("|forall|"));
    ENSURE(rn.get_symbol(symbol("a|b"), false) == symbol("|a_b|"));
    ENSURE(rn.get_symbol(symbol("a\\b"), false) == symbol("|a_b!1|"));

    {
        Z3_context ctx = Z3_mk_context(nullptr);
        Z3_set_error_handler(ctx, setError);
        is_error = false;
        Z3_ast a = Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, "abc"), Z3_mk_bool_sort(ctx));
        Z3_ast b = Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, "|abc|"), Z3_mk_bool_sort(ctx));
        Z3_ast f = Z3_mk_xor(ctx, a, b);
        std::string str = Z3_benchmark_to_smtlib_string(ctx, "", nullptr, nullptr, nullptr, 0, nullptr, f);
        Z3_solver solver = Z3_mk_simple_solver(ctx);
        Z3_solver_inc_ref(ctx, solver);
        Z3_ast_vector parsed = Z3_parse_smtlib2_string(ctx, str.c_str(), 0, nullptr, nullptr, 0, nullptr, nullptr);
        ENSURE(!is_error && Z3_ast_vector_size(ctx, parsed) == 1);
        Z3_solver_assert(ctx, solver, Z3_ast_vector_get(ctx, parsed, 0));
        ENSURE(Z3_solver_check(ctx, solver) == Z3_L_TRUE);
        Z3_solver_dec_ref(ctx, solver);
        Z3_del_context(ctx);
    }

    // Functions named by reserved words are applied as (|forall| x), not parsed as binders.
    for (char const* name : { "forall", "let", "_", "as", "!", "match", "lambda", "exists" }) {
        Z3_context ctx = Z3_mk_context(nullptr);
        Z3_set_error_handler(ctx, setError);
        is_error = false;
        Z3_sort b = Z3_mk_bool_sort(ctx);
        Z3_func_decl f = Z3_mk_func_decl(ctx, Z3_mk_string_symbol(ctx, name), 1, &b, b);
        Z3_ast x = Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, "x"), b);
        Z3_ast fx = Z3_mk_app(ctx, f, 1, &x);
        Z3_solver solver = Z3_mk_simple_solver(ctx);
        Z3_solver_inc_ref(ctx, solver);
        Z3_solver_assert(ctx, solver, fx);
        std::string const printed[] = {
            Z3_solver_to_string(ctx, solver),
            Z3_benchmark_to_smtlib_string(ctx, "", nullptr, nullptr, nullptr, 0, nullptr, fx) };
        for (std::string const& str : printed) {
            Z3_ast_vector parsed = Z3_parse_smtlib2_string(
                ctx, str.c_str(), 0, nullptr, nullptr, 0, nullptr, nullptr);
            ENSURE(!is_error && Z3_ast_vector_size(ctx, parsed) == 1);
            ENSURE(Z3_is_app(ctx, Z3_ast_vector_get(ctx, parsed, 0)));
        }
        Z3_solver_dec_ref(ctx, solver);
        Z3_del_context(ctx);
    }
}

void test_duplicate_declaration_option() {
    Z3_context ctx = Z3_mk_context(nullptr);
    Z3_set_error_handler(ctx, nullptr);
    auto eval = [ctx](char const* input, Z3_error_code expected) {
        std::string result = Z3_eval_smtlib2_string(ctx, input);
        ENSURE(Z3_get_error_code(ctx) == expected);
        return result;
    };

    ENSURE(eval("(get-option :allow-duplicate-declarations)", Z3_OK) == "false\n");
    ENSURE(eval("(declare-const x Int)", Z3_OK).empty());
    ENSURE(eval("(declare-const x Int)", Z3_PARSER_ERROR).find("already declared") != std::string::npos);

    ENSURE(eval("(set-option :allow-duplicate-declarations true)"
                "(get-option :allow-duplicate-declarations)", Z3_OK) == "true\n");
    ENSURE(eval("(declare-const x Int)"
                "(declare-fun f (Int) Int)(declare-fun f (Int) Int)"
                "(assert (= x 3))(check-sat)", Z3_OK) == "sat\n");
    ENSURE(eval("(push)(declare-const y Int)(declare-const y Int)"
                "(pop)(declare-const y Int)", Z3_OK).empty());
    ENSURE(eval("(declare-const z UndefinedSort)", Z3_PARSER_ERROR)
               .find("unknown sort") != std::string::npos);
    ENSURE(eval("(declare-sort S 0)", Z3_OK).empty());
    ENSURE(eval("(declare-sort S 0)", Z3_PARSER_ERROR)
               .find("sort already declared/defined") != std::string::npos);

    ENSURE(eval("(set-option :allow-duplicate-declarations 1)", Z3_PARSER_ERROR)
               .find("option value") != std::string::npos);
    ENSURE(eval("(set-option :allow-duplicate-declarations \"true\")", Z3_PARSER_ERROR)
               .find("option value") != std::string::npos);
    ENSURE(eval("(get-option :allow-duplicate-declarations)", Z3_OK) == "true\n");
    ENSURE(eval("(set-option :allow-duplicate-declarations false)"
                "(get-option :allow-duplicate-declarations)", Z3_OK) == "false\n");
    ENSURE(eval("(declare-const x Int)", Z3_PARSER_ERROR).find("already declared") != std::string::npos);
    Z3_del_context(ctx);

    ctx = Z3_mk_context(nullptr);
    Z3_set_error_handler(ctx, nullptr);
    Z3_ast_vector assertions = Z3_parse_smtlib2_string(ctx,
        "(set-option :allow-duplicate-declarations true)"
        "(declare-const x Int)(declare-const x Int)(assert (= x 1))",
        0, nullptr, nullptr, 0, nullptr, nullptr);
    ENSURE(Z3_get_error_code(ctx) == Z3_OK);
    ENSURE(Z3_ast_vector_size(ctx, assertions) == 1);
    Z3_parser_context parser = Z3_mk_parser_context(ctx);
    Z3_parser_context_inc_ref(ctx, parser);
    Z3_parser_context_from_string(ctx, parser,
        "(set-option :allow-duplicate-declarations true)(declare-const y Int)");
    ENSURE(Z3_get_error_code(ctx) == Z3_OK);
    assertions = Z3_parser_context_from_string(ctx, parser,
        "(declare-const y Int)(assert (= y 1))");
    ENSURE(Z3_get_error_code(ctx) == Z3_OK);
    ENSURE(Z3_ast_vector_size(ctx, assertions) == 1);
    Z3_parser_context_dec_ref(ctx, parser);
    Z3_del_context(ctx);
}

static void test_ast_pp_util_incremental_datatypes() {
    ast_manager m;
    reg_decl_plugins(m);
    cmd_context ctx(false, &m);
    ctx.set_ignore_check(true);
    char const* spec =
        "(declare-datatypes ((A 0) (B 0) (C 0)) (\n"
        "  ((mkA (a Int)))\n"
        "  ((mkB (b A)))\n"
        "  ((mkC (c A)))\n"
        "))\n"
        "(declare-datatypes ((M1 0) (M2 0)) (\n"
        "  ((mkM1 (m1 M2)) (nilM1))\n"
        "  ((mkM2 (m2 M1)) (nilM2))\n"
        "))\n"
        "(declare-datatypes ((Opt 1)) (\n"
        "  (par (T) ((None) (Some (val T))))\n"
        "))\n"
        "(declare-const x A)\n"
        "(declare-const y B)\n"
        "(declare-const z C)\n"
        "(declare-const v1 M1)\n"
        "(declare-const v2 M2)\n"
        "(declare-const o1 (Opt Int))\n"
        "(declare-const o2 (Opt Bool))\n"
        "(assert (= (a x) 1))\n"
        "(assert (= (b y) x))\n"
        "(assert (= v1 nilM1))\n"
        "(assert (= v2 nilM2))\n"
        "(assert (= o1 (Some 1)))\n"
        "(assert (= o2 (Some true)))\n"
        "(assert (= (c z) x))\n";
    std::istringstream is(spec);
    VERIFY(parse_smt2_commands(ctx, is));
    VERIFY(ctx.assertions().size() == 7);

    ast_pp_util pp(m);
    std::ostringstream out;
    // Emit each assertion's declarations incrementally across separate display_decls calls.
    for (unsigned i = 0; i < 6; ++i) {
        expr* f = ctx.assertions().get(i);
        pp.collect(f);
        pp.display_decls(out);
        pp.display_assert(out, f);
    }
    // Also exercise push/pop around incremental datatype declarations.
    out << "(push 1)\n";
    pp.push();
    pp.collect(ctx.assertions().get(6));
    pp.display_decls(out);
    pp.display_assert(out, ctx.assertions().get(6));
    pp.pop(1);
    out << "(pop 1)\n";
    pp.collect(ctx.assertions().get(6));
    pp.display_decls(out);
    pp.display_assert(out, ctx.assertions().get(6));

    ast_manager m2;
    reg_decl_plugins(m2);
    cmd_context ctx2(false, &m2);
    ctx2.set_ignore_check(true);
    std::istringstream is2(out.str());
    VERIFY(parse_smt2_commands(ctx2, is2));
}

static void test_ast_pp_util_pop_removed_datatype() {
    // Regression test: cmd_context pop frees datatype defs while an outliving
    // ast_pp_util (as in proof logging) still holds the old sort in coll.
    ast_manager m;
    reg_decl_plugins(m);
    cmd_context ctx(false, &m);
    ctx.set_ignore_check(true);
    ast_pp_util pp(m);
    std::ostringstream out;

    {
        std::istringstream is(
            "(declare-datatypes ((A 0)) (((mkA (a Int)))))\n"
            "(declare-const x A)\n"
            "(assert (= (a x) 1))\n");
        VERIFY(parse_smt2_commands(ctx, is));
        expr* f = ctx.assertions().get(0);
        pp.collect(f);
        pp.display_decls(out);
    }
    {
        std::istringstream is(
            "(push 1)\n"
            "(declare-datatypes ((B 0)) (((mkB (b Int)))))\n"
            "(declare-const y B)\n"
            "(assert (= (b y) 2))\n");
        VERIFY(parse_smt2_commands(ctx, is));
        expr* f = ctx.assertions().get(1);
        pp.collect(f);
        pp.display_decls(out);
    }
    {
        std::istringstream is(
            "(pop 1)\n"
            "(declare-datatypes ((C 0)) (((mkC (c Int)))))\n"
            "(declare-const z C)\n"
            "(assert (= (c z) 3))\n");
        VERIFY(parse_smt2_commands(ctx, is));
        expr* f = ctx.assertions().get(1);
        pp.collect(f);
        pp.display_decls(out);
    }

    ast_manager m2;
    reg_decl_plugins(m2);
    cmd_context ctx2(false, &m2);
    ctx2.set_ignore_check(true);
    std::istringstream is2(out.str());
    VERIFY(parse_smt2_commands(ctx2, is2));
}

static void test_ast_pp_util_overloaded_const() {
    ast_manager m;
    reg_decl_plugins(m);
    arith_util au(m);
    sort* int_s = au.mk_int();
    sort* bool_s = m.mk_bool_sort();
    sort* proof_s = m.mk_proof_sort();

    sort* nla_dom[2] = { int_s, bool_s };
    sort* pp_dom[2] = { proof_s, proof_s };
    func_decl_ref nla2(m.mk_func_decl(symbol("nla"), 2, nla_dom, proof_s), m);
    func_decl_ref nla0(m.mk_const_decl(symbol("nla"), proof_s), m);
    func_decl_ref c1(m.mk_func_decl(symbol("c"), 1, &int_s, int_s), m);
    func_decl_ref c0(m.mk_const_decl(symbol("c"), int_s), m);
    func_decl_ref u0(m.mk_const_decl(symbol("u"), int_s), m);
    func_decl_ref u1(m.mk_func_decl(symbol("u"), 1, &int_s, int_s), m);
    func_decl_ref pair_proof(m.mk_func_decl(symbol("pair_proof"), 2, pp_dom, proof_s), m);

    expr_ref e_nla2(m.mk_app(nla2.get(), au.mk_int(1), m.mk_true()), m);
    expr_ref e_nla0(m.mk_const(nla0.get()), m);
    expr_ref e_pair(m.mk_app(pair_proof.get(), e_nla2.get(), e_nla0.get()), m);
    expr_ref e_c0(m.mk_const(c0.get()), m);
    expr_ref e_c1(m.mk_app(c1.get(), e_c0.get()), m);
    expr_ref e_u0(m.mk_const(u0.get()), m);
    expr_ref e_u1(m.mk_app(u1.get(), e_u0.get()), m);
    expr_ref e_eq(m.mk_eq(e_c1.get(), e_u0.get()), m);

    ast_pp_util pp(m);
    std::ostringstream out;
    // Incremental semantics: 0-ary nla emitted before 2-ary nla is unambiguous bare.
    pp.collect(e_nla0);
    pp.display_decls(out);
    std::ostringstream bare_nla;
    pp.display_expr_def(bare_nla, e_nla0);
    VERIFY(bare_nla.str() == "nla");

    pp.collect(e_pair);
    pp.collect(e_eq);
    pp.display_decls(out);
    pp.define_expr(out, e_pair);
    pp.define_expr(out, e_eq);
    out << "(define-const test_nla0 Proof ";
    pp.display_expr_def(out, e_nla0) << ")\n";
    out << "(define-const test_c0 Int ";
    pp.display_expr_def(out, e_c0) << ")\n";
    out << "(define-const test_u0 Int ";
    pp.display_expr_def(out, e_u0) << ")\n";

    std::string printed = out.str();
    VERIFY(printed.find("(as nla Proof)") != std::string::npos);
    VERIFY(printed.find("(as c Int)") != std::string::npos);
    VERIFY(printed.find("(as u Int)") == std::string::npos);

    // Popping an overload restores bare printing for u.
    pp.push();
    pp.collect(e_u1);
    std::ostringstream scoped_out;
    pp.display_decls(scoped_out);
    std::ostringstream qual_u;
    pp.display_expr_def(qual_u, e_u0);
    VERIFY(qual_u.str() == "(as u Int)");
    pp.pop(1);
    std::ostringstream bare_u;
    pp.display_expr_def(bare_u, e_u0);
    VERIFY(bare_u.str() == "u");

    ast_manager m2;
    reg_decl_plugins(m2);
    cmd_context ctx2(false, &m2);
    ctx2.set_ignore_check(true);
    std::istringstream is2(printed);
    VERIFY(parse_smt2_commands(ctx2, is2));
}

static void test_ast_pp_util_param_ctor() {
    ast_manager m;
    reg_decl_plugins(m);
    cmd_context ctx(false, &m);
    ctx.set_ignore_check(true);
    char const* spec =
        "(declare-datatypes ((Opt 1)) ((par (T) ((None) (Some (val T))))))\n"
        "(declare-datatypes ((Unit 0)) (((unit))))\n"
        "(declare-const w (Opt Bool))\n"
        "(declare-const v (Opt Int))\n"
        "(declare-const u Unit)\n"
        "(assert (= w (as None (Opt Bool))))\n"
        "(assert (= v (as None (Opt Int))))\n"
        "(assert (= u unit))\n";
    std::istringstream is(spec);
    VERIFY(parse_smt2_commands(ctx, is));
    VERIFY(ctx.assertions().size() == 3);

    ast_pp_util pp(m);
    std::ostringstream out;
    for (unsigned i = 0; i < 3; ++i) {
        expr* f = ctx.assertions().get(i);
        pp.collect(f);
        pp.display_decls(out);
        pp.define_expr(out, f);
    }

    std::string printed = out.str();
    VERIFY(printed.find("(as None (Opt Bool))") != std::string::npos);
    VERIFY(printed.find("(as None (Opt Int))") != std::string::npos);
    VERIFY(printed.find("(as unit Unit)") == std::string::npos);

    ast_manager m2;
    reg_decl_plugins(m2);
    cmd_context ctx2(false, &m2);
    ctx2.set_ignore_check(true);
    std::istringstream is2(printed);
    VERIFY(parse_smt2_commands(ctx2, is2));
}

static void test_solver_proof_log_printer() {
    // Exercise the real solver.proof.log path end-to-end (sibling datatypes),
    // then check the emitted proof log with Z3_eval_smtlib2_string.
    std::string log_path = "smt2print_parse_proof_log.smt2";
    std::remove(log_path.c_str());
    char const* spec =
        "(declare-datatypes ((A 0) (B 0)) (((mkA (a Int))) ((mkB (b A)))))\n"
        "(declare-const x A)\n"
        "(declare-const y B)\n"
        "(assert (= (a x) 1))\n"
        "(assert (not (= (a (b y)) 1)))\n"
        "(assert (= (b y) x))\n"
        "(check-sat)\n";

    Z3_global_param_set("sat.euf", "true");
    Z3_global_param_set("tactic.default_tactic", "smt");
    Z3_global_param_set("solver.proof.log", log_path.c_str());
    Z3_context ctx = Z3_mk_context(nullptr);
    Z3_set_error_handler(ctx, setError);
    is_error = false;
    std::string resp = Z3_eval_smtlib2_string(ctx, spec);
    Z3_del_context(ctx);
    Z3_global_param_reset_all();
    VERIFY(!is_error);
    VERIFY(resp.find("unsat") != std::string::npos);

    std::ifstream ifs(log_path);
    VERIFY(ifs.good());
    std::ostringstream buf;
    buf << ifs.rdbuf();
    ifs.close();
    std::remove(log_path.c_str());
    std::string log_content = buf.str();
    VERIFY(!log_content.empty());

    Z3_context ctx2 = Z3_mk_context(nullptr);
    Z3_set_error_handler(ctx2, setError);
    is_error = false;
    std::string chk_resp = Z3_eval_smtlib2_string(ctx2, log_content.c_str());
    Z3_del_context(ctx2);
    VERIFY(!is_error);
    VERIFY(chk_resp.find("(error") == std::string::npos);
}

void tst_smt2print_parse() {
    test_duplicate_declaration_option();
    test_quoted_symbol_printing();
    test_binary_concat_printing();

    // test basic datatypes  
    char const* spec1 = 
        "(declare-datatypes (T) ((list (nil) (cons (car T) (cdr list)))))\n"
        "(declare-const x Int)\n"
        "(declare-const l (list Int))\n"
        "(declare-fun f ((list Int)) Bool)\n"
        "(assert (f (cons x l)))\n";

    test_parseprint(spec1);

    // test basic arrays
    char const* spec2 = 
        "(declare-const x Int)\n"
        "(declare-const a (Array Int Int))\n"
        "(declare-const b (Array (Array Int Int) Bool))\n"
        "(assert (select b a))\n"
        "(assert (= b ((as const (Array (Array Int Int) Bool)) true)))\n"
        "(assert (= b (store b a true)))\n"
        "(declare-const b1 (Array Bool Bool))\n"
        "(declare-const b2 (Array Bool Bool))\n"
        "(assert (= ((as const (Array Bool Bool)) false) ((_ map and) b1 b2)))\n";

    // TBD: const, map, store

    test_parseprint(spec2);

    // Test mutually recursive datatypes
    char const* spec3 = 
        "(declare-datatypes () ((list (nil) (cons (car tree) (cdr list))) (tree (leaf) (node (n list)))))\n"
        "(declare-const x tree)\n"
        "(declare-const l list)\n"
        "(declare-fun f (list) Bool)\n"
        "(assert (f (cons x l)))\n";

    test_parseprint(spec3);

    // Test arithmetic
    char const* spec4 = 
        "(declare-const x Real)\n"
        "(declare-const y Int)\n"
        "(assert (= x 0.0))\n"
        "(assert (= y 6))\n"
        "(assert (> (/ x 1.4) (to_real y)))";

    test_parseprint(spec4);

    // Test bit-vectors
    char const* spec5 = 
        "(declare-const x (_ BitVec 4))\n"
        "(declare-const y (_ BitVec 4))\n"
        "(assert (bvule x (bvmul y (concat ((_ extract 2 0) x) ((_ extract 3 3) #xf0)))))";

    test_parseprint(spec5);

    // Test strings
    char const* spec6 =
        "(assert (= \"abc\" \"abc\"))";

    test_parseprint(spec6);

    {
        Z3_context ctx = Z3_mk_context(nullptr);
        Z3_set_error_handler(ctx, setError);
        is_error = false;
        std::string response = Z3_eval_smtlib2_string(ctx,
            "(declare-const s (Seq Int))\n"
            "(declare-const t (Seq Int))\n"
            "(declare-const r (RegEx (Seq Int)))\n"
            "(assert (not (and\n"
            "  (= (seq.replace_all \"aaa\" \"a\" \"b\") (str.replace_all \"aaa\" \"a\" \"b\"))\n"
            "  (= (seq.replace_re \"aba\" (str.to_re \"a\") \"b\") (str.replace_re \"aba\" (str.to_re \"a\") \"b\"))\n"
            "  (= (seq.replace_re_all \"aba\" (str.to_re \"a\") \"b\") (str.replace_re_all \"aba\" (str.to_re \"a\") \"b\"))\n"
            "  (= (seq.replace_all s t s) (str.replace_all s t s))\n"
            "  (= (seq.replace_re s r t) (str.replace_re s r t))\n"
            "  (= (seq.replace_re_all s r t) (str.replace_re_all s r t)))))\n"
            "(check-sat)\n");
        ENSURE(!is_error && response == "unsat\n");
        Z3_del_context(ctx);
    }

    // Test ?

    test_repeated_eval();
    test_ho_curried_application();
    test_ho_choice_expression();

    test_symbol_escape();
    test_builtin_signature_clash();
    test_logic_sort_namespace();
    test_ast_pp_util_incremental_datatypes();
    test_ast_pp_util_pop_removed_datatype();
    test_ast_pp_util_overloaded_const();
    test_ast_pp_util_param_ctor();
    test_solver_proof_log_printer();

    // Regression test for GitHub issue #10815:
    // Internal bit-vector division and remainder operators emitted by simplify
    // must be accepted under QF_AUFBV.
    {
        char const* spec =
            "(set-logic QF_AUFBV)\n"
            "(declare-const x (_ BitVec 32))\n"
            "(declare-const y (_ BitVec 32))\n"
            "(assert (= (bvsdiv_i x y) (bvsdiv_i x y)))\n"
            "(assert (= (bvudiv_i x y) (bvudiv_i x y)))\n"
            "(assert (= (bvsrem_i x y) (bvsrem_i x y)))\n"
            "(assert (= (bvurem_i x y) (bvurem_i x y)))\n"
            "(assert (= (bvsmod_i x y) (bvsmod_i x y)))\n"
            "(check-sat)\n";

        Z3_context ctx = Z3_mk_context(nullptr);
        Z3_set_error_handler(ctx, setError);
        test_eval(ctx, spec, false);
        Z3_del_context(ctx);
    }

    // Regression test for GitHub issue #10166:
    // With (set-option :smtlib2_compliant true), a formula involving to_real
    // and mixed Int/Real arithmetic should return "unsat", not "unknown".
    {
        char const* spec =
            "(set-option :smtlib2_compliant true)\n"
            "(set-logic ALL)\n"
            "(declare-datatype SBVRational ((SBV.Rational (sbv.rat.numerator Int) (sbv.rat.denominator Int))))\n"
            "(define-fun sbv.rat.eq ((x SBVRational) (y SBVRational)) Bool\n"
            "   (= (* (sbv.rat.numerator   x) (sbv.rat.denominator y))\n"
            "      (* (sbv.rat.denominator x) (sbv.rat.numerator   y))))\n"
            "(define-fun s4 () Real 0.0)\n"
            "(declare-fun s0 () SBVRational)\n"
            "(assert (< 0 (sbv.rat.denominator s0)))\n"
            "(declare-fun s1 () SBVRational)\n"
            "(assert (< 0 (sbv.rat.denominator s1)))\n"
            "(define-fun s2 () Int (sbv.rat.denominator s1))\n"
            "(define-fun s3 () Real (to_real s2))\n"
            "(define-fun s5 () Bool (= s3 s4))\n"
            "(define-fun s6 () Int (sbv.rat.numerator s1))\n"
            "(define-fun s7 () Real (to_real s6))\n"
            "(define-fun s8 () Real (/ s7 s3))\n"
            "(define-fun s9 () Real (ite s5 s4 s8))\n"
            "(define-fun s10 () Int (sbv.rat.denominator s0))\n"
            "(define-fun s11 () Real (to_real s10))\n"
            "(define-fun s12 () Bool (= s4 s11))\n"
            "(define-fun s13 () Int (sbv.rat.numerator s0))\n"
            "(define-fun s14 () Real (to_real s13))\n"
            "(define-fun s15 () Real (/ s14 s11))\n"
            "(define-fun s16 () Real (ite s12 s4 s15))\n"
            "(define-fun s17 () Bool (= s9 s16))\n"
            "(define-fun s18 () Bool (sbv.rat.eq s0 s1))\n"
            "(assert s17)\n"
            "(assert (not s18))\n"
            "(check-sat)\n";

        Z3_context ctx = Z3_mk_context(nullptr);
        Z3_set_error_handler(ctx, setError);
        is_error = false;
        std::string resp = Z3_eval_smtlib2_string(ctx, spec);
        Z3_del_context(ctx);
        std::cout << "Issue #10166 response: " << resp << "\n";
        ENSURE(!is_error);
        ENSURE(resp.find("unsat") != std::string::npos);
        ENSURE(resp.find("unknown") == std::string::npos);
    }
}
