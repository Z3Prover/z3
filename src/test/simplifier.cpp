
/*++
Copyright (c) 2015 Microsoft Corporation

--*/

#include "api/z3.h"
#include "api/z3_private.h"
#include <algorithm>
#include <cstring>
#include <iostream>
#include <string>
#include <vector>
#include "util/util.h"
#include "util/trace.h"
#include "ast/arith_decl_plugin.h"
#include "ast/reg_decl_plugins.h"
#include "ast/for_each_expr.h"
#include "ast/proofs/proof_checker.h"
#include "ast/rewriter/th_rewriter.h"
#include "ast/rewriter/maximize_ac_sharing.h"
#include "ast/rewriter/rewriter_def.h"
#include "ast/rewriter/var_subst.h"
#include "ast/simplifiers/demodulator_simplifier.h"
#include "ast/simplifiers/bit2int.h"
#include "ast/simplifiers/recfun_finder.h"
#include "ast/occurs.h"
#include "ast/simplifiers/solve_eqs.h"
#include "ast/simplifiers/pull_nested_quantifiers.h"
#include "ast/simplifiers/lambda_simplifier.h"
#include "ast/simplifiers/randomizer.h"
#include "ast/simplifiers/rewriter_simplifier.h"
#include "ast/simplifiers/then_simplifier.h"
#include "ast/array_decl_plugin.h"
#include "smt/smt_solver.h"
#include "solver/solver.h"
#include "solver/simplifier_solver.h"
#include "qe/qe_tactic.h"
#include "tactic/tactical.h"
#include "tactic/smtlogics/smt_tactic.h"
#include "tactic/core/solve_eqs_tactic.h"
#include "ast/bv_decl_plugin.h"


static void ev_const(Z3_context ctx, Z3_ast e) {
    Z3_ast r = Z3_simplify(ctx, e);
    TRACE(simplifier, 
          tout << Z3_ast_to_string(ctx, e) << " -> ";
          tout << Z3_ast_to_string(ctx, r) << "\n";);
    Z3_ast_kind k = Z3_get_ast_kind(ctx, r);
    ENSURE(k == Z3_NUMERAL_AST ||
            (k == Z3_APP_AST && 
             (Z3_OP_TRUE  == Z3_get_decl_kind(ctx,Z3_get_app_decl(ctx, Z3_to_app(ctx, r))) ||
              Z3_OP_FALSE == Z3_get_decl_kind(ctx,Z3_get_app_decl(ctx, Z3_to_app(ctx, r))))));
}

static void expect_simplifies_to(Z3_context ctx, Z3_ast input, Z3_ast expected) {
    Z3_ast actual = Z3_simplify(ctx, input);
    expected = Z3_simplify(ctx, expected);
    TRACE(simplifier,
        tout << Z3_ast_to_string(ctx, input) << " -> "
             << Z3_ast_to_string(ctx, actual) << "\n";);
    ENSURE(Z3_is_eq_ast(ctx, actual, expected));
}

static void expect_context_simplifies_to(
    Z3_context ctx, Z3_ast context, Z3_ast input, Z3_ast expected) {
    Z3_goal goal = Z3_mk_goal(ctx, false, false, false);
    Z3_goal_inc_ref(ctx, goal);
    Z3_goal_assert(ctx, goal, context);
    Z3_goal_assert(ctx, goal, input);

    Z3_tactic tactic = Z3_mk_tactic(ctx, "propagate-bv-bounds2");
    Z3_tactic_inc_ref(ctx, tactic);
    Z3_apply_result result = Z3_tactic_apply(ctx, tactic, goal);
    Z3_apply_result_inc_ref(ctx, result);
    ENSURE(Z3_apply_result_get_num_subgoals(ctx, result) == 1);

    expected = Z3_simplify(ctx, expected);
    Z3_goal subgoal = Z3_apply_result_get_subgoal(ctx, result, 0);
    bool found = false;
    for (unsigned i = 0; i < Z3_goal_size(ctx, subgoal); ++i)
        found |= Z3_is_eq_ast(ctx, Z3_goal_formula(ctx, subgoal, i), expected);
    ENSURE(found);

    Z3_apply_result_dec_ref(ctx, result);
    Z3_tactic_dec_ref(ctx, tactic);
    Z3_goal_dec_ref(ctx, goal);
}

static void test_bv() {
    Z3_config cfg = Z3_mk_config();
    Z3_context ctx = Z3_mk_context(cfg);
    Z3_sort bv1 = Z3_mk_bv_sort(ctx,1);
    Z3_sort bv2 = Z3_mk_bv_sort(ctx,2);
    Z3_sort bv72 = Z3_mk_bv_sort(ctx,72);
    Z3_ast bit1_1 = Z3_mk_numeral(ctx, "1", bv1);
    Z3_ast bit3_2 = Z3_mk_numeral(ctx, "3", bv2);

    Z3_ast e = Z3_mk_eq(ctx, bit3_2, Z3_mk_sign_ext(ctx, 1, bit1_1));
    ENSURE(Z3_simplify(ctx, e) == Z3_mk_true(ctx));
    TRACE(simplifier, tout << Z3_ast_to_string(ctx, e) << "\n";);

    Z3_ast b12 = Z3_mk_numeral(ctx, "12", bv72);
    Z3_ast b13 = Z3_mk_numeral(ctx, "13", bv72);

    ev_const(ctx, Z3_mk_bvnot(ctx,b12));
    ev_const(ctx, Z3_mk_bvnot(ctx,Z3_simplify(ctx, Z3_mk_bvnot(ctx, b12))));
    ev_const(ctx, Z3_mk_bvand(ctx,b12,b13));
    ev_const(ctx, Z3_mk_bvor(ctx,b12,b13));
    ev_const(ctx, Z3_mk_bvxor(ctx,b12,b13));
    ev_const(ctx, Z3_mk_bvnand(ctx,b12,b13));
    ev_const(ctx, Z3_mk_bvnor(ctx,b12,b13));
    ev_const(ctx, Z3_mk_bvxnor(ctx,b12,b13));
    ev_const(ctx, Z3_mk_bvneg(ctx,b12));
    ev_const(ctx, Z3_mk_bvadd(ctx,b12,b13));
    ev_const(ctx, Z3_mk_bvsub(ctx,b12,b13));
    ev_const(ctx, Z3_mk_bvmul(ctx,b12,b13));
    ev_const(ctx, Z3_mk_bvudiv(ctx,b12,b13));
    ev_const(ctx, Z3_mk_bvsdiv(ctx,b12,b13));
    ev_const(ctx, Z3_mk_bvsrem(ctx,b12,b13));

    ev_const(ctx, Z3_mk_bvuge(ctx,b12,b13));
    ev_const(ctx, Z3_mk_bvsge(ctx,b12,b13));
    ev_const(ctx, Z3_mk_bvugt(ctx,b12,b13));
    ev_const(ctx, Z3_mk_bvsgt(ctx,b12,b13));
    ev_const(ctx, Z3_mk_bvule(ctx,b12,b13));
    ev_const(ctx, Z3_mk_bvult(ctx,b12,b13));
    ev_const(ctx, Z3_mk_bvsle(ctx,b12,b13));
    ev_const(ctx, Z3_mk_bvslt(ctx,b12,b13));

    ev_const(ctx, Z3_mk_concat(ctx,b12,b13));
    ev_const(ctx, Z3_mk_extract(ctx,43,1,b13));
    ev_const(ctx, Z3_mk_sign_ext(ctx,33,b13));
    ev_const(ctx, Z3_mk_zero_ext(ctx,33,b13));
    ev_const(ctx, Z3_mk_bvshl(ctx,b12,b13));

    ev_const(ctx, Z3_mk_bvshl(ctx,b12,b13));
    ev_const(ctx, Z3_mk_bvlshr(ctx,b12,b13));
    ev_const(ctx, Z3_mk_bvashr(ctx,b12,b13));

    ev_const(ctx, Z3_mk_rotate_left(ctx,21,b13));
    ev_const(ctx, Z3_mk_rotate_right(ctx,21,b13));

    Z3_sort bv8 = Z3_mk_bv_sort(ctx, 8);
    Z3_sort bv16 = Z3_mk_bv_sort(ctx, 16);
    Z3_ast x8 = Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, "x8"), bv8);
    Z3_ast y8 = Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, "y8"), bv8);
    Z3_ast x16 = Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, "x16"), bv16);
    Z3_ast cond = Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, "cond"), Z3_mk_bool_sort(ctx));
    Z3_ast zx = Z3_mk_zero_ext(ctx, 8, x8);
    Z3_ast zy = Z3_mk_zero_ext(ctx, 8, y8);
    Z3_ast sx = Z3_mk_sign_ext(ctx, 8, x8);
    Z3_ast sy = Z3_mk_sign_ext(ctx, 8, y8);

    expect_simplifies_to(ctx,
        Z3_mk_extract(ctx, 7, 0, Z3_mk_bvudiv(ctx, zx, zy)),
        Z3_mk_bvudiv(ctx, x8, y8));
    expect_simplifies_to(ctx,
        Z3_mk_extract(ctx, 7, 0, Z3_mk_bvurem(ctx, zx, zy)),
        Z3_mk_bvurem(ctx, x8, y8));
    expect_simplifies_to(ctx,
        Z3_mk_extract(ctx, 7, 0, Z3_mk_bvsdiv(ctx, sx, sy)),
        Z3_mk_bvsdiv(ctx, x8, y8));
    expect_simplifies_to(ctx,
        Z3_mk_extract(ctx, 7, 0, Z3_mk_bvsrem(ctx, sx, sy)),
        Z3_mk_bvsrem(ctx, x8, y8));
    expect_simplifies_to(ctx,
        Z3_mk_bvsle(ctx, zx, zy),
        Z3_mk_bvule(ctx, x8, y8));
    expect_simplifies_to(ctx,
        Z3_mk_bvand(ctx, zx, zy),
        Z3_mk_zero_ext(ctx, 8, Z3_mk_bvand(ctx, x8, y8)));
    expect_simplifies_to(ctx,
        Z3_mk_bvor(ctx, zx, zy),
        Z3_mk_zero_ext(ctx, 8, Z3_mk_bvor(ctx, x8, y8)));
    expect_simplifies_to(ctx,
        Z3_mk_ite(ctx, cond, zx, zy),
        Z3_mk_zero_ext(ctx, 8, Z3_mk_ite(ctx, cond, x8, y8)));
    expect_simplifies_to(ctx,
        Z3_mk_ite(ctx, cond, sx, sy),
        Z3_mk_sign_ext(ctx, 8, Z3_mk_ite(ctx, cond, x8, y8)));

    Z3_ast bv12 = Z3_mk_numeral(ctx, "12", bv16);
    Z3_ast bv4 = Z3_mk_numeral(ctx, "4", bv16);
    expect_simplifies_to(ctx,
        Z3_mk_bvsrem(ctx, Z3_mk_bvsrem(ctx, x16, bv12), bv4),
        Z3_mk_bvsrem(ctx, x16, bv4));

    Z3_ast y16 = Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, "y16"), bv16);
    Z3_ast bv255 = Z3_mk_numeral(ctx, "255", bv16);
    expect_context_simplifies_to(ctx,
        Z3_mk_bvule(ctx, y16, bv255),
        Z3_mk_eq(ctx, zx, y16),
        Z3_mk_eq(ctx, x8, Z3_mk_extract(ctx, 7, 0, y16)));

    Z3_ast bv0 = Z3_mk_numeral(ctx, "0", bv8);
    Z3_sort bv9 = Z3_mk_bv_sort(ctx, 9);
    Z3_ast bv0_9 = Z3_mk_numeral(ctx, "0", bv9);
    Z3_ast nonnegative_x = Z3_mk_concat(ctx, bv0_9, Z3_mk_extract(ctx, 6, 0, x8));
    expect_context_simplifies_to(ctx,
        Z3_mk_bvsle(ctx, bv0, x8),
        Z3_mk_eq(ctx, x16, sx),
        Z3_mk_eq(ctx, x16, nonnegative_x));

    // extract indices that do not fit in a non-negative int are rejected
    Z3_set_error_handler(ctx, nullptr);
    Z3_mk_extract(ctx, 3, 0xFFFFFFFF, x8);
    ENSURE(Z3_get_error_code(ctx) != Z3_OK);
    Z3_mk_extract(ctx, 0xFFFFFFFF, 0xFFFFFFFE, x8);
    ENSURE(Z3_get_error_code(ctx) != Z3_OK);

    Z3_del_config(cfg);
    Z3_del_context(ctx);
}

static void test_datatypes() {
    Z3_config cfg = Z3_mk_config();
    Z3_context ctx = Z3_mk_context(cfg);
    Z3_sort int_ty, int_list;
    Z3_func_decl nil_decl, is_nil_decl, cons_decl, is_cons_decl, head_decl, tail_decl;
    Z3_ast nil, l1;    

    int_ty = Z3_mk_int_sort(ctx);

    int_list = Z3_mk_list_sort(ctx, Z3_mk_string_symbol(ctx, "int_list"), int_ty,
                               &nil_decl, &is_nil_decl, &cons_decl, &is_cons_decl, &head_decl, &tail_decl);
                    
    (void) int_list;
    nil = Z3_mk_app(ctx, nil_decl, 0, nullptr);

    Z3_ast a = Z3_simplify(ctx, Z3_mk_app(ctx, is_nil_decl, 1, &nil));
    ENSURE(a == Z3_mk_true(ctx));

    a = Z3_simplify(ctx, Z3_mk_app(ctx, is_cons_decl, 1, &nil));
    ENSURE(a == Z3_mk_false(ctx));

    Z3_ast one = Z3_mk_numeral(ctx, "1", int_ty);
    Z3_ast args[2] = { one, nil };
    l1 = Z3_mk_app(ctx, cons_decl, 2, args);
    ENSURE(nil == Z3_simplify(ctx, Z3_mk_app(ctx, tail_decl, 1, &l1))); 
    ENSURE(one == Z3_simplify(ctx, Z3_mk_app(ctx, head_decl, 1, &l1))); 

    ENSURE(Z3_mk_false(ctx) == Z3_simplify(ctx, Z3_mk_eq(ctx, nil, l1)));
    
    Z3_del_config(cfg);
    Z3_del_context(ctx);
}


static void test_skolemize_bug() {
    Z3_config cfg = Z3_mk_config();
    Z3_set_param_value(cfg, "MODEL", "true");
    Z3_context ctx = Z3_mk_context(cfg);
    Z3_del_config(cfg);

    Z3_sort Real = Z3_mk_real_sort(ctx);
    Z3_ast x = Z3_mk_bound(ctx, 0, Real);
    Z3_symbol x_name = Z3_mk_string_symbol(ctx, "x");
    Z3_ast y = Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, "y"), Real);
    Z3_ast xp = Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, "xp"), Real);
    Z3_ast n0 = Z3_mk_numeral(ctx, "0", Real);
    Z3_ast n1 = Z3_mk_numeral(ctx, "1", Real);
    Z3_ast args1[2] = { x, n1 };
    Z3_ast args2[2] = { x, y };
    Z3_ast args[2] = { Z3_mk_eq(ctx, Z3_mk_add(ctx, 2, args1), xp), 
                       Z3_mk_ge(ctx, Z3_mk_add(ctx, 2, args2), n0) };
    Z3_ast f  = Z3_mk_and(ctx, 2, args);
    Z3_ast f2 = Z3_mk_exists(ctx, 0, 0, nullptr, 1, &Real, &x_name, f);
    std::cout << Z3_ast_to_string(ctx, f2) << "\n";
    Z3_ast f3 = Z3_simplify(ctx, f2);
    std::cout << Z3_ast_to_string(ctx, f3) << "\n";

    Z3_del_context(ctx);
}


static void test_bool() {
    Z3_config cfg = Z3_mk_config();
    Z3_context ctx = Z3_mk_context(cfg);

    Z3_ast a = Z3_simplify(ctx, Z3_mk_not(ctx, Z3_mk_eq(ctx, Z3_mk_false(ctx), Z3_mk_true(ctx))));
    Z3_ast b = Z3_simplify(ctx, Z3_mk_not(ctx, Z3_mk_iff(ctx, Z3_mk_false(ctx), Z3_mk_true(ctx))));
    ENSURE(Z3_mk_true(ctx) == a);
    ENSURE(Z3_mk_true(ctx) == b);
    TRACE(simplifier, tout << Z3_ast_to_string(ctx, a) << "\n";);
    TRACE(simplifier, tout << Z3_ast_to_string(ctx, b) << "\n";);

    Z3_del_config(cfg);
    Z3_del_context(ctx);
}

static void test_sort_name_collision() {
    Z3_config cfg = Z3_mk_config();
    Z3_context ctx = Z3_mk_context(cfg);
    Z3_del_config(cfg);

    Z3_sort builtins[] = { Z3_mk_bool_sort(ctx), Z3_mk_int_sort(ctx), Z3_mk_real_sort(ctx) };
    for (Z3_sort builtin : builtins) {
        Z3_sort user = Z3_mk_uninterpreted_sort(ctx, Z3_get_sort_name(ctx, builtin));
        Z3_sort b = Z3_mk_bool_sort(ctx);
        Z3_symbol p = Z3_mk_string_symbol(ctx, "p");
        Z3_ast x = Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, "x"), builtin);
        Z3_ast y = Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, "y"), user);
        Z3_func_decl p1 = Z3_mk_func_decl(ctx, p, 1, &builtin, b);
        Z3_func_decl p2 = Z3_mk_func_decl(ctx, p, 1, &user, b);
        Z3_ast a1 = Z3_mk_app(ctx, p1, 1, &x);
        Z3_ast a2 = Z3_mk_app(ctx, p2, 1, &y);
        for (bool reverse : { false, true }) {
            Z3_ast args[] = { reverse ? a1 : a2, reverse ? a2 : a1 };
            Z3_ast result = Z3_simplify(ctx, Z3_mk_or(ctx, 2, args));
            ENSURE(result);
            ENSURE(Z3_get_error_code(ctx) == Z3_OK);
            Z3_app app = Z3_to_app(ctx, result);
            ENSURE(Z3_get_decl_kind(ctx, Z3_get_app_decl(ctx, app)) == Z3_OP_OR);
            ENSURE(Z3_get_app_num_args(ctx, app) == 2);
            Z3_ast r1 = Z3_get_app_arg(ctx, app, 0);
            Z3_ast r2 = Z3_get_app_arg(ctx, app, 1);
            ENSURE((r1 == a1 && r2 == a2) || (r1 == a2 && r2 == a1));
        }
    }
    Z3_del_context(ctx);
}

static void test_fpa() {
    Z3_config cfg = Z3_mk_config();
    Z3_context ctx = Z3_mk_context(cfg);
    Z3_sort fp64 = Z3_mk_fpa_sort(ctx, 11, 53);
    // x is created before y, so ast_lt orders x before y and fp.add RNE y x should normalize to fp.add RNE x y.
    Z3_ast x = Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, "x"), fp64);
    Z3_ast y = Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, "y"), fp64);
    Z3_ast rm = Z3_mk_fpa_rne(ctx);
    Z3_ast add_yx = Z3_mk_fpa_add(ctx, rm, y, x);
    Z3_ast add_xy = Z3_mk_fpa_add(ctx, rm, x, y);
    Z3_ast simp = Z3_simplify(ctx, add_yx);
    ENSURE(Z3_is_eq_ast(ctx, simp, add_xy));
    Z3_del_config(cfg);
    Z3_del_context(ctx);
}

static void test_const_array_lambda() {
    Z3_config cfg = Z3_mk_config();
    Z3_context ctx = Z3_mk_context(cfg);
    Z3_del_config(cfg);

    char const* cases[] = {
        "(assert (forall ((a Int))"
        " (= ((as const (Array Int Int)) a) (lambda ((x Int)) x))))"
        "(assert (forall ((a Int) (x Int)) (= x a)))",

        "(assert (forall ((a Int))"
        " (= (lambda ((x Int)) x) ((as const (Array Int Int)) a))))"
        "(assert (forall ((a Int) (x Int)) (= x a)))",

        "(assert (forall ((a Int) (b (Array Int Int)))"
        " (= ((as const (Array Int Int)) a) (lambda ((x Int)) x))))"
        "(assert (forall ((a Int) (b (Array Int Int)) (x Int)) (= x a)))",

        "(assert (forall ((a Int))"
        " (= ((as const (Array Int Int Int)) a) (lambda ((x Int) (y Int)) (+ x y)))))"
        "(assert (forall ((a Int) (x Int) (y Int)) (= (+ x y) a)))",

        "(assert (forall ((a Int))"
        " (= ((as const (Array Int Int)) (+ a 1)) (lambda ((x Int)) (+ a x)))))"
        "(assert (forall ((a Int) (x Int)) (= (+ a x) (+ a 1))))",

        "(declare-const a Int)"
        "(assert (= ((as const (Array Int Int)) a) (lambda ((x Int)) x)))"
        "(assert (forall ((x Int)) (! (= x a) :skolemid generated)))"
    };

    for (char const* test : cases) {
        Z3_ast_vector fmls = Z3_parse_smtlib2_string(ctx, test, 0, nullptr, nullptr, 0, nullptr, nullptr);
        Z3_ast_vector_inc_ref(ctx, fmls);
        ENSURE(Z3_ast_vector_size(ctx, fmls) == 2);
        Z3_ast input = Z3_ast_vector_get(ctx, fmls, 0);
        Z3_ast expected = Z3_ast_vector_get(ctx, fmls, 1);
        Z3_ast actual = Z3_simplify(ctx, input);
        ENSURE(Z3_is_well_sorted(ctx, actual));
        expect_simplifies_to(ctx, input, expected);

        Z3_solver solver = Z3_mk_solver(ctx);
        Z3_solver_inc_ref(ctx, solver);
        Z3_solver_assert(ctx, solver, input);
        ENSURE(Z3_solver_check(ctx, solver) == Z3_L_FALSE);
        Z3_solver_dec_ref(ctx, solver);
        Z3_ast_vector_dec_ref(ctx, fmls);
    }
    Z3_del_context(ctx);
}

static void test_array() {
    
    Z3_config cfg = Z3_mk_config();
    Z3_context ctx = Z3_mk_context(cfg);
    Z3_sort i = Z3_mk_int_sort(ctx);
    Z3_ast n1 = Z3_mk_numeral(ctx, "1", i);
    Z3_ast n2 = Z3_mk_numeral(ctx, "2", i);
    Z3_ast n3 = Z3_mk_numeral(ctx, "3", i);
    Z3_ast n4 = Z3_mk_numeral(ctx, "4", i);
    Z3_ast s1 = Z3_mk_const(ctx, Z3_mk_string_symbol(ctx,"s1"), i);
    Z3_ast s2 = Z3_mk_const(ctx, Z3_mk_string_symbol(ctx,"s2"), i);
    (void) s2;
    
    Z3_ast c1 = Z3_mk_const_array(ctx, i, n1);
    Z3_ast x1  = Z3_mk_store(ctx, Z3_mk_store(ctx, c1, n2, n3), n1, n4);
    Z3_ast x2  = Z3_mk_store(ctx, Z3_mk_store(ctx, c1, n1, n4), n2, n3);
    Z3_ast x3  = Z3_mk_store(ctx, Z3_mk_store(ctx, c1, s1, n1), n2, n3);
    Z3_ast x4  = Z3_mk_store(ctx, Z3_mk_store(ctx, Z3_mk_store(ctx, c1, n2, n3), n1, n4), n2, n3);
    Z3_ast xs[4] = { x1, x2, x3, x4};
    Z3_ast exy  = Z3_mk_eq(ctx, x2, x1);
    Z3_ast rxy  = Z3_simplify(ctx, exy);
    (void)rxy;

    TRACE(simplifier, tout << Z3_ast_to_string(ctx, rxy) << "\n";);
    TRACE(simplifier, tout << Z3_ast_to_string(ctx, Z3_simplify(ctx, Z3_mk_eq(ctx, x2, x3))) << "\n";);
    // ENSURE(rxy == Z3_mk_true(ctx));
    // ENSURE(Z3_simplify(ctx, Z3_mk_eq(ctx, x2, x3)) == Z3_mk_false(ctx));
    
    for (unsigned i = 0; i < 4; ++i) {
        for (unsigned j = 0; j < 4; ++j) {
            exy  = Z3_mk_eq(ctx, xs[i], xs[j]);
            rxy  = Z3_simplify(ctx, exy);
            
            TRACE(simplifier, 
                  tout << Z3_ast_to_string(ctx, exy);
                  tout << " -> " << Z3_ast_to_string(ctx, rxy) << "\n";  
                  );
        }
    }

    Z3_ast sel1 = Z3_mk_select(ctx, x1, n1);
    Z3_ast sel2 = Z3_mk_select(ctx, x1, n4);
    (void)sel1;
    (void)sel2;

    TRACE(simplifier, 
          tout << Z3_ast_to_string(ctx,  Z3_simplify(ctx, sel1)) << "\n";
          tout << Z3_ast_to_string(ctx,  Z3_simplify(ctx, sel2)) << "\n";
          );

    Z3_del_config(cfg);
    Z3_del_context(ctx);
}

static void test_recfun_finder() {
    ast_manager m;
    reg_decl_plugins(m);
    arith_util a(m);
    sort* int_sort = a.mk_int();
    sort* domain[1] = { int_sort };
    func_decl_ref f(m.mk_func_decl(symbol("f"), 1, domain, int_sort), m);
    var_ref x(m.mk_var(0, int_sort), m);
    expr_ref zero(a.mk_int(0), m);
    expr_ref one(a.mk_int(1), m);
    expr_ref fx(m.mk_app(f, x.get()), m);
    expr_ref xm1(a.mk_sub(x, one), m);
    expr_ref rec(m.mk_app(f, xm1.get()), m);
    expr_ref condition(m.mk_eq(x, zero), m);
    expr_ref else_value(a.mk_add(one, rec), m);
    expr_ref body(m.mk_ite(condition, zero, else_value), m);
    expr_ref eq(m.mk_eq(fx, body), m);
    symbol x_name("x");
    quantifier_ref q(m.mk_forall(1, &int_sort, &x_name, eq), m);

    base_dependent_expr_state st(m);
    st.push();
    st.add(dependent_expr(m, q, nullptr, nullptr));
    expr_ref three(a.mk_int(3), m);
    expr_ref f3(m.mk_app(f, three.get()), m);
    st.add(dependent_expr(m, m.mk_not(m.mk_eq(f3, three)), nullptr, nullptr));

    recfun_finder rf(m, params_ref(), st);
    rf.push();
    rf.reduce();
    st.flatten_suffix();

    ENSURE(st.qtail() == 1);
    ENSURE(!is_quantifier(st[0].fml()));
    recfun::util ru(m);
    ENSURE(ru.has_defs());
    st.pop(1);
    ENSURE(!ru.has_defs());
}

// A definition whose recursive call already sits under an ite with a
// recursion-free test is registered as is: the sibling conjunct p(x) of the
// recursive call stays in the body of the case instead of becoming a case guard.
static void test_recfun_finder_guarded_body() {
    ast_manager m;
    reg_decl_plugins(m);
    arith_util a(m);
    sort* int_sort = a.mk_int();
    sort* domain[1] = { int_sort };
    func_decl_ref f(m.mk_func_decl(symbol("f"), 1, domain, m.mk_bool_sort()), m);
    func_decl_ref p(m.mk_func_decl(symbol("p"), 1, domain, m.mk_bool_sort()), m);
    var_ref x(m.mk_var(0, int_sort), m);
    expr_ref zero(a.mk_int(0), m);
    expr_ref one(a.mk_int(1), m);
    expr_ref fx(m.mk_app(f, x.get()), m);
    expr_ref px(m.mk_app(p, x.get()), m);
    expr_ref xm1(a.mk_sub(x, one), m);
    expr_ref rec(m.mk_app(f, xm1.get()), m);
    expr_ref condition(m.mk_eq(x, zero), m);
    expr_ref else_value(m.mk_and(rec, px), m);
    expr_ref body(m.mk_ite(condition, m.mk_true(), else_value), m);
    expr_ref eq(m.mk_eq(fx, body), m);
    symbol x_name("x");
    quantifier_ref q(m.mk_forall(1, &int_sort, &x_name, eq), m);
    base_dependent_expr_state st(m);
    st.push();
    st.add(dependent_expr(m, q, nullptr, nullptr));
    expr_ref three(a.mk_int(3), m);
    expr_ref f3(m.mk_app(f, three.get()), m);
    st.add(dependent_expr(m, f3, nullptr, nullptr));
    recfun_finder rf(m, params_ref(), st);
    rf.push();
    rf.reduce();
    st.flatten_suffix();
    recfun::util ru(m);
    ENSURE(ru.has_defs());
    recfun::def* d = nullptr;
    for (func_decl* g : ru.get_rec_funs())
        if (g->get_name() == symbol("f"))
            d = &ru.get_def(g);
    ENSURE(d);
    ENSURE(d->get_cases().size() == 2);
    for (recfun::case_def const& c : d->get_cases())
        for (expr* g : c.get_guards())
            ENSURE(!occurs(p, g));
    st.pop(1);
    rf.pop(1);
}

static void test_incremental_demodulator() {
    ast_manager m;
    reg_decl_plugins(m);
    arith_util a(m);
    sort* int_sort = a.mk_int();
    sort* domain[1] = { int_sort };
    func_decl_ref f(m.mk_func_decl(symbol("f"), 1, domain, int_sort), m);
    var_ref x(m.mk_var(0, int_sort), m);
    expr_ref one(a.mk_int(1), m);
    expr_ref fx(m.mk_app(f, x.get()), m);
    expr_ref rhs(a.mk_add(x, one), m);
    expr_ref eq(m.mk_eq(fx, rhs), m);
    symbol x_name("x");
    quantifier_ref q(m.mk_forall(1, &int_sort, &x_name, eq), m);

    base_dependent_expr_state st(m);
    demodulator_simplifier demod(m, params_ref(), st);
    st.add(dependent_expr(m, q, nullptr, nullptr));
    demod.reduce();
    st.advance_qhead();

    expr_ref two(a.mk_int(2), m);
    expr_ref three(a.mk_int(3), m);
    expr_ref f2(m.mk_app(f, two.get()), m);
    st.add(dependent_expr(m, m.mk_not(m.mk_eq(f2, three)), nullptr, nullptr));
    demod.reduce();

    ENSURE(m.is_false(st[1].fml()));
}

static void check_simplifier_proofs(ast_manager& m, base_dependent_expr_state& st,
                                    expr_ref_vector const& assertions) {
    proof_checker checker(m);
    for (unsigned i = 0; i < st.qtail(); ++i) {
        proof* pr = st[i].pr();
        ENSURE(pr && m.get_fact(pr) == st[i].fml());
        expr_ref_vector side_conditions(m);
        ENSURE(checker.check(pr, side_conditions));
        for (expr* condition : side_conditions) {
            expr_ref closed(condition, m);
            expr_free_vars variables(condition);
            if (!variables.empty()) {
                // PR_BIND bodies can contribute conditions with free de Bruijn variables.
                expr_ref_vector values(m);
                for (unsigned j = 0; j < variables.size(); ++j)
                    values.push_back(m.mk_fresh_const("proof-var", variables[j] ? variables[j] : m.mk_bool_sort()));
                var_subst substitute(m, false);
                closed = substitute(condition, values);
            }
            solver_ref check(mk_smt_solver(m, params_ref(), symbol()));
            check->assert_expr(m.mk_not(closed));
            ENSURE(check->check_sat(0, nullptr) == l_false);
        }
        for (expr* e : subterms::all(expr_ref(pr, m))) {
            if (!m.is_asserted(e))
                continue;
            bool found = false;
            for (expr* f : assertions)
                found |= f == m.get_fact(to_app(e));
            ENSURE(found);
        }
    }
}

static void test_proof_mode_simplifier_pipeline() {
    for (bool proofs : {false, true}) {
        ast_manager m(ast_config{proofs ? PGM_ENABLED : PGM_DISABLED});
        reg_decl_plugins(m);
        arith_util a(m);
        expr_ref x(m.mk_const("pipeline-x", a.mk_int()), m);
        expr_ref zero(a.mk_int(0), m), one(a.mk_int(1), m);
        expr_ref sum(a.mk_add(x, zero), m);
        expr_ref original(m.mk_eq(sum, one), m);
        expr_ref expected(m.mk_eq(x, one), m);
        base_dependent_expr_state st(m);
        proof_ref pr(proofs ? m.mk_asserted(original) : nullptr, m);
        st.add(dependent_expr(m, original, pr, nullptr));
        then_simplifier outer(m, params_ref(), st);
        auto* inner = alloc(then_simplifier, m, params_ref(), st);
        inner->add_simplifier(alloc(randomizer_simplifier, m, params_ref(), st));
        inner->add_simplifier(alloc(rewriter_simplifier, m, params_ref(), st));
        outer.add_simplifier(inner);
        outer.reduce();
        ENSURE(st.qtail() == 1 && st[0].fml() != original);
        ENSURE(occurs(x, st[0].fml()) == proofs);
        if (proofs) {
            ENSURE(st[0].fml() == expected);
            expr_ref_vector assertions(m);
            assertions.push_back(original);
            check_simplifier_proofs(m, st, assertions);
        }

        for (bool nested : {false, true}) {
            simplifier_factory factory = [nested](ast_manager& m, params_ref const& p, dependent_expr_state& s) {
                dependent_expr_simplifier* simp = alloc(randomizer_simplifier, m, p, s);
                if (nested) {
                    auto* seq = alloc(then_simplifier, m, p, s);
                    seq->add_simplifier(simp);
                    simp = seq;
                }
                return simp;
            };
            solver_ref backend(mk_smt_solver(m, params_ref(), symbol()));
            solver_ref solver(mk_simplifier_solver(backend.get(), &factory));
            expr_ref positive(a.mk_gt(x, zero), m), negative(a.mk_lt(x, zero), m);
            solver->assert_expr(positive);
            solver->assert_expr(negative);
            ENSURE(solver->check_sat(0, nullptr) == l_false);
            if (proofs) {
                proof_ref refutation(solver->get_proof(), m);
                ENSURE(refutation && m.is_false(m.get_fact(refutation)));
                base_dependent_expr_state result(m);
                result.add(dependent_expr(m, m.mk_false(), refutation, nullptr));
                expr_ref_vector assertions(m);
                assertions.push_back(positive);
                assertions.push_back(negative);
                check_simplifier_proofs(m, result, assertions);
            }
        }
    }
}

static void test_bit2int_proofs() {
    ast_manager m(ast_config{PGM_ENABLED});
    reg_decl_plugins(m);
    arith_util a(m);
    bv_util bv(m);
    expr_ref u(m.mk_const("mod-u", bv.mk_sort(3)), m);
    expr_ref v(m.mk_const("mod-v", bv.mk_sort(3)), m);
    expr_ref ui(bv.mk_ubv2int(u), m), vi(bv.mk_ubv2int(v), m);
    expr_ref zero(a.mk_int(0), m);
    expr_ref negative(a.mk_uminus(ui), m);
    expr_ref neg_v(a.mk_uminus(vi), m);
    expr_ref difference(a.mk_add(ui, neg_v), m);
    expr_ref three(bv.mk_numeral(3, 3), m);
    expr_ref nonzero(bv.mk_ubv2int(three), m);
    expr_ref_vector dividends(m), divisors(m);
    dividends.push_back(ui);
    dividends.push_back(negative);
    dividends.push_back(difference);
    divisors.push_back(zero);
    divisors.push_back(vi);
    divisors.push_back(nonzero);
    bit2int rewrite(m);
    expr_ref result(m);
    proof_ref pr(m);
    for (expr* dividend : dividends) {
        for (expr* divisor : divisors) {
            expr_ref original(a.mk_mod(dividend, divisor), m);
            rewrite(original, result, pr);
            if (divisor == nonzero) {
                ENSURE(bv.is_ubv2int(result));
            }
            else {
                ENSURE(a.is_mod(result));
            }
            solver_ref check(mk_smt_solver(m, params_ref(), symbol()));
            expr_ref equality(m.mk_eq(original, result), m);
            check->assert_expr(m.mk_not(equality));
            ENSURE(check->check_sat(0, nullptr) == l_false);
            if (pr) {
                ENSURE(m.get_fact(pr) == equality);
                base_dependent_expr_state state(m);
                state.add(dependent_expr(m, equality, pr, nullptr));
                expr_ref_vector assertions(m);
                check_simplifier_proofs(m, state, assertions);
            }
        }
    }

    expr_ref one(a.mk_int(1), m);
    expr_ref converted(m.mk_eq(ui, one), m);
    rewrite(converted, result, pr);
    ENSURE(result != converted && pr);
    expr_ref x(m.mk_const("mod-x", a.mk_int()), m);
    expr_ref unchanged(a.mk_gt(x, zero), m);
    rewrite(unchanged, result, pr);
    ENSURE(result == unchanged && !pr);

    base_dependent_expr_state state(m);
    expr_ref_vector assertions(m);
    assertions.push_back(converted);
    assertions.push_back(unchanged);
    assertions.push_back(a.mk_lt(x, zero));
    for (expr* assertion : assertions)
        state.add(dependent_expr(m, assertion, m.mk_asserted(assertion), nullptr));
    bit2int_simplifier simplify(m, params_ref(), state);
    simplify.reduce();
    check_simplifier_proofs(m, state, assertions);
}

static void test_bit2int_negative_numeral_product() {
    ast_manager m;
    reg_decl_plugins(m);
    arith_util a(m);
    bv_util bv(m);
    expr_ref u(m.mk_const("mul-u", bv.mk_sort(3)), m);
    expr_ref ui(bv.mk_ubv2int(u), m);
    bit2int rewrite(m);
    expr_ref result(m);
    proof_ref pr(m);
    for (int k : {-1, -2, -3, -4, -5, -7, -8, 3, 5}) {
        expr_ref original(a.mk_mul(a.mk_int(k), ui), m);
        rewrite(original, result, pr);
        solver_ref check(mk_smt_solver(m, params_ref(), symbol()));
        check->assert_expr(m.mk_not(m.mk_eq(original, result)));
        ENSURE(check->check_sat(0, nullptr) == l_false);
    }
}

static void test_bit2int_negative_numeral_qe() {
    // forall R . exists x, y . 8*x + 3*y = R holds over the integers.
    ast_manager m;
    reg_decl_plugins(m);
    arith_util a(m);
    sort* integer = a.mk_int();
    expr_ref x(m.mk_var(1, integer), m), y(m.mk_var(0, integer), m), r(m.mk_var(2, integer), m);
    expr_ref sum(a.mk_add(a.mk_mul(a.mk_int(8), x), a.mk_mul(a.mk_int(3), y)), m);
    expr_ref body(m.mk_eq(sum, r), m);
    sort* xy_sorts[] = {integer, integer};
    symbol xy_names[] = {symbol("x"), symbol("y")};
    expr_ref inner(m.mk_exists(2, xy_sorts, xy_names, body), m);
    symbol r_name("R");
    expr_ref original(m.mk_forall(1, &integer, &r_name, inner), m);
    goal_ref input = alloc(goal, m, false, true, false);
    input->assert_expr(original);
    tactic_ref qe = mk_qe_tactic(m);
    tactic_ref smt = mk_smt_tactic(m);
    tactic_ref pipeline = and_then(qe.get(), smt.get());
    model_ref model;
    labels_vec labels;
    proof_ref proof(m);
    expr_dependency_ref core(m);
    std::string reason;
    ENSURE(check_sat(*pipeline, input, model, labels, proof, core, reason) == l_true);
}

static void test_bit2int_zero_divisor_qe() {
    for (bool proofs : {false, true}) {
        ast_manager m(ast_config{proofs ? PGM_ENABLED : PGM_DISABLED});
        reg_decl_plugins(m);
        arith_util a(m);
        bv_util bv(m);
        expr_ref u(m.mk_const("qe-u", bv.mk_sort(4)), m);
        expr_ref v(m.mk_const("qe-v", bv.mk_sort(4)), m);
        expr_ref ui(bv.mk_ubv2int(u), m), vi(bv.mk_ubv2int(v), m);
        sort* integer = a.mk_int();
        symbol name("x");
        expr_ref x(m.mk_var(0, integer), m);
        expr_ref mod(a.mk_mod(ui, vi), m);
        expr_ref one(bv.mk_numeral(1, 4), m), zero(bv.mk_numeral(0, 4), m);
        expr_ref u_value(m.mk_eq(u, one), m), v_value(m.mk_eq(v, zero), m);
        expr_ref x_value(m.mk_eq(x, mod), m);
        expr_ref different(m.mk_not(m.mk_eq(x, ui)), m);
        expr* conjuncts[] = {u_value, v_value, x_value, different};
        expr_ref body(m.mk_and(conjuncts), m);
        expr_ref original(m.mk_exists(1, &integer, &name, body), m);
        solver_ref plain(mk_smt_solver(m, params_ref(), symbol()));
        plain->assert_expr(original);
        ENSURE(plain->check_sat(0, nullptr) == l_true);
        goal_ref input = alloc(goal, m, proofs, true, false);
        input->assert_expr(original);
        tactic_ref qe = mk_qe_tactic(m);
        tactic_ref smt = mk_smt_tactic(m);
        tactic_ref pipeline = and_then(qe.get(), smt.get());
        model_ref model;
        labels_vec labels;
        proof_ref proof(m);
        expr_dependency_ref core(m);
        std::string reason;
        ENSURE(check_sat(*pipeline, input, model, labels, proof, core, reason) == l_true);
    }
}

static void test_solve_eqs_proofs() {
    ast_manager m(ast_config{PGM_ENABLED});
    reg_decl_plugins(m);
    expr_ref p(m.mk_const("p", m.mk_bool_sort()), m);
    expr_ref q(m.mk_const("q", m.mk_bool_sort()), m);
    expr_ref r(m.mk_const("r", m.mk_bool_sort()), m);
    expr_ref s(m.mk_const("s", m.mk_bool_sort()), m);
    expr_ref_vector assertions(m);

    auto check = [&]() {
        base_dependent_expr_state st(m);
        for (expr* f : assertions)
            st.add(dependent_expr(m, f, m.mk_asserted(f), nullptr));
        euf::solve_eqs solve(m, st);
        ENSURE(solve.supports_proofs());
        solve.reduce();
        ENSURE(st.inconsistent());
        check_simplifier_proofs(m, st, assertions);
    };

    assertions.push_back(m.mk_eq(p, q));
    assertions.push_back(m.mk_eq(q, r));
    assertions.push_back(m.mk_or(p, s));
    assertions.push_back(m.mk_not(r));
    assertions.push_back(m.mk_not(s));
    check();

    assertions.reset();
    assertions.push_back(m.mk_eq(m.mk_not(q), p));
    assertions.push_back(m.mk_not(q));
    assertions.push_back(m.mk_not(p));
    check();

    assertions.reset();
    assertions.push_back(m.mk_eq(p, m.mk_or(q, r)));
    assertions.push_back(m.mk_not(q));
    assertions.push_back(m.mk_not(r));
    assertions.push_back(p);
    check();

    arith_util a(m);
    expr_ref x(m.mk_const("x", a.mk_int()), m);
    assertions.reset();
    assertions.push_back(m.mk_eq(x, a.mk_int(3)));
    assertions.push_back(a.mk_lt(x, a.mk_int(2)));
    check();

    assertions.reset();
    assertions.push_back(m.mk_eq(p, q));
    base_dependent_expr_state st(m);
    st.add(dependent_expr(m, assertions.get(0), m.mk_asserted(assertions.get(0)), nullptr));
    euf::solve_eqs solve(m, st);
    solve.reduce();
    check_simplifier_proofs(m, st, assertions);
    st.flatten_suffix();
    st.advance_qhead();
    assertions.push_back(m.mk_not(p));
    assertions.push_back(q);
    for (unsigned i = 1; i < assertions.size(); ++i)
        st.add(dependent_expr(m, assertions.get(i), m.mk_asserted(assertions.get(i)), nullptr));
    expr_ref_vector assumptions(m);
    st.replay(st.qhead(), assumptions);
    check_simplifier_proofs(m, st, assertions);
    solve.reduce();
    ENSURE(st.inconsistent());
    check_simplifier_proofs(m, st, assertions);
}

static void test_solve_eqs_macro_constants() {
    char const* definitions[] = {
        "(define-fun B () Int x)",
        "(define-fun B ((y Int)) Int (+ x y))",
        "(define-fun-rec f ((y Int)) Int (ite (= y 0) x (f (- y 1))))"
    };
    for (unsigned i = 0; i < 3; ++i) {
        Z3_config cfg = Z3_mk_config();
        Z3_context ctx = Z3_mk_context(cfg);
        Z3_del_config(cfg);
        std::string source = "(declare-const x Int)";
        source += definitions[i];
        source += "(assert (= x 0))";
        Z3_ast_vector assertions = Z3_parse_smtlib2_string(ctx, source.c_str(), 0, nullptr, nullptr,
                                                        0, nullptr, nullptr);
        Z3_ast_vector_inc_ref(ctx, assertions);
        Z3_goal goal = Z3_mk_goal(ctx, false, false, false);
        Z3_goal_inc_ref(ctx, goal);
        Z3_goal_assert(ctx, goal, Z3_ast_vector_get(ctx, assertions, 0));
        Z3_tactic tactic = Z3_mk_tactic(ctx, "solve-eqs");
        Z3_tactic_inc_ref(ctx, tactic);
        Z3_apply_result result = Z3_tactic_apply(ctx, tactic, goal);
        Z3_apply_result_inc_ref(ctx, result);
        ENSURE(Z3_apply_result_get_num_subgoals(ctx, result) == 1);
        Z3_goal subgoal = Z3_apply_result_get_subgoal(ctx, result, 0);
        ENSURE(Z3_goal_size(ctx, subgoal) == (i == 2 ? 1 : 0));
        Z3_apply_result_dec_ref(ctx, result);
        Z3_tactic_dec_ref(ctx, tactic);
        Z3_goal_dec_ref(ctx, goal);
        Z3_ast_vector_dec_ref(ctx, assertions);
        Z3_del_context(ctx);
    }
}

// solve-eqs must honor solve_eqs_max_occs: a variable with more occurrences
// than the bound is not eliminated. Occurrences are argument positions in
// distinct subterms, and the defining equation counts (the QF_BV preamble
// sets the bound to 2 for conservative Gaussian elimination).
static void test_solve_eqs_max_occs() {
    // xx occurs in its definition and in three other formulas.
    // yy occurs in its definition and in one other formula.
    char const* source =
        "(declare-const a (_ BitVec 8)) (declare-const b (_ BitVec 8))"
        "(declare-const xx (_ BitVec 8)) (declare-const yy (_ BitVec 8))"
        "(assert (= xx (bvadd a b)))"
        "(assert (bvult xx #x10)) (assert (bvult #x01 xx)) (assert (distinct xx b))"
        "(assert (= yy (bvmul a b))) (assert (bvult yy #x20))"
        // a and b occur often enough that only xx and yy are candidates.
        "(assert (distinct a b)) (assert (bvult a #x05))";
    // Returns the printed result goal of solve-eqs with the given bound.
    auto run = [&](unsigned max_occs) {
        Z3_config cfg = Z3_mk_config();
        Z3_context ctx = Z3_mk_context(cfg);
        Z3_del_config(cfg);
        Z3_ast_vector assertions = Z3_parse_smtlib2_string(ctx, source, 0, nullptr, nullptr,
                                                        0, nullptr, nullptr);
        Z3_ast_vector_inc_ref(ctx, assertions);
        Z3_goal goal = Z3_mk_goal(ctx, false, false, false);
        Z3_goal_inc_ref(ctx, goal);
        for (unsigned i = 0; i < Z3_ast_vector_size(ctx, assertions); ++i)
            Z3_goal_assert(ctx, goal, Z3_ast_vector_get(ctx, assertions, i));
        Z3_params p = Z3_mk_params(ctx);
        Z3_params_inc_ref(ctx, p);
        Z3_params_set_uint(ctx, p, Z3_mk_string_symbol(ctx, "solve_eqs_max_occs"), max_occs);
        Z3_tactic tactic = Z3_tactic_using_params(ctx, Z3_mk_tactic(ctx, "solve-eqs"), p);
        Z3_tactic_inc_ref(ctx, tactic);
        Z3_apply_result result = Z3_tactic_apply(ctx, tactic, goal);
        Z3_apply_result_inc_ref(ctx, result);
        ENSURE(Z3_apply_result_get_num_subgoals(ctx, result) == 1);
        std::string out = Z3_goal_to_string(ctx, Z3_apply_result_get_subgoal(ctx, result, 0));
        Z3_apply_result_dec_ref(ctx, result);
        Z3_tactic_dec_ref(ctx, tactic);
        Z3_params_dec_ref(ctx, p);
        Z3_goal_dec_ref(ctx, goal);
        Z3_ast_vector_dec_ref(ctx, assertions);
        Z3_del_context(ctx);
        return out;
    };
    auto has = [](std::string const& goal, char const* name) { return goal.find(name) != std::string::npos; };
    // Unbounded: both xx and yy are eliminated.
    std::string unbounded = run(UINT_MAX);
    ENSURE(!has(unbounded, "xx") && !has(unbounded, "yy"));
    // Bound 2: yy (2 occurrences) is eliminated; xx (4 occurrences) is kept.
    std::string bounded = run(2);
    ENSURE(has(bounded, "xx") && !has(bounded, "yy"));
}

// A simplifier-backed tactic (dependent_expr_state_tactic) rebuilds its
// simplifier after every application. The rebuilt simplifier must use the
// tactic's parameters: those given to the factory, and those received by
// updt_params before an earlier application. solve-eqs ignores the params
// argument of its factory, so it shows the property through max_occs.
static void test_solve_eqs_tactic_keeps_params() {
    ast_manager m;
    reg_decl_plugins(m);
    bv_util bv(m);
    sort* s = bv.mk_sort(8);
    expr_ref a(m.mk_const("a", s), m), b(m.mk_const("b", s), m), xx(m.mk_const("xx", s), m);
    // xx occurs in its definition and in three other formulas; a and b occur
    // often enough that xx is the only candidate (as in test_solve_eqs_max_occs).
    auto mk_goal = [&]() {
        goal_ref g = alloc(goal, m, false, false, false);
        g->assert_expr(m.mk_eq(xx, bv.mk_bv_add(a, b)));
        g->assert_expr(bv.mk_ult(xx, bv.mk_numeral(16, 8)));
        g->assert_expr(bv.mk_ult(bv.mk_numeral(1, 8), xx));
        g->assert_expr(m.mk_not(m.mk_eq(xx, b)));
        g->assert_expr(m.mk_not(m.mk_eq(a, b)));
        g->assert_expr(bv.mk_ult(a, bv.mk_numeral(5, 8)));
        return g;
    };
    // true iff xx survives one application of t.
    auto keeps_xx = [&](tactic& t) {
        goal_ref_buffer result;
        t(mk_goal(), result);
        ENSURE(result.size() == 1);
        goal const& r = *result[0];
        for (unsigned i = 0; i < r.size(); ++i)
            if (occurs(xx, r.form(i)))
                return true;
        return false;
    };
    params_ref p;
    p.set_uint("solve_eqs_max_occs", 2);

    // Without a bound xx is eliminated.
    tactic_ref unbounded = mk_solve_eqs_tactic(m);
    ENSURE(!keeps_xx(*unbounded));

    // Params given to the factory, no updt_params.
    tactic_ref t1 = mk_solve_eqs_tactic(m, p);
    ENSURE(keeps_xx(*t1));
    ENSURE(keeps_xx(*t1));

    // Params given through updt_params, then two applications.
    tactic_ref t2 = mk_solve_eqs_tactic(m);
    t2->updt_params(p);
    ENSURE(keeps_xx(*t2));
    ENSURE(keeps_xx(*t2));

    // A translated copy keeps the params.
    tactic_ref t3 = t2->translate(m);
    ENSURE(keeps_xx(*t3));
}

static void test_solve_eqs_proof_scope() {
    for (bool proofs : {false, true}) {
        ast_manager m(ast_config{proofs ? PGM_ENABLED : PGM_DISABLED});
        reg_decl_plugins(m);
        arith_util a(m);
        expr_ref x(m.mk_const("x", a.mk_int()), m);
        expr_ref y(m.mk_const("y", a.mk_int()), m);
        expr_ref lhs(a.mk_add(x, y), m);
        expr_ref rhs(a.mk_int(0), m);
        expr_ref equation(m.mk_eq(lhs, rhs), m);
        base_dependent_expr_state st(m);
        st.add(dependent_expr(m, equation, proofs ? m.mk_asserted(equation) : nullptr, nullptr));
        euf::solve_eqs solve(m, st);
        solve.reduce();
        if (proofs) {
            ENSURE(st[0].fml() == equation);
            expr_ref_vector assertions(m);
            assertions.push_back(equation);
            check_simplifier_proofs(m, st, assertions);
        }
        else
            ENSURE(m.is_true(st[0].fml()));
    }
}

static void test_flatten_suffix_proofs() {
    ast_manager m(ast_config{PGM_ENABLED});
    reg_decl_plugins(m);
    expr_ref p(m.mk_const("p", m.mk_bool_sort()), m);
    expr_ref q(m.mk_const("q", m.mk_bool_sort()), m);
    expr_ref r(m.mk_const("r", m.mk_bool_sort()), m);
    expr_ref_vector assertions(m);
    assertions.push_back(m.mk_and(p, m.mk_not(m.mk_or(m.mk_not(q), r))));
    base_dependent_expr_state st(m);
    st.add(dependent_expr(m, assertions.get(0), m.mk_asserted(assertions.get(0)), nullptr));
    st.flatten_suffix();
    ENSURE(st.qtail() == 3);
    check_simplifier_proofs(m, st, assertions);
}

// Exercises `lambda_simplifier`'s new proof production end-to-end:
// - a chain of two nested macros (c2's body mentions c1), so `resolve`
//   actually builds a `PR_DEMODULATION` + transitivity chain;
// - a macro's own defining equation gets collapsed to `true` via
//   `PR_IFF_TRUE`;
// - a separate use-site formula gets rewritten by substituting the fully
//   resolved macro bodies, combined with the `th_rewriter`'s own proof.
// `check_simplifier_proofs` independently re-checks every resulting proof
// object via `proof_checker` (including, for `PR_DEMODULATION`, actually
// re-deriving the substitution and comparing results structurally).
static void test_lambda_simplifier_proofs() {
    ast_manager m(ast_config{PGM_ENABLED});
    reg_decl_plugins(m);
    array_util au(m);
    arith_util a(m);
    sort* I = a.mk_int();
    sort* arr = au.mk_array_sort(I, I);

    expr_ref c1(m.mk_const("c1", arr), m);
    expr_ref c2(m.mk_const("c2", arr), m);
    expr_ref y(m.mk_const("y", I), m);
    symbol xn("x");

    // c1 = (lambda ((x Int)) 0)
    expr_ref zero(a.mk_int(0), m);
    expr_ref lam1(m.mk_lambda(1, &I, &xn, zero.get()), m);
    expr_ref def1(m.mk_eq(c1.get(), lam1.get()), m);

    // c2 = (lambda ((x Int)) (select c1 x))   -- nested macro reference
    expr_ref sel_c1x(au.mk_select(c1.get(), m.mk_var(0, I)), m);
    expr_ref lam2(m.mk_lambda(1, &I, &xn, sel_c1x.get()), m);
    expr_ref def2(m.mk_eq(c2.get(), lam2.get()), m);

    // use site: (select c2 y) = 0
    expr_ref use(m.mk_eq(au.mk_select(c2.get(), y.get()), zero.get()), m);

    expr_ref_vector assertions(m);
    assertions.push_back(def1);
    assertions.push_back(def2);
    assertions.push_back(use);

    base_dependent_expr_state st(m);
    for (expr* f : assertions)
        st.add(dependent_expr(m, f, m.mk_asserted(f), nullptr));

    lambda_simplifier lam_simp(m, params_ref(), st);
    ENSURE(lam_simp.supports_proofs());
    lam_simp.reduce();

    // both macro-defining equations collapse to `true`.
    ENSURE(m.is_true(st[0].fml()));
    ENSURE(m.is_true(st[1].fml()));
    // the use site got rewritten (beta-reduced/simplified) away from its
    // original shape.
    ENSURE(st[2].fml() != use.get());

    check_simplifier_proofs(m, st, assertions);
}

// Exercises `demodulator_simplifier`'s new proof production end-to-end:
// - the demodulator `forall x. f(x) = x + 1` justifies rewriting a ground
//   use site `f(2) != 3` down to `false` via a `PR_QUANT_INST` instance
//   combined (via unit resolution and congruence/transitivity) with the
//   th_rewriter's own arithmetic normalization proof;
// - a second, `not`-shaped demodulator (`forall x. not p(x) <-> x > 0`,
//   i.e. one of `demodulator_util::is_demodulator`'s reshaped cases) is
//   also exercised, forcing `mk_instance_proof`'s `mk_rewrite` bridge path.
// `check_simplifier_proofs` independently re-checks every resulting proof
// object via `proof_checker`.
static void test_demodulator_simplifier_proofs() {
    ast_manager m(ast_config{PGM_ENABLED});
    reg_decl_plugins(m);
    arith_util a(m);
    sort* I = a.mk_int();
    sort* dom1[1] = { I };
    func_decl_ref f(m.mk_func_decl(symbol("f"), 1, dom1, I), m);
    symbol xn("x");

    // forall x. f(x) = x + 1
    var_ref x(m.mk_var(0, I), m);
    expr_ref one(a.mk_int(1), m);
    expr_ref fx(m.mk_app(f, x.get()), m);
    expr_ref rhs(a.mk_add(x, one), m);
    expr_ref def(m.mk_eq(fx, rhs), m);
    quantifier_ref q(m.mk_forall(1, &I, &xn, def), m);

    // use site: not (f(2) = 3)   -- should rewrite to `false`.
    expr_ref two(a.mk_int(2), m);
    expr_ref three(a.mk_int(3), m);
    expr_ref f2(m.mk_app(f, two.get()), m);
    expr_ref use(m.mk_not(m.mk_eq(f2, three)), m);

    expr_ref_vector assertions(m);
    assertions.push_back(q);
    assertions.push_back(use);

    base_dependent_expr_state st(m);
    demodulator_simplifier demod(m, params_ref(), st);
    ENSURE(demod.supports_proofs());
    st.add(dependent_expr(m, q, m.mk_asserted(q), nullptr));
    demod.reduce();
    st.advance_qhead();
    st.add(dependent_expr(m, use, m.mk_asserted(use), nullptr));
    demod.reduce();

    ENSURE(m.is_false(st[1].fml()));
    check_simplifier_proofs(m, st, assertions);
}

static void test_demodulator_quantified_proofs() {
    for (bool proofs : {false, true}) {
        for (bool nested : {false, true}) {
            ast_manager m(ast_config{proofs ? PGM_ENABLED : PGM_DISABLED});
            reg_decl_plugins(m);
            arith_util a(m);
            sort* integer = a.mk_int();
            func_decl_ref f(m.mk_func_decl(symbol("demod-f"), integer, integer), m);
            symbol name("x"), bool_name("b");
            expr_ref x(m.mk_var(0, integer), m);
            expr_ref fx(m.mk_app(f, x.get()), m);
            expr_ref definition(m.mk_eq(fx, x), m);
            expr_ref use(a.mk_gt(fx, x), m);
            if (nested) {
                expr_ref outer(m.mk_var(1, integer), m), one(a.mk_int(1), m);
                expr_ref arg(a.mk_add(outer, one), m);
                expr_ref farg(m.mk_app(f, arg.get()), m);
                sort* boolean = m.mk_bool_sort();
                expr_ref b(m.mk_var(0, boolean), m);
                expr_ref comparison(a.mk_gt(farg, arg), m);
                expr_ref body(m.mk_implies(b, comparison), m);
                use = m.mk_forall(1, &boolean, &bool_name, body);
            }
            expr_ref_vector assertions(m);
            assertions.push_back(m.mk_forall(1, &integer, &name, definition));
            assertions.push_back(m.mk_forall(1, &integer, &name, use));
            base_dependent_expr_state state(m);
            demodulator_simplifier demod(m, params_ref(), state);
            state.add(dependent_expr(m, assertions.get(0), proofs ? m.mk_asserted(assertions.get(0)) : nullptr, nullptr));
            demod.reduce();
            state.advance_qhead();
            state.add(dependent_expr(m, assertions.get(1), proofs ? m.mk_asserted(assertions.get(1)) : nullptr, nullptr));
            demod.reduce();
            ENSURE(state[1].fml() != assertions.get(1));
            ENSURE(!occurs(f, state[1].fml()));
            if (!nested) {
                ENSURE(m.is_false(state[1].fml()));
            }
            if (proofs)
                check_simplifier_proofs(m, state, assertions);
        }
    }
}

static void test_pull_nested_quantifier_proofs() {
    for (bool proofs : {false, true}) {
        ast_manager m(ast_config{proofs ? PGM_ENABLED : PGM_DISABLED});
        reg_decl_plugins(m);
        sort* boolean = m.mk_bool_sort();
        symbol x_name("x"), y_name("y");
        expr_ref x(m.mk_var(0, boolean), m), outer(m.mk_var(1, boolean), m);
        func_decl_ref predicate(m.mk_func_decl(symbol("quant-p"), boolean, boolean), m);
        expr_ref px(m.mk_app(predicate.get(), x), m);
        expr_ref not_px(m.mk_not(px), m), double_not_px(m.mk_not(not_px), m);
        sort* domains[] = {boolean, boolean};
        func_decl_ref relation(m.mk_func_decl(symbol("quant-r"), 2, domains, boolean), m);
        expr_ref rxy(m.mk_app(relation.get(), outer, x), m);
        expr_ref inner_exists(m.mk_exists(1, &boolean, &y_name, rxy), m);
        expr_ref inner_forall(m.mk_forall(1, &boolean, &y_name, rxy), m);
        expr_ref_vector originals(m);
        originals.push_back(m.mk_exists(1, &boolean, &x_name, px));
        originals.push_back(m.mk_exists(1, &boolean, &x_name, double_not_px));
        originals.push_back(m.mk_forall(1, &boolean, &x_name, inner_exists));
        originals.push_back(m.mk_exists(1, &boolean, &x_name, inner_forall));
        pull_nested_quant rewrite(m);
        for (expr* original : originals) {
            expr_ref result(m);
            proof_ref pr(m);
            rewrite(original, result, pr);
            ENSURE(result != original);
            if (proofs) {
                expr_ref equality(m.mk_eq(original, result), m);
                ENSURE(pr && m.get_fact(pr) == equality);
            }
            base_dependent_expr_state state(m);
            state.add(dependent_expr(m, original, proofs ? m.mk_asserted(original) : nullptr, nullptr));
            pull_nested_quantifiers_simplifier simplify(m, params_ref(), state);
            simplify.reduce();
            ENSURE(state[0].fml() == result);
            if (proofs) {
                expr_ref_vector assertions(m);
                assertions.push_back(original);
                check_simplifier_proofs(m, state, assertions);
            }
        }
    }
}

static void test_quantified_bool_literals() {
    for (bool proofs : {false, true}) {
        ast_manager m(ast_config{proofs ? PGM_ENABLED : PGM_DISABLED});
        reg_decl_plugins(m);
        th_rewriter rw(m);
        sort* b = m.mk_bool_sort();
        symbol name("x");
        expr_ref x(m.mk_var(0, b), m);
        expr_ref p(m.mk_const("p", b), m);
        expr_ref result(m);
        proof_ref pr(m);
        for (bool universal : {false, true}) {
            for (bool negate_body : {false, true}) {
                for (bool negate_literal : {false, true}) {
                    expr_ref lit(negate_literal ? m.mk_not(x) : x.get(), m);
                    bool conjunction = universal != negate_body;
                    expr_ref body(conjunction ? m.mk_and(lit, p) : m.mk_or(lit, p), m);
                    if (negate_body)
                        body = m.mk_not(body);
                    quantifier_ref q(m.mk_quantifier(
                        universal ? forall_k : exists_k, 1, &b, &name, body), m);
                    rw(q, result, pr);
                    ENSURE(universal ? m.is_false(result) : m.is_true(result));
                    if (proofs) {
                        ENSURE(pr);
                        expr_ref equality(m.mk_eq(q, result), m);
                        ENSURE(m.get_fact(pr) == equality);
                        base_dependent_expr_state st(m);
                        st.add(dependent_expr(m, equality, pr, nullptr));
                        expr_ref_vector assertions(m);
                        check_simplifier_proofs(m, st, assertions);
                    }
                }
            }
        }

        func_decl_ref f(m.mk_func_decl(symbol("f"), b, b), m);
        expr_ref fx(m.mk_app(f.get(), x.get()), m);
        expr_ref outer(m.mk_var(1, b), m);
        expr_ref body(m.mk_or(outer, fx), m);
        quantifier_ref q(m.mk_exists(1, &b, &name, body), m);
        rw(q, result, pr);
        ENSURE(!m.is_true(result) && !m.is_false(result));

        body = m.mk_and(x, p);
        q = m.mk_lambda(1, &b, &name, body);
        rw(q, result, pr);
        ENSURE(is_lambda(result));
    }
}

static void test_nested_symbolic_rotations() {
    Z3_config cfg = Z3_mk_config();
    Z3_context ctx = Z3_mk_context(cfg);
    Z3_del_config(cfg);
    for (unsigned width : { 3u, 4u, 24u }) {
        unsigned mask = (1u << width) - 1;
        Z3_sort sort = Z3_mk_bv_sort(ctx, width);
        Z3_ast vars[] = {
            Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, "x"), sort),
            Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, "y"), sort),
            Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, "z"), sort)
        };
        auto rotate = [&](unsigned value, unsigned amount, bool left) {
            unsigned shift = amount % width;
            if (!left)
                shift = (width - shift) % width;
            return ((value << shift) | (value >> (width - shift))) & mask;
        };
        for (bool inner_left : { false, true }) {
            Z3_ast inner = inner_left ? Z3_mk_ext_rotate_left(ctx, vars[0], vars[1]) :
                                       Z3_mk_ext_rotate_right(ctx, vars[0], vars[1]);
            for (bool outer_left : { false, true }) {
                Z3_ast nested = outer_left ? Z3_mk_ext_rotate_left(ctx, inner, vars[2]) :
                                            Z3_mk_ext_rotate_right(ctx, inner, vars[2]);
                Z3_ast simplified = Z3_simplify(ctx, nested);
                for (unsigned amount : { 0u, mask }) {
                    Z3_ast values[] = {
                        Z3_mk_unsigned_int(ctx, 1, sort),
                        Z3_mk_unsigned_int(ctx, amount, sort),
                        Z3_mk_unsigned_int(ctx, 1, sort)
                    };
                    unsigned expected = rotate(rotate(1, amount, inner_left), 1, outer_left);
                    Z3_ast actual = Z3_substitute(ctx, simplified, 3, vars, values);
                    expect_simplifies_to(ctx, actual, Z3_mk_unsigned_int(ctx, expected, sort));
                }
            }
        }
    }
    Z3_del_context(ctx);
}

// max-bv-sharing must rewrite n-ary bvadd into binary trees that reuse
// common pairs. It does so without a preceding push: the operator kinds it
// handles are registered when it first rewrites a term.
static void test_max_bv_sharing() {
    Z3_config cfg = Z3_mk_config();
    Z3_context ctx = Z3_mk_context(cfg);
    Z3_del_config(cfg);
    Z3_ast_vector assertions = Z3_parse_smtlib2_string(ctx,
        "(declare-const a (_ BitVec 8)) (declare-const b (_ BitVec 8))"
        "(declare-const c (_ BitVec 8)) (declare-const d (_ BitVec 8))"
        "(assert (distinct (bvadd a b c) (bvadd a b d)))",
        0, nullptr, nullptr, 0, nullptr, nullptr);
    Z3_ast_vector_inc_ref(ctx, assertions);
    Z3_goal goal = Z3_mk_goal(ctx, false, false, false);
    Z3_goal_inc_ref(ctx, goal);
    for (unsigned i = 0; i < Z3_ast_vector_size(ctx, assertions); ++i)
        Z3_goal_assert(ctx, goal, Z3_ast_vector_get(ctx, assertions, i));
    Z3_tactic tactic = Z3_mk_tactic(ctx, "max-bv-sharing");
    Z3_tactic_inc_ref(ctx, tactic);
    Z3_apply_result result = Z3_tactic_apply(ctx, tactic, goal);
    Z3_apply_result_inc_ref(ctx, result);
    ENSURE(Z3_apply_result_get_num_subgoals(ctx, result) == 1);
    Z3_goal out = Z3_apply_result_get_subgoal(ctx, result, 0);
    ENSURE(Z3_goal_size(ctx, out) == 1);
    // Collect the distinct bvadd nodes of the result.
    std::vector<Z3_ast> todo{ Z3_goal_formula(ctx, out, 0) };
    std::vector<unsigned> adds;
    bool all_binary = true;
    while (!todo.empty()) {
        Z3_ast e = todo.back();
        todo.pop_back();
        if (Z3_get_ast_kind(ctx, e) != Z3_APP_AST)
            continue;
        Z3_app a = Z3_to_app(ctx, e);
        if (Z3_get_decl_kind(ctx, Z3_get_app_decl(ctx, a)) == Z3_OP_BADD) {
            unsigned id = Z3_get_ast_id(ctx, e);
            if (std::find(adds.begin(), adds.end(), id) != adds.end())
                continue;
            adds.push_back(id);
            all_binary &= Z3_get_app_num_args(ctx, a) == 2;
        }
        for (unsigned i = 0; i < Z3_get_app_num_args(ctx, a); ++i)
            todo.push_back(Z3_get_app_arg(ctx, a, i));
    }
    // (bvadd a b) is shared: (bvadd (bvadd a b) c), (bvadd (bvadd a b) d).
    ENSURE(all_binary);
    ENSURE(adds.size() == 3);
    Z3_apply_result_dec_ref(ctx, result);
    Z3_tactic_dec_ref(ctx, tactic);
    Z3_goal_dec_ref(ctx, goal);
    Z3_ast_vector_dec_ref(ctx, assertions);
    Z3_del_context(ctx);
}

static void test_max_bv_sharing_families() {
    ast_manager m;
    reg_decl_plugins(m);
    arith_util a(m);
    bv_util bv(m);
    maximize_bv_sharing_rw rw(m);
    expr_ref result(m);
    proof_ref pr(m);

    expr_ref_vector bools(m), ints(m), bits(m);
    for (char const* name : {"x", "y", "z", "w"}) {
        bools.push_back(m.mk_const(symbol(name), m.mk_bool_sort()));
        ints.push_back(m.mk_const(symbol(name), a.mk_int()));
        bits.push_back(m.mk_const(symbol(name), bv.mk_sort(8)));
    }

    expr_ref disjunction(m.mk_or(bools), m);
    expr_ref sum(a.mk_add(ints), m);
    rw(disjunction, result, pr);
    ENSURE(result == disjunction);
    rw(sum, result, pr);
    ENSURE(result == sum);

    for (decl_kind kind : {OP_BADD, OP_BMUL, OP_BOR, OP_BAND}) {
        expr_ref input(m.mk_app(bv.get_family_id(), kind, bits.size(), bits.data()), m);
        rw(input, result, pr);
        ENSURE(result != input);
        ENSURE(is_app(result) && to_app(result)->get_num_args() == 2);
        ENSURE(to_app(result)->get_decl()->get_family_id() == bv.get_family_id());
        ENSURE(to_app(result)->get_decl_kind() == kind);
    }
}

void tst_simplifier() {

    test_proof_mode_simplifier_pipeline();
    test_bit2int_proofs();
    test_bit2int_negative_numeral_product();
    test_bit2int_negative_numeral_qe();
    test_bit2int_zero_divisor_qe();
    test_nested_symbolic_rotations();
    test_quantified_bool_literals();
    test_array();
    test_const_array_lambda();
    test_bv();
    test_datatypes();
    test_bool();
    test_sort_name_collision();
    test_fpa();
    test_incremental_demodulator();
    test_recfun_finder();
    test_recfun_finder_guarded_body();
    test_solve_eqs_proofs();
    test_solve_eqs_macro_constants();
    test_solve_eqs_proof_scope();
    test_solve_eqs_max_occs();
    test_solve_eqs_tactic_keeps_params();
    test_flatten_suffix_proofs();
    test_skolemize_bug();
    test_lambda_simplifier_proofs();
    test_pull_nested_quantifier_proofs();
    test_demodulator_simplifier_proofs();
    test_demodulator_quantified_proofs();
    test_max_bv_sharing();
    test_max_bv_sharing_families();
}
