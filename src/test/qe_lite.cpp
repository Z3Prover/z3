/*++
Copyright (c) 2026 Microsoft Corporation

--*/

#include "ast/bv_decl_plugin.h"
#include "ast/arith_decl_plugin.h"
#include "ast/array_decl_plugin.h"
#include "ast/reg_decl_plugins.h"
#include "ast/rewriter/bool_rewriter.h"
#include "qe/lite/qe_lite_tactic.h"
#include "qe/qsat.h"
#include "tactic/tactic.h"
#include "parsers/smt2/smt2parser.h"
#include "smt/smt_context.h"
#include <sstream>

static expr_ref apply_qe_lite(ast_manager& m, expr* fml) {
    expr_ref result(fml, m);
    proof_ref pr(m);
    qe_lite qe(m, params_ref());
    qe(result, pr);
    return result;
}

static void test_disequality_elimination() {
    ast_manager m;
    reg_decl_plugins(m);
    bv_util bv(m);
    bool_rewriter rw(m);

    sort* s = bv.mk_sort(3);
    expr_ref x(m.mk_var(0, s), m);
    app_ref p(m.mk_fresh_const("p", m.mk_bool_sort()), m);
    expr_ref eq0(m.mk_eq(x, bv.mk_numeral(0, 3)), m);
    expr_ref eq1(m.mk_eq(x, bv.mk_numeral(1, 3)), m);
    expr_ref guarded(m);
    rw.mk_and(eq1, m.mk_not(p), guarded);
    expr* args[] = { p, m.mk_not(eq0), m.mk_not(guarded) };
    expr_ref body(m);
    rw.mk_and(3, args, body);
    symbol name("x");
    expr_ref fml(m.mk_exists(1, &s, &name, body), m);

    fml = apply_qe_lite(m, fml);
    VERIFY(!has_quantifiers(fml));

    smt_params params;
    smt::context ctx(m, params);
    ctx.assert_expr(m.mk_not(m.mk_iff(fml, p)));
    VERIFY(l_false == ctx.check());
}

static void test_fully_forbidden_bv() {
    ast_manager m;
    reg_decl_plugins(m);
    bv_util bv(m);
    bool_rewriter rw(m);

    sort* s = bv.mk_sort(1);
    expr_ref x(m.mk_var(0, s), m);
    expr* args[] = {
        m.mk_not(m.mk_eq(x, bv.mk_numeral(0, 1))),
        m.mk_not(m.mk_eq(x, bv.mk_numeral(1, 1)))
    };
    expr_ref body(m);
    rw.mk_and(2, args, body);
    symbol name("x");
    expr_ref fml(m.mk_exists(1, &s, &name, body), m);

    fml = apply_qe_lite(m, fml);
    smt_params params;
    smt::context ctx(m, params);
    ctx.assert_expr(fml);
    VERIFY(l_false == ctx.check());
}

static void test_mixed_sort_declarations() {
    ast_manager m;
    reg_decl_plugins(m);
    arith_util arith(m);
    bv_util bv(m);
    bool_rewriter rw(m);

    sort* sorts[] = { arith.mk_int(), bv.mk_sort(1) };
    symbol names[] = { symbol("x"), symbol("y") };
    expr_ref x(m.mk_var(1, sorts[0]), m);
    expr_ref y(m.mk_var(0, sorts[1]), m);
    expr* args[] = {
        arith.mk_gt(x, arith.mk_int(3)),
        m.mk_not(m.mk_eq(y, bv.mk_numeral(0, 1))),
        m.mk_not(m.mk_eq(y, bv.mk_numeral(1, 1)))
    };
    expr_ref body(m);
    rw.mk_and(3, args, body);
    expr_ref fml(m.mk_exists(2, sorts, names, body), m);

    fml = apply_qe_lite(m, fml);
    smt_params params;
    smt::context ctx(m, params);
    ctx.assert_expr(fml);
    VERIFY(l_false == ctx.check());
}

static void test_nested_array_index_occurrence() {
    ast_manager m;
    reg_decl_plugins(m);
    cmd_context commands(false, &m);
    std::istringstream input(R"(
(declare-const A (Array Int Int))
(declare-const B (Array Int Int))
(declare-fun h (Real) Bool)
(assert (h 0.0))
(assert (= (select A 0) (select B 0)))
(assert (distinct A B))
(assert (forall ((x Int))
  (or (= (select A x) (select B x))
      (forall ((z Real)) (=> (h z) (not (= x 0)))))))
)");
    VERIFY(parse_smt2_commands(commands, input));

    smt_params params;
    smt::context ctx(m, params);
    for (expr* fml : commands.assertions()) {
        expr_ref result = apply_qe_lite(m, fml);
        ctx.assert_expr(result);
    }
    // The arrays need only agree at 0, not everywhere.
    VERIFY(l_true == ctx.check());
}

static void test_lambda_unchanged() {
    ast_manager m;
    reg_decl_plugins(m);
    arith_util arith(m);

    sort* s = arith.mk_int();
    symbol name("x");
    expr_ref x(m.mk_var(0, s), m);
    expr_ref body(m.mk_not(m.mk_eq(x, arith.mk_int(0))), m);
    expr_ref fml(m.mk_lambda(1, &s, &name, body), m);
    expr_ref result = apply_qe_lite(m, fml);

    smt_params params;
    smt::context ctx(m, params);
    ctx.assert_expr(m.mk_not(m.mk_eq(fml, result)));
    VERIFY(l_false == ctx.check());
}

static void test_multidimensional_array_indices() {
    ast_manager m;
    reg_decl_plugins(m);
    arith_util arith(m);
    array_util a(m);

    sort* s = arith.mk_int();
    sort* arr = a.mk_array_sort(s, s, s);
    app_ref A(m.mk_fresh_const("A", arr), m);
    app_ref B(m.mk_fresh_const("B", arr), m);
    expr_ref x(m.mk_var(0, s), m);
    expr_ref y(m.mk_var(1, s), m);
    symbol name("x");

    // Agreement on the diagonal does not imply equality of the arrays.
    expr_ref sel_a(a.mk_select(A, x, x), m);
    expr_ref sel_b(a.mk_select(B, x, x), m);
    expr_ref diag(m.mk_eq(sel_a, sel_b), m);
    expr_ref fml(m.mk_forall(1, &s, &name, diag), m);
    expr_ref result = apply_qe_lite(m, fml);
    expr_ref zero(a.mk_const_array(arr, arith.mk_int(0)), m);
    expr* args[] = { zero, arith.mk_int(0), arith.mk_int(1), arith.mk_int(1) };
    expr_ref off_diagonal(a.mk_store(4, args), m);

    smt_params params;
    smt::context ctx(m, params);
    ctx.assert_expr(m.mk_eq(A, zero));
    ctx.assert_expr(m.mk_eq(B, off_diagonal));
    ctx.assert_expr(result);
    VERIFY(l_true == ctx.check());

    // Independent indices still admit the extensionality rewrite.
    sort* sorts[] = { s, s };
    symbol names[] = { symbol("y"), symbol("x") };
    sel_a = a.mk_select(A, y, x);
    sel_b = a.mk_select(B, y, x);
    expr_ref all(m.mk_eq(sel_a, sel_b), m);
    expr_ref all_fml(m.mk_forall(2, sorts, names, all), m);
    result = apply_qe_lite(m, all_fml);
    VERIFY(!has_quantifiers(result));
    smt::context check(m, params);
    check.assert_expr(m.mk_not(m.mk_iff(result, m.mk_eq(A, B))));
    VERIFY(l_false == check.check());
}

static void test_datatype_constructor_lower_bound() {
    ast_manager m;
    reg_decl_plugins(m);
    cmd_context cmd(false, &m);
    std::istringstream input(R"(
(declare-sort S)
(declare-datatypes ((List 1)) ((par (T) ((nil) (cons (head T) (tail (List T)))))))
(declare-datatypes ((Box 1)) ((par (T) ((box (value T))))))
(declare-const xs (List S))
(declare-const b (Box S))
(assert (exists ((ys (List S))) (distinct xs ys)))
(assert (exists ((c (Box S))) (distinct b c)))
)");
    VERIFY(parse_smt2_commands(cmd, input));
    VERIFY(cmd.assertions().size() == 2);
    VERIFY(m.is_true(apply_qe_lite(m, cmd.assertions()[0])));
    VERIFY(has_quantifiers(apply_qe_lite(m, cmd.assertions()[1])));
}

static void test_eq_representative_projection() {
    ast_manager m;
    reg_decl_plugins(m);

    // Both qsat and qe2 project via mbp::term_graph; eliminating v makes (= x 0)
    // the representative of the {(= x 0), (> v c)} equivalence class.
    char const* qsat_smt = R"(
(declare-const x Int)
(declare-const c Int)
(declare-const s (Array Int Bool))
(declare-const v Int)
(assert (forall ((x Int) (c Int))
  (exists ((s (Array Int Bool)) (v Int))
    (and (= (store s 0 (= x 0)) (store s 0 (> v c))) (<= v 0)))))
)";

    // Test qsat tactic
    {
        cmd_context cmd(false, &m);
        std::istringstream input(qsat_smt);
        VERIFY(parse_smt2_commands(cmd, input));
        VERIFY(cmd.assertions().size() == 1);
        tactic_ref t = mk_qsat_tactic(m, params_ref());
        goal_ref g = alloc(goal, m);
        g->assert_expr(cmd.assertions()[0]);
        goal_ref_buffer result;
        (*t)(g, result);
        VERIFY(result.size() == 1);
        VERIFY(result[0]->is_decided_unsat());
    }

    // Test qe2 tactic on the existential body: result must not be satisfied by x = 0, c = 0.
    {
        char const* qe2_smt = R"(
(declare-const x Int)
(declare-const c Int)
(assert (exists ((s (Array Int Bool)) (v Int))
  (and (= (store s 0 (= x 0)) (store s 0 (> v c))) (<= v 0))))
)";
        cmd_context cmd(false, &m);
        std::istringstream input(qe2_smt);
        VERIFY(parse_smt2_commands(cmd, input));
        VERIFY(cmd.assertions().size() == 1);

        tactic_ref t = mk_qe2_tactic(m, params_ref());
        goal_ref g = alloc(goal, m);
        g->assert_expr(cmd.assertions()[0]);
        goal_ref_buffer result;
        (*t)(g, result);
        VERIFY(result.size() == 1);
        VERIFY(!has_quantifiers(result[0]->form(0)));

        arith_util arith(m);
        smt_params params;
        smt::context ctx(m, params);
        ctx.assert_expr(result[0]->form(0));
        expr_ref x0(arith.mk_numeral(rational(0), true), m);
        expr_ref c_const(m.mk_const("c", arith.mk_int()), m);
        expr_ref x_const(m.mk_const("x", arith.mk_int()), m);
        ctx.assert_expr(m.mk_eq(x_const, x0));
        ctx.assert_expr(m.mk_eq(c_const, x0));
        VERIFY(l_false == ctx.check());
    }
}

void tst_qe_lite() {
    test_datatype_constructor_lower_bound();
    test_multidimensional_array_indices();
    test_disequality_elimination();
    test_fully_forbidden_bv();
    test_mixed_sort_declarations();
    test_lambda_unchanged();
    test_nested_array_index_occurrence();
    test_eq_representative_projection();
}
