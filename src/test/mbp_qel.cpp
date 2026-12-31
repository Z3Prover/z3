
/*++
Copyright (c) 2025 Microsoft Corporation

Module Name:

    mbp_qel.cpp

Abstract:

    Unit tests for model-based projection with QEL (term-graph based)

Author:

    Hari Govind V K (hgvk94) 2025-05-25

--*/

#include "qe/qe_mbp.h"
#include "qe/mbp/mbp_qel.h"
#include "qe/mbp/mbp_qel_util.h"
#include "qe/qe_tactic.h"
#include "qe/qsat.h"
#include "ast/array_decl_plugin.h"
#include "ast/array_peq.h"
#include "ast/reg_decl_plugins.h"
#include "ast/datatype_decl_plugin.h"
#include "ast/arith_decl_plugin.h"
#include "ast/ast_pp.h"
#include "ast/rewriter/th_rewriter.h"
#include "smt/smt_context.h"
#include "params/smt_params.h"
#include "cmd_context/cmd_context.h"
#include "parsers/smt2/smt2parser.h"
#include <iostream>
#include <sstream>

// Test that MBP with QEL does not return false for a satisfiable formula
// involving datatype accessors applied past the end of a list.
//
// Formula: (and ((_ is cons) x) ((_ is nil) (tl x)) (= nil (tl (tl x))) (< 8 n))
// Project: x
// Expected: result should imply n >= 9 (and model should satisfy it)
// Bug: QEL was returning false because rm_accessor unconditionally
//      assumed (tl x) has constructor cons when eliminating (tl (tl x)),
//      contradicting the ((_ is nil) (tl x)) literal.
static void test_dt_accessor_past_end() {
    std::cout << "test_dt_accessor_past_end\n";
    ast_manager m;
    reg_decl_plugins(m);
    datatype_util dt(m);
    arith_util a(m);

    // Create list datatype: (declare-datatypes ((L 0)) (((cons (hd Int) (tl L)) (nil))))
    sort_ref int_sort(a.mk_int(), m);
    func_decl_ref cons(m), is_cons(m), head(m), tail(m), nil(m), is_nil(m);
    sort_ref L = dt.mk_list_datatype(int_sort, symbol("L"),
                                     cons, is_cons, head, tail, nil, is_nil);

    // Declare variables
    app_ref x(m.mk_const("x", L), m);
    app_ref n(m.mk_const("n", int_sort), m);

    // Build formula: (and ((_ is cons) x) ((_ is nil) (tl x)) (= nil (tl (tl x))) (< 8 n))
    expr_ref tl_x(m.mk_app(tail, x.get()), m);
    expr_ref tl_tl_x(m.mk_app(tail, tl_x.get()), m);
    expr_ref nil_val(m.mk_const(nil), m);

    expr_ref is_cons_x(m.mk_app(is_cons, x.get()), m);
    expr_ref is_nil_tl_x(m.mk_app(is_nil, tl_x.get()), m);
    expr_ref eq_nil_tl_tl_x(m.mk_eq(nil_val, tl_tl_x), m);
    expr_ref lt_8_n(a.mk_lt(a.mk_int(8), n), m);

    expr_ref_vector conjs(m);
    conjs.push_back(is_cons_x).push_back(is_nil_tl_x).push_back(eq_nil_tl_tl_x).push_back(lt_8_n);
    expr_ref fml(m.mk_and(conjs), m);

    std::cout << "  formula:\n     " << mk_pp(fml, m, 5) << "\n";

    // Get a model
    smt_params params;
    params.m_model = true;
    model_ref mdl;
    {
        smt::context ctx(m, params);
        ctx.assert_expr(fml);
        lbool result = ctx.check();
        VERIFY(result == l_true);
        ctx.get_model(mdl);
    }

    std::cout << "  model: x = " << mk_pp((*mdl)(x), m)
              << ", n = " << mk_pp((*mdl)(n), m) << "\n";

    // Call MBP with QEL enabled
    app_ref_vector vars(m);
    vars.push_back(x);

    params_ref p;
    p.set_bool("qsat_use_qel", true);
    qe::mbproj mbp(m, p);
    expr_ref projected(fml, m);
    mbp.spacer(vars, *mdl.get(), projected);

    std::cout << "  projected (qel=true):\n     " << mk_pp(projected, m, 5) << "\n";

    // The result must not be false
    VERIFY(!m.is_false(projected));

    // The model should satisfy the projected formula
    VERIFY(mdl->is_true(projected));

    // x should have been eliminated
    VERIFY(vars.empty());

    std::cout << "  PASS\n\n";
}

// Same test but with a deeper list structure:
// x is a 2-element list with a past-end accessor constraint
// Formula: (and ((_ is cons) x) ((_ is cons) (tl x)) ((_ is nil) (tl (tl x)))
//               (= nil (tl (tl (tl x)))) (< 8 n))
static void test_dt_accessor_past_end_depth2() {
    std::cout << "test_dt_accessor_past_end_depth2\n";
    ast_manager m;
    reg_decl_plugins(m);
    datatype_util dt(m);
    arith_util a(m);

    sort_ref int_sort(a.mk_int(), m);
    func_decl_ref cons(m), is_cons(m), head(m), tail(m), nil(m), is_nil(m);
    sort_ref L = dt.mk_list_datatype(int_sort, symbol("L"),
                                     cons, is_cons, head, tail, nil, is_nil);

    app_ref x(m.mk_const("x", L), m);
    app_ref n(m.mk_const("n", int_sort), m);

    // Build: (and (is-cons x) (is-cons (tl x)) (is-nil (tl (tl x)))
    //             (= nil (tl (tl (tl x)))) (< 8 n))
    expr_ref tl_x(m.mk_app(tail, x.get()), m);
    expr_ref tl_tl_x(m.mk_app(tail, tl_x.get()), m);
    expr_ref tl_tl_tl_x(m.mk_app(tail, tl_tl_x.get()), m);
    expr_ref nil_val(m.mk_const(nil), m);

    expr_ref is_cons_x(m.mk_app(is_cons, x.get()), m);
    expr_ref is_cons_tl_x(m.mk_app(is_cons, tl_x.get()), m);
    expr_ref is_nil_tl_tl_x(m.mk_app(is_nil, tl_tl_x.get()), m);
    expr_ref eq_nil_tl3(m.mk_eq(nil_val, tl_tl_tl_x), m);
    expr_ref lt_8_n(a.mk_lt(a.mk_int(8), n), m);

    expr_ref_vector conjs(m);
    conjs.push_back(is_cons_x).push_back(is_cons_tl_x).push_back(is_nil_tl_tl_x).push_back(eq_nil_tl3).push_back(lt_8_n);
    expr_ref fml(m.mk_and(conjs), m);

    std::cout << "  formula:\n     " << mk_pp(fml, m, 5) << "\n";

    smt_params sparams;
    sparams.m_model = true;
    model_ref mdl;
    {
        smt::context ctx(m, sparams);
        ctx.assert_expr(fml);
        lbool result = ctx.check();
        VERIFY(result == l_true);
        ctx.get_model(mdl);
    }

    std::cout << "  model: x = " << mk_pp((*mdl)(x), m)
              << ", n = " << mk_pp((*mdl)(n), m) << "\n";

    app_ref_vector vars(m);
    vars.push_back(x);

    params_ref p;
    p.set_bool("qsat_use_qel", true);
    qe::mbproj mbp(m, p);
    expr_ref projected(fml, m);
    mbp.spacer(vars, *mdl.get(), projected);

    std::cout << "  projected (qel=true):\n     " << mk_pp(projected, m, 5) << "\n";

    VERIFY(!m.is_false(projected));
    VERIFY(mdl->is_true(projected));
    VERIFY(vars.empty());

    std::cout << "  PASS\n\n";
}

// Test with multiple DT variables projected simultaneously
// Formula: (and (= nil (tl (tl (tl x)))) ((_ is nil) (tl (tl x)))
//               ((_ is cons) y) ((_ is nil) (tl y)) (< 8 n))
// Project: x, y
static void test_dt_multiple_vars() {
    std::cout << "test_dt_multiple_vars\n";
    ast_manager m;
    reg_decl_plugins(m);
    datatype_util dt(m);
    arith_util a(m);

    sort_ref int_sort(a.mk_int(), m);
    func_decl_ref cons(m), is_cons(m), head(m), tail(m), nil(m), is_nil(m);
    sort_ref L = dt.mk_list_datatype(int_sort, symbol("L"),
                                     cons, is_cons, head, tail, nil, is_nil);

    app_ref x(m.mk_const("x", L), m);
    app_ref y(m.mk_const("y", L), m);
    app_ref n(m.mk_const("n", int_sort), m);

    expr_ref tl_x(m.mk_app(tail, x.get()), m);
    expr_ref tl_tl_x(m.mk_app(tail, tl_x.get()), m);
    expr_ref tl_tl_tl_x(m.mk_app(tail, tl_tl_x.get()), m);
    expr_ref tl_y(m.mk_app(tail, y.get()), m);
    expr_ref nil_val(m.mk_const(nil), m);

    expr_ref eq_nil_tl3x(m.mk_eq(nil_val, tl_tl_tl_x), m);
    expr_ref is_nil_tl2x(m.mk_app(is_nil, tl_tl_x.get()), m);
    expr_ref is_cons_y(m.mk_app(is_cons, y.get()), m);
    expr_ref is_nil_tl_y(m.mk_app(is_nil, tl_y.get()), m);
    expr_ref lt_8_n(a.mk_lt(a.mk_int(8), n), m);

    expr_ref_vector conjs(m);
    conjs.push_back(eq_nil_tl3x).push_back(is_nil_tl2x).push_back(is_cons_y).push_back(is_nil_tl_y).push_back(lt_8_n);
    expr_ref fml(m.mk_and(conjs), m);

    std::cout << "  formula:\n     " << mk_pp(fml, m, 5) << "\n";

    smt_params sparams;
    sparams.m_model = true;
    model_ref mdl;
    {
        smt::context ctx(m, sparams);
        ctx.assert_expr(fml);
        lbool result = ctx.check();
        VERIFY(result == l_true);
        ctx.get_model(mdl);
    }

    app_ref_vector vars(m);
    vars.push_back(x);
    vars.push_back(y);

    params_ref p;
    p.set_bool("qsat_use_qel", true);
    qe::mbproj mbp(m, p);
    expr_ref projected(fml, m);
    mbp.spacer(vars, *mdl.get(), projected);

    std::cout << "  projected (qel=true):\n     " << mk_pp(projected, m, 5) << "\n";

    VERIFY(!m.is_false(projected));
    VERIFY(mdl->is_true(projected));
    VERIFY(vars.empty());

    std::cout << "  PASS\n\n";
}

static void test_qe2_does_not_expose_fresh_constant() {
    ast_manager m;
    reg_decl_plugins(m);
    arith_util a(m);

    sort_ref bool_sort(m.mk_bool_sort(), m);
    app_ref x(m.mk_const("x", bool_sort), m);
    app_ref x2(m.mk_const("x2", bool_sort), m);
    expr_ref bound_var(m.mk_var(0, bool_sort), m);
    expr_ref zero(a.mk_int(0), m);
    expr_ref one(a.mk_int(1), m);
    expr_ref condition(m.mk_or(x, bound_var), m);
    expr_ref ite(m.mk_ite(condition, zero, one), m);
    expr* distinct_args[] = { zero, ite };
    expr_ref body(m.mk_or(x2, m.mk_distinct(2, distinct_args)), m);
    sort* sorts[] = { bool_sort };
    symbol names[] = { symbol("X") };
    expr_ref quantified(m.mk_forall(1, sorts, names, body), m);

    goal_ref input = alloc(goal, m);
    input->assert_expr(quantified);
    tactic_ref qe2 = mk_qe2_tactic(m);
    goal_ref_buffer result;
    (*qe2)(input, result);

    VERIFY(result.size() == 1);
    expr_ref_vector formulas(m);
    result[0]->get_formulas(formulas);
    expr_ref projected(m.mk_and(formulas), m);
    VERIFY(!has_quantifiers(projected));

    obj_hashtable<app> constants;
    collect_uninterp_consts(projected, constants);
    for (app* constant : constants)
        VERIFY(constant == x || constant == x2);

    // X = true reduces the body to x2, while x2 = true satisfies every X.
    smt_params sparams;
    smt::context ctx(m, sparams);
    ctx.assert_expr(m.mk_not(m.mk_eq(projected, x2)));
    VERIFY(ctx.check() == l_false);
}

static void test_qe2_does_not_expose_array_bound_constant() {
    ast_manager m;
    reg_decl_plugins(m);
    arith_util a(m);
    array_util arrays(m);

    sort* integer = a.mk_int();
    sort* array_int = arrays.mk_array_sort(integer, integer);
    sort* nested_array = arrays.mk_array_sort(integer, array_int);
    app_ref valid(m.mk_const("valid", array_int), m);
    app_ref mem(m.mk_const("mem", nested_array), m);
    app_ref a_var(m.mk_const("a", integer), m);
    app_ref b_var(m.mk_const("b", integer), m);
    expr_ref v(m.mk_var(0, array_int), m);
    expr* store_args[] = { mem, b_var, v };
    expr_ref read(arrays.mk_select(arrays.mk_select(
        arrays.mk_store(3, store_args), a_var), a.mk_int(8)), m);
    expr_ref body(m.mk_eq(arrays.mk_select(valid, read), a.mk_int(1)), m);
    symbol name("v");
    expr_ref quantified(m.mk_forall(1, &array_int, &name, body), m);

    goal_ref input = alloc(goal, m);
    input->assert_expr(quantified);
    tactic_ref qe2 = mk_qe2_tactic(m);
    goal_ref_buffer result;
    (*qe2)(input, result);

    VERIFY(result.size() == 1);
    expr_ref_vector formulas(m);
    result[0]->get_formulas(formulas);
    expr_ref projected(m.mk_and(formulas), m);

    obj_hashtable<app> constants;
    collect_uninterp_consts(projected, constants);
    for (app* constant : constants)
        VERIFY(constant == valid || constant == mem || constant == a_var || constant == b_var);
}

// Regression: projecting an array through a multi-dimensional store must use the
// stored value, not the second index, in the select equalities it adds.
static void test_array_project_multidim_store() {
    ast_manager m;
    reg_decl_plugins(m);
    arith_util a(m);
    array_util arrays(m);

    sort* integer = a.mk_int();
    sort* domain[] = { integer, integer };
    sort_ref array2(arrays.mk_array_sort(2, domain, integer), m);
    app_ref arr(m.mk_const("a", array2), m);
    app_ref b(m.mk_const("b", array2), m);
    app_ref i(m.mk_const("i", integer), m);
    expr_ref zero(a.mk_int(0), m), one(a.mk_int(1), m);
    expr* inner_args[] = { arr, i, one, a.mk_int(42) };
    expr_ref inner(arrays.mk_store(4, inner_args), m);
    expr* outer_args[] = { inner, zero, zero, a.mk_int(99) };
    expr_ref outer(arrays.mk_store(4, outer_args), m);
    expr* arr_00[] = { arr, zero, zero };
    expr_ref store_eq(m.mk_eq(outer, b), m);
    expr_ref sel_00(arrays.mk_select(3, arr_00), m);
    expr_ref sel_eq(m.mk_eq(sel_00, zero), m);
    expr_ref i_pos(a.mk_gt(i, zero), m);
    expr_ref fml(m.mk_and(store_eq, sel_eq, i_pos), m);

    model_ref mdl;
    smt_params params;
    smt::context ctx(m, params);
    ctx.assert_expr(fml);
    VERIFY(ctx.check() == l_true);
    ctx.get_model(mdl);

    app_ref_vector vars(m);
    vars.push_back(arr);
    params_ref p;
    p.set_bool("qsat_use_qel", false);
    qe::mbproj mbp(m, p);
    expr_ref projected(fml, m);
    mbp.spacer(vars, *mdl.get(), projected);

    VERIFY(mdl->is_true(projected));
}

static void test_frobenius_qe_keeps_satisfying_bound() {
    ast_manager m;
    reg_decl_plugins(m);
    arith_util a(m);

    sort* integer = a.mk_int();
    app_ref P(m.mk_const("P", integer), m);
    expr_ref x0(m.mk_var(1, integer), m);
    expr_ref x1(m.mk_var(0, integer), m);
    expr_ref linear(a.mk_add(a.mk_mul(x0, a.mk_int(23)),
                             a.mk_mul(x1, a.mk_int(29))), m);
    expr_ref domain(m.mk_and(a.mk_ge(x0, a.mk_int(0)),
                             a.mk_ge(x1, a.mk_int(0))), m);
    symbol names[] = { symbol("x0"), symbol("x1") };
    sort* sorts[] = { integer, integer };
    expr_ref no_sum_P(m.mk_forall(2, sorts, names,
                                  m.mk_implies(domain, m.mk_not(m.mk_eq(linear, P)))), m);

    expr_ref R(m.mk_var(2, integer), m);
    expr_ref inner_linear(a.mk_add(a.mk_mul(x0, a.mk_int(23)),
                                   a.mk_mul(x1, a.mk_int(29))), m);
    expr_ref no_sum_R(m.mk_forall(2, sorts, names,
                                  m.mk_implies(domain,
                                               m.mk_not(m.mk_eq(inner_linear, R)))), m);
    symbol R_name("R");
    expr_ref bound_R(m.mk_forall(1, &integer, &R_name,
                                 m.mk_implies(no_sum_R, a.mk_le(m.mk_var(0, integer), P))), m);
    expr_ref formula(m.mk_and(a.mk_ge(P, a.mk_int(0)), no_sum_P, bound_R), m);

    goal_ref input = alloc(goal, m);
    input->assert_expr(formula);
    tactic_ref qe = mk_qe_tactic(m);
    goal_ref_buffer result;
    (*qe)(input, result);
    VERIFY(result.size() == 1);

    expr_ref_vector formulas(m);
    result[0]->get_formulas(formulas);
    expr_ref projected(m.mk_and(formulas), m);
    VERIFY(!has_quantifiers(projected));
    VERIFY(!m.is_false(projected));

    smt_params params;
    smt::context ctx(m, params);
    ctx.assert_expr(m.mk_eq(P, a.mk_int(615)));
    ctx.assert_expr(projected);
    VERIFY(ctx.check() == l_true);
}

// Regression: Spacer's fallback to classic MBP must not recursively
// re-enter QEL when projecting nested multidimensional array stores.
static void test_spacer_qel_fallback_recursion() {
    cmd_context commands;
    std::ostringstream output;
    commands.set_regular_stream(output);
    commands.set_solver_factory(mk_smt_strategic_solver_factory());
    std::istringstream script(R"(
(set-logic HORN)
(declare-fun P ((Array Int Int Int)) Bool)
(declare-fun Q ((Array Int Int Int)) Bool)
(assert (forall ((a (Array Int Int Int))) (=> (= (select a 0 0) 0) (P a))))
(assert (forall ((a (Array Int Int Int)) (b (Array Int Int Int)) (i Int))
  (=> (and (P a) (= (store (store a i 1 42) 0 0 99) b)
           (distinct i 0) (= (select b (+ (select a 0 0) i) 1) 42))
      (Q b))))
(assert (forall ((b (Array Int Int Int))) (=> (and (Q b) (= (select b 0 0) 99)) false)))
(check-sat)
)");
    ENSURE(parse_smt2_commands(commands, script));
    ENSURE(output.str() == "unsat\n");
}

// Taking y empty forces x to be empty, which also suffices for every y.
static void test_qe2_set_maps() {
    ast_manager m;
    reg_decl_plugins(m);
    array_util arrays(m);
    arith_util a(m);
    sort* set = arrays.mk_array_sort(a.mk_int(), m.mk_bool_sort());
    expr_ref x(m.mk_const("x", set), m), y(m.mk_var(0, set), m);
    expr_ref meet(arrays.mk_intersection(y, x), m);
    expr_ref diff(arrays.mk_setminus(x, y), m);
    expr_ref body(m.mk_eq(meet, diff), m);
    symbol name("y");
    goal_ref input = alloc(goal, m);
    input->assert_expr(m.mk_forall(1, &set, &name, body));
    tactic_ref qe2 = mk_qe2_tactic(m);
    goal_ref_buffer result;
    (*qe2)(input, result);
    ENSURE(result.size() == 1);
    expr_ref_vector formulas(m);
    result[0]->get_formulas(formulas);
    expr_ref projected(m.mk_and(formulas), m);
    ENSURE(!has_quantifiers(projected));
    smt_params params;
    smt::context ctx(m, params);
    ctx.assert_expr(m.mk_xor(projected, m.mk_eq(x, arrays.mk_empty_set(set))));
    ENSURE(ctx.check() == l_false);
}

static void test_qel_map_witnesses() {
    ast_manager m;
    reg_decl_plugins(m);
    array_util arrays(m);
    arith_util a(m);
    sort_ref set(arrays.mk_array_sort(a.mk_int(), m.mk_bool_sort()), m);
    app_ref x(m.mk_const("x", set), m), y(m.mk_const("y", set), m);
    app_ref w(m.mk_const("w", set), m), z(m.mk_const("z", set), m);
    app_ref p(m.mk_const("p", m.mk_bool_sort()), m);
    expr_ref empty(arrays.mk_empty_set(set), m);
    model mdl(m);
    for (app* v : { x.get(), y.get(), w.get(), z.get() })
        mdl.register_decl(v->get_decl(), empty);
    mdl.register_decl(p->get_decl(), m.mk_true());

    auto check = [&](std::initializer_list<app*> eliminate, expr* body, expr* expected, bool exact) {
        expr_ref result(body, m), consequence(expected, m);
        app_ref_vector vars(m);
        for (app* v : eliminate) vars.push_back(v);
        mbp::mbp_qel project(m, params_ref());
        project(vars, result, mdl);
        ENSURE(mdl.is_true(result));
        smt_params params;
        smt::context ctx(m, params);
        if (exact) {
            ENSURE(vars.empty());
            ctx.assert_expr(m.mk_xor(result, consequence));
        }
        else {
            ctx.assert_expr(result);
            ctx.assert_expr(m.mk_not(consequence));
        }
        return ctx.check() == l_false;
    };

    expr* args[] = { y, w };
    app_ref conjunction(m.mk_and(p, m.mk_true()), m);
    expr_ref meet(arrays.mk_map(conjunction->get_decl(), 2, args), m);
    expr_ref eq(m.mk_eq(meet, x), m);
    ENSURE(check({ y, w }, m.mk_and(eq, p), p, true));
    app_ref neg(m.mk_not(p), m);
    expr_ref complement(arrays.mk_map(neg->get_decl(), 1, args), m);
    expr_ref full(arrays.mk_full_set(set), m);
    app_ref u(m.mk_const("u", set), m);
    mdl.register_decl(u->get_decl(), full);
    ENSURE(check({ y }, m.mk_eq(u, complement), m.mk_true(), true));

    // With repeated inputs xor can only produce the empty set.
    app_ref parity(m.mk_xor(p, m.mk_true()), m);
    expr* repeated[] = { y, y };
    expr_ref zero(arrays.mk_map(parity->get_decl(), 2, repeated), m);
    ENSURE(check({ y }, m.mk_eq(zero, x), m.mk_eq(x, empty), false));

    // Sharing an operand, the map or the equality must preserve its consequences.
    ENSURE(check({ y, w }, m.mk_and(eq, m.mk_eq(y, empty)), m.mk_eq(x, empty), false));
    ENSURE(check({ y, w }, m.mk_and(eq, m.mk_eq(meet, z)), m.mk_eq(x, z), false));
    ENSURE(check({ y, w }, m.mk_and(eq, m.mk_implies(eq, p)), p, false));

    // A free operand bounds the intersection at every index.
    expr_ref index(a.mk_int(0), m);
    expr_ref xi(arrays.mk_select(x, index), m), wi(arrays.mk_select(w, index), m);
    ENSURE(check({ y }, eq, m.mk_implies(xi, wi), false));

    // abs has an independent input but cannot produce negative entries.
    sort_ref ints(arrays.mk_array_sort(a.mk_int(), a.mk_int()), m);
    app_ref input(m.mk_const("input", ints), m), output(m.mk_const("output", ints), m);
    expr_ref zeros(arrays.mk_const_array(ints, index), m);
    mdl.register_decl(input->get_decl(), zeros);
    mdl.register_decl(output->get_decl(), zeros);
    app_ref abs_op(m.mk_app(a.get_family_id(), OP_ABS, index.get()), m);
    expr* operand[] = { input };
    expr_ref image(arrays.mk_map(abs_op->get_decl(), 1, operand), m);
    expr_ref entry(arrays.mk_select(output, index), m);
    ENSURE(check({ input }, m.mk_eq(image, output), a.mk_ge(entry, index), false));
}

// Choosing both inputs equal to x witnesses every output without enumeration.
static void test_qe2_array_intersection() {
    ast_manager m;
    reg_decl_plugins(m);
    array_util arrays(m);
    arith_util a(m);
    sort* set = arrays.mk_array_sort(a.mk_int(), m.mk_bool_sort());
    sort* sorts[] = { set, set };
    symbol names[] = { symbol("y"), symbol("w") };
    expr_ref x(m.mk_const("x", set), m);
    expr_ref y(m.mk_var(1, set), m), w(m.mk_var(0, set), m);
    app_ref conjunction(m.mk_and(m.mk_true(), m.mk_false()), m);
    expr* args[] = { y, w };
    expr_ref meet(arrays.mk_map(conjunction->get_decl(), 2, args), m);
    expr_ref body(m.mk_eq(meet, x), m);
    goal_ref input = alloc(goal, m);
    input->assert_expr(m.mk_exists(2, sorts, names, body));
    tactic_ref qe2 = mk_qe2_tactic(m);
    goal_ref_buffer result;
    {
        scoped_rlimit limit(m.limit(), 1000000);
        (*qe2)(input, result);
    }
    ENSURE(result.size() == 1);
    expr_ref_vector formulas(m);
    result[0]->get_formulas(formulas);
    expr_ref projected(m.mk_and(formulas), m);
    ENSURE(!has_quantifiers(projected));
    smt_params params;
    smt::context ctx(m, params);
    ctx.assert_expr(m.mk_not(projected));
    ENSURE(ctx.check() == l_false);
}

static void test_array_partial_equality() {
    ast_manager m;
    reg_decl_plugins(m);
    arith_util a(m);
    array_util arrays(m);
    sort* integer = a.mk_int();
    sort_ref s(arrays.mk_array_sort(integer, m.mk_bool_sort(), integer), m);
    app_ref x(m.mk_const("x", s), m);
    expr_ref_vector index(m);
    index.push_back(a.mk_int(0));
    index.push_back(m.mk_false());
    vector<expr_ref_vector> indices;
    indices.push_back(index);

    app_ref p = mk_peq(x, x, indices, m);
    VERIFY(arrays.is_peq(p));
    VERIFY(arrays.is_peq(p->get_decl()));
    vector<expr_ref_vector> decoded;
    peq(p, m).get_diff_indices(decoded);
    VERIFY(decoded.size() == 1 && decoded[0].size() == 2);
    VERIFY(decoded[0].get(0) == index.get(0) && decoded[0].get(1) == index.get(1));

    th_rewriter rw(m);
    expr_ref result(m);
    rw(p, result);
    VERIFY(m.is_true(result));

    func_decl* d = p->get_decl();
    func_decl_info info(null_family_id, null_decl_kind);
    info.set_skolem(true);
    func_decl_ref skolem(m.mk_func_decl(d->get_name(), d->get_arity(), d->get_domain(), d->get_range(), info), m);
    app_ref other(m.mk_app(skolem, p->get_num_args(), p->get_args()), m);
    VERIFY(!arrays.is_peq(other));
    rw(other, result);
    VERIFY(result == other);
}

// A function from the input that has the internal name of partial equalities
// is an ordinary uninterpreted function.
static void test_user_function_named_partial_eq() {
    cmd_context commands;
    std::ostringstream output;
    commands.set_regular_stream(output);
    commands.set_solver_factory(mk_smt_strategic_solver_factory());
    std::istringstream script(R"(
(declare-const x Int)
(declare-const a (Array Int Int))
(push)
(declare-fun |!partial_eq| (Int Int) Bool)
(assert (not (|!partial_eq| x x)))
(check-sat)
(pop)
(push)
(declare-fun |!partial_eq| ((Array Int Int) (Array Int Int)) Bool)
(assert (not (|!partial_eq| a a)))
(check-sat)
(pop)
(declare-fun |!partial_eq| (Int Int) Int)
(assert (= (|!partial_eq| x x) 3))
(check-sat)
)");
    ENSURE(parse_smt2_commands(commands, script));
    ENSURE(output.str() == "sat\nsat\nsat\n");
}

void tst_mbp_qel() {
    test_qe2_set_maps();
    test_qel_map_witnesses();
    test_qe2_array_intersection();
    test_array_partial_equality();
    test_user_function_named_partial_eq();
    test_spacer_qel_fallback_recursion();
    test_dt_accessor_past_end();
    test_dt_accessor_past_end_depth2();
    test_dt_multiple_vars();
    test_qe2_does_not_expose_fresh_constant();
    test_qe2_does_not_expose_array_bound_constant();
    test_frobenius_qe_keeps_satisfying_bound();
    test_array_project_multidim_store();
}
