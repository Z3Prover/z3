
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
#include "qe/mbp/mbp_qel_util.h"
#include "qe/qe_tactic.h"
#include "qe/qsat.h"
#include "api/z3.h"
#include "ast/array_decl_plugin.h"
#include "ast/bv_decl_plugin.h"
#include "ast/occurs.h"
#include "ast/reg_decl_plugins.h"
#include "ast/datatype_decl_plugin.h"
#include "ast/arith_decl_plugin.h"
#include "ast/ast_pp.h"
#include "smt/smt_context.h"
#include "params/smt_params.h"
#include "cmd_context/cmd_context.h"
#include "parsers/smt2/smt2parser.h"
#include <iostream>
#include <sstream>
#include <string>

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

// Project the array variables vars from fml with the QEL based MBP, under a
// model of fml /\ side. The result must be true in the model, must not
// mention vars, and must imply (exists vars . fml). The last property is
// checked through refuted, a formula over the remaining symbols that
// contradicts (exists vars . fml): the result must be inconsistent with it.
// If allowed is given, the result must be consistent with it: it must not
// exclude assignments that (exists vars . fml) allows and that need no
// further case split.
static void check_array_projection(ast_manager& m, char const* name, app_ref_vector const& array_vars,
                                   expr* fml, expr* side, expr* refuted, expr* allowed = nullptr) {
    std::cout << name << "\n";
    std::cout << "  formula:\n     " << mk_pp(fml, m, 5) << "\n";
    smt_params sparams;
    sparams.m_model = true;
    model_ref mdl;
    {
        smt::context ctx(m, sparams);
        ctx.assert_expr(fml);
        ctx.assert_expr(side);
        VERIFY(ctx.check() == l_true);
        ctx.get_model(mdl);
    }
    VERIFY(mdl->is_true(fml));

    app_ref_vector vars(array_vars);
    params_ref p;
    p.set_bool("qsat_use_qel", true);
    qe::mbproj mbp(m, p);
    expr_ref projected(fml, m);
    mbp.spacer(vars, *mdl.get(), projected);
    std::cout << "  projected (qel=true):\n     " << mk_pp(projected, m, 5) << "\n";

    VERIFY(vars.empty());
    VERIFY(mdl->is_true(projected));
    for (app* v : array_vars)
        VERIFY(!occurs(v, projected));

    smt::context ctx(m, sparams);
    ctx.assert_expr(projected);
    ctx.assert_expr(refuted);
    VERIFY(ctx.check() == l_false);
    if (allowed) {
        smt::context ctx2(m, sparams);
        ctx2.assert_expr(projected);
        ctx2.assert_expr(allowed);
        VERIFY(ctx2.check() == l_true);
    }
    std::cout << "  PASS\n\n";
}

// Two reads of an eliminated array constrain their indices:
//   exists A . A[i] = 0 /\ A[j] = 1         is equivalent to   i != j
//   exists A . A[i] = x /\ A[j] = y         is equivalent to   i = j => x = y
// The projection has to split on i = j in the model. It used to drop the
// index constraint and return true for both (issue #12128).
static void test_array_read_indices() {
    ast_manager m;
    reg_decl_plugins(m);
    arith_util a(m);
    array_util arrays(m);
    sort* integer = a.mk_int();
    sort* array_int = arrays.mk_array_sort(integer, integer);
    app_ref A(m.mk_const("A", array_int), m);
    app_ref i(m.mk_const("i", integer), m);
    app_ref j(m.mk_const("j", integer), m);
    app_ref x(m.mk_const("x", integer), m);
    app_ref y(m.mk_const("y", integer), m);
    app_ref_vector vars(m);
    vars.push_back(A);
    expr_ref eq_ij(m.mk_eq(i, j), m);
    expr_ref fml(m), refuted(m);

    fml = m.mk_and(m.mk_eq(arrays.mk_select(A, i), a.mk_int(0)),
                   m.mk_eq(arrays.mk_select(A, j), a.mk_int(1)));
    check_array_projection(m, "test_array_read_indices: distinct indices", vars, fml, m.mk_true(), eq_ij);

    fml = m.mk_and(m.mk_eq(arrays.mk_select(A, i), x),
                   m.mk_eq(arrays.mk_select(A, j), y));
    refuted = m.mk_and(eq_ij, m.mk_not(m.mk_eq(x, y)));
    check_array_projection(m, "test_array_read_indices: equal indices", vars, fml, eq_ij, refuted);

    // the same with two index positions; the second index is shared
    sort* array_int2 = arrays.mk_array_sort(integer, integer, integer);
    app_ref A2(m.mk_const("A2", array_int2), m);
    vars.reset();
    vars.push_back(A2);
    fml = m.mk_and(m.mk_eq(arrays.mk_select(A2, i, x), a.mk_int(0)),
                   m.mk_eq(arrays.mk_select(A2, j, x), a.mk_int(1)));
    check_array_projection(m, "test_array_read_indices: two index positions", vars, fml, m.mk_true(), eq_ij);

    // reads A2[i, x] and A2[j, y] are at the same position iff i = j and
    // x = y. If one index differs in the model, its disequality is enough;
    // the result must not fix the other index.
    expr_ref eq_xy(m.mk_eq(x, y), m);
    expr_ref same_position(m.mk_and(eq_ij, eq_xy), m);
    fml = m.mk_and(m.mk_eq(arrays.mk_select(A2, i, x), a.mk_int(0)),
                   m.mk_eq(arrays.mk_select(A2, j, y), a.mk_int(1)));
    check_array_projection(m, "test_array_read_indices: first index differs", vars, fml,
                           m.mk_and(m.mk_not(eq_ij), eq_xy), same_position, m.mk_not(eq_xy));
    check_array_projection(m, "test_array_read_indices: second index differs", vars, fml,
                           m.mk_and(eq_ij, m.mk_not(eq_xy)), same_position, m.mk_not(eq_ij));
    app_ref v(m.mk_const("v", integer), m);
    app_ref w(m.mk_const("w", integer), m);
    fml = m.mk_and(m.mk_eq(arrays.mk_select(A2, i, x), v),
                   m.mk_eq(arrays.mk_select(A2, j, y), w));
    refuted = m.mk_and(same_position, m.mk_not(m.mk_eq(v, w)));
    check_array_projection(m, "test_array_read_indices: both indices equal", vars, fml, same_position, refuted);

    // nested arrays: M[i] and M[j] are the same array when i = j, so
    //   exists M . M[i][x] = 0 /\ M[j][y] = 1    is equivalent to   i = j => x != y
    sort* nested_array = arrays.mk_array_sort(integer, array_int);
    app_ref M(m.mk_const("M", nested_array), m);
    vars.reset();
    vars.push_back(M);
    fml = m.mk_and(m.mk_eq(arrays.mk_select(arrays.mk_select(M, i), x), a.mk_int(0)),
                   m.mk_eq(arrays.mk_select(arrays.mk_select(M, j), y), a.mk_int(1)));
    refuted = m.mk_and(eq_ij, m.mk_eq(x, y));
    check_array_projection(m, "test_array_read_indices: nested arrays", vars, fml, eq_ij, refuted);
}

// The body of the step clause of issue #12128, reduced: two arrays over
// bit-vectors that are read at a fixed position (ka, kb) and at r.
//   exists A, B . A[ka] = 0 /\ B[kb] = 0 /\ A[r] != B[r] /\ A[r] = lower(B[r])
// where lower(b) = ite(b + 191 <u 26, b | 32, b) is 0 only for b = 0.
// The formula implies r != ka and r != kb.
static void test_array_read_indices_bv() {
    ast_manager m;
    reg_decl_plugins(m);
    bv_util bv(m);
    array_util arrays(m);
    sort* index = bv.mk_sort(64);
    sort* byte = bv.mk_sort(8);
    sort* array_bv = arrays.mk_array_sort(index, byte);
    app_ref A(m.mk_const("A", array_bv), m);
    app_ref B(m.mk_const("B", array_bv), m);
    app_ref ka(m.mk_const("ka", index), m);
    app_ref kb(m.mk_const("kb", index), m);
    app_ref r(m.mk_const("r", index), m);
    app_ref_vector vars(m);
    vars.push_back(A);
    vars.push_back(B);

    expr_ref zero(bv.mk_numeral(0, 8), m);
    expr_ref a_r(arrays.mk_select(A, r), m);
    expr_ref b_r(arrays.mk_select(B, r), m);
    expr_ref is_upper(bv.mk_ult(bv.mk_bv_add(b_r, bv.mk_numeral(191, 8)), bv.mk_numeral(26, 8)), m);
    expr_ref lower(m.mk_ite(is_upper, bv.mk_bv_or(b_r, bv.mk_numeral(32, 8)), b_r), m);
    expr_ref_vector conjs(m);
    conjs.push_back(m.mk_eq(arrays.mk_select(A, ka), zero));
    conjs.push_back(m.mk_eq(arrays.mk_select(B, kb), zero));
    conjs.push_back(m.mk_not(m.mk_eq(a_r, b_r)));
    conjs.push_back(m.mk_eq(a_r, lower));
    expr_ref fml(m.mk_and(conjs), m);
    expr_ref refuted(m.mk_or(m.mk_eq(r, ka), m.mk_eq(r, kb)), m);
    check_array_projection(m, "test_array_read_indices_bv", vars, fml, m.mk_true(), refuted);
}

// Evaluate an SMT-LIB2 script in a fresh context. The resource limit is set
// in the script: no global parameter is changed, and a regression cannot
// make the test run long.
static std::string eval_smtlib2(char const* rlimit, std::string const& script) {
    std::string spec = "(set-option :rlimit " + std::string(rlimit) + ")" + script;
    Z3_config cfg = Z3_mk_config();
    Z3_context ctx = Z3_mk_context(cfg);
    Z3_del_config(cfg);
    std::string response = Z3_eval_smtlib2_string(ctx, spec.c_str());
    Z3_del_context(ctx);
    return response;
}

// Issue #12128: Spacer answered unsat on a satisfiable HORN problem where two
// arrays occur only in the body of a clause, because the projection of the
// arrays dropped the constraints on the indices they are read at, so that
// reach facts contained unreachable states. The clauses are the input of the
// issue; they are satisfied by
//   c0 = r /\ c1 = r /\ r <=u ka /\ r <=u kb /\ kb <u nb.
// $BV is the sort of the indices and counters. It is 64 bits in the issue;
// Spacer does not find the invariant of that version in reasonable time, so
// the test uses 4 bits, where it does. The answer was unsat for both. The
// resource limit is several times what the sat answer needs; unknown is
// accepted, unsat is not.
static void test_horn_array_in_body() {
    std::string clauses = R"(
(set-logic HORN)
(declare-fun I_31_bb2i1 ($BV $BV $BV $BV $BV $BV $BV) Bool)
(assert (forall ((na $BV) (ka $BV) (nb $BV) (kb $BV))
  (=> (and (bvult ka na) (bvult kb nb) (bvule na $MAX) (bvule nb $MAX))
      (I_31_bb2i1 na ka nb kb $ZERO $ZERO $ZERO))))
(assert (forall ((A (Array $BV (_ BitVec 8))) (na $BV) (ka $BV)
                 (B (Array $BV (_ BitVec 8))) (nb $BV) (kb $BV)
                 (cs_0 $BV) (cs_1 $BV) (rs_0 $BV)
                 (ca_1_17 $BV) (ca_1_18 $BV) (ra_1_2 $BV) (ra_1_3 (_ BitVec 8))
                 (ra_1_5 $BV) (ra_1_6 (_ BitVec 8)) (ra_1_7 Bool) (ra_1_14 (_ BitVec 8))
                 (ra_1_15 (_ BitVec 32)) (ra_1_16 (_ BitVec 8)) (ra_1_17 Bool) (ra_1_18 (_ BitVec 8))
                 (ra_1_19 (_ BitVec 8)) (ra_1_20 (_ BitVec 32)) (ra_1_21 (_ BitVec 32)) (ra_1_22 Bool)
                 (ra_1_23 $BV))
  (=> (and (I_31_bb2i1 na ka nb kb cs_0 cs_1 rs_0)
           (= (select A ka) #x00)
           (= (select B kb) #x00)
           (= ca_1_17 (bvadd cs_1 $ONE))
           (= ca_1_18 (bvadd cs_0 $ONE))
           (= ra_1_2 (bvadd $ZERO rs_0))
           (= ra_1_3 (select A ra_1_2))
           (= ra_1_5 (bvadd $ZERO rs_0))
           (bvule $ONE nb)
           (bvule ra_1_5 (bvsub nb $ONE))
           (= ra_1_6 (select B ra_1_5))
           (= ra_1_7 (= ra_1_3 ra_1_6))
           (not ra_1_7)
           (= ra_1_14 ra_1_3)
           (= ra_1_15 ((_ zero_extend 24) ra_1_14))
           (= ra_1_16 (bvadd ra_1_6 (_ bv191 8)))
           (= ra_1_17 (bvult ra_1_16 (_ bv26 8)))
           (= ra_1_18 (bvor ra_1_6 (_ bv32 8)))
           (= ra_1_19 (ite ra_1_17 ra_1_18 ra_1_6))
           (= ra_1_20 ((_ zero_extend 24) ra_1_19))
           (= ra_1_21 (bvsub ra_1_15 ra_1_20))
           (= ra_1_22 (= ra_1_21 (_ bv0 32)))
           ra_1_22
           (= ra_1_23 (bvadd rs_0 $ONE)))
      (I_31_bb2i1 na ka nb kb ca_1_18 ca_1_17 ra_1_23))))
(assert (forall ((na $BV) (ka $BV) (nb $BV) (kb $BV)
                 (cs_0 $BV) (cs_1 $BV) (rs_0 $BV))
  (=> (and (I_31_bb2i1 na ka nb kb cs_0 cs_1 rs_0)
           (bvult kb nb)
           (not (and (bvule $ONE nb) (bvule cs_0 (bvsub nb $ONE)))))
      false)))
(check-sat)
)";
    auto replace_all = [](std::string& s, std::string const& from, std::string const& to) {
        for (size_t pos = s.find(from); pos != std::string::npos; pos = s.find(from, pos + to.size()))
            s.replace(pos, from.size(), to);
    };
    replace_all(clauses, "$BV", "(_ BitVec 4)");
    replace_all(clauses, "$ZERO", "(_ bv0 4)");
    replace_all(clauses, "$ONE", "(_ bv1 4)");
    replace_all(clauses, "$MAX", "#x7");
    std::string response = eval_smtlib2("50000000", clauses);
    std::cout << "test_horn_array_in_body: 4 bits: " << response;
    VERIFY(response == "sat\n" || response == "unknown\n");
}

// Small clause sets of the same kind that Spacer decides: the counter r
// cannot pass the position k of the terminator, because A[k] = 0 and
// A[r] != 0 imply r != k, so r <= k is invariant and the query is not
// reachable. With the index constraint missing from the reach facts the
// answer was unsat. The resource limits are a guard against a hang; they are
// more than 30 times what the sat answers need.
static void test_horn_array_in_body_small() {
    std::string response = eval_smtlib2("100000000", R"(
(set-logic HORN)
(declare-fun I (Int Int) Bool)
(assert (forall ((k Int)) (=> (>= k 0) (I k 0))))
(assert (forall ((A (Array Int Int)) (k Int) (r Int))
  (=> (and (I k r) (= (select A k) 0) (not (= (select A r) 0))) (I k (+ r 1)))))
(assert (forall ((k Int) (r Int)) (=> (and (I k r) (>= r 2) (<= k 1)) false)))
(check-sat)
)");
    std::cout << "test_horn_array_in_body_small: integers: " << response;
    VERIFY(response == "sat\n");

    response = eval_smtlib2("100000000", R"(
(set-logic HORN)
(declare-fun I ((_ BitVec 64) (_ BitVec 64)) Bool)
(assert (forall ((k (_ BitVec 64))) (I k (_ bv0 64))))
(assert (forall ((A (Array (_ BitVec 64) (_ BitVec 8))) (k (_ BitVec 64)) (r (_ BitVec 64)))
  (=> (and (I k r) (bvult r (_ bv5 64)) (= (select A k) #x00) (not (= (select A r) #x00)))
      (I k (bvadd r (_ bv1 64))))))
(assert (forall ((k (_ BitVec 64)) (r (_ BitVec 64)))
  (=> (and (I k r) (bvuge r (_ bv2 64)) (bvule k (_ bv1 64))) false)))
(check-sat)
)");
    std::cout << "test_horn_array_in_body_small: 64-bit vectors: " << response;
    VERIFY(response == "sat\n");
}

// qsat uses the same projection (smt.qsat_use_qel, default true):
//   forall i j . exists A . A[i] = 0 /\ A[j] = 1               is false (i = j)
//   exists i j . forall A . not (A[i] = 0 /\ A[j] = 1)         is true  (i = j)
//   forall i j x y . exists M . M[i][x] = 0 /\ M[j][y] = 1     is false (i = j, x = y)
// The answers were sat, unsat and sat.
static void test_qsat_array_read_indices() {
    std::string response = eval_smtlib2("10000000", R"(
(assert (forall ((i Int) (j Int))
  (exists ((A (Array Int Int))) (and (= (select A i) 0) (= (select A j) 1)))))
(check-sat-using qsat)
)");
    std::cout << "test_qsat_array_read_indices: forall-exists: " << response;
    VERIFY(response == "unsat\n");

    response = eval_smtlib2("10000000", R"(
(declare-const i Int)
(declare-const j Int)
(assert (forall ((A (Array Int Int))) (not (and (= (select A i) 0) (= (select A j) 1)))))
(check-sat-using qsat)
)");
    std::cout << "test_qsat_array_read_indices: exists-forall: " << response;
    VERIFY(response == "sat\n");

    response = eval_smtlib2("10000000", R"(
(assert (forall ((i Int) (j Int) (x Int) (y Int))
  (exists ((M (Array Int (Array Int Int))))
    (and (= (select (select M i) x) 0) (= (select (select M j) y) 1)))))
(check-sat-using qsat)
)");
    std::cout << "test_qsat_array_read_indices: nested arrays: " << response;
    VERIFY(response == "unsat\n");
}

void tst_mbp_qel() {
    test_user_function_named_partial_eq();
    test_spacer_qel_fallback_recursion();
    test_array_read_indices();
    test_array_read_indices_bv();
    test_horn_array_in_body();
    test_horn_array_in_body_small();
    test_qsat_array_read_indices();
    test_dt_accessor_past_end();
    test_dt_accessor_past_end_depth2();
    test_dt_multiple_vars();
    test_qe2_does_not_expose_fresh_constant();
    test_qe2_does_not_expose_array_bound_constant();
    test_frobenius_qe_keeps_satisfying_bound();
    test_array_project_multidim_store();
}
