
/*++
Copyright (c) 2015 Microsoft Corporation

--*/

#include "api/z3.h"
#include "api/z3_private.h"
#include "cmd_context/cmd_context.h"
#include "parsers/smt2/smt2parser.h"
#include "ast/reg_decl_plugins.h"
#include "ast/arith_decl_plugin.h"
#include "ast/seq_decl_plugin.h"
#include "params/smt_params.h"
#include "smt/smt_kernel.h"
#include <cstring>
#include <iostream>
#include "util/util.h"
#include "util/trace.h"
#include <map>
#include <sstream>
#include <string>
#include <vector>
#include "util/trace.h"

static void test_solver_model_completion() {
    Z3_global_param_set("model.completion", "true");
    Z3_config cfg = Z3_mk_config();
    Z3_set_param_value(cfg, "MODEL", "true");
    Z3_context ctx = Z3_mk_context(cfg);
    Z3_del_config(cfg);

    Z3_solver solver = Z3_mk_solver(ctx);
    Z3_solver_inc_ref(ctx, solver);
    Z3_sort s = Z3_mk_uninterpreted_sort(ctx, Z3_mk_string_symbol(ctx, "S"));
    Z3_ast x = Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, "x"), s);
    Z3_func_decl f = Z3_mk_func_decl(ctx, Z3_mk_string_symbol(ctx, "f"), 1, &s, s);
    Z3_ast fx = Z3_mk_app(ctx, f, 1, &x);
    Z3_ast args[] = { Z3_mk_eq(ctx, x, x), Z3_mk_eq(ctx, fx, fx) };
    Z3_solver_assert(ctx, solver, Z3_mk_and(ctx, 2, args));

    ENSURE(Z3_solver_check(ctx, solver) == Z3_L_TRUE);
    Z3_model mdl = Z3_solver_get_model(ctx, solver);
    Z3_model_inc_ref(ctx, mdl);
    ENSURE(Z3_model_get_const_interp(ctx, mdl, Z3_get_app_decl(ctx, Z3_to_app(ctx, x))));
    ENSURE(Z3_model_get_func_interp(ctx, mdl, f));
    ENSURE(Z3_model_get_num_sorts(ctx, mdl) == 1);
    ENSURE(Z3_model_get_sort(ctx, mdl, 0) == s);
    Z3_ast_vector universe = Z3_model_get_sort_universe(ctx, mdl, s);
    ENSURE(universe);
    ENSURE(Z3_ast_vector_size(ctx, universe) == 1);

    Z3_model_dec_ref(ctx, mdl);
    Z3_solver_dec_ref(ctx, solver);
    Z3_del_context(ctx);
    Z3_global_param_set("model.completion", "false");
}

static void test_partial_model_eval() {
    Z3_config cfg = Z3_mk_config();
    Z3_context ctx = Z3_mk_context(cfg);
    Z3_context target = Z3_mk_context(cfg);
    Z3_del_config(cfg);
    Z3_solver solver = Z3_mk_simple_solver(ctx);
    Z3_solver_inc_ref(ctx, solver);
    Z3_params params = Z3_mk_params(ctx);
    Z3_params_inc_ref(ctx, params);
    Z3_params_set_bool(ctx, params, Z3_mk_string_symbol(ctx, "partial"), true);
    Z3_solver_set_params(ctx, solver, params);
    Z3_params_dec_ref(ctx, params);
    ENSURE(Z3_solver_check(ctx, solver) == Z3_L_TRUE);
    Z3_model partial = Z3_solver_get_model(ctx, solver);
    Z3_model_inc_ref(ctx, partial);
    Z3_sort reals = Z3_mk_real_sort(ctx);
    Z3_ast zero = Z3_mk_int(ctx, 0, reals);
    Z3_ast one = Z3_mk_int(ctx, 1, reals);
    Z3_ast div = Z3_mk_div(ctx, one, zero);
    Z3_ast value;
    ENSURE(Z3_model_eval(ctx, partial, div, false, &value));
    ENSURE(!Z3_is_numeral_ast(ctx, value));
    ENSURE(Z3_model_eval(ctx, partial, div, true, &value));
    ENSURE(Z3_is_eq_ast(ctx, value, zero));
    ENSURE(Z3_model_eval(ctx, partial, div, false, &value));
    ENSURE(!Z3_is_numeral_ast(ctx, value));

    Z3_sort bools = Z3_mk_bool_sort(ctx);
    Z3_ast x = Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, "x"), bools);
    Z3_ast y = Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, "y"), bools);
    Z3_ast all_zero = Z3_mk_const_array(ctx, bools, zero);
    Z3_ast all_one = Z3_mk_const_array(ctx, bools, one);
    Z3_ast store_x = Z3_mk_store(ctx, all_zero, x, one);
    Z3_ast store_y = Z3_mk_store(ctx, store_x, y, one);
    Z3_ast arrays_eq = Z3_mk_eq(ctx, store_y, all_one);
    ENSURE(Z3_model_eval(ctx, partial, arrays_eq, false, &value));
    Z3_solver check = Z3_mk_solver(ctx);
    Z3_solver_inc_ref(ctx, check);
    Z3_solver_assert(ctx, check, Z3_mk_xor(ctx, arrays_eq, value));
    ENSURE(Z3_solver_check(ctx, check) == Z3_L_FALSE);
    Z3_solver_dec_ref(ctx, check);

    Z3_goal goal = Z3_mk_goal(ctx, true, false, false);
    Z3_goal_inc_ref(ctx, goal);
    Z3_model copied = Z3_goal_convert_model(ctx, goal, partial);
    Z3_model_inc_ref(ctx, copied);
    ENSURE(Z3_model_eval(ctx, copied, div, false, &value));
    ENSURE(!Z3_is_numeral_ast(ctx, value));
    Z3_model_dec_ref(ctx, copied);
    Z3_goal_dec_ref(ctx, goal);

    Z3_model translated = Z3_model_translate(ctx, partial, target);
    Z3_model_inc_ref(target, translated);
    Z3_ast target_div = Z3_translate(ctx, div, target);
    ENSURE(Z3_model_eval(target, translated, target_div, false, &value));
    ENSURE(!Z3_is_numeral_ast(target, value));
    Z3_model_dec_ref(target, translated);

    Z3_model ordinary = Z3_mk_model(ctx);
    Z3_model_inc_ref(ctx, ordinary);
    ENSURE(Z3_model_eval(ctx, ordinary, div, false, &value));
    ENSURE(Z3_is_eq_ast(ctx, value, zero));
    Z3_model_dec_ref(ctx, ordinary);
    Z3_model_dec_ref(ctx, partial);
    Z3_solver_dec_ref(ctx, solver);
    Z3_del_context(target);
    Z3_del_context(ctx);
}

static void test_partial_model_conversion() {
    Z3_global_param_set("model.partial", "true");
    Z3_config cfg = Z3_mk_config();
    Z3_context ctx = Z3_mk_context(cfg);
    Z3_del_config(cfg);
    Z3_sort ints = Z3_mk_int_sort(ctx);
    Z3_ast x = Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, "x"), ints);
    Z3_ast y = Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, "y"), ints);
    Z3_ast one = Z3_mk_int(ctx, 1, ints);
    Z3_ast two = Z3_mk_int(ctx, 2, ints);
    Z3_ast args[] = { two, y };
    Z3_ast rhs = Z3_mk_mul(ctx, 2, args);
    Z3_goal goal = Z3_mk_goal(ctx, true, false, false);
    Z3_goal_inc_ref(ctx, goal);
    Z3_goal_assert(ctx, goal, Z3_mk_eq(ctx, x, rhs));
    Z3_goal_assert(ctx, goal, Z3_mk_ge(ctx, y, one));
    Z3_tactic tactic = Z3_mk_tactic(ctx, "solve-eqs");
    Z3_tactic_inc_ref(ctx, tactic);
    Z3_apply_result result = Z3_tactic_apply(ctx, tactic, goal);
    Z3_apply_result_inc_ref(ctx, result);
    ENSURE(Z3_apply_result_get_num_subgoals(ctx, result) == 1);
    Z3_goal subgoal = Z3_apply_result_get_subgoal(ctx, result, 0);
    Z3_goal_inc_ref(ctx, subgoal);
    Z3_model partial = Z3_goal_convert_model(ctx, subgoal, nullptr);
    Z3_model_inc_ref(ctx, partial);
    Z3_ast value;
    ENSURE(Z3_model_eval(ctx, partial, x, false, &value));
    ENSURE(Z3_is_eq_ast(ctx, value, rhs));
    ENSURE(Z3_model_eval(ctx, partial, y, false, &value));
    ENSURE(Z3_is_eq_ast(ctx, value, y));
    Z3_model_dec_ref(ctx, partial);
    Z3_goal_dec_ref(ctx, subgoal);
    Z3_apply_result_dec_ref(ctx, result);
    Z3_tactic_dec_ref(ctx, tactic);
    Z3_goal_dec_ref(ctx, goal);
    Z3_del_context(ctx);
    Z3_global_param_set("model.partial", "false");
}

static void test_goal_model_conversion_enabled() {
    Z3_config cfg = Z3_mk_config();
    Z3_context ctx = Z3_mk_context(cfg);
    Z3_del_config(cfg);
    Z3_set_error_handler(ctx, [](Z3_context, Z3_error_code) {});
    Z3_sort ints = Z3_mk_int_sort(ctx);
    Z3_ast x = Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, "x"), ints);
    Z3_ast seven = Z3_mk_int(ctx, 7, ints);
    Z3_tactic tactic = Z3_mk_tactic(ctx, "solve-eqs");
    Z3_tactic_inc_ref(ctx, tactic);
    Z3_probe probe = Z3_mk_probe(ctx, "produce-model");
    Z3_probe_inc_ref(ctx, probe);
    Z3_model input = Z3_mk_model(ctx);
    Z3_model_inc_ref(ctx, input);

    for (bool enabled : { false, true }) {
        Z3_goal goal = Z3_mk_goal(ctx, enabled, false, false);
        Z3_goal_inc_ref(ctx, goal);
        Z3_goal_assert(ctx, goal, Z3_mk_eq(ctx, x, seven));
        Z3_apply_result result = Z3_tactic_apply(ctx, tactic, goal);
        Z3_apply_result_inc_ref(ctx, result);
        ENSURE(Z3_apply_result_get_num_subgoals(ctx, result) == 1);
        Z3_goal subgoal = Z3_apply_result_get_subgoal(ctx, result, 0);
        Z3_goal_inc_ref(ctx, subgoal);
        for (Z3_goal g : { goal, subgoal }) {
            ENSURE(Z3_probe_apply(ctx, probe, g) == (enabled ? 1.0 : 0.0));
            for (Z3_model m : { static_cast<Z3_model>(nullptr), input }) {
                Z3_model converted = Z3_goal_convert_model(ctx, g, m);
                if (!enabled) {
                    ENSURE(!converted);
                    ENSURE(Z3_get_error_code(ctx) == Z3_INVALID_ARG);
                }
                else {
                    ENSURE(converted);
                    ENSURE(Z3_get_error_code(ctx) == Z3_OK);
                    Z3_model_inc_ref(ctx, converted);
                    if (g == subgoal) {
                        Z3_ast value = nullptr;
                        ENSURE(Z3_model_eval(ctx, converted, x, false, &value));
                        ENSURE(Z3_is_eq_ast(ctx, value, seven));
                    }
                    Z3_model_dec_ref(ctx, converted);
                }
            }
        }
        Z3_goal_dec_ref(ctx, subgoal);
        Z3_apply_result_dec_ref(ctx, result);
        Z3_goal_dec_ref(ctx, goal);
    }
    ENSURE(Z3_model_get_num_consts(ctx, input) == 0);
    Z3_model_dec_ref(ctx, input);
    Z3_probe_dec_ref(ctx, probe);
    Z3_tactic_dec_ref(ctx, tactic);
    Z3_del_context(ctx);
}

void test_apps() {
    Z3_config cfg = Z3_mk_config();
    Z3_set_param_value(cfg,"MODEL","true");
    Z3_context ctx = Z3_mk_context(cfg);
    Z3_solver s = Z3_mk_solver(ctx);
    Z3_solver_inc_ref(ctx, s);
    Z3_symbol A = Z3_mk_string_symbol(ctx, "A");
    Z3_symbol F = Z3_mk_string_symbol(ctx, "f");
    Z3_sort SA = Z3_mk_uninterpreted_sort(ctx, A);
    Z3_func_decl f = Z3_mk_func_decl(ctx, F, 1, &SA, SA);
    Z3_symbol X = Z3_mk_string_symbol(ctx, "x");
    Z3_ast x = Z3_mk_const(ctx, X, SA);
    Z3_ast fx = Z3_mk_app(ctx, f, 1, &x);
    Z3_ast ffx = Z3_mk_app(ctx, f, 1, &fx);
    Z3_ast fffx = Z3_mk_app(ctx, f, 1, &ffx);
    Z3_ast ffffx = Z3_mk_app(ctx, f, 1, &fffx);
    Z3_ast fffffx = Z3_mk_app(ctx, f, 1, &ffffx);

    Z3_ast fml = Z3_mk_not(ctx, Z3_mk_eq(ctx, x, fffffx));
    
    Z3_solver_assert(ctx, s, fml);
    Z3_lbool r = Z3_solver_check(ctx, s);
    std::cout << r << "\n";
    Z3_solver_dec_ref(ctx, s);
    Z3_del_config(cfg);
    Z3_del_context(ctx);
}

static void test_mk_app_polymorphic_arity() {
    Z3_config cfg = Z3_mk_config();
    Z3_context ctx = Z3_mk_context(cfg);
    Z3_del_config(cfg);
    Z3_set_error_handler(ctx, [](Z3_context, Z3_error_code) {});

    Z3_sort type_var = Z3_mk_type_variable(ctx, Z3_mk_string_symbol(ctx, "A"));
    Z3_func_decl f = Z3_mk_func_decl(ctx, Z3_mk_string_symbol(ctx, "f"), 1, &type_var, type_var);
    Z3_sort int_sort = Z3_mk_int_sort(ctx);
    Z3_ast args[] = {
        Z3_mk_int(ctx, 1, int_sort), Z3_mk_int(ctx, 2, int_sort), Z3_mk_int(ctx, 3, int_sort)
    };

    ENSURE(Z3_mk_app(ctx, f, 1, args));
    ENSURE(Z3_get_error_code(ctx) == Z3_OK);
    ENSURE(!Z3_mk_app(ctx, f, 0, nullptr));
    ENSURE(Z3_get_error_code(ctx) == Z3_INVALID_ARG);
    ENSURE(!Z3_mk_app(ctx, f, 2, args));
    ENSURE(Z3_get_error_code(ctx) == Z3_INVALID_ARG);

    Z3_sort set_type_var = Z3_mk_set_sort(ctx, type_var);
    Z3_ast poly_set = Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, "poly_set"), set_type_var);
    Z3_ast poly_sets[] = { poly_set, poly_set };
    Z3_ast set_union = Z3_mk_set_union(ctx, 2, poly_sets);
    Z3_func_decl set_union_decl = Z3_get_app_decl(ctx, Z3_to_app(ctx, set_union));
    ENSURE(Z3_get_arity(ctx, set_union_decl) == 2);

    Z3_sort int_set_sort = Z3_mk_set_sort(ctx, int_sort);
    Z3_ast int_sets[] = {
        Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, "int_set1"), int_set_sort),
        Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, "int_set2"), int_set_sort),
        Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, "int_set3"), int_set_sort)
    };
    ENSURE(Z3_mk_app(ctx, set_union_decl, 1, int_sets));
    ENSURE(Z3_get_error_code(ctx) == Z3_OK);
    Z3_ast set_union3 = Z3_mk_app(ctx, set_union_decl, 3, int_sets);
    ENSURE(set_union3);
    ENSURE(Z3_get_error_code(ctx) == Z3_OK);
    Z3_app set_union3_app = Z3_to_app(ctx, set_union3);
    Z3_func_decl set_union3_decl = Z3_get_app_decl(ctx, set_union3_app);
    ENSURE(Z3_get_arity(ctx, set_union3_decl) == 2);
    ENSURE(Z3_get_app_num_args(ctx, set_union3_app) == 2);
    ENSURE(Z3_get_app_arg(ctx, set_union3_app, 0) == int_sets[0]);
    Z3_app set_union3_tail = Z3_to_app(ctx, Z3_get_app_arg(ctx, set_union3_app, 1));
    ENSURE(Z3_get_app_num_args(ctx, set_union3_tail) == 2);
    ENSURE(Z3_get_app_arg(ctx, set_union3_tail, 0) == int_sets[1]);
    ENSURE(Z3_get_app_arg(ctx, set_union3_tail, 1) == int_sets[2]);

    Z3_sort bool_set_sort = Z3_mk_set_sort(ctx, Z3_mk_bool_sort(ctx));
    Z3_ast bool_set = Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, "bool_set"), bool_set_sort);
    Z3_ast incompatible_sets[] = { int_sets[0], int_sets[1], bool_set };
    ENSURE(!Z3_mk_app(ctx, set_union_decl, 3, incompatible_sets));
    ENSURE(Z3_get_error_code(ctx) == Z3_INVALID_ARG);

    Z3_ast poly_value = Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, "poly_value"), type_var);
    Z3_ast poly_eq = Z3_mk_eq(ctx, poly_value, poly_value);
    Z3_func_decl eq_decl = Z3_get_app_decl(ctx, Z3_to_app(ctx, poly_eq));
    ENSURE(Z3_mk_app(ctx, eq_decl, 3, args));
    ENSURE(Z3_get_error_code(ctx) == Z3_OK);

    Z3_sort re_type_var = Z3_mk_re_sort(ctx, Z3_mk_seq_sort(ctx, type_var));
    Z3_ast empty_re_type_var = Z3_mk_re_empty(ctx, re_type_var);
    Z3_ast poly_res[] = { empty_re_type_var, empty_re_type_var };
    Z3_ast re_union = Z3_mk_re_union(ctx, 2, poly_res);
    Z3_func_decl re_union_decl = Z3_get_app_decl(ctx, Z3_to_app(ctx, re_union));
    Z3_sort re_int = Z3_mk_re_sort(ctx, Z3_mk_seq_sort(ctx, int_sort));
    Z3_ast empty_re_int = Z3_mk_re_empty(ctx, re_int);
    Z3_ast int_res[] = { empty_re_int, empty_re_int, empty_re_int };
    ENSURE(Z3_mk_app(ctx, re_union_decl, 3, int_res));
    ENSURE(Z3_get_error_code(ctx) == Z3_OK);

    Z3_del_context(ctx);
}

static void test_mk_quantifier_const_loose_bound_variables() {
    Z3_config cfg = Z3_mk_config();
    Z3_context ctx = Z3_mk_context(cfg);
    Z3_del_config(cfg);
    Z3_sort int_sort = Z3_mk_int_sort(ctx);
    Z3_ast q = Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, "q"), int_sort);
    Z3_app bound[] = { Z3_to_app(ctx, q) };
    Z3_ast loose[] = { Z3_mk_bound(ctx, 0, int_sort), Z3_mk_bound(ctx, 1, int_sort) };
    Z3_ast body = Z3_mk_eq(ctx, q, Z3_mk_add(ctx, 2, loose));

    Z3_ast quantifier = Z3_mk_exists_const(ctx, 0, 1, bound, 0, nullptr, body);
    ENSURE(quantifier);
    ENSURE(Z3_get_error_code(ctx) == Z3_OK);
    Z3_ast quantifier_body = Z3_get_quantifier_body(ctx, quantifier);
    Z3_app eq = Z3_to_app(ctx, quantifier_body);
    ENSURE(Z3_get_index_value(ctx, Z3_get_app_arg(ctx, eq, 0)) == 0);
    Z3_app add = Z3_to_app(ctx, Z3_get_app_arg(ctx, eq, 1));
    ENSURE(Z3_get_index_value(ctx, Z3_get_app_arg(ctx, add, 0)) == 1);
    ENSURE(Z3_get_index_value(ctx, Z3_get_app_arg(ctx, add, 1)) == 2);

    Z3_del_context(ctx);
}

void test_bvneg() {
    Z3_config cfg = Z3_mk_config();
    Z3_set_param_value(cfg,"MODEL","true");
    Z3_context ctx = Z3_mk_context(cfg);
    Z3_solver s = Z3_mk_solver(ctx);
    Z3_solver_inc_ref(ctx, s);

    {
        Z3_sort bv30 = Z3_mk_bv_sort(ctx, 30);
        Z3_ast  x30 = Z3_mk_fresh_const(ctx, "x", bv30);
        Z3_ast fml = Z3_mk_eq(ctx, Z3_mk_int(ctx, -1, bv30), 
                              Z3_mk_bvadd(ctx, Z3_mk_int(ctx, 0, bv30), 
                                      x30));        
        Z3_solver_assert(ctx, s, fml);
        Z3_lbool r = Z3_solver_check(ctx, s);
        std::cout << r << "\n";
    }

    {
        Z3_sort bv31 = Z3_mk_bv_sort(ctx, 31);
        Z3_ast  x31 = Z3_mk_fresh_const(ctx, "x", bv31);
        Z3_ast fml = Z3_mk_eq(ctx, Z3_mk_int(ctx, -1, bv31), 
                              Z3_mk_bvadd(ctx, Z3_mk_int(ctx, 0, bv31), 
                                      x31));        
        Z3_solver_assert(ctx, s, fml);
        Z3_lbool r = Z3_solver_check(ctx, s);
        std::cout << r << "\n";
    }

    {
        Z3_sort bv32 = Z3_mk_bv_sort(ctx, 32);
        Z3_ast  x32 = Z3_mk_fresh_const(ctx, "x", bv32);
        Z3_ast fml = Z3_mk_eq(ctx, 
                              Z3_mk_int(ctx,-1, bv32), 
                              Z3_mk_bvadd(ctx, Z3_mk_int(ctx, 0, bv32), 
                                          x32));        
        Z3_solver_assert(ctx, s, fml);
        Z3_lbool r = Z3_solver_check(ctx, s);
        std::cout << r << "\n";
    }

    {
        Z3_sort bv1 = Z3_mk_bv_sort(ctx, 1);
        Z3_sort bv64 = Z3_mk_bv_sort(ctx, 64);
        Z3_ast x = Z3_mk_fresh_const(ctx, "x", bv1);
        Z3_ast sx = Z3_mk_sign_ext(ctx, 63, x);
        Z3_ast zero = Z3_mk_int64(ctx, 0, bv64);
        Z3_ast minus_one = Z3_mk_int64(ctx, -1, bv64);
        Z3_ast args[2] = { Z3_mk_eq(ctx, sx, zero), Z3_mk_eq(ctx, sx, minus_one) };
        Z3_ast claim = Z3_mk_or(ctx, 2, args);

        Z3_solver_push(ctx, s);
        Z3_solver_assert(ctx, s, Z3_mk_not(ctx, claim));
        ENSURE(Z3_solver_check(ctx, s) == Z3_L_FALSE);
        Z3_solver_pop(ctx, s, 1);

        Z3_solver_push(ctx, s);
        Z3_solver_assert(ctx, s, Z3_mk_eq(ctx, sx, minus_one));
        std::string smt2 = Z3_solver_to_string(ctx, s);
        // Bit-vector numerals must print in canonical unsigned SMT2 form.
        ENSURE(smt2.find("(_ bv-") == std::string::npos);
        Z3_solver_pop(ctx, s, 1);
    }

    Z3_solver_dec_ref(ctx, s);
    Z3_del_config(cfg);
    Z3_del_context(ctx);    
}

static bool cb_called = false;
static void my_cb(Z3_context, Z3_error_code) {
    cb_called = true;
}

static void test_mk_distinct() {
    Z3_config cfg = Z3_mk_config();
    Z3_context ctx = Z3_mk_context(cfg);
    Z3_set_error_handler(ctx, my_cb);
    
    Z3_sort bv8 = Z3_mk_bv_sort(ctx, 8);
    Z3_sort bv32 = Z3_mk_bv_sort(ctx, 32);
    Z3_ast args[] = { Z3_mk_int64(ctx, 0, bv8), Z3_mk_int64(ctx, 0, bv32) };
    Z3_ast d = Z3_mk_distinct(ctx, 2, args);
    ENSURE(cb_called);
    VERIFY(!d);
    Z3_del_config(cfg);
    Z3_del_context(ctx);    
    
}

void test_optimize_translate() {
    Z3_config cfg1 = Z3_mk_config();
    Z3_context ctx1 = Z3_mk_context(cfg1);
    Z3_del_config(cfg1);
    
    // Create optimization context in first context
    Z3_optimize opt1 = Z3_mk_optimize(ctx1);
    Z3_optimize_inc_ref(ctx1, opt1);
    
    // Add some constraints
    Z3_sort int_sort = Z3_mk_int_sort(ctx1);
    Z3_symbol x_sym = Z3_mk_string_symbol(ctx1, "x");
    Z3_ast x = Z3_mk_const(ctx1, x_sym, int_sort);
    
    Z3_ast zero = Z3_mk_int(ctx1, 0, int_sort);
    Z3_ast constraint = Z3_mk_gt(ctx1, x, zero);  // x > 0
    
    Z3_optimize_assert(ctx1, opt1, constraint);
    
    // Add an objective to maximize x
    Z3_optimize_maximize(ctx1, opt1, x);
    
    // Create second context
    Z3_config cfg2 = Z3_mk_config();
    Z3_context ctx2 = Z3_mk_context(cfg2);
    Z3_del_config(cfg2);
    
    // Translate optimize context to second context
    Z3_optimize opt2 = Z3_optimize_translate(ctx1, opt1, ctx2);
    Z3_optimize_inc_ref(ctx2, opt2);
    
    // Check sat in the translated context
    Z3_lbool result = Z3_optimize_check(ctx2, opt2, 0, nullptr);
    
    ENSURE(result == Z3_L_TRUE);
    
    // Verify we can get assertions from translated context
    Z3_ast_vector assertions = Z3_optimize_get_assertions(ctx2, opt2);
    unsigned num_assertions = Z3_ast_vector_size(ctx2, assertions);
    ENSURE(num_assertions == 1);
    
    // Verify we can get objectives from translated context
    Z3_ast_vector objectives = Z3_optimize_get_objectives(ctx2, opt2);
    unsigned num_objectives = Z3_ast_vector_size(ctx2, objectives);
    ENSURE(num_objectives == 1);
    
    // Clean up
    Z3_optimize_dec_ref(ctx2, opt2);
    Z3_optimize_dec_ref(ctx1, opt1);
    Z3_del_context(ctx2);
    Z3_del_context(ctx1);
}

// A tracked constraint has no effect in a copy that does not know its literal.
static void test_optimize_translate_tracked() {
    Z3_config cfg = Z3_mk_config();
    Z3_context ctx = Z3_mk_context(cfg);
    Z3_context other = Z3_mk_context(cfg);
    Z3_del_config(cfg);
    Z3_optimize opt = Z3_mk_optimize(ctx);
    Z3_optimize_inc_ref(ctx, opt);
    Z3_sort int_sort = Z3_mk_int_sort(ctx), bool_sort = Z3_mk_bool_sort(ctx);
    Z3_ast x = Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, "x"), int_sort);
    Z3_ast p = Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, "p"), bool_sort);
    Z3_ast q = Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, "q"), bool_sort);
    Z3_optimize_assert_and_track(ctx, opt, Z3_mk_gt(ctx, x, Z3_mk_int(ctx, 5, int_sort)), p);
    Z3_optimize_assert_and_track(ctx, opt, Z3_mk_lt(ctx, x, Z3_mk_int(ctx, 3, int_sort)), q);
    Z3_optimize copy = Z3_optimize_translate(ctx, opt, other);
    Z3_optimize_inc_ref(other, copy);
    ENSURE(Z3_optimize_check(other, copy, 0, nullptr) == Z3_L_FALSE);
    ENSURE(Z3_ast_vector_size(other, Z3_optimize_get_unsat_core(other, copy)) == 2);
    Z3_optimize_dec_ref(other, copy);
    Z3_optimize_dec_ref(ctx, opt);
    Z3_del_context(other);
    Z3_del_context(ctx);
}

static void test_optimize_arith_params();

void test_strict_real_maximize() {
    Z3_config cfg = Z3_mk_config();
    Z3_context ctx = Z3_mk_context(cfg);
    Z3_del_config(cfg);

    Z3_sort real_sort = Z3_mk_real_sort(ctx);
    Z3_ast a = Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, "a"), real_sort);
    Z3_ast b = Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, "b"), real_sort);

    auto mk_real = [&](int num, int den = 1) { return Z3_mk_real(ctx, num, den); };
    auto mk_add = [&](Z3_ast x, Z3_ast y) { Z3_ast args[] = { x, y }; return Z3_mk_add(ctx, 2, args); };
    auto mk_mul = [&](Z3_ast x, Z3_ast y) { Z3_ast args[] = { x, y }; return Z3_mk_mul(ctx, 2, args); };

    Z3_optimize opt = Z3_mk_optimize(ctx);
    Z3_optimize_inc_ref(ctx, opt);

    Z3_ast lhs = mk_add(Z3_mk_unary_minus(ctx, a), mk_mul(mk_real(4), b));
    Z3_optimize_assert(ctx, opt, Z3_mk_ge(ctx, lhs, mk_real(-1000000)));
    Z3_optimize_assert(ctx, opt, Z3_mk_gt(ctx, mk_real(0), b));
    unsigned h = Z3_optimize_maximize(ctx, opt, a);

    ENSURE(Z3_optimize_check(ctx, opt, 0, nullptr) == Z3_L_TRUE);

    Z3_ast_vector lower = Z3_optimize_get_lower_as_vector(ctx, opt, h);
    ENSURE(Z3_ast_vector_size(ctx, lower) == 3);

    int64_t inf = 0, rat = 0, eps = 0;
    ENSURE(Z3_get_numeral_int64(ctx, Z3_ast_vector_get(ctx, lower, 0), &inf));
    ENSURE(Z3_get_numeral_int64(ctx, Z3_ast_vector_get(ctx, lower, 1), &rat));
    ENSURE(Z3_get_numeral_int64(ctx, Z3_ast_vector_get(ctx, lower, 2), &eps));
    std::cout << "strict real maximize lower: "
              << Z3_ast_to_string(ctx, Z3_optimize_get_lower(ctx, opt, h)) << std::endl;
    ENSURE(inf == 0);
    ENSURE(rat == 1000000);
    ENSURE(eps < 0);

    Z3_optimize_dec_ref(ctx, opt);
    Z3_del_context(ctx);
}

void test_strict_real_maximize_disjunction() {
    Z3_config cfg = Z3_mk_config();
    Z3_context ctx = Z3_mk_context(cfg);
    Z3_del_config(cfg);

    Z3_sort real_sort = Z3_mk_real_sort(ctx);
    auto mk_const = [&](char const* name) {
        return Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, name), real_sort);
    };
    Z3_ast v = mk_const("v");
    Z3_ast j = mk_const("j");
    Z3_ast x = mk_const("x");
    Z3_ast zero = Z3_mk_real(ctx, 0, 1);
    Z3_ast one = Z3_mk_real(ctx, 1, 1);

    Z3_optimize opt = Z3_mk_optimize(ctx);
    Z3_optimize_inc_ref(ctx, opt);
    Z3_optimize_assert(ctx, opt, Z3_mk_lt(ctx, j, zero));
    Z3_ast two_v_args[] = { v, v };
    Z3_optimize_assert(ctx, opt, Z3_mk_gt(ctx, Z3_mk_add(ctx, 2, two_v_args), x));
    Z3_ast cases[] = { Z3_mk_eq(ctx, zero, x), Z3_mk_eq(ctx, zero, v) };
    Z3_optimize_assert(ctx, opt, Z3_mk_or(ctx, 2, cases));
    Z3_ast objective_args[] = { one, x };
    unsigned h = Z3_optimize_maximize(ctx, opt, Z3_mk_add(ctx, 2, objective_args));

    ENSURE(Z3_optimize_check(ctx, opt, 0, nullptr) == Z3_L_TRUE);
    ENSURE(std::string(Z3_ast_to_string(ctx, Z3_optimize_get_lower(ctx, opt, h))) == "1");

    Z3_optimize_dec_ref(ctx, opt);
    Z3_del_context(ctx);
}

// The propagator requires that the registered bit-vector terms x and (ite c y z) are 0.
// When a term has its value from an equal term, a conflict must not lose the condition of the equality.
static void test_propagator_fixed_by_equal_term() {
    Z3_context ctx = Z3_mk_context(nullptr);
    Z3_solver solver = Z3_mk_simple_solver(ctx);
    Z3_solver_inc_ref(ctx, solver);
    auto push = [](void*, Z3_solver_callback) {};
    auto pop = [](void*, Z3_solver_callback, unsigned) {};
    auto fresh = [](void* user, Z3_context) { return user; };
    auto fixed = [](void* user, Z3_solver_callback cb, Z3_ast term, Z3_ast value) {
        Z3_context ctx = static_cast<Z3_context>(user);
        unsigned v = 0;
        ENSURE(Z3_get_numeral_uint(ctx, value, &v));
        if (v != 0)
            Z3_solver_propagate_consequence(ctx, cb, 1, &term, 0, nullptr, nullptr, Z3_mk_false(ctx));
    };
    Z3_solver_propagate_init(ctx, solver, ctx, push, pop, fresh);
    Z3_solver_propagate_fixed(ctx, solver, fixed);
    Z3_sort bv2 = Z3_mk_bv_sort(ctx, 2), b = Z3_mk_bool_sort(ctx);
    auto mk_const = [&](char const* name, Z3_sort s) { return Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, name), s); };
    auto mk_num = [&](unsigned n) { return Z3_mk_unsigned_int(ctx, n, bv2); };
    Z3_ast x = mk_const("x", bv2), y = mk_const("y", bv2), z = mk_const("z", bv2), t = mk_const("t", bv2);
    Z3_ast p = mk_const("p", b), c = mk_const("c", b), not_c = Z3_mk_not(ctx, c);
    Z3_solver_propagate_register(ctx, solver, x);
    Z3_solver_propagate_register(ctx, solver, Z3_mk_ite(ctx, c, y, z));
    Z3_solver_assert(ctx, solver, Z3_mk_implies(ctx, p, Z3_mk_eq(ctx, Z3_mk_bvadd(ctx, x, t), mk_num(0))));
    Z3_solver_assert(ctx, solver, Z3_mk_bvult(ctx, mk_num(0), y));
    ENSURE(Z3_solver_check_assumptions(ctx, solver, 1, &p) == Z3_L_TRUE);
    for (unsigned i = 0; i < 4; ++i) {
        // without p, t can have any value
        Z3_ast t_is_i = Z3_mk_eq(ctx, t, mk_num(i));
        ENSURE(Z3_solver_check_assumptions(ctx, solver, 1, &t_is_i) == Z3_L_TRUE);
    }
    ENSURE(Z3_solver_check_assumptions(ctx, solver, 1, &c) == Z3_L_FALSE);
    ENSURE(Z3_solver_check_assumptions(ctx, solver, 1, &not_c) == Z3_L_TRUE);
    Z3_solver_dec_ref(ctx, solver);
    Z3_del_context(ctx);
}

static Z3_context g_last_error_ctx = nullptr;
static Z3_error_code g_last_error_code = Z3_OK;
static int g_error_handler_calls = 0;

static void custom_test_error_handler(Z3_context c, Z3_error_code e) {
    g_last_error_ctx = c;
    g_last_error_code = e;
    g_error_handler_calls++;
}

static void test_static_features_arith_eq() {
    // Equalities whose numeral is not the second argument were not counted, so a
    // difference-logic setup was selected for problems outside of it.
    {
        Z3_config cfg = Z3_mk_config();
        Z3_context ctx = Z3_mk_context(cfg);
        Z3_del_config(cfg);
        std::string response = Z3_eval_smtlib2_string(ctx,
            "(set-logic QF_UFIDL)\n"
            "(declare-sort U 0)\n"
            "(declare-const u U)\n"
            "(declare-const v U)\n"
            "(declare-const x Int)\n"
            "(declare-const y Int)\n"
            "(assert (= u v))\n"
            "(assert (and (<= x 10) (<= x 11) (<= x 12) (<= x 13) (<= x 14) (<= x 15) (<= x 16) (<= x 17) (<= x 18)\n"
            "             (<= x 19) (<= x 20) (<= x 21) (<= x 22) (<= x 23) (<= x 24) (<= x 25) (<= x 26) (<= x 27)))\n"
            "(assert (or (= x (- y 4294967296)) (= x (- y 8589934592))))\n"
            "(assert (< x y))\n"
            "(check-sat)\n");
        ENSURE(Z3_get_error_code(ctx) == Z3_OK);
        ENSURE(response == "sat\n");
        Z3_del_context(ctx);
    }
    {
        Z3_config cfg = Z3_mk_config();
        Z3_context ctx = Z3_mk_context(cfg);
        Z3_del_config(cfg);
        std::string response = Z3_eval_smtlib2_string(ctx,
            "(set-option :model_validate true)\n"
            "(set-logic ALL)\n"
            "(declare-sort U 0)(declare-const u U)(declare-const v U)(declare-const x Int)(declare-const y Int)\n"
            "(assert (and (= u v) (<= x 10) (<= x 11) (<= x 12) (<= x 13) (<= x 14) (<= x 15) (<= x 16) (<= x 17) (<= x 18) (<= x 19) (<= x 20) (<= x 21) (<= x 22) (<= x 23) (<= x 24) (<= x 25) (<= x 26) (<= x 27) (<= x 28) (or (= x (- y 9223372036854775811)) (= y x))))\n"
            "(check-sat)\n");
        ENSURE(Z3_get_error_code(ctx) == Z3_OK);
        ENSURE(response == "sat\n");
        Z3_del_context(ctx);
    }
    {
        Z3_global_param_set("rewriter.flat", "false");
        Z3_config cfg = Z3_mk_config();
        Z3_context ctx = Z3_mk_context(cfg);
        Z3_del_config(cfg);
        std::string response = Z3_eval_smtlib2_string(ctx,
            "(set-logic QF_NIA)\n"
            "(declare-const M Int)\n"
            "(assert (< M 0))\n"
            "(assert (= 1 (* M (* 3 M))))\n"
            "(check-sat)\n");
        ENSURE(Z3_get_error_code(ctx) == Z3_OK);
        ENSURE(response == "unsat\n");
        Z3_del_context(ctx);
        Z3_global_param_set("rewriter.flat", "true");
    }
    {
        Z3_global_param_set("rewriter.flat", "false");
        Z3_config cfg = Z3_mk_config();
        Z3_context ctx = Z3_mk_context(cfg);
        Z3_del_config(cfg);
        std::string response = Z3_eval_smtlib2_string(ctx,
            "(set-option :model_validate true)\n"
            "(set-logic QF_NIA)\n"
            "(declare-const M Int)\n"
            "(assert (< M 0))\n"
            "(assert (= 12 (* M (* 3 M))))\n"
            "(check-sat)\n");
        ENSURE(Z3_get_error_code(ctx) == Z3_OK);
        ENSURE(response == "sat\n");
        Z3_del_context(ctx);
        Z3_global_param_set("rewriter.flat", "true");
    }
}

static void test_error_handler() {
    Z3_config cfg = Z3_mk_config();
    Z3_context ctx = Z3_mk_context(cfg);
    Z3_del_config(cfg);

    // Test 1: Disabling error handler with nullptr prevents exit(1) and records error code
    Z3_set_error_handler(ctx, nullptr);
    Z3_solver s = Z3_mk_solver(ctx);
    Z3_solver_inc_ref(ctx, s);

    // Provoke an invalid argument error (asserting null formula triggers CHECK_FORMULA)
    Z3_solver_assert(ctx, s, nullptr);
    ENSURE(Z3_get_error_code(ctx) == Z3_INVALID_ARG);

    // Explicit error setting also works with nullptr handler
    Z3_set_error(ctx, Z3_PARSER_ERROR);
    ENSURE(Z3_get_error_code(ctx) == Z3_PARSER_ERROR);

    // Test 2: Custom error handler is invoked with expected arguments
    g_last_error_ctx = nullptr;
    g_last_error_code = Z3_OK;
    g_error_handler_calls = 0;

    Z3_set_error_handler(ctx, custom_test_error_handler);
    Z3_solver_assert(ctx, s, nullptr);
    ENSURE(g_error_handler_calls == 1);
    ENSURE(g_last_error_ctx == ctx);
    ENSURE(g_last_error_code == Z3_INVALID_ARG);
    ENSURE(Z3_get_error_code(ctx) == Z3_INVALID_ARG);

    Z3_solver_dec_ref(ctx, s);
    Z3_del_context(ctx);
}

static void test_apply_result_subgoal_bounds() {
    Z3_config cfg = Z3_mk_config();
    Z3_context ctx = Z3_mk_context(cfg);
    Z3_del_config(cfg);
    Z3_set_error_handler(ctx, nullptr);

    Z3_goal goal = Z3_mk_goal(ctx, false, false, false);
    Z3_goal_inc_ref(ctx, goal);
    Z3_tactic tactic = Z3_mk_tactic(ctx, "skip");
    Z3_tactic_inc_ref(ctx, tactic);
    Z3_apply_result result = Z3_tactic_apply(ctx, tactic, goal);
    Z3_apply_result_inc_ref(ctx, result);
    unsigned size = Z3_apply_result_get_num_subgoals(ctx, result);
    ENSURE(size == 1);
    for (unsigned i : { size, size + 1 }) {
        ENSURE(!Z3_apply_result_get_subgoal(ctx, result, i));
        ENSURE(Z3_get_error_code(ctx) == Z3_IOB);
    }
    Z3_goal subgoal = Z3_apply_result_get_subgoal(ctx, result, 0);
    ENSURE(subgoal);
    ENSURE(Z3_get_error_code(ctx) == Z3_OK);
    Z3_goal_inc_ref(ctx, subgoal);
    ENSURE(Z3_goal_size(ctx, subgoal) == 0);
    Z3_goal_dec_ref(ctx, subgoal);

    Z3_apply_result_dec_ref(ctx, result);
    Z3_tactic_dec_ref(ctx, tactic);
    Z3_goal_dec_ref(ctx, goal);
    Z3_del_context(ctx);
}

static void test_apply_keep_sat_subgoals_command() {
    Z3_context ctx = Z3_mk_context(nullptr);
    Z3_set_error_handler(ctx, nullptr);
    std::string output = Z3_eval_smtlib2_string(ctx,
        "(declare-const x Int)"
        "(assert (or (= x 0) (= x 1)))"
        "(apply (then split-clause solve-eqs))"
        "(apply (then split-clause solve-eqs) :keep_sat_subgoals true)"
        "(apply (then split-clause solve-eqs) :keep_sat_subgoals false)"
        "(check-sat-using (then split-clause solve-eqs))");
    ENSURE(Z3_get_error_code(ctx) == Z3_OK);
    ENSURE(output.find("(error") == std::string::npos);
    unsigned goals = 0;
    for (size_t pos = 0; (pos = output.find("(goal\n", pos)) != std::string::npos; pos += 6)
        ++goals;
    ENSURE(goals == 4);
    ENSURE(output.find("sat\n") != std::string::npos);
    Z3_del_context(ctx);
}

static void test_apply_keep_sat_subgoals_params() {
    Z3_context ctx = Z3_mk_context(nullptr);
    Z3_goal goal = Z3_mk_goal(ctx, true, false, false);
    Z3_goal_inc_ref(ctx, goal);
    Z3_sort ints = Z3_mk_int_sort(ctx);
    Z3_ast x = Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, "x"), ints);
    Z3_ast choices[] = { Z3_mk_eq(ctx, x, Z3_mk_int(ctx, 0, ints)),
                         Z3_mk_eq(ctx, x, Z3_mk_int(ctx, 1, ints)) };
    Z3_goal_assert(ctx, goal, Z3_mk_or(ctx, 2, choices));
    Z3_tactic split = Z3_mk_tactic(ctx, "split-clause");
    Z3_tactic_inc_ref(ctx, split);
    Z3_tactic solve = Z3_mk_tactic(ctx, "solve-eqs");
    Z3_tactic_inc_ref(ctx, solve);
    Z3_tactic tactic = Z3_tactic_and_then(ctx, split, solve);
    Z3_tactic_inc_ref(ctx, tactic);
    Z3_params params = Z3_mk_params(ctx);
    Z3_params_inc_ref(ctx, params);
    Z3_params_set_bool(ctx, params, Z3_mk_string_symbol(ctx, "keep_sat_subgoals"), true);
    for (unsigned i = 0; i < 2; ++i) {
        Z3_apply_result result = Z3_tactic_apply_ex(ctx, tactic, goal, params);
        Z3_apply_result_inc_ref(ctx, result);
        ENSURE(Z3_apply_result_get_num_subgoals(ctx, result) == 2);
        Z3_apply_result_dec_ref(ctx, result);
    }
    Z3_apply_result result = Z3_tactic_apply(ctx, tactic, goal);
    Z3_apply_result_inc_ref(ctx, result);
    ENSURE(Z3_apply_result_get_num_subgoals(ctx, result) == 1);
    Z3_apply_result_dec_ref(ctx, result);
    Z3_params_dec_ref(ctx, params);
    Z3_tactic_dec_ref(ctx, tactic);
    Z3_tactic_dec_ref(ctx, solve);
    Z3_tactic_dec_ref(ctx, split);
    Z3_goal_dec_ref(ctx, goal);
    Z3_del_context(ctx);
}

static void test_query_constructor_bounds() {
    Z3_config cfg = Z3_mk_config();
    Z3_context ctx = Z3_mk_context(cfg);
    Z3_del_config(cfg);
    Z3_set_error_handler(ctx, nullptr);

    Z3_symbol field_names[] = {
        Z3_mk_string_symbol(ctx, "fst"), Z3_mk_string_symbol(ctx, "snd")
    };
    Z3_sort field_sorts[] = { Z3_mk_int_sort(ctx), Z3_mk_int_sort(ctx) };
    unsigned sort_refs[] = { 0, 0 };
    for (unsigned arity : { 0u, 1u, 2u }) {
        Z3_constructor ctor = Z3_mk_constructor(
            ctx, Z3_mk_string_symbol(ctx, "mk"), Z3_mk_string_symbol(ctx, "is_mk"),
            arity, field_names, field_sorts, sort_refs);
        ENSURE(Z3_mk_datatype(ctx, Z3_mk_string_symbol(ctx, "P"), 1, &ctor));
        Z3_func_decl constructor = nullptr, tester = nullptr;
        Z3_func_decl accessors[3] = {};
        Z3_query_constructor(ctx, ctor, arity + 1, &constructor, &tester, accessors);
        ENSURE(Z3_get_error_code(ctx) == Z3_INVALID_ARG);
        ENSURE(!constructor && !tester);
        for (auto accessor : accessors)
            ENSURE(!accessor);

        Z3_query_constructor(ctx, ctor, arity, &constructor, &tester, accessors);
        ENSURE(Z3_get_error_code(ctx) == Z3_OK);
        ENSURE(constructor && tester);
        ENSURE(Z3_get_arity(ctx, constructor) == arity);
        for (unsigned i = 0; i < arity; ++i)
            ENSURE(accessors[i]);
        ENSURE(!accessors[arity]);

        for (unsigned count = 0; count < arity; ++count) {
            Z3_func_decl partial[2] = {};
            Z3_query_constructor(ctx, ctor, count, nullptr, nullptr, partial);
            ENSURE(Z3_get_error_code(ctx) == Z3_OK);
            for (unsigned i = 0; i < count; ++i)
                ENSURE(partial[i] == accessors[i]);
            ENSURE(!partial[count]);
        }
        Z3_del_constructor(ctx, ctor);
    }
    Z3_del_context(ctx);
}

struct proof_callback_state {
    Z3_context context = nullptr;
    std::vector<std::vector<std::string>> inputs;
    std::string report = "client proof report";
    bool null_report = false;
    bool ast_report = false;
    bool unregister = false;
};

static Z3_string test_proof_callback(void* user_context, Z3_context c, Z3_ast pr, Z3_ast_vector assertions) {
    auto& state = *static_cast<proof_callback_state*>(user_context);
    ENSURE(c == state.context);
    Z3_mk_ast_vector(c);
    Z3_mk_true(c);
    ENSURE(Z3_get_ast_kind(c, pr) == Z3_APP_AST);
    std::vector<std::string> inputs;
    for (unsigned i = 0; i < Z3_ast_vector_size(c, assertions); ++i) {
        Z3_ast input = Z3_ast_vector_get(c, assertions, i);
        ENSURE(Z3_get_sort_kind(c, Z3_get_sort(c, input)) == Z3_BOOL_SORT);
        inputs.emplace_back(Z3_ast_to_string(c, input));
    }
    state.inputs.push_back(std::move(inputs));
    if (state.unregister)
        Z3_set_proof_check_callback(c, nullptr, nullptr);
    if (state.null_report)
        return nullptr;
    if (state.ast_report)
        return Z3_ast_to_string(c, pr);
    return state.report.c_str();
}

static void test_command_proof_check_callback() {
    Z3_context ctx = Z3_mk_context_rc(nullptr);
    Z3_set_error_handler(ctx, nullptr);
    proof_callback_state state;
    state.context = ctx;
    Z3_set_proof_check_callback(ctx, &state, test_proof_callback);
    auto eval = [&](char const* commands) {
        std::string result = Z3_eval_smtlib2_string(ctx, commands);
        ENSURE(Z3_get_error_code(ctx) == Z3_OK);
        return result;
    };
    ENSURE(eval("(set-option :produce-proofs true)"
                "(declare-const p Bool)(assert p)(check-sat)"
                "(check-sat-assuming ((not p)))") == "sat\nunsat\nclient proof report\n");
    ENSURE(state.inputs.size() == 1);
    ENSURE(state.inputs.back() == (std::vector<std::string>{"p", "(not p)"}));
    ENSURE(eval("(push)(assert (not p))(check-sat)(pop)(check-sat)") ==
           "unsat\nclient proof report\nsat\n");
    ENSURE(state.inputs.size() == 2);
    ENSURE(state.inputs.back() == (std::vector<std::string>{"p", "(not p)"}));
    ENSURE(eval("(check-sat-using skip)") == "unknown\n");
    ENSURE(state.inputs.size() == 2);
    ENSURE(eval("(assert (not p))(check-sat-using smt)") == "unsat\nclient proof report\n");
    ENSURE(state.inputs.size() == 3);
    ENSURE(eval("(reset-assertions)(assert false)(check-sat)") == "unsat\nclient proof report\n");
    ENSURE(state.inputs.back() == std::vector<std::string>{"false"});
    state.ast_report = true;
    ENSURE(eval("(check-sat)") == "unsat\n(asserted false)\n");
    state.ast_report = false;
    state.report.clear();
    ENSURE(eval("(check-sat)") == "unsat\n");
    state.report = "client proof report";
    ENSURE(eval("(reset)(set-option :produce-proofs true)"
                "(set-option :produce-unsat-cores true)"
                "(declare-const p Bool)(assert (! p :named A))"
                "(assert (! (not p) :named B))(check-sat)") == "unsat\nclient proof report\n");
    ENSURE(state.inputs.back() == (std::vector<std::string>{"(=> A p)", "A", "(=> B (not p))", "B"}));

    proof_callback_state replacement;
    replacement.context = ctx;
    replacement.report = "new report\n";
    Z3_set_proof_check_callback(ctx, &replacement, test_proof_callback);
    ENSURE(eval("(check-sat)") == "unsat\nnew report\n");
    ENSURE(replacement.inputs.size() == 1);
    Z3_set_proof_check_callback(ctx, nullptr, nullptr);
    ENSURE(eval("(check-sat)") == "unsat\n");
    ENSURE(replacement.inputs.size() == 1);
    replacement.unregister = true;
    Z3_set_proof_check_callback(ctx, &replacement, test_proof_callback);
    ENSURE(eval("(check-sat)(check-sat)") == "unsat\nnew report\nunsat\n");
    ENSURE(replacement.inputs.size() == 2);
    replacement.unregister = false;
    replacement.null_report = true;
    Z3_set_proof_check_callback(ctx, &replacement, test_proof_callback);
    std::string error = Z3_eval_smtlib2_string(ctx, "(check-sat)");
    ENSURE(Z3_get_error_code(ctx) == Z3_PARSER_ERROR);
    ENSURE(error.find("proof checking callback returned null") != std::string::npos);
    Z3_del_context(ctx);

    ctx = Z3_mk_context_rc(nullptr);
    Z3_set_error_handler(ctx, nullptr);
    ENSURE(std::string(Z3_eval_smtlib2_string(ctx, "(assert false)(check-sat)")) == "unsat\n");
    state.context = ctx;
    state.inputs.clear();
    Z3_set_proof_check_callback(ctx, &state, test_proof_callback);
    error = Z3_eval_smtlib2_string(ctx, "(check-sat)");
    ENSURE(Z3_get_error_code(ctx) == Z3_PARSER_ERROR);
    ENSURE(error.find("proof checking callback requires") != std::string::npos);
    ENSURE(state.inputs.empty());
    Z3_del_context(ctx);

    cmd_context commands;
    std::ostringstream regular, diagnostic;
    commands.set_regular_stream(regular);
    commands.set_diagnostic_stream(diagnostic);
    commands.set_solver_factory(mk_smt_strategic_solver_factory());
    commands.set_proof_check_callback([](proof* pr, expr_ref_vector const& inputs) {
        ENSURE(pr && inputs.size() == 1 && inputs.m().is_false(inputs[0]));
        return "diagnostic proof report";
    });
    std::istringstream script("(set-option :produce-proofs true)(assert false)(check-sat)");
    ENSURE(parse_smt2_commands(commands, script));
    ENSURE(regular.str() == "unsat\n");
    ENSURE(diagnostic.str() == "diagnostic proof report\n");
}

// The QF_NRA regression for #10505 lives in tst_upolynomial(). Driving it
// through Z3_solver_check is not reproducible: the QF_NRA portfolio is a
// sequence of try_for() tactics guarded by wall-clock timeouts and a probe on
// process-global allocated memory, so the work reaching the factorizer depends
// on machine load and on whatever ran earlier in the same process.

static void test_apply_result_nonempty_subgoal_bounds() {
    Z3_config cfg = Z3_mk_config();
    Z3_context ctx = Z3_mk_context(cfg);
    Z3_del_config(cfg);
    Z3_set_error_handler(ctx, [](Z3_context, Z3_error_code) {});

    Z3_sort int_sort = Z3_mk_int_sort(ctx);
    Z3_ast x = Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, "x"), int_sort);
    Z3_goal g = Z3_mk_goal(ctx, true, false, false);
    Z3_goal_inc_ref(ctx, g);
    Z3_goal_assert(ctx, g, Z3_mk_gt(ctx, x, Z3_mk_int(ctx, 1, int_sort)));
    Z3_tactic t = Z3_mk_tactic(ctx, "skip");
    Z3_tactic_inc_ref(ctx, t);
    Z3_apply_result r = Z3_tactic_apply(ctx, t, g);
    Z3_apply_result_inc_ref(ctx, r);

    unsigned n = Z3_apply_result_get_num_subgoals(ctx, r);
    ENSURE(n == 1);
    ENSURE(Z3_apply_result_get_subgoal(ctx, r, n - 1) != nullptr);
    ENSURE(Z3_get_error_code(ctx) == Z3_OK);
    // the valid indices are 0 .. n-1
    ENSURE(Z3_apply_result_get_subgoal(ctx, r, n) == nullptr);
    ENSURE(Z3_get_error_code(ctx) == Z3_IOB);

    Z3_apply_result_dec_ref(ctx, r);
    Z3_tactic_dec_ref(ctx, t);
    Z3_goal_dec_ref(ctx, g);
    Z3_del_context(ctx);
}

static void test_query_constructor_num_fields() {
    Z3_config cfg = Z3_mk_config();
    Z3_context ctx = Z3_mk_context(cfg);
    Z3_del_config(cfg);
    Z3_set_error_handler(ctx, [](Z3_context, Z3_error_code) {});

    // (declare-datatype P ((mk (fst Int))))
    Z3_symbol field_names[1] = { Z3_mk_string_symbol(ctx, "fst") };
    Z3_sort field_sorts[1] = { Z3_mk_int_sort(ctx) };
    unsigned sort_refs[1] = { 0 };
    Z3_constructor con = Z3_mk_constructor(ctx, Z3_mk_string_symbol(ctx, "mk"), Z3_mk_string_symbol(ctx, "is_mk"),
                                           1, field_names, field_sorts, sort_refs);
    Z3_mk_datatype(ctx, Z3_mk_string_symbol(ctx, "P"), 1, &con);

    Z3_func_decl cd = nullptr, tester = nullptr;
    Z3_func_decl accs[3] = { nullptr, nullptr, nullptr };
    Z3_query_constructor(ctx, con, 1, &cd, &tester, accs);
    ENSURE(Z3_get_error_code(ctx) == Z3_OK);
    ENSURE(accs[0] != nullptr);

    // asking for more accessors than the constructor has must not read past them
    Z3_func_decl more[3] = { nullptr, nullptr, nullptr };
    Z3_query_constructor(ctx, con, 3, &cd, &tester, more);
    ENSURE(Z3_get_error_code(ctx) == Z3_INVALID_ARG);
    ENSURE(more[0] == nullptr && more[1] == nullptr && more[2] == nullptr);

    Z3_del_constructor(ctx, con);
    Z3_del_context(ctx);
}

// A zero value for these "every N" parameters used to crash with a modulo
// by zero: smt.qi.profile_freq, smt.arith.branch_cut_ratio (old arithmetic
// solver) and smt.arith.nl.horner_frequency.
static void test_zero_frequency_params() {
    char const* specs[] = {
        "(set-option :smt.qi.profile true)\n"
        "(set-option :smt.qi.profile_freq 0)\n"
        "(set-option :timeout 2000)\n"
        "(declare-fun f (Int) Int)\n"
        "(declare-const a Int)\n"
        "(assert (forall ((x Int)) (! (> (f x) x) :pattern ((f x)))))\n"
        "(assert (> (f a) (f (+ a 1))))\n"
        "(assert (> (f (f a)) 0))\n"
        "(check-sat)\n",

        "(set-option :smt.arith.solver 2)\n"
        "(set-option :smt.arith.branch_cut_ratio 0)\n"
        "(set-option :timeout 2000)\n"
        "(declare-fun f (Int) Int)\n"
        "(declare-const x Int)\n"
        "(declare-const y Int)\n"
        "(declare-const z Int)\n"
        "(assert (= (f x) (+ (* 13 x) (* 17 y) (* 19 z))))\n"
        "(assert (= (f x) 1001))\n"
        "(assert (and (>= x 0) (>= y 0) (>= z 0) (<= x 100) (<= y 100) (<= z 100)))\n"
        "(assert (> (* 2 x) (+ y 5)))\n"
        "(assert (< (* 3 z) (+ x 7)))\n"
        "(check-sat)\n",

        "(set-option :smt.arith.nl.horner_frequency 0)\n"
        "(set-option :timeout 2000)\n"
        "(declare-const x Int)\n"
        "(declare-const y Int)\n"
        "(declare-const z Int)\n"
        "(assert (= (* x y z) 1000003))\n"
        "(assert (> x 1))\n"
        "(assert (> y 1))\n"
        "(assert (> z 1))\n"
        "(check-sat)\n",
    };
    for (char const* spec : specs) {
        Z3_config cfg = Z3_mk_config();
        Z3_context ctx = Z3_mk_context(cfg);
        Z3_del_config(cfg);
        std::string response = Z3_eval_smtlib2_string(ctx, spec);
        bool ok = response.find("error") == std::string::npos &&
                  (response.find("sat\n") != std::string::npos || response.find("unknown\n") != std::string::npos);
        if (!ok)
            std::cout << spec << response << "\n";
        ENSURE(ok);
        Z3_del_context(ctx);
    }
}

static void test_bv_bounds2_propagate_eq() {
    Z3_config cfg = Z3_mk_config();
    Z3_context ctx = Z3_mk_context(cfg);
    Z3_del_config(cfg);
    std::string response = Z3_eval_smtlib2_string(ctx,
        "(check-sat-using (using-params propagate-bv-bounds2 :propagate_eq true))\n");
    ENSURE(response == "sat\n");
    Z3_del_context(ctx);
}

static void test_eq2bv_recursive_definitions() {
    for (char const* value : {"0", "1", "2147483647", "2147483648", "4294967295"}) {
        for (bool equality : {false, true}) {
            for (bool optimize : {false, true}) {
                for (bool contradictory : {false, true}) {
                    std::ostringstream input;
                    input <<
                        "(declare-const x Int)\n"
                        "(declare-const chip Int)\n"
                        "(define-fun-rec read_x ((n Int)) Int\n"
                        "  (ite (= n 0) x (read_x (- n 1))))\n";
                    if (equality)
                        input << "(assert (= x " << value << "))\n";
                    else
                        input << "(assert (<= " << value << " x))\n"
                              << "(assert (<= x " << value << "))\n";
                    input << "(assert (or (= chip 0) (= chip 1)))\n"
                          << "(assert (= (read_x 0) (+ " << value << " "
                          << (contradictory ? 1 : 0) << ")))\n";
                    if (optimize)
                        input << "(minimize (ite (= chip 0) 0 1))\n(check-sat)\n";
                    else
                        input << "(check-sat-using (then eq2bv smt))\n";
                    Z3_config cfg = Z3_mk_config();
                    Z3_context ctx = Z3_mk_context(cfg);
                    Z3_del_config(cfg);
                    std::string response = Z3_eval_smtlib2_string(ctx, input.str().c_str());
                    ENSURE(Z3_get_error_code(ctx) == Z3_OK);
                    ENSURE(response == (contradictory ? "unsat\n" : "sat\n"));
                    Z3_del_context(ctx);
                }
            }
        }
    }
}

// eq2bv replaces color by a bit-vector. The solver sees the integer color again when an initial value or a preferred
// formula mentions it. The value of color in the model must still come from the bit-vector.
static void test_eq2bv_hints() {
    for (char const* command : {
            "(set-initial-value color 1)",
            "(set-initial-value copy 1)",
            "(set-initial-value price 5)",
            "(set-initial-value (= color 1) true)",
            "(prefer (= color 1))",
            "(prefer (distinct color 1))"}) {
        std::ostringstream input;
        input <<
            "(declare-const color Int)\n"
            "(declare-const copy Int)\n"
            "(declare-const price Int)\n"
            "(declare-const cost Int)\n"
            "(assert (>= color 0))\n"
            "(assert (= copy color))\n"
            "(assert (= price (ite (= color 1) 5 3)))\n"
            "(assert (>= cost 0))\n"
            "(minimize cost)\n"
            "(assert-soft (distinct color 1))\n"
            << command <<
            "(check-sat)\n"
            "(eval (and (distinct color 1) (= copy color) (= price 3)))\n"
            "(assert (distinct color 0))\n"
            "(check-sat)\n"
            "(eval (and (distinct color 0 1) (= copy color) (= price 3)))\n";
        Z3_config cfg = Z3_mk_config();
        Z3_context ctx = Z3_mk_context(cfg);
        Z3_del_config(cfg);
        std::string response = Z3_eval_smtlib2_string(ctx, input.str().c_str());
        ENSURE(Z3_get_error_code(ctx) == Z3_OK);
        ENSURE(response == "sat\ntrue\nsat\ntrue\n");
        Z3_del_context(ctx);
    }
}

static void test_dt2bv_under_qf_dt() {
    // dt2bv turns the enumeration sort into bit-vectors. The SMT core then needs
    // a bit-vector theory although the declared logic is QF_DT.
    for (char const* check : {"(check-sat-using (then dt2bv smt))\n",
                              "(check-sat-using (then dt2bv simplify smt))\n",
                              "(check-sat)\n"}) {
        std::string input =
            "(set-logic QF_DT)\n"
            "(declare-datatypes ((C 0)) (((r) (g) (b))))\n"
            "(declare-fun c1 () C)\n"
            "(declare-fun c2 () C)\n"
            "(declare-fun c3 () C)\n"
            "(declare-fun c4 () C)\n"
            "(assert (distinct c1 c2 c3 c4))\n";
        input += check;
        Z3_config cfg = Z3_mk_config();
        Z3_context ctx = Z3_mk_context(cfg);
        Z3_del_config(cfg);
        std::string response = Z3_eval_smtlib2_string(ctx, input.c_str());
        ENSURE(Z3_get_error_code(ctx) == Z3_OK);
        ENSURE(response == "unsat\n");
        Z3_del_context(ctx);
    }
}

static void test_nary_probe() {
    // (+ a b c) and (* a b c) in user-written probes must combine each argument once.
    Z3_context ctx = Z3_mk_context(nullptr);
    Z3_set_error_handler(ctx, nullptr);
    auto holds = [&](char const* probe) {
        std::string cmd = std::string("(check-sat-using (if ") + probe + " smt fail))";
        std::string result = Z3_eval_smtlib2_string(ctx, cmd.c_str());
        return Z3_get_error_code(ctx) == Z3_OK && result == "sat\n";
    };
    ENSURE(holds("(= (+ 2 3) 5)"));
    ENSURE(holds("(= (* 2 3) 6)"));
    ENSURE(holds("(= (+ 2 3 4) 9)"));
    ENSURE(holds("(= (* 2 3 4) 24)"));
    ENSURE(holds("(= (+ 7) 7)"));
    Z3_del_context(ctx);
}

static void test_char_and_u32string_range() {
    Z3_config cfg = Z3_mk_config();
    Z3_context ctx = Z3_mk_context(cfg);
    Z3_del_config(cfg);
    Z3_set_error_handler(ctx, [](Z3_context, Z3_error_code) {});

    // Max valid Unicode code point in Z3 is 0x2FFFF.
    Z3_ast ok_ch = Z3_mk_char(ctx, 0x2FFFF);
    ENSURE(ok_ch != nullptr);
    ENSURE(Z3_get_error_code(ctx) == Z3_OK);

    Z3_ast bad_ch = Z3_mk_char(ctx, 0x30000);
    ENSURE(bad_ch == nullptr);
    ENSURE(Z3_get_error_code(ctx) == Z3_INVALID_ARG);

    unsigned ok_chars[2] = { 0x41, 0x2FFFF };
    Z3_ast ok_str = Z3_mk_u32string(ctx, 2, ok_chars);
    ENSURE(ok_str != nullptr);
    ENSURE(Z3_get_error_code(ctx) == Z3_OK);

    unsigned bad_chars[2] = { 0x41, 0x30000 };
    Z3_ast bad_str = Z3_mk_u32string(ctx, 2, bad_chars);
    ENSURE(bad_str == nullptr);
    ENSURE(Z3_get_error_code(ctx) == Z3_INVALID_ARG);

    Z3_ast empty_str = Z3_mk_u32string(ctx, 0, nullptr);
    ENSURE(empty_str != nullptr);
    ENSURE(Z3_get_error_code(ctx) == Z3_OK);

    Z3_ast null_str = Z3_mk_u32string(ctx, 1, nullptr);
    ENSURE(null_str == nullptr);
    ENSURE(Z3_get_error_code(ctx) == Z3_INVALID_ARG);

    Z3_del_context(ctx);
}

// Unsigned arguments that are stored as int parameters are rejected when they exceed INT_MAX.
static void test_int_param_range() {
    Z3_config cfg = Z3_mk_config();
    Z3_context ctx = Z3_mk_context(cfg);
    Z3_del_config(cfg);
    Z3_set_error_handler(ctx, [](Z3_context, Z3_error_code) {});
    unsigned const big = 2147483648u;
    Z3_sort bv8 = Z3_mk_bv_sort(ctx, 8);
    Z3_ast x = Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, "x"), bv8);
    Z3_ast b = Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, "b"), Z3_mk_bool_sort(ctx));
    Z3_ast t = Z3_mk_fpa_zero(ctx, Z3_mk_fpa_sort_single(ctx), false);
    Z3_ast rm = Z3_mk_fpa_rne(ctx);
    Z3_ast re = Z3_mk_re_full(ctx, Z3_mk_re_sort(ctx, Z3_mk_string_sort(ctx)));
    auto expect_invalid = [&](void const* r) {
        ENSURE(r == nullptr);
        ENSURE(Z3_get_error_code(ctx) == Z3_INVALID_ARG);
    };
    expect_invalid(Z3_mk_bv_sort(ctx, big));
    expect_invalid(Z3_mk_extract(ctx, big, 0, x));
    expect_invalid(Z3_mk_extract(ctx, 7, big, x));
    expect_invalid(Z3_mk_rotate_left(ctx, 4294967295u, x));
    expect_invalid(Z3_mk_zero_ext(ctx, big, x));
    expect_invalid(Z3_mk_int2bv(ctx, big, Z3_mk_int(ctx, 1, Z3_mk_int_sort(ctx))));
    expect_invalid(Z3_mk_atmost(ctx, 1, &b, big));
    expect_invalid(Z3_mk_atleast(ctx, 1, &b, big));
    expect_invalid(Z3_mk_divides(ctx, Z3_mk_unsigned_int(ctx, big, Z3_mk_int_sort(ctx)), Z3_mk_int(ctx, 1, Z3_mk_int_sort(ctx))));
    expect_invalid(Z3_mk_partial_order(ctx, bv8, big));
    expect_invalid(Z3_mk_fpa_sort(ctx, 8, big));
    expect_invalid(Z3_mk_fpa_to_ubv(ctx, rm, t, big));
    expect_invalid(Z3_mk_re_power(ctx, re, big));
    ENSURE(Z3_mk_rotate_left(ctx, 2147483647u, x) != nullptr);
    ENSURE(Z3_get_error_code(ctx) == Z3_OK);
    Z3_del_context(ctx);
}

static void test_ignore_binder_names() {
    for (char const* value : { "default", "false", "true" }) {
        Z3_config cfg = Z3_mk_config();
        if (strcmp(value, "default") != 0)
            Z3_set_param_value(cfg, "ignore_binder_names", value);
        Z3_context ctx = Z3_mk_context(cfg);
        Z3_del_config(cfg);
        Z3_solver solver = Z3_mk_solver(ctx);
        Z3_solver_inc_ref(ctx, solver);
        Z3_solver_from_string(ctx, solver,
            "(declare-const p Bool)"
            "(declare-fun P (Int Real) Bool)"
            "(assert p)"
            "(assert (=> p (exists ((a (Array Int Real))) (forall ((n Int)) (P n (select a n))))))"
            "(assert (not (exists ((b (Array Int Real))) (forall ((m Int)) (P m (select b m))))))");
        Z3_ast_vector assertions = Z3_solver_get_assertions(ctx, solver);
        Z3_ast_vector_inc_ref(ctx, assertions);
        Z3_ast implication = Z3_ast_vector_get(ctx, assertions, 1);
        Z3_ast negation = Z3_ast_vector_get(ctx, assertions, 2);
        Z3_ast q1 = Z3_get_app_arg(ctx, Z3_to_app(ctx, implication), 1);
        Z3_ast q2 = Z3_get_app_arg(ctx, Z3_to_app(ctx, negation), 0);
        bool enabled = strcmp(value, "true") == 0;
        ENSURE(Z3_is_eq_ast(ctx, q1, q2) == enabled);
        if (enabled) {
            Z3_params params = Z3_mk_params(ctx);
            Z3_params_inc_ref(ctx, params);
            Z3_params_set_uint(ctx, params, Z3_mk_string_symbol(ctx, "rlimit"), 1000);
            Z3_solver_set_params(ctx, solver, params);
            ENSURE(Z3_solver_check(ctx, solver) == Z3_L_FALSE);
            Z3_params_dec_ref(ctx, params);
        }
        Z3_ast_vector_dec_ref(ctx, assertions);
        Z3_solver_dec_ref(ctx, solver);
        Z3_del_context(ctx);
    }
}

static void test_intblast_final_check_term_lifetime() {
    Z3_context ctx = Z3_mk_context_rc(nullptr);
    Z3_tactic smt = Z3_mk_tactic(ctx, "smt");
    Z3_tactic_inc_ref(ctx, smt);
    Z3_params p = Z3_mk_params(ctx);
    Z3_params_inc_ref(ctx, p);
    Z3_params_set_uint(ctx, p, Z3_mk_string_symbol(ctx, "bv.solver"), 2);
    Z3_tactic configured = Z3_tactic_using_params(ctx, smt, p);
    Z3_tactic_inc_ref(ctx, configured);
    Z3_solver solver = Z3_mk_solver_from_tactic(ctx, configured);
    Z3_solver_inc_ref(ctx, solver);
    Z3_solver_from_string(ctx, solver,
        "(declare-fun f32.to_real ((_ BitVec 32)) Real)"
        "(declare-fun pia_0 () (Array (_ BitVec 68) (_ BitVec 32)))"
        "(declare-fun pia_4 () (_ BitVec 32))"
        "(assert (= (ite true (bvneg (select pia_0 #x00000000000000000)) #x7fffffff) #x00000000))"
        "(assert (=> (= pia_4 #x7f800000) (and true true (bvslt pia_4 #x00000000)"
        " (= (= (ite (bvuge pia_4 #x80000000) (bvneg (bvand pia_4 #x7fffffff))"
        " (bvand pia_4 #x7fffffff)) #x00000000) (= (f32.to_real pia_4) 0.0)))))");
    ENSURE(Z3_get_error_code(ctx) == Z3_OK);
    ENSURE(Z3_solver_check(ctx, solver) == Z3_L_TRUE);
    Z3_solver_dec_ref(ctx, solver);
    Z3_tactic_dec_ref(ctx, configured);
    Z3_params_dec_ref(ctx, p);
    Z3_tactic_dec_ref(ctx, smt);
    Z3_del_context(ctx);
}

// Regression for #11957: repeated (then simplify solve-eqs (using-params smt :bv.solver 2))
// checks on one reference-counted context used to corrupt reference counts of terms created
// by the intblast final check and crash in theory_lra's internalize state destructor.
static void test_intblast_repeated_tactic_checks() {
    char const* spec =
        "(declare-fun a0 () (_ BitVec 256))"
        "(declare-fun b1 () (_ BitVec 160))"
        "(declare-fun b2 () (_ BitVec 160))"
        "(declare-fun s1 () (_ BitVec 160))"
        "(declare-fun s2 () (_ BitVec 160))"
        "(declare-fun op () (_ BitVec 160))"
        "(declare-fun avs () (_ BitVec 160))"
        "(declare-fun salt () (_ BitVec 256))"
        "(declare-fun i2 () Int)"
        "(declare-fun h ((_ BitVec 256) (_ BitVec 160) (_ BitVec 160) (_ BitVec 256) Int) (_ BitVec 256))"
        "(declare-fun inv0 ((_ BitVec 256)) (_ BitVec 256))"
        "(declare-fun inv1 ((_ BitVec 256)) (_ BitVec 160))"
        "(declare-fun inv2 ((_ BitVec 256)) (_ BitVec 160))"
        "(declare-fun inv3 ((_ BitVec 256)) (_ BitVec 256))"
        "(assert (or (= b1 #x0000000000000000000000000000000000000000)"
        " (and (bvugt b1 #x0000000000000000000000000000000000000011)"
        " (not (= b1 #x0000000000000000000000000000000000000100)))))"
        "(assert (or (= b2 #x0000000000000000000000000000000000000000)"
        " (and (bvugt b2 #x0000000000000000000000000000000000000011)"
        " (not (= b2 #x0000000000000000000000000000000000000100)))))"
        "(assert (not (= s1 #x0000000000000000000000000000000000000000)))"
        "(assert (not (= s2 b2)))"
        "(assert (= avs s2))"
        "(assert (<= i2 115792089237316195423570985008687907853269984665640564039457584007913129639935))"
        "(assert (= (inv0 (h a0 op avs salt i2)) a0))"
        "(assert (= (inv1 (h a0 op avs salt i2)) op))"
        "(assert (= (inv2 (h a0 op avs salt i2)) avs))"
        "(assert (= (inv3 (h a0 op avs salt i2)) salt))";

    Z3_context ctx = Z3_mk_context_rc(nullptr);
    Z3_params p = Z3_mk_params(ctx);
    Z3_params_inc_ref(ctx, p);
    Z3_params_set_uint(ctx, p, Z3_mk_string_symbol(ctx, "smt.bv.solver"), 2);
    for (unsigned i = 0; i < 5; ++i) {
        Z3_tactic simp = Z3_mk_tactic(ctx, "simplify");
        Z3_tactic_inc_ref(ctx, simp);
        Z3_tactic solve_eqs = Z3_mk_tactic(ctx, "solve-eqs");
        Z3_tactic_inc_ref(ctx, solve_eqs);
        Z3_tactic smt = Z3_mk_tactic(ctx, "smt");
        Z3_tactic_inc_ref(ctx, smt);
        Z3_tactic configured = Z3_tactic_using_params(ctx, smt, p);
        Z3_tactic_inc_ref(ctx, configured);
        Z3_tactic t1 = Z3_tactic_and_then(ctx, solve_eqs, configured);
        Z3_tactic_inc_ref(ctx, t1);
        Z3_tactic t = Z3_tactic_and_then(ctx, simp, t1);
        Z3_tactic_inc_ref(ctx, t);
        Z3_solver solver = Z3_mk_solver_from_tactic(ctx, t);
        Z3_solver_inc_ref(ctx, solver);
        Z3_solver_from_string(ctx, solver, spec);
        ENSURE(Z3_get_error_code(ctx) == Z3_OK);
        ENSURE(Z3_solver_check(ctx, solver) == Z3_L_TRUE);
        Z3_solver_dec_ref(ctx, solver);
        Z3_tactic_dec_ref(ctx, t);
        Z3_tactic_dec_ref(ctx, t1);
        Z3_tactic_dec_ref(ctx, configured);
        Z3_tactic_dec_ref(ctx, smt);
        Z3_tactic_dec_ref(ctx, solve_eqs);
        Z3_tactic_dec_ref(ctx, simp);
    }
    Z3_params_dec_ref(ctx, p);
    Z3_del_context(ctx);
}

// The result of euf-completion must be equivalent to the asserted formulas.
// It has to retain the equalities it uses to simplify formulas: a formula must not be
// simplified away by a merge that it justifies itself, such as (or (not p) false) after (assert p),
// nor by a merge that no formula of the result justifies.
static void test_euf_completion_preserves_equivalence() {
    struct { char const* spec; char const* expected; } cases[] = {
        // the rewritten formula (not p) is merged with true.
        { "(set-simplifier euf-completion)"
          "(declare-const p Bool)"
          "(assert p)"
          "(assert (or (not p) false))"
          "(check-sat)", "unsat\n" },
        { "(set-option :model_validate true)"
          "(set-simplifier euf-completion)"
          "(declare-const p Bool)"
          "(assert (or p false))"
          "(check-sat)", "sat\n" },
        { "(set-simplifier euf-completion)"
          "(declare-fun x () String)"
          "(declare-fun y () String)"
          "(assert (str.in_re x (re.diff (re.* (str.to_re \"A\")) re.none)))"
          "(assert (or (not (str.in_re x (re.* (str.to_re \"A\"))))"
          " (str.in_re y (re.diff (re.* (str.to_re \"B\")) re.all))))"
          "(check-sat)", "unsat\n" },
        // arguments of formulas that are already true in later rounds have to be canonized.
        { "(set-simplifier euf-completion)"
          "(declare-fun u () String)"
          "(declare-fun x () String)"
          "(assert (= \"\" (str.++ u u)))"
          "(assert (= (str.++ \"{\" u) (str.++ x \"\")))"
          "(assert (str.in_re (str.++ x (str.++ x \"\")) (re.++ (re.* re.allchar) (re.++ (str.to_re \"3c\") (re.* re.allchar)))))"
          "(check-sat)", "unsat\n" },
        // the arithmetic plugin derives 2z = 2y from the two equations.
        { "(set-option :model_validate true)"
          "(set-simplifier euf-completion)"
          "(declare-const x Int)"
          "(declare-const y Int)"
          "(declare-const z Int)"
          "(assert (= (+ x (* 2 y)) 10))"
          "(assert (= (+ x (* 2 z)) 10))"
          "(assert (distinct y z))"
          "(check-sat)", "unsat\n" },
        // an equation between constants.
        { "(set-option :model_validate true)"
          "(set-simplifier euf-completion)"
          "(declare-const a Int)"
          "(declare-const b Int)"
          "(assert (= a b))"
          "(assert (> a 0))"
          "(check-sat)", "sat\n" },
        // the head of a conditional rule.
        { "(set-option :model_validate true)"
          "(set-simplifier euf-completion)"
          "(declare-const a Int)"
          "(declare-const b Int)"
          "(declare-fun p (Int) Bool)"
          "(assert (p a))"
          "(assert (=> (p a) (= a b)))"
          "(assert (> a 5))"
          "(check-sat)", "sat\n" },
        // an instance of a quantifier.
        { "(set-option :model_validate true)"
          "(set-simplifier euf-completion)"
          "(declare-sort U)"
          "(declare-const a U)"
          "(declare-const b U)"
          "(declare-fun p (U) Bool)"
          "(assert (p a))"
          "(assert (forall ((x U)) (! (=> (p x) (= x b)) :pattern ((p x)))))"
          "(check-sat)", "sat\n" },
        // a clause with an equality is a conditional rule: a = b follows only when q is false.
        { "(set-option :model_validate true)"
          "(set-simplifier euf-completion)"
          "(declare-sort U)"
          "(declare-const a U)"
          "(declare-const b U)"
          "(declare-const q Bool)"
          "(assert q)"
          "(assert (or q (= a b)))"
          "(assert (distinct a b))"
          "(check-sat)", "sat\n" },
    };
    for (auto const& c : cases) {
        Z3_context ctx = Z3_mk_context(nullptr);
        Z3_set_error_handler(ctx, nullptr);
        std::string response = Z3_eval_smtlib2_string(ctx, c.spec);
        ENSURE(Z3_get_error_code(ctx) == Z3_OK);
        ENSURE(response == c.expected);
        Z3_del_context(ctx);
    }
}

// With the option euf, this solver uses euf::solver, which has no node for p.
static void test_initial_value_of_unused_constant() {
    Z3_config cfg = Z3_mk_config();
    Z3_context ctx = Z3_mk_context(cfg);
    Z3_del_config(cfg);
    Z3_solver s = Z3_mk_solver_for_logic(ctx, Z3_mk_string_symbol(ctx, "QF_FD"));
    Z3_solver_inc_ref(ctx, s);
    Z3_params params = Z3_mk_params(ctx);
    Z3_params_inc_ref(ctx, params);
    Z3_params_set_bool(ctx, params, Z3_mk_string_symbol(ctx, "sat.euf"), true);
    Z3_solver_set_params(ctx, s, params);
    Z3_params_dec_ref(ctx, params);
    Z3_ast p = Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, "p"), Z3_mk_bool_sort(ctx));
    Z3_solver_set_initial_value(ctx, s, p, Z3_mk_true(ctx));
    ENSURE(Z3_get_error_code(ctx) == Z3_OK);
    ENSURE(Z3_solver_check(ctx, s) == Z3_L_TRUE);
    Z3_solver_dec_ref(ctx, s);
    Z3_del_context(ctx);
}

// Issue #12003: the objectives and values of the last optimization must not
// survive a pop.
static void test_get_objectives_after_pop() {
    auto mk_ctx = []() {
        Z3_config cfg = Z3_mk_config();
        Z3_context ctx = Z3_mk_context(cfg);
        Z3_del_config(cfg);
        Z3_set_error_handler(ctx, nullptr);
        return ctx;
    };

    // A check-sat after the pop reports the objectives that are left.
    struct { char const* spec; char const* expected; } cases[] = {
        // all objectives popped, then a check without objectives: no objectives, no error
        { "(declare-const x Int)(push 1)(maximize x)(assert (<= x 3))(check-sat)(pop 1)(check-sat)(get-objectives)",
          "sat\nsat\n(objectives\n)\n" },
        // an objective outside the scope survives and is optimized again
        { "(declare-const x Int)(maximize x)(assert (<= x 5))(push 1)(assert (<= x 3))(check-sat)(get-objectives)"
          "(pop 1)(check-sat)(get-objectives)",
          "sat\n(objectives\n (x 3)\n)\nsat\n(objectives\n (x 5)\n)\n" },
        // soft constraints added to an outer group inside the scope are retracted
        { "(declare-const a Bool)(declare-const b Bool)(assert (not a))(assert (not b))(assert-soft a :id g :weight 2)"
          "(push 1)(assert-soft b :id g :weight 3)(check-sat)(get-objectives)(pop 1)(check-sat)(get-objectives)",
          "sat\n(objectives\n (g 5)\n)\nsat\n(objectives\n (g 2)\n)\n" },
    };
    for (auto const& c : cases) {
        Z3_context ctx = mk_ctx();
        std::string response = Z3_eval_smtlib2_string(ctx, c.spec);
        ENSURE(Z3_get_error_code(ctx) == Z3_OK);
        if (response != c.expected)
            std::cout << c.spec << "\n" << response << "\n";
        ENSURE(response == c.expected);
        Z3_del_context(ctx);
    }

    // Without a new check-sat, get-objectives does not report values after
    // the pop, the same way get-model has no model then.
    struct { char const* spec; char const* expected; } stale_cases[] = {
        // an objective outside the scope
        { "(declare-const x Int)(maximize x)(assert (<= x 5))(check-sat)(get-objectives)(push 1)(pop 1)",
          "sat\n(objectives\n (x 5)\n)\n" },
        // soft constraints outside the scope
        { "(declare-const a Bool)(assert (not a))(assert-soft a :id g :weight 2)(check-sat)(get-objectives)(push 1)(pop 1)",
          "sat\n(objectives\n (g 2)\n)\n" },
        // the popped objective is replaced by another one
        { "(declare-const x Int)(push 1)(maximize x)(assert (<= x 5))(check-sat)(get-objectives)(pop 1)"
          "(maximize x)(assert (<= x 5))",
          "sat\n(objectives\n (x 5)\n)\n" },
    };
    for (auto const& c : stale_cases) {
        Z3_context ctx = mk_ctx();
        std::string response = Z3_eval_smtlib2_string(ctx, c.spec);
        ENSURE(Z3_get_error_code(ctx) == Z3_OK);
        ENSURE(response == c.expected);
        response = Z3_eval_smtlib2_string(ctx, "(get-objectives)");
        if (response.find("check-sat has not been called with latest objectives") == std::string::npos)
            std::cout << c.spec << "\n" << response << "\n";
        ENSURE(response.find("check-sat has not been called with latest objectives") != std::string::npos);
        response = Z3_eval_smtlib2_string(ctx, "(check-sat)(get-objectives)");
        ENSURE(Z3_get_error_code(ctx) == Z3_OK);
        ENSURE(response == c.expected);
        Z3_del_context(ctx);
    }

    // The bounds of an objective are not available after a pop either.
    Z3_context ctx = mk_ctx();
    Z3_optimize opt = Z3_mk_optimize(ctx);
    Z3_optimize_inc_ref(ctx, opt);
    Z3_sort int_sort = Z3_mk_int_sort(ctx);
    Z3_ast x = Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, "x"), int_sort);
    Z3_optimize_assert(ctx, opt, Z3_mk_le(ctx, x, Z3_mk_int(ctx, 5, int_sort)));
    unsigned h = Z3_optimize_maximize(ctx, opt, x);
    auto lower_is_5 = [&]() {
        Z3_ast lower = Z3_optimize_get_lower(ctx, opt, h);
        return Z3_get_error_code(ctx) == Z3_OK && lower && std::string(Z3_ast_to_string(ctx, lower)) == "5";
    };
    ENSURE(Z3_optimize_check(ctx, opt, 0, nullptr) == Z3_L_TRUE);
    ENSURE(lower_is_5());
    Z3_optimize_push(ctx, opt);
    Z3_optimize_pop(ctx, opt);
    ENSURE(!lower_is_5());
    ENSURE(Z3_get_error_code(ctx) != Z3_OK);
    ENSURE(Z3_optimize_check(ctx, opt, 0, nullptr) == Z3_L_TRUE);
    ENSURE(lower_is_5());
    Z3_optimize_dec_ref(ctx, opt);
    Z3_del_context(ctx);
}

// The bound for n turns (> n 5) into false, and this simplifies the sum of the objective.
static void test_optimize_min_of_sums() {
    Z3_config cfg = Z3_mk_config();
    Z3_context ctx = Z3_mk_context(cfg);
    Z3_del_config(cfg);
    std::string response = Z3_eval_smtlib2_string(ctx,
        "(declare-const cost Int)\n"
        "(declare-const n Int)\n"
        "(declare-const p Bool)\n"
        "(declare-const q Bool)\n"
        "(assert (<= 0 n 1))\n"
        "(assert (or (> n 5) (not q)))\n"
        "(assert (>= cost (+ (ite p 1 0) (ite q 1 0) (ite (not q) 1 0))))\n"
        "(minimize cost)\n"
        "(check-sat)\n"
        "(eval cost)\n");
    ENSURE(Z3_get_error_code(ctx) == Z3_OK);
    ENSURE(response == "sat\n1\n");
    Z3_del_context(ctx);
}

// Issue #12024: smt.string_solver=z3str3 was accepted although theory_str has been removed, and
// other invalid values were reported but stored anyway. smt::setup rejected the value only when
// the solver was configured at the first push, after it had marked the context as configured and
// registered other theories. The push failed, so the command context had a scope that the solver
// did not have, and later checks ran without a sequence theory: sat on unsatisfiable string
// constraints, or a crash on assertions that outlived the declarations of their scope.
static void test_invalid_string_solver() {
    // The parameters are global (module) parameters: do not leak them to other tests.
    struct restore_params {
        ~restore_params() {
            Z3_global_param_set("smt.string_solver", "nseq");
            Z3_global_param_set("smt.phase_selection", "3");
        }
    };
    auto string_solver = []() {
        Z3_string value = nullptr;
        return Z3_global_param_get("smt.string_solver", &value) && value ? std::string(value) : std::string();
    };
    auto last_line = [](std::string const& response) {
        size_t start = response.size() < 2 ? std::string::npos : response.rfind('\n', response.size() - 2);
        return start == std::string::npos ? response : response.substr(start + 1);
    };
    auto contains = [](std::string const& s, char const* t) { return s.find(t) != std::string::npos; };
    auto eval = [](std::string const& spec, bool& error) {
        Z3_context ctx = Z3_mk_context(nullptr);
        Z3_set_error_handler(ctx, nullptr);
        std::string response = Z3_eval_smtlib2_string(ctx, spec.c_str());
        error = Z3_get_error_code(ctx) != Z3_OK;
        Z3_del_context(ctx);
        return response;
    };
    // unsat: s is the empty string
    std::string const decls = "(declare-const r RegLan)(declare-const s String)";
    std::string const fmls = "(assert (= r (str.to_re \"\")))(assert (str.in_re s r))(assert (>= (str.len s) 1))";
    auto option = [](char const* value) { return std::string("(set-option :smt.string_solver ") + value + ")"; };
    bool error = false;
    { restore_params _defaults; }

    // An invalid value is rejected by the set-option with the list of legal values. It is not
    // stored: the solver that was selected before is used.
    for (char const* value : { "z3str3", "char", "foo" }) {
        for (char const* check : { "(push 1)(pop 1)(check-sat)", "(check-sat)", "(check-sat)(check-sat)" }) {
            // the option is set before and after the declarations
            for (std::string const& spec : { option(value) + decls + fmls + check, decls + option(value) + fmls + check }) {
                restore_params _restore;
                std::string response = eval(spec, error);
                if (!error || last_line(response) != "unsat\n")
                    std::cout << spec << "\n" << response << "\n";
                ENSURE(error);
                ENSURE(contains(response, (std::string("invalid value '") + value + "' for smt.string_solver").c_str()));
                ENSURE(contains(response, "legal values are nseq, seq, auto, empty, none\""));
                ENSURE(last_line(response) == "unsat\n");
                ENSURE(string_solver() == "nseq");
            }
        }
    }

    // The second script of the issue: the assertion on x used to remain in the solver after
    // the pop, without the datatype.
    for (char const* value : { "z3str3", "foo" }) {
        restore_params _restore;
        std::string response = eval(option(value) + "(push 1)(declare-datatypes () ((S A B)))(declare-const x S)"
                                    "(assert (= x A))(assert false)(pop 1)(check-sat)", error);
        ENSURE(error);
        ENSURE(last_line(response) == "sat\n");
    }

    // Other parameters are still rejected when the solver is set up, after a set-option that
    // reports but stores the value. The solver is then not used with a part of its theories.
    for (char const* check : { "(push 1)(pop 1)(check-sat)", "(check-sat)(check-sat)" }) {
        restore_params _restore;
        std::string response = eval(decls + "(set-option :smt.phase_selection 99)" + fmls + check, error);
        ENSURE(error);
        ENSURE(last_line(response) != "sat\n");
    }
    {
        restore_params _restore;
        std::string response = eval("(declare-const b Bool)(set-option :smt.phase_selection 99)(push 1)"
                                    "(declare-datatypes () ((S A B)))(declare-const x S)(assert (= x A))(pop 1)(check-sat)", error);
        ENSURE(error);
        ENSURE(last_line(response) != "unsat\n");
    }

    // The legal values are accepted, also after declarations and around push and pop.
    for (char const* value : { "nseq", "seq", "auto", "empty", "none" }) {
        for (std::string const& spec : { option(value) + decls + fmls + "(push 1)(pop 1)(check-sat)",
                                         decls + option(value) + fmls + "(push 1)(pop 1)(check-sat)",
                                         option(value) + decls + fmls + "(check-sat)" }) {
            restore_params _restore;
            std::string response = eval(spec, error);
            if (error)
                std::cout << spec << "\n" << response << "\n";
            ENSURE(!error);
            if (strcmp(value, "empty") != 0 && strcmp(value, "none") != 0)
                ENSURE(response == "unsat\n");
        }
    }

    // Z3_solver_set_params: the invalid value is rejected, the solver is not modified.
    for (char const* value : { "z3str3", "foo" }) {
        Z3_context ctx = Z3_mk_context(nullptr);
        Z3_set_error_handler(ctx, nullptr);
        Z3_solver solver = Z3_mk_solver(ctx);
        Z3_solver_inc_ref(ctx, solver);
        Z3_solver_from_string(ctx, solver, (decls + fmls).c_str());
        ENSURE(Z3_get_error_code(ctx) == Z3_OK);
        Z3_params params = Z3_mk_params(ctx);
        Z3_params_inc_ref(ctx, params);
        Z3_params_set_symbol(ctx, params, Z3_mk_string_symbol(ctx, "string_solver"), Z3_mk_string_symbol(ctx, value));
        Z3_solver_set_params(ctx, solver, params);
        ENSURE(Z3_get_error_code(ctx) != Z3_OK);
        Z3_solver_push(ctx, solver);
        ENSURE(Z3_get_error_code(ctx) == Z3_OK);
        Z3_solver_pop(ctx, solver, 1);
        ENSURE(Z3_get_error_code(ctx) == Z3_OK);
        ENSURE(Z3_solver_check(ctx, solver) == Z3_L_FALSE);
        Z3_params_dec_ref(ctx, params);
        Z3_solver_dec_ref(ctx, solver);
        Z3_del_context(ctx);
    }

    // Z3_solver_set_params before the solver is created: the parameters are checked when the
    // solver is created. It is not created with an invalid value.
    for (char const* value : { "z3str3", "foo" }) {
        Z3_context ctx = Z3_mk_context(nullptr);
        Z3_set_error_handler(ctx, nullptr);
        Z3_solver solver = Z3_mk_solver(ctx);
        Z3_solver_inc_ref(ctx, solver);
        Z3_params params = Z3_mk_params(ctx);
        Z3_params_inc_ref(ctx, params);
        Z3_symbol name = Z3_mk_string_symbol(ctx, "string_solver");
        Z3_params_set_symbol(ctx, params, name, Z3_mk_string_symbol(ctx, value));
        Z3_solver_set_params(ctx, solver, params);
        Z3_solver_from_string(ctx, solver, (decls + fmls).c_str());
        ENSURE(Z3_get_error_code(ctx) != Z3_OK);
        Z3_solver_push(ctx, solver);
        ENSURE(Z3_get_error_code(ctx) != Z3_OK);
        ENSURE(Z3_solver_check(ctx, solver) == Z3_L_UNDEF);
        ENSURE(Z3_get_error_code(ctx) != Z3_OK);
        // the solver is created once the value is legal
        Z3_params_set_symbol(ctx, params, name, Z3_mk_string_symbol(ctx, "nseq"));
        Z3_solver_set_params(ctx, solver, params);
        ENSURE(Z3_get_error_code(ctx) == Z3_OK);
        Z3_solver_from_string(ctx, solver, "(declare-const r2 RegLan)(declare-const s2 String)(assert (= r2 (str.to_re \"\")))"
                                           "(assert (str.in_re s2 r2))(assert (>= (str.len s2) 1))");
        ENSURE(Z3_get_error_code(ctx) == Z3_OK);
        ENSURE(Z3_solver_check(ctx, solver) == Z3_L_FALSE);
        Z3_params_dec_ref(ctx, params);
        Z3_solver_dec_ref(ctx, solver);
        Z3_del_context(ctx);
    }

    // Z3_global_param_set: the invalid value is not stored (a warning is printed).
    for (char const* value : { "z3str3", "foo" }) {
        restore_params _restore;
        Z3_global_param_set("smt.string_solver", "seq");
        Z3_global_param_set("smt.string_solver", value);
        ENSURE(string_solver() == "seq");
        Z3_context ctx = Z3_mk_context(nullptr);
        ENSURE(ctx);
        Z3_set_error_handler(ctx, nullptr);
        Z3_solver solver = Z3_mk_solver(ctx);
        Z3_solver_inc_ref(ctx, solver);
        Z3_solver_from_string(ctx, solver, (decls + fmls).c_str());
        ENSURE(Z3_get_error_code(ctx) == Z3_OK);
        Z3_solver_push(ctx, solver);
        ENSURE(Z3_get_error_code(ctx) == Z3_OK);
        Z3_solver_pop(ctx, solver, 1);
        ENSURE(Z3_solver_check(ctx, solver) == Z3_L_FALSE);
        Z3_solver_dec_ref(ctx, solver);
        Z3_del_context(ctx);
    }

    // smt::setup: a context that could not be configured stays unconfigured. Every push and check
    // reports the error until the parameters are valid. The fields are set directly, they bypass
    // the validation of parameters. The invalid parameters are rejected before any theory is
    // registered, so the theories of the successful setup use the corrected parameters (with
    // AS_NO_ARITH, a dummy arithmetic solver registered by the failed setup would remain).
    for (unsigned k = 0; k < 3; ++k) {
        ast_manager m;
        reg_decl_plugins(m);
        seq_util seq(m);
        arith_util arith(m);
        smt_params params;
        if (k == 0)
            params.m_string_solver = symbol("z3str3");
        else
            params.m_array_mode = AR_MODEL_BASED;
        if (k == 2)
            params.m_arith_mode = arith_solver_id::AS_NO_ARITH;
        smt::kernel ctx(m, params);
        expr_ref s(m.mk_const("s", seq.str.mk_string_sort()), m);
        ctx.assert_expr(seq.str.mk_prefix(seq.str.mk_string("a"), s));
        ctx.assert_expr(m.mk_eq(seq.str.mk_length(s), arith.mk_int(0)));
        for (unsigned i = 0; i < 3; ++i) {
            bool rejected = false;
            try {
                if (i < 2)
                    ctx.push();
                else
                    ctx.check();
            }
            catch (z3_exception&) {
                rejected = true;
            }
            ENSURE(rejected);
        }
        params.m_string_solver = symbol("nseq");
        params.m_array_mode = AR_FULL;
        params.m_arith_mode = arith_solver_id::AS_NEW_ARITH;
        ctx.push();
        ENSURE(ctx.check() == l_false);
        ctx.pop(1);
        ENSURE(ctx.check() == l_false);
    }
}

// Issue #12024: a push that fails in the solver is not a scope of the command context either.
// Assertions that were added after the failed push remained in the solver when the scope was
// popped, in this case with a datatype that no longer existed.
static void test_failed_push_is_retracted() {
    Z3_context ctx = Z3_mk_context(nullptr);
    Z3_set_error_handler(ctx, nullptr);
    std::string response = Z3_eval_smtlib2_string(ctx,
        "(declare-const b Bool)(declare-const c Bool)(assert (or b c))"
        "(set-option :rlimit 1)(push 1)"
        "(declare-datatypes () ((S A B)))(declare-const x S)(assert (= x A))"
        "(pop 1)(set-option :rlimit 0)(check-sat)");
    Z3_del_context(ctx);
    Z3_global_param_set("rlimit", "0");
    bool push_failed = response.find("push canceled") != std::string::npos;
    if (!push_failed)
        std::cout << "the push did not fail\n" << response << "\n";
    ENSURE(push_failed);
    ENSURE(response.find("invalid pop command") != std::string::npos);
    ENSURE(response.size() >= 4 && response.substr(response.size() - 4) == "sat\n" &&
           response.find("unsat") == std::string::npos);
}

// smt.seq.* parameters given to a solver or a tactic, rather than set globally, were ignored:
// smt_params::updt_params did not update theory_seq_params.
static void test_solver_seq_params() {
    {
        params_ref p;
        p.set_bool("seq.monadic_leaf", false);
        p.set_uint("seq.monadic_leaf_budget", 7);
        p.set_sym("seq.regex_orientation", symbol("reversed"));
        smt_params constructed(p);
        smt_params updated;
        updated.updt_params(p);
        for (smt_params const* sp : { &constructed, &updated }) {
            ENSURE(!sp->m_seq_monadic_leaf);
            ENSURE(sp->m_seq_monadic_leaf_budget == 7);
            ENSURE(sp->m_seq_regex_orientation == "reversed");
        }
        // an invalid value is rejected, it does not replace the valid one.
        p.set_bool("seq.monadic_leaf", true);
        p.set_sym("seq.regex_orientation", symbol("sideways"));
        bool rejected = false;
        try {
            updated.updt_params(p);
        }
        catch (z3_exception&) {
            rejected = true;
        }
        ENSURE(rejected);
        ENSURE(!updated.m_seq_monadic_leaf);
        ENSURE(updated.m_seq_regex_orientation == "reversed");
    }

    // mem_leaf_split (smt.seq.monadic_leaf, on by default) is asked on these memberships.
    std::string const fmls =
        "(declare-const x String)"
        "(assert (str.in_re x (re.+ (str.to_re \"ab\"))))"
        "(assert (str.in_re x (re.++ (re.* re.allchar) (str.to_re \"ba\") (re.* re.allchar))))";
    auto leaf_asked = [](std::string const& stats) {
        return stats.find("seq-mem-leaf-num-asked") != std::string::npos ||
               stats.find("seq-mem-leaf-num-root-asked") != std::string::npos;
    };
    for (bool leaf : { true, false }) {
        // check-sat-using: the parameters of the smt tactic.
        {
            Z3_context ctx = Z3_mk_context(nullptr);
            std::string script = fmls + "(check-sat-using (using-params smt :seq.monadic_leaf " +
                                 (leaf ? "true" : "false") + "))(get-info :all-statistics)";
            std::string response = Z3_eval_smtlib2_string(ctx, script.c_str());
            Z3_del_context(ctx);
            ENSURE(response.rfind("sat\n", 0) == 0);
            ENSURE(leaf_asked(response) == leaf);
        }
        // Z3_solver_set_params: the tactic solver, and smt_solver after a push.
        for (bool incremental : { false, true }) {
            Z3_context ctx = Z3_mk_context(nullptr);
            Z3_set_error_handler(ctx, nullptr);
            Z3_solver solver = Z3_mk_solver(ctx);
            Z3_solver_inc_ref(ctx, solver);
            Z3_params params = Z3_mk_params(ctx);
            Z3_params_inc_ref(ctx, params);
            Z3_params_set_bool(ctx, params, Z3_mk_string_symbol(ctx, "seq.monadic_leaf"), leaf);
            Z3_solver_set_params(ctx, solver, params);
            Z3_solver_from_string(ctx, solver, fmls.c_str());
            if (incremental)
                Z3_solver_push(ctx, solver);
            ENSURE(Z3_get_error_code(ctx) == Z3_OK);
            ENSURE(Z3_solver_check(ctx, solver) == Z3_L_TRUE);
            Z3_stats st = Z3_solver_get_statistics(ctx, solver);
            Z3_stats_inc_ref(ctx, st);
            ENSURE(leaf_asked(Z3_stats_to_string(ctx, st)) == leaf);
            Z3_stats_dec_ref(ctx, st);
            Z3_params_dec_ref(ctx, params);
            Z3_solver_dec_ref(ctx, solver);
            Z3_del_context(ctx);
        }
    }

    // An invalid value given to an existing solver is rejected before the solver stores it:
    // later updates and checks still succeed.
    {
        Z3_context ctx = Z3_mk_context(nullptr);
        Z3_set_error_handler(ctx, nullptr);
        Z3_solver solver = Z3_mk_solver(ctx);
        Z3_solver_inc_ref(ctx, solver);
        Z3_solver_from_string(ctx, solver, fmls.c_str());
        ENSURE(Z3_get_error_code(ctx) == Z3_OK);
        Z3_params invalid = Z3_mk_params(ctx);
        Z3_params_inc_ref(ctx, invalid);
        Z3_params_set_symbol(ctx, invalid, Z3_mk_string_symbol(ctx, "seq.regex_orientation"),
                             Z3_mk_string_symbol(ctx, "sideways"));
        Z3_solver_set_params(ctx, solver, invalid);
        ENSURE(Z3_get_error_code(ctx) != Z3_OK);
        Z3_params valid = Z3_mk_params(ctx);
        Z3_params_inc_ref(ctx, valid);
        Z3_params_set_bool(ctx, valid, Z3_mk_string_symbol(ctx, "seq.monadic_leaf"), false);
        Z3_solver_set_params(ctx, solver, valid);
        ENSURE(Z3_get_error_code(ctx) == Z3_OK);
        Z3_solver_push(ctx, solver);
        ENSURE(Z3_solver_check(ctx, solver) == Z3_L_TRUE);
        ENSURE(Z3_get_error_code(ctx) == Z3_OK);
        Z3_params_dec_ref(ctx, valid);
        Z3_params_dec_ref(ctx, invalid);
        Z3_solver_dec_ref(ctx, solver);
        Z3_del_context(ctx);
    }
}

static void test_intblast_bit_operators();
static void test_max_with_nl_blocker();
static void test_max_with_nl_giveup();

static void test_horn_non_unique_values() {
    cmd_context commands;
    std::ostringstream output;
    commands.set_regular_stream(output);
    commands.set_solver_factory(mk_smt_strategic_solver_factory());
    std::istringstream script(R"(
(set-logic HORN)
(declare-fun P ((Array Int Int)) Bool)
(assert (P (store ((as const (Array Int Int)) 0) 0 0)))
(assert (=> (P ((as const (Array Int Int)) 0)) false))
(check-sat)
)");
    ENSURE(parse_smt2_commands(commands, script));
    ENSURE(output.str() == "unsat\n");
}

static void test_singleton_uninterpreted_sort() {
    auto check = [](char const* script, char const* expected, bool allow_unknown = false) {
        Z3_context ctx = Z3_mk_context(nullptr);
        Z3_set_error_handler(ctx, nullptr);
        std::string result = Z3_eval_smtlib2_string(ctx, script);
        if (result != expected)
            std::cout << result;
        ENSURE(Z3_get_error_code(ctx) == Z3_OK);
        ENSURE(result == expected || (allow_unknown && result == "unknown\n"));
        Z3_del_context(ctx);
    };

    check(R"(
(declare-sort U 0)
(declare-const a (Array Int U))
(declare-const c (Array Int U))
(assert (forall ((x (Array Int U))) (= x c)))
(assert (forall ((y U)) (= (store a 0 y) a)))
(check-sat)
)", "sat\n", true);

    check(R"(
(set-logic AUFNIRA)
(declare-sort U 0)
(declare-fun f (Int) (Array Int U))
(declare-fun p (Int) Bool)
(declare-fun q (Int) Bool)
(declare-const c (Array Int U))
(assert (forall ((x Int)) (= (= (f x) c) (or (p x) (q x)))))
(assert (forall ((x U) (y U)) (= x y)))
(check-sat)
)", "sat\n");

    check(R"(
(set-option :produce-models false)
(declare-sort U 0)
(declare-datatype Box ((box (content U))))
(declare-const c Box)
(declare-const d Box)
(assert (forall ((x U) (y U)) (= x y)))
(assert (not (= c d)))
(check-sat)
)", "unsat\n");

    check(R"(
(declare-sort U 0)
(declare-datatype Box ((box (content U))))
(declare-const c Box)
(assert (forall ((x Box)) (= x c)))
(check-sat-using (then qe-light smt))
)", "sat\n");

    check(R"(
(declare-sort U 0)
(declare-sort V 0)
(declare-datatype Pair ((pair (first U) (second V))))
(declare-const c Pair)
(declare-const a V)
(declare-const b V)
(assert (forall ((x Pair)) (= c x)))
(check-sat-using (then qe-light smt))
(assert (distinct a b))
(check-sat-using (then qe-light smt))
)", "sat\nunsat\n");
}

void tst_api() {
    test_horn_non_unique_values();
    test_singleton_uninterpreted_sort();
    test_char_and_u32string_range();
    test_int_param_range();
    test_euf_completion_preserves_equivalence();
    test_ignore_binder_names();
    test_intblast_final_check_term_lifetime();
    test_intblast_repeated_tactic_checks();
    test_intblast_bit_operators();
    test_bv_bounds2_propagate_eq();
    test_eq2bv_recursive_definitions();
    test_eq2bv_hints();
    test_dt2bv_under_qf_dt();
    test_solver_model_completion();
    test_partial_model_eval();
    test_partial_model_conversion();
    test_goal_model_conversion_enabled();
    test_apps();
    test_mk_app_polymorphic_arity();
    test_mk_quantifier_const_loose_bound_variables();
    test_bvneg();
    test_static_features_arith_eq();
    test_mk_distinct();
    test_optimize_translate();
    test_optimize_translate_tracked();
    test_optimize_arith_params();
    test_get_objectives_after_pop();
    test_initial_value_of_unused_constant();
    test_invalid_string_solver();
    test_optimize_min_of_sums();
    test_failed_push_is_retracted();
    test_solver_seq_params();
    test_strict_real_maximize();
    test_strict_real_maximize_disjunction();
    test_propagator_fixed_by_equal_term();
    test_max_with_nl_blocker();
    test_max_with_nl_giveup();
    test_error_handler();
    test_apply_result_subgoal_bounds();
    test_apply_keep_sat_subgoals_command();
    test_apply_keep_sat_subgoals_params();
    test_query_constructor_bounds();
    test_command_proof_check_callback();
    test_apply_result_nonempty_subgoal_bounds();
    test_query_constructor_num_fields();
    test_zero_frequency_params();
    test_nary_probe();
}

void test_max_rev() {
    // Same as test_max_regimize but with reversed argument order in f1/f2 construction.
    Z3_config cfg = Z3_mk_config();
    Z3_context ctx = Z3_mk_context(cfg);
    Z3_del_config(cfg);

    Z3_sort real_sort = Z3_mk_real_sort(ctx);
    Z3_ast x1 = Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, "x1"), real_sort);
    Z3_ast x2 = Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, "x2"), real_sort);

    auto mk_real = [&](int num, int den = 1) { return Z3_mk_real(ctx, num, den); };
    auto mk_mul = [&](Z3_ast a, Z3_ast b) { Z3_ast args[] = {a, b}; return Z3_mk_mul(ctx, 2, args); };
    auto mk_add = [&](Z3_ast a, Z3_ast b) { Z3_ast args[] = {a, b}; return Z3_mk_add(ctx, 2, args); };
    auto mk_sub = [&](Z3_ast a, Z3_ast b) { Z3_ast args[] = {a, b}; return Z3_mk_sub(ctx, 2, args); };
    auto mk_sq = [&](Z3_ast a) { return mk_mul(a, a); };

    // f1 = 4*x2^2 + 4*x1^2  (reversed from: 4*x1^2 + 4*x2^2)
    Z3_ast f1 = mk_add(mk_mul(mk_sq(x2), mk_real(4)), mk_mul(mk_sq(x1), mk_real(4)));
    // f2 = (x2-5)^2 + (x1-5)^2  (reversed from: (x1-5)^2 + (x2-5)^2)
    Z3_ast f2 = mk_add(mk_sq(mk_sub(mk_real(5), x2)), mk_sq(mk_sub(mk_real(5), x1)));

    auto mk_max_reg = [&]() -> Z3_optimize {
        Z3_optimize opt = Z3_mk_optimize(ctx);
        Z3_optimize_inc_ref(ctx, opt);
        Z3_params p = Z3_mk_params(ctx);
        Z3_params_inc_ref(ctx, p);
        Z3_params_set_uint(ctx, p, Z3_mk_string_symbol(ctx, "timeout"), 5000);
        Z3_optimize_set_params(ctx, opt, p);
        Z3_params_dec_ref(ctx, p);
        Z3_optimize_assert(ctx, opt, Z3_mk_ge(ctx, x1, mk_real(0)));
        Z3_optimize_assert(ctx, opt, Z3_mk_le(ctx, x1, mk_real(5)));
        Z3_optimize_assert(ctx, opt, Z3_mk_ge(ctx, x2, mk_real(0)));
        Z3_optimize_assert(ctx, opt, Z3_mk_le(ctx, x2, mk_real(3)));
        Z3_optimize_assert(ctx, opt, Z3_mk_le(ctx, mk_add(mk_sq(mk_sub(mk_real(5), x1)), mk_sq(x2)), mk_real(25)));
        Z3_optimize_assert(ctx, opt, Z3_mk_ge(ctx, mk_add(mk_sq(mk_sub(mk_real(8), x1)), mk_sq(mk_add(mk_real(3), x2))), mk_real(77, 10)));
        return opt;
    };

    auto result_str = [](Z3_lbool r) { return r == Z3_L_TRUE ? "sat" : r == Z3_L_FALSE ? "unsat" : "unknown"; };
    auto is_true = [&](Z3_ast fml) { return Z3_is_eq_ast(ctx, Z3_simplify(ctx, fml), Z3_mk_true(ctx)); };

    unsigned num_sat = 0;
    unsigned num_unknown = 0;

    {
        Z3_optimize opt = mk_max_reg();
        Z3_optimize_minimize(ctx, opt, f1);
        Z3_lbool result = Z3_optimize_check(ctx, opt, 0, nullptr);
        std::cout << "max_rev min f1: " << result_str(result) << std::endl;
        ENSURE(result == Z3_L_TRUE);
        if (result == Z3_L_TRUE) {
            Z3_model m = Z3_optimize_get_model(ctx, opt);
            Z3_model_inc_ref(ctx, m);
            Z3_ast val; Z3_model_eval(ctx, m, f1, true, &val);
            std::cout << "  f1=" << Z3_ast_to_string(ctx, val) << std::endl;
            ENSURE(is_true(Z3_mk_eq(ctx, val, mk_real(0))));   // attained at (0, 0)
            Z3_model_dec_ref(ctx, m);
            num_sat++;
        }
        Z3_optimize_dec_ref(ctx, opt);
    }

    {
        Z3_optimize opt = mk_max_reg();
        Z3_optimize_minimize(ctx, opt, f2);
        Z3_lbool result = Z3_optimize_check(ctx, opt, 0, nullptr);
        std::cout << "max_rev min f2: " << result_str(result) << std::endl;
        ENSURE(result == Z3_L_TRUE);
        if (result == Z3_L_TRUE) {
            Z3_model m = Z3_optimize_get_model(ctx, opt);
            Z3_model_inc_ref(ctx, m);
            Z3_ast val; Z3_model_eval(ctx, m, f2, true, &val);
            std::cout << "  f2=" << Z3_ast_to_string(ctx, val) << std::endl;
            ENSURE(is_true(Z3_mk_eq(ctx, val, mk_real(4))));   // attained at (5, 3)
            Z3_model_dec_ref(ctx, m);
            num_sat++;
        }
        Z3_optimize_dec_ref(ctx, opt);
    }

    int weights[][2] = {{1, 4}, {2, 3}, {1, 1}, {3, 2}, {4, 1}};
    for (auto& w : weights) {
        Z3_optimize opt = mk_max_reg();
        Z3_ast weighted = mk_add(mk_mul(mk_real(w[1], 100), f2), mk_mul(mk_real(w[0], 100), f1));
        Z3_optimize_minimize(ctx, opt, weighted);
        Z3_lbool result = Z3_optimize_check(ctx, opt, 0, nullptr);
        std::cout << "max_rev weighted (w1=" << w[0] << "/5, w2=" << w[1] << "/5): "
                  << result_str(result) << std::endl;
        // Ground truth: the objective is separable and its unconstrained
        // minimizer x1 = x2 = 5*w2/(w2 + 4*w1) is feasible for all these
        // weights, so the optimum is 2*w1*w2/(w2 + 4*w1). It is an interior
        // optimum of a nonlinear objective, which the optimizer can only
        // certify when its search lands on it exactly; otherwise it must
        // answer unknown with an interval [lower, upper] enclosing it.
        Z3_ast best = mk_real(2 * w[0] * w[1], w[1] + 4 * w[0]);
        ENSURE(result == Z3_L_TRUE || result == Z3_L_UNDEF);
        Z3_model m = Z3_optimize_get_model(ctx, opt);
        Z3_model_inc_ref(ctx, m);
        Z3_ast v1, v2, v;
        Z3_model_eval(ctx, m, f1, true, &v1);
        Z3_model_eval(ctx, m, f2, true, &v2);
        Z3_model_eval(ctx, m, weighted, true, &v);
        std::cout << "  f1=" << Z3_ast_to_string(ctx, v1)
                  << " f2=" << Z3_ast_to_string(ctx, v2)
                  << " objective=" << Z3_ast_to_string(ctx, v)
                  << " optimum=" << Z3_ast_to_string(ctx, best) << std::endl;
        Z3_model_dec_ref(ctx, m);
        if (result == Z3_L_TRUE) {
            ENSURE(is_true(Z3_mk_eq(ctx, v, best)));
            num_sat++;
        }
        else {
            Z3_ast lo = Z3_optimize_get_lower(ctx, opt, 0);
            Z3_ast hi = Z3_optimize_get_upper(ctx, opt, 0);
            std::cout << "  interval [" << Z3_ast_to_string(ctx, lo) << ", " << Z3_ast_to_string(ctx, hi) << "]" << std::endl;
            Z3_ast encloses[] = { Z3_mk_le(ctx, lo, best), Z3_mk_le(ctx, best, hi), Z3_mk_le(ctx, lo, v), Z3_mk_le(ctx, v, hi) };
            ENSURE(is_true(Z3_mk_and(ctx, 4, encloses)));
            num_unknown++;
        }
        Z3_optimize_dec_ref(ctx, opt);
    }

    std::cout << "max_rev: " << num_sat << " sat, " << num_unknown << " unknown with enclosing interval, of 7" << std::endl;
    ENSURE(num_sat + num_unknown == 7);
    ENSURE(num_sat >= 2);   // the single objectives f1 and f2 are always certified
    Z3_del_context(ctx);
    std::cout << "max_rev optimization test done" << std::endl;
}

// Regression test for issue #8998:
// minimize(3*a) should be unbounded, same as minimize(a),
// when constraints allow a to go to -infinity.
void test_scaled_minimize_unbounded() {
    Z3_config cfg = Z3_mk_config();
    Z3_context ctx = Z3_mk_context(cfg);
    Z3_del_config(cfg);

    Z3_sort real_sort = Z3_mk_real_sort(ctx);
    Z3_sort int_sort = Z3_mk_int_sort(ctx);
    Z3_ast a = Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, "a"), real_sort);
    Z3_ast b = Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, "b"), real_sort);

    // (xor (= 0 b) (> (mod (to_int (- a)) 50) 3))
    Z3_ast neg_a = Z3_mk_unary_minus(ctx, a);
    Z3_ast to_int_neg_a = Z3_mk_real2int(ctx, neg_a);
    Z3_ast mod_expr = Z3_mk_mod(ctx, to_int_neg_a, Z3_mk_int(ctx, 50, int_sort));
    Z3_ast gt_3 = Z3_mk_gt(ctx, mod_expr, Z3_mk_int(ctx, 3, int_sort));
    Z3_ast b_eq_0 = Z3_mk_eq(ctx, Z3_mk_real(ctx, 0, 1), b);
    Z3_ast xor_expr = Z3_mk_xor(ctx, b_eq_0, gt_3);

    auto check_unbounded_min = [&](Z3_ast objective, const char* label) {
        Z3_optimize opt = Z3_mk_optimize(ctx);
        Z3_optimize_inc_ref(ctx, opt);
        Z3_optimize_assert(ctx, opt, xor_expr);
        unsigned h = Z3_optimize_minimize(ctx, opt, objective);
        Z3_lbool result = Z3_optimize_check(ctx, opt, 0, nullptr);
        std::cout << label << ": " << (result == Z3_L_TRUE ? "sat" : "not sat") << std::endl;
        ENSURE(result == Z3_L_TRUE);
        // get_lower_as_vector returns [infinity_coeff, rational, epsilon_coeff]
        // for -infinity, infinity_coeff should be negative
        Z3_ast_vector lower = Z3_optimize_get_lower_as_vector(ctx, opt, h);
        Z3_ast inf_coeff = Z3_ast_vector_get(ctx, lower, 0);
        int64_t inf_val;
        bool ok = Z3_get_numeral_int64(ctx, inf_coeff, &inf_val);
        std::cout << "  infinity coeff: " << inf_val << std::endl;
        ENSURE(ok && inf_val < 0);
        Z3_optimize_dec_ref(ctx, opt);
    };

    // minimize(a) should be -infinity
    check_unbounded_min(a, "minimize(a)");

    // minimize(3*a) should also be -infinity
    Z3_ast three = Z3_mk_real(ctx, 3, 1);
    Z3_ast args[] = {three, a};
    Z3_ast three_a = Z3_mk_mul(ctx, 2, args);
    check_unbounded_min(three_a, "minimize(3*a)");

    Z3_del_context(ctx);
    std::cout << "scaled minimize unbounded test done" << std::endl;
}

// Sets a global parameter for the duration of the scope and restores the
// previous value on exit.
class scoped_global_param {
    std::string m_id;
    std::string m_old;
    bool m_had = false;
public:
    scoped_global_param(char const* id, char const* value) : m_id(id) {
        Z3_string v = nullptr;
        m_had = Z3_global_param_get(id, &v);
        if (m_had && v)
            m_old = v;
        Z3_global_param_set(id, value);
    }
    ~scoped_global_param() {
        if (m_had)
            Z3_global_param_set(m_id.c_str(), m_old.c_str());
    }
};

static Z3_lbool check_factor_problem(Z3_context ctx, unsigned arith_solver) {
    Z3_sort int_sort = Z3_mk_int_sort(ctx);
    Z3_ast x = Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, "x"), int_sort);
    Z3_ast y = Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, "y"), int_sort);
    Z3_ast lower = Z3_mk_int(ctx, 31000, int_sort);
    Z3_ast upper = Z3_mk_int(ctx, 32000, int_sort);
    Z3_ast product = Z3_mk_int64(ctx, 999616589, int_sort);
    Z3_ast xy[] = { x, y };

    Z3_optimize opt = Z3_mk_optimize(ctx);
    Z3_optimize_inc_ref(ctx, opt);
    Z3_params params = Z3_mk_params(ctx);
    Z3_params_inc_ref(ctx, params);
    Z3_params_set_uint(ctx, params, Z3_mk_string_symbol(ctx, "smt.arith.solver"), arith_solver);
    Z3_params_set_uint(ctx, params, Z3_mk_string_symbol(ctx, "timeout"), 5000);
    Z3_optimize_set_params(ctx, opt, params);
    Z3_params_dec_ref(ctx, params);

    Z3_optimize_assert(ctx, opt, Z3_mk_ge(ctx, x, lower));
    Z3_optimize_assert(ctx, opt, Z3_mk_ge(ctx, y, lower));
    Z3_optimize_assert(ctx, opt, Z3_mk_le(ctx, x, upper));
    Z3_optimize_assert(ctx, opt, Z3_mk_le(ctx, y, upper));
    Z3_optimize_assert(ctx, opt, Z3_mk_le(ctx, x, y));
    Z3_optimize_assert(ctx, opt, Z3_mk_eq(ctx, Z3_mk_mul(ctx, 2, xy), product));
    Z3_lbool result = Z3_optimize_check(ctx, opt, 0, nullptr);
    Z3_optimize_dec_ref(ctx, opt);
    return result;
}

static void test_optimize_arith_params() {
    scoped_global_param arith_solver("smt.arith.solver", "6");
    Z3_config cfg = Z3_mk_config();
    Z3_context ctx = Z3_mk_context(cfg);
    Z3_del_config(cfg);

    ENSURE(check_factor_problem(ctx, 2) == Z3_L_FALSE);

    Z3_optimize opt = Z3_mk_optimize(ctx);
    Z3_optimize_inc_ref(ctx, opt);
    Z3_params params = Z3_mk_params(ctx);
    Z3_params_inc_ref(ctx, params);
    Z3_params_set_symbol(ctx, params, Z3_mk_string_symbol(ctx, "optsmt_engine"),
        Z3_mk_string_symbol(ctx, "symba"));
    Z3_optimize_set_params(ctx, opt, params);
    Z3_params_dec_ref(ctx, params);

    Z3_sort int_sort = Z3_mk_int_sort(ctx);
    Z3_ast x = Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, "z"), int_sort);
    Z3_ast zero = Z3_mk_int(ctx, 0, int_sort);
    Z3_ast one = Z3_mk_int(ctx, 1, int_sort);
    Z3_optimize_assert(ctx, opt, Z3_mk_ge(ctx, x, zero));
    Z3_optimize_assert(ctx, opt, Z3_mk_le(ctx, x, one));
    Z3_optimize_maximize(ctx, opt, x);
    ENSURE(Z3_optimize_check(ctx, opt, 0, nullptr) == Z3_L_TRUE);
    Z3_string value = nullptr;
    ENSURE(Z3_global_param_get("smt.arith.solver", &value));
    ENSURE(value && std::string(value) == "6");

    Z3_optimize_dec_ref(ctx, opt);
    Z3_del_context(ctx);
}

// Issue #12022: intblast (smt.bv.solver=2) has to translate mkbv, which bit-blasting leaves
// behind in mixed floating-point and real constraints, bit2bool and the signed multiplication
// overflow predicates. The translation used to stop in NOT_IMPLEMENTED_YET.
static void test_intblast_bit_operators() {
    scoped_global_param bv_solver("smt.bv.solver", "2");
    scoped_global_param validate("model_validate", "true");
    auto check = [](std::string const& spec, char const* expected) {
        Z3_context ctx = Z3_mk_context(nullptr);
        Z3_set_error_handler(ctx, nullptr);
        std::string response = Z3_eval_smtlib2_string(ctx, spec.c_str());
        if (Z3_get_error_code(ctx) != Z3_OK || response != expected)
            std::cout << spec << "\n" << response << "\n";
        ENSURE(Z3_get_error_code(ctx) == Z3_OK);
        ENSURE(response == expected);
        Z3_del_context(ctx);
    };

    // The default tactic bit-blasts the encoding of to_fp and calls smt on terms with mkbv.
    std::string to_fp = "(declare-fun r () Real)(assert (fp.isZero ((_ to_fp 8 24) RNE r)))";
    check(to_fp + "(check-sat)", "sat\n");
    check(to_fp + "(assert (> r 1.0))(check-sat)", "unsat\n");
    {
        // With sat.smt the model value of a mkbv term, here of the rounding mode, has to be a numeral.
        scoped_global_param sat_smt("sat.smt", "true");
        check("(declare-fun m () RoundingMode)(declare-fun s () Real)"
              "(assert (fp.isZero ((_ to_fp 3 5) RTZ s)))(assert (not (= m RNA)))(check-sat)", "sat\n");
    }

    struct { char const* spec; char const* expected; } cases[] = {
        // b_0 is the least significant bit of (mkbv b_0 ... b_{n-1})
        { "(declare-fun p () Bool)(declare-fun q () Bool)(declare-fun x () (_ BitVec 3))"
          "(assert (= x (mkbv p q (bvult x #b110))))(assert (= x #b101))", "sat\n" },
        { "(declare-fun p () Bool)(declare-fun q () Bool)"
          "(assert (= (mkbv p q q) #b001))(assert (not p))", "unsat\n" },
        { "(declare-fun x () (_ BitVec 4))"
          "(assert ((_ bit2bool 2) x))(assert (not ((_ bit2bool 0) x)))(assert (bvult x #x5))", "sat\n" },
        { "(declare-fun x () (_ BitVec 4))"
          "(assert ((_ bit2bool 3) x))(assert (bvult x #x8))", "unsat\n" },
        { "(declare-fun x () (_ BitVec 4))(declare-fun y () (_ BitVec 4))"
          "(assert (not (bvsmul_noovfl x y)))(assert (bvsmul_noudfl x y))", "sat\n" },
        { "(declare-fun x () (_ BitVec 4))(declare-fun y () (_ BitVec 4))"
          "(assert (not (bvsmul_noudfl x y)))(assert (bvsmul_noovfl x y))", "sat\n" },
        // x in [-2,2] and y in [-3,3] cannot overflow or underflow 4 bits
        { "(declare-fun x () (_ BitVec 4))(declare-fun y () (_ BitVec 4))"
          "(assert (bvsle #xe x))(assert (bvsle x #x2))(assert (bvsle #xd y))(assert (bvsle y #x3))"
          "(assert (bvsmulo x y))", "unsat\n" },
    };
    for (auto const& c : cases) {
        // theory_intblast
        check(std::string(c.spec) + "(check-sat-using smt)", c.expected);
        // intblast::solver, used by the incremental solver of sat.smt
        scoped_global_param sat_smt("sat.smt", "true");
        check(std::string("(push)") + c.spec + "(check-sat)", c.expected);
    }
}

// Maximizes x with random seeds 0..31 subject to (1 - x) * y = 1, y > 0 and the given constraints, which
// only remove intervals below 1. x < 1 follows from the first two constraints and x can get arbitrarily
// close to 1, so every random seed has to report 1 - epsilon.
static void check_open_maximum_for_seeds(char const* gaps) {
    std::string spec =
        "(declare-const x Real)(declare-const y Real)"
        "(assert (= (* (- 1.0 x) y) 1.0))(assert (> y 0.0))";
    spec += gaps;
    spec += "(maximize x)(check-sat)(get-objectives)";
    char const* expected = "sat\n(objectives\n (x (+ 1.0 (* (- 1.0) epsilon)))\n)\n";
    for (unsigned seed = 0; seed < 32; ++seed) {
        scoped_global_param _seed("smt.random_seed", std::to_string(seed).c_str());
        Z3_context ctx = Z3_mk_context(nullptr);
        Z3_set_error_handler(ctx, nullptr);
        std::string response = Z3_eval_smtlib2_string(ctx, spec.c_str());
        if (Z3_get_error_code(ctx) != Z3_OK || response != expected)
            std::cout << "smt.random_seed=" << seed << "\n" << response << "\n";
        ENSURE(Z3_get_error_code(ctx) == Z3_OK);
        ENSURE(response == expected);
        Z3_del_context(ctx);
    }
}

// Issue #12054: theory_lra::max_with_nl returned the LP value saved before check_nla but built the
// blocker from the column of x after it. For some seeds check_nla left that column 1 above the last
// blocker (the model came from nlsat), the optimizer refuted the new blocker and reported the returned
// value, 0.99994790..., as the maximum.
static void test_max_with_nl_blocker() {
    check_open_maximum_for_seeds(
        "(assert (>= (* (- x 0.9) (- x 0.91)) 0.0))(assert (>= (* (- x 0.99) (- x 0.991)) 0.0))"
        "(assert (>= (* (- x 0.999) (- x 0.9991)) 0.0))(assert (>= (* (- x 0.9999) (- x 0.99991)) 0.0))"
        "(assert (>= (* (- x 0.99999) (- x 0.999991)) 0.0))");
}

// With random seed 3 check_nla gives up at an LP optimum of x = 69455/36352 - epsilon. max_with_nl
// turned that into an unbounded LP, and the optimizer reported (x oo) with a model where x = 69455/75953.
static void test_max_with_nl_giveup() {
    check_open_maximum_for_seeds(
        "(assert (>= (* (- x (/ 68567.0 1000000.0)) (- x (/ 41319721.0 100000000.0))) 0.0))"
        "(assert (>= (* (- x (/ 391681.0 1000000.0)) (- x (/ 5808491.0 12500000.0))) 0.0))"
        "(assert (>= (* (- x (/ 389343.0 500000.0)) (- x (/ 20905691.0 25000000.0))) 0.0))"
        "(assert (>= (* (- x (/ 280299.0 1000000.0)) (- x (/ 70492259.0 100000000.0))) 0.0))"
        "(assert (>= (* (- x (/ 19977.0 500000.0)) (- x (/ 12078183.0 50000000.0))) 0.0))"
        "(assert (>= (* (- x (/ 725373.0 1000000.0)) (- x (/ 90937309.0 100000000.0))) 0.0))");
}

void tst_scaled_min() {
    test_scaled_minimize_unbounded();

    // The same objectives must stay unbounded when the integer cut/cube
    // heuristics run less often.  At these periods the LRA optimizer stalls at
    // a delta-rational value r + k*delta, whose blocker degenerates to the same
    // 'objective > r' literal in consecutive rounds; the search used to stop
    // there and report a finite value for an unbounded objective.
    for (unsigned period : {16u, 32u, 64u, 128u}) {
        std::cout << "lp.int_hammer_period=" << period << std::endl;
        scoped_global_param _period("lp.int_hammer_period", std::to_string(period).c_str());
        test_scaled_minimize_unbounded();
    }
}

void tst_max_rev() {
    test_max_rev();
}

// Regression test for issue #9012: box mode returns wrong optimum for mod.
// With (set-option :opt.priority box) and multiple objectives,
// maximize (mod (- (* 232 a)) 256) must return 248, not 0.
void tst_box_mod_opt() {
    Z3_config cfg = Z3_mk_config();
    Z3_context ctx = Z3_mk_context(cfg);
    Z3_del_config(cfg);

    Z3_sort int_sort = Z3_mk_int_sort(ctx);
    Z3_ast a = Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, "a"), int_sort);
    Z3_ast b = Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, "b"), int_sort);
    Z3_ast d = Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, "d"), int_sort);
    Z3_ast c = Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, "c"), int_sort);

    auto mk_int = [&](int v) { return Z3_mk_int(ctx, v, int_sort); };
    auto mk_int64 = [&](int64_t v) { return Z3_mk_int64(ctx, v, int_sort); };

    Z3_optimize opt = Z3_mk_optimize(ctx);
    Z3_optimize_inc_ref(ctx, opt);

    // set box priority
    Z3_params p = Z3_mk_params(ctx);
    Z3_params_inc_ref(ctx, p);
    Z3_params_set_symbol(ctx, p, Z3_mk_string_symbol(ctx, "priority"),
                         Z3_mk_string_symbol(ctx, "box"));
    Z3_optimize_set_params(ctx, opt, p);
    Z3_params_dec_ref(ctx, p);

    // bounds: 0 <= a < 256, 0 <= b < 2^32, 0 <= d < 2^32, 0 <= c < 16
    Z3_optimize_assert(ctx, opt, Z3_mk_ge(ctx, a, mk_int(0)));
    Z3_optimize_assert(ctx, opt, Z3_mk_lt(ctx, a, mk_int(256)));
    Z3_optimize_assert(ctx, opt, Z3_mk_ge(ctx, b, mk_int(0)));
    Z3_optimize_assert(ctx, opt, Z3_mk_lt(ctx, b, mk_int64(4294967296)));
    Z3_optimize_assert(ctx, opt, Z3_mk_ge(ctx, d, mk_int(0)));
    Z3_optimize_assert(ctx, opt, Z3_mk_lt(ctx, d, mk_int64(4294967296)));
    Z3_optimize_assert(ctx, opt, Z3_mk_ge(ctx, c, mk_int(0)));
    Z3_optimize_assert(ctx, opt, Z3_mk_lt(ctx, c, mk_int(16)));

    // minimize (mod (* d 536144634) 4294967296)
    Z3_ast mul_d_args[] = { mk_int64(536144634), d };
    Z3_ast mul_d = Z3_mk_mul(ctx, 2, mul_d_args);
    Z3_optimize_minimize(ctx, opt, Z3_mk_mod(ctx, mul_d, mk_int64(4294967296)));

    // minimize b
    Z3_optimize_minimize(ctx, opt, b);

    // maximize (mod (- (* 232 a)) 256)
    Z3_ast mul_a_args[] = { mk_int(232), a };
    Z3_ast mul_a = Z3_mk_mul(ctx, 2, mul_a_args);
    Z3_ast neg_mul_a = Z3_mk_unary_minus(ctx, mul_a);
    unsigned max_idx = Z3_optimize_maximize(ctx, opt, Z3_mk_mod(ctx, neg_mul_a, mk_int(256)));

    Z3_lbool result = Z3_optimize_check(ctx, opt, 0, nullptr);
    ENSURE(result == Z3_L_TRUE);

    // The optimum of (mod (- (* 232 a)) 256) should be 248
    Z3_ast lower = Z3_optimize_get_lower(ctx, opt, max_idx);
    Z3_string lower_str = Z3_ast_to_string(ctx, lower);
    ENSURE(std::string(lower_str) == "248");

    Z3_optimize_dec_ref(ctx, opt);
    Z3_del_context(ctx);
    std::cout << "box mod optimization test passed" << std::endl;
}

// Regression test for #9030: adding an objective in box mode must not
// change the optimal values of other objectives.
void tst_box_independent() {
    Z3_config cfg = Z3_mk_config();
    Z3_context ctx = Z3_mk_context(cfg);
    Z3_del_config(cfg);

    Z3_sort int_sort = Z3_mk_int_sort(ctx);
    Z3_ast a = Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, "a"), int_sort);
    Z3_ast b = Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, "b"), int_sort);

    auto mk_int = [&](int v) { return Z3_mk_int(ctx, v, int_sort); };

    // Helper: create a fresh optimizer with box priority and constraints
    // equivalent to: b >= -166, a <= -166, 5a >= 9b + 178
    auto mk_opt = [&]() {
        Z3_optimize opt = Z3_mk_optimize(ctx);
        Z3_optimize_inc_ref(ctx, opt);
        Z3_params p = Z3_mk_params(ctx);
        Z3_params_inc_ref(ctx, p);
        Z3_params_set_symbol(ctx, p, Z3_mk_string_symbol(ctx, "priority"),
                             Z3_mk_string_symbol(ctx, "box"));
        Z3_optimize_set_params(ctx, opt, p);
        Z3_params_dec_ref(ctx, p);
        Z3_optimize_assert(ctx, opt, Z3_mk_ge(ctx, b, mk_int(-166)));
        Z3_optimize_assert(ctx, opt, Z3_mk_le(ctx, a, mk_int(-166)));
        // 5a - 9b >= 178
        Z3_ast lhs_args[] = { mk_int(5), a };
        Z3_ast five_a = Z3_mk_mul(ctx, 2, lhs_args);
        Z3_ast rhs_args[] = { mk_int(9), b };
        Z3_ast nine_b = Z3_mk_mul(ctx, 2, rhs_args);
        Z3_ast diff_args[] = { five_a, nine_b };
        Z3_ast diff = Z3_mk_sub(ctx, 2, diff_args);
        Z3_optimize_assert(ctx, opt, Z3_mk_ge(ctx, diff, mk_int(178)));
        return opt;
    };

    // objective: maximize -(b + a)
    auto mk_neg_sum = [&]() {
        Z3_ast args[] = { b, a };
        return Z3_mk_unary_minus(ctx, Z3_mk_add(ctx, 2, args));
    };

    // Run 1: three objectives
    Z3_optimize opt3 = mk_opt();
    unsigned idx_max_expr_3 = Z3_optimize_maximize(ctx, opt3, mk_neg_sum());
    Z3_optimize_maximize(ctx, opt3, b);
    unsigned idx_min_a_3 = Z3_optimize_minimize(ctx, opt3, a);
    ENSURE(Z3_optimize_check(ctx, opt3, 0, nullptr) == Z3_L_TRUE);

    // Run 2: two objectives, without (maximize b)
    Z3_optimize opt2 = mk_opt();
    unsigned idx_max_expr_2 = Z3_optimize_maximize(ctx, opt2, mk_neg_sum());
    unsigned idx_min_a_2 = Z3_optimize_minimize(ctx, opt2, a);
    ENSURE(Z3_optimize_check(ctx, opt2, 0, nullptr) == Z3_L_TRUE);

    // The shared objectives must have the same optimal values.
    // Copy strings immediately since Z3_ast_to_string reuses an internal buffer.
    std::string val_max3 = Z3_ast_to_string(ctx, Z3_optimize_get_lower(ctx, opt3, idx_max_expr_3));
    std::string val_max2 = Z3_ast_to_string(ctx, Z3_optimize_get_lower(ctx, opt2, idx_max_expr_2));
    std::cout << "maximize expr with 3 obj: " << val_max3 << ", with 2 obj: " << val_max2 << std::endl;
    ENSURE(val_max3 == val_max2);

    std::string val_min3 = Z3_ast_to_string(ctx, Z3_optimize_get_upper(ctx, opt3, idx_min_a_3));
    std::string val_min2 = Z3_ast_to_string(ctx, Z3_optimize_get_upper(ctx, opt2, idx_min_a_2));
    std::cout << "minimize a with 3 obj: " << val_min3 << ", with 2 obj: " << val_min2 << std::endl;
    ENSURE(val_min3 == val_min2);

    Z3_optimize_dec_ref(ctx, opt3);
    Z3_optimize_dec_ref(ctx, opt2);
    Z3_del_context(ctx);
    std::cout << "box independent objectives test passed" << std::endl;
}

// Regression test for issue #10465:
// duplicate minimize objectives must not trigger an LP assertion in debug mode.
void tst_opt_dup_min() {
    Z3_config cfg = Z3_mk_config();
    Z3_context ctx = Z3_mk_context(cfg);
    Z3_del_config(cfg);

    Z3_sort bool_sort = Z3_mk_bool_sort(ctx);
    Z3_sort real_sort = Z3_mk_real_sort(ctx);
    Z3_ast x = Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, "x"), bool_sort);
    Z3_ast i = Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, "i"), real_sort);
    Z3_ast o = Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, "o"), real_sort);
    Z3_ast n = Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, "n"), real_sort);
    Z3_ast zero = Z3_mk_real(ctx, 0, 1);

    Z3_optimize opt = Z3_mk_optimize(ctx);
    Z3_optimize_inc_ref(ctx, opt);

    Z3_optimize_assert(ctx, opt, Z3_mk_lt(ctx, o, zero));
    Z3_ast neg_o = Z3_mk_unary_minus(ctx, o);
    Z3_ast disj[] = { x, Z3_mk_eq(ctx, i, neg_o) };
    Z3_ast conj[] = { Z3_mk_or(ctx, 2, disj), Z3_mk_lt(ctx, n, zero) };
    Z3_optimize_assert(ctx, opt, Z3_mk_and(ctx, 2, conj));

    Z3_ast neg_n = Z3_mk_unary_minus(ctx, n);
    Z3_optimize_minimize(ctx, opt, neg_n);
    Z3_optimize_minimize(ctx, opt, neg_n);
    Z3_optimize_minimize(ctx, opt, i);
    Z3_optimize_minimize(ctx, opt, o);

    ENSURE(Z3_optimize_check(ctx, opt, 0, nullptr) == Z3_L_TRUE);

    Z3_optimize_dec_ref(ctx, opt);
    Z3_del_context(ctx);
    std::cout << "duplicate minimize objective test passed" << std::endl;
}
