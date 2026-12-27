/*++
Copyright (c) 2026 Microsoft Corporation
--*/
#include "ast/simplifiers/solve_context_eqs_arena2.h"
#include "ast/arena2/arena2_solve_eqs_plugin.h"
#include "ast/arena2/rewrite_arena2.h"
#include "ast/arith_decl_plugin.h"
#include "ast/ast_pp.h"
#include "ast/bv_decl_plugin.h"
#include "ast/reg_decl_plugins.h"
#include "ast/proofs/proof_checker.h"
#include "model/model.h"
#include "smt/smt_solver.h"
#include "solver/solver.h"
#include <string>

namespace {

double counter(solve_context_eqs_arena2 const& pass, char const* key) {
    statistics st;
    pass.collect_statistics(st);
    for (unsigned i = 0; i < st.size(); ++i)
        if (std::string(st.get_key(i)) == key)
            return st.is_uint(i) ? st.get_uint_value(i) : st.get_double_value(i);
    return 0;
}

void add(ast_manager& m, base_dependent_expr_state& state, expr* f, expr* label = nullptr) {
    proof_ref p(m);
    if (m.proofs_enabled()) p = m.mk_asserted(f);
    state.add(dependent_expr(m, f, p, label ? m.mk_leaf(label) : nullptr));
}

void validate(ast_manager& m, base_dependent_expr_state& state, expr_ref_vector const& original) {
    expr_ref_vector result(m);
    for (unsigned i = 0; i < state.qtail(); ++i) {
        result.push_back(state[i].fml());
        if (!m.proofs_enabled()) continue;
        ENSURE(state[i].pr() && m.get_fact(state[i].pr()) == state[i].fml());
        proof_checker checker(m);
        expr_ref_vector conditions(m);
        ENSURE(checker.check(state[i].pr(), conditions));
        for (expr* condition : conditions) {
            solver_ref s = mk_smt_solver(m, params_ref(), symbol::null);
            s->assert_expr(m.mk_not(condition));
            ENSURE(s->check_sat(0, nullptr) == l_false);
        }
    }
    expr_ref before(m.mk_and(original), m), after(m.mk_and(result), m);
    solver_ref s = mk_smt_solver(m, params_ref(), symbol::null);
    s->assert_expr(m.mk_not(m.mk_eq(before, after)));
    ENSURE(s->check_sat(0, nullptr) == l_false);
    s = mk_smt_solver(m, params_ref(), symbol::null);
    for (expr* f : result) s->assert_expr(f);
    lbool status = s->check_sat(0, nullptr);
    ENSURE(status != l_undef);
    if (status == l_true) {
        model_ref model;
        s->get_model(model);
        for (expr* f : original) {
            expr_ref value(m);
            ENSURE(model->eval_expr(f, value, true) && m.is_true(value));
        }
    }
}

void run(ast_manager& m, expr* formula, expr* expected = nullptr) {
    base_dependent_expr_state state(m);
    add(m, state, formula);
    params_ref params;
    params.set_bool("arena_check", true);
    solve_context_eqs_arena2 pass(m, params, state);
    pass.reduce();
    if (expected && state[0].fml() != expected) {
        std::cerr << "input: " << mk_pp(formula, m) << "\nactual: " << mk_pp(state[0].fml(), m)
                  << "\nexpected: " << mk_pp(expected, m) << "\n";
        ENSURE(false);
    }
    ENSURE(counter(pass, "arena-context-gates-after") <= counter(pass, "arena-context-gates-before"));
    ENSURE(counter(pass, "arena-context-nodes-after") <= counter(pass, "arena-context-nodes-before"));
    ENSURE(counter(pass, "arena-context-edges-after") <= counter(pass, "arena-context-edges-before"));
    expr_ref_vector original(m);
    original.push_back(formula);
    validate(m, state, original);
}

void boolean_contexts(bool proofs) {
    ast_manager m(ast_config{proofs ? PGM_ENABLED : PGM_DISABLED});
    reg_decl_plugins(m);
    scoped_rlimit budget(m.limit(), 10000000);
    expr_ref p(m.mk_const("p", m.mk_bool_sort()), m), q(m.mk_const("q", m.mk_bool_sort()), m);
    expr_ref r(m.mk_const("r", m.mk_bool_sort()), m), np(m.mk_not(p), m);
    expr_ref inner(m.mk_and(p, q), m), input(m.mk_or(p, inner), m);
    run(m, input, p);
    inner = m.mk_or(np, q);
    input = m.mk_and(p, inner);
    expr_ref expected(m.mk_and(p, q), m);
    run(m, input, expected);
    expr_ref yes(m.mk_and(p, q), m), no(m.mk_or(p, r), m);
    input = m.mk_ite(p, yes, no);
    expected = m.mk_ite(p, q, r);
    run(m, input, expected);
    input = m.mk_ite(p, yes, yes);
    run(m, input, yes);
    input = m.mk_implies(p, inner);
    run(m, input);
    input = m.mk_not(m.mk_and(p, m.mk_or(np, q)));
    run(m, input);
    func_decl_ref f(m.mk_func_decl(symbol("f"), m.mk_bool_sort(), m.mk_bool_sort()), m);
    expr_ref fp(m.mk_app(f.get(), p.get()), m), ft(m.mk_app(f.get(), m.mk_true()), m);
    expr_ref eq(m.mk_eq(fp, ft), m);
    input = m.mk_and(p, eq);
    run(m, input, p);
    input = m.mk_eq(fp, p);
    run(m, input, input);
}

void equations(bool proofs) {
    ast_manager m(ast_config{proofs ? PGM_ENABLED : PGM_DISABLED});
    reg_decl_plugins(m);
    scoped_rlimit budget(m.limit(), 10000000);
    arith_util arith(m);
    bv_util bv(m);
    expr_ref x(m.mk_const("x", arith.mk_int()), m), y(m.mk_const("y", arith.mk_int()), m);
    expr_ref one(arith.mk_int(1), m), two(arith.mk_int(2), m), zero(arith.mk_int(0), m);
    expr_ref guard(m.mk_eq(x, one), m), test(arith.mk_gt(x, zero), m);
    expr_ref input(m.mk_and(guard, test), m);
    run(m, input, guard);
    expr_ref sum(arith.mk_add(x, one), m), equation(m.mk_eq(sum, two), m);
    input = m.mk_and(equation, m.mk_eq(x, one));
    run(m, input, guard);
    func_decl_ref f(m.mk_func_decl(symbol("f"), arith.mk_int(), arith.mk_int()), m);
    expr_ref fx(m.mk_app(f.get(), x.get()), m);
    expr_ref neg_y(arith.mk_uminus(y), m), f_neg_y(m.mk_app(f.get(), neg_y.get()), m);
    sum = arith.mk_add(x, y);
    equation = m.mk_eq(sum, zero);
    input = m.mk_and(equation, m.mk_eq(fx, f_neg_y));
    run(m, input, equation);
    expr_ref n_guard(m.mk_not(guard), m), n_test(m.mk_not(test), m);
    input = m.mk_or(n_guard, n_test);
    run(m, input, n_guard);
    expr_ref xy(arith.mk_add(y, one), m), yx(arith.mk_add(x, one), m);
    expr_ref a(m.mk_eq(x, xy), m), b(m.mk_eq(y, yx), m);
    input = m.mk_and(a, b, test);
    run(m, input, m.mk_false());
    expr_ref modulus(arith.mk_mod(x, arith.mk_int(3)), m);
    guard = m.mk_eq(modulus, one);
    input = m.mk_and(guard, m.mk_eq(x, one));
    run(m, input);
    expr_ref v(m.mk_const("v", bv.mk_sort(8)), m);
    expr_ref v1(bv.mk_numeral(rational(1), 8), m), v4(bv.mk_numeral(rational(4), 8), m);
    expr_ref v5(bv.mk_numeral(rational(5), 8), m);
    sum = bv.mk_bv_add(v, v1);
    guard = m.mk_eq(sum, v5);
    input = m.mk_and(guard, m.mk_eq(v, v4));
    expr_ref v_eq(m.mk_eq(v, v4), m);
    run(m, input, v_eq);
}

void cost_and_sharing(bool proofs) {
    ast_manager m(ast_config{proofs ? PGM_ENABLED : PGM_DISABLED});
    reg_decl_plugins(m);
    scoped_rlimit budget(m.limit(), 10000000);
    arith_util arith(m);
    expr_ref x(m.mk_const("x", arith.mk_int()), m), y(m.mk_const("y", arith.mk_int()), m);
    func_decl_ref f(m.mk_func_decl(symbol("f"), arith.mk_int(), arith.mk_int()), m);
    expr_ref fx(m.mk_app(f.get(), x.get()), m);
    expr_ref one(arith.mk_int(1), m), zero(arith.mk_int(0), m);
    expr_ref guard(m.mk_eq(x, one), m), positive(arith.mk_gt(fx, zero), m);
    expr_ref input(m.mk_and(guard, positive), m);
    base_dependent_expr_state state(m);
    add(m, state, input);
    add(m, state, positive);
    solve_context_eqs_arena2 pass(m, params_ref(), state);
    pass.reduce();
    if (state[0].fml() != input || state[1].fml() != positive) {
        std::cerr << "shared: " << mk_pp(state[0].fml(), m) << "\nother: " << mk_pp(state[1].fml(), m) << "\n";
        statistics st;
        pass.collect_statistics(st);
        st.display_smt2(std::cerr);
    }
    ENSURE(state[0].fml() == input && state[1].fml() == positive);
    ENSURE(counter(pass, "arena-context-rejected") == 1);
    expr_ref_vector original(m);
    original.push_back(input); original.push_back(positive);
    validate(m, state, original);

    expr_ref large(arith.mk_add(y, arith.mk_int(2)), m);
    for (unsigned i = 0; i < 4; ++i) large = m.mk_app(f.get(), large.get());
    guard = m.mk_eq(x, large);
    expr_ref test(arith.mk_gt(x, zero), m);
    input = m.mk_and(guard, test);
    run(m, input);
}

void dependencies_and_prefix(bool proofs) {
    ast_manager m(ast_config{proofs ? PGM_ENABLED : PGM_DISABLED});
    reg_decl_plugins(m);
    scoped_rlimit budget(m.limit(), 10000000);
    expr_ref p(m.mk_const("p", m.mk_bool_sort()), m), q(m.mk_const("q", m.mk_bool_sort()), m);
    expr_ref a(m.mk_const("a", m.mk_bool_sort()), m), b(m.mk_const("b", m.mk_bool_sort()), m);
    expr_ref first(m.mk_and(p, m.mk_or(m.mk_not(p), q)), m);
    expr_ref second(m.mk_and(q, m.mk_or(m.mk_not(q), p)), m);
    base_dependent_expr_state state(m);
    add(m, state, first, a);
    state.advance_qhead();
    add(m, state, second, b);
    solve_context_eqs_arena2 pass(m, params_ref(), state);
    pass.reduce();
    ENSURE(state[0].fml() == first && state[1].fml() != second);
    ptr_vector<expr> leaves;
    m.linearize(state[1].dep(), leaves);
    ENSURE(leaves.size() == 1 && leaves.contains(b));
    expr_ref_vector original(m);
    original.push_back(first); original.push_back(second);
    validate(m, state, original);

    base_dependent_expr_state duplicate(m);
    add(m, duplicate, first);
    add(m, duplicate, first);
    solve_context_eqs_arena2 duplicates(m, params_ref(), duplicate);
    duplicates.reduce();
    ENSURE(duplicate[0].fml() == duplicate[1].fml() && duplicate[0].fml() != first);
    original.reset();
    original.push_back(first); original.push_back(first);
    validate(m, duplicate, original);
}

void dual_extraction() {
    ast_manager m;
    reg_decl_plugins(m);
    scoped_rlimit budget(m.limit(), 10000000);
    arith_util arith(m);
    expr_ref p(m.mk_const("p", m.mk_bool_sort()), m), np(m.mk_not(p), m);
    expr_ref x(m.mk_const("x", arith.mk_int()), m);
    expr_ref eq1(m.mk_eq(x, arith.mk_int(1)), m), eq2(m.mk_eq(x, arith.mk_int(2)), m);
    for (bool dual : {false, true}) for (unsigned permutation = 0; permutation < 8; ++permutation) {
        expr* g1 = permutation & 1 ? np.get() : p.get();
        expr* g2 = permutation & 1 ? p.get() : np.get();
        expr_ref l(m), r(m), input(m);
        expr* l_args[] = {permutation & 2 ? eq1.get() : g1, permutation & 2 ? g1 : eq1.get()};
        expr* r_args[] = {permutation & 4 ? eq2.get() : g2, permutation & 4 ? g2 : eq2.get()};
        l = dual ? m.mk_or(l_args[0], l_args[1]) : m.mk_and(l_args[0], l_args[1]);
        r = dual ? m.mk_or(r_args[0], r_args[1]) : m.mk_and(r_args[0], r_args[1]);
        input = dual ? m.mk_and(l, r) : m.mk_or(l, r);
        arena2::rewrite_arena a(m);
        arena2::rewrite_arena_bridge bridge(a);
        arena2::rewrite_builder b(a);
        auto n = bridge.import_expr(input);
        scoped_ptr_vector<arena2::solve_eqs_plugin> plugins;
        arena2::register_solve_eqs_plugins(plugins);
        bool found = false;
        for (auto* plugin : plugins) {
            vector<arena2::solve_eqs_plugin::candidate> choices;
            plugin->get_candidates(b, n, choices);
            for (auto const& c : choices) {
                if (c.condition == arena2::node_id{}) continue;
                symbol rule;
                auto result = bridge.export_expr(plugin->solve(b, n, c, rule));
                expr_ref equality(m.mk_eq(x, result), m);
                solver_ref s = mk_smt_solver(m, params_ref(), symbol::null);
                s->assert_expr(m.mk_not(m.mk_eq(input, equality)));
                ENSURE(s->check_sat(0, nullptr) == l_false);
                found = true;
            }
        }
        ENSURE(found);
    }
}

void limits() {
    ast_manager m;
    reg_decl_plugins(m);
    scoped_rlimit budget(m.limit(), 10000000);
    expr_ref p(m.mk_const("p", m.mk_bool_sort()), m);
    expr_ref formula(m.mk_and(p, m.mk_or(m.mk_not(p), m.mk_true())), m);
    base_dependent_expr_state state(m);
    add(m, state, formula);
    solve_context_eqs_arena2 pass(m, params_ref(), state);
    for (char const* key : {"arena_max_steps", "arena_context_max_visits"}) {
        params_ref params;
        params.set_uint(key, 0);
        pass.updt_params(params);
        bool limited = false;
        try { pass.reduce(); } catch (rewriter_exception const&) { limited = true; }
        ENSURE(limited && state[0].fml() == formula);
        params.set_uint(key, 200000);
        pass.updt_params(params);
    }
    params_ref params;
    params.set_uint("arena_context_max_nodes", 1);
    pass.updt_params(params);
    pass.reduce();
    ENSURE(state[0].fml() == formula && counter(pass, "arena-context-limited") == 1);
    params.set_uint("arena_context_max_nodes", 20000);
    pass.updt_params(params);
    m.limit().cancel();
    bool cancelled = false;
    try { pass.reduce(); } catch (rewriter_exception const&) { cancelled = true; }
    m.limit().reset_cancel();
    ENSURE(cancelled && state[0].fml() == formula);
    pass.reduce();
    ENSURE(state[0].fml() == p);
    base_dependent_expr_state open(m);
    expr_ref free(m.mk_var(0, m.mk_bool_sort()), m);
    add(m, open, formula); add(m, open, free);
    solve_context_eqs_arena2 guarded(m, params_ref(), open);
    guarded.reduce();
    ENSURE(open[0].fml() == formula && counter(guarded, "arena-context-skipped") == 1);
}

}

void tst_solve_context_eqs_arena2() {
    for (bool proofs : {false, true}) {
        boolean_contexts(proofs);
        equations(proofs);
        cost_and_sharing(proofs);
        dependencies_and_prefix(proofs);
    }
    dual_extraction();
    limits();
}
