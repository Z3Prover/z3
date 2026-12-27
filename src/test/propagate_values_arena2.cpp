/*++
Copyright (c) 2026 Microsoft Corporation
--*/
#include "ast/simplifiers/propagate_values_arena2.h"
#include "ast/arith_decl_plugin.h"
#include "ast/reg_decl_plugins.h"
#include "ast/proofs/proof_checker.h"
#include "model/model.h"
#include "smt/smt_solver.h"
#include "solver/solver.h"
#include <string>

namespace {

double counter(propagate_values_arena2 const& pass, char const* key) {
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
        if (m.proofs_enabled()) {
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

void reverse_chain(bool proofs) {
    ast_manager m(ast_config{proofs ? PGM_ENABLED : PGM_DISABLED});
    reg_decl_plugins(m);
    scoped_rlimit budget(m.limit(), 10000000);
    arith_util arith(m);
    expr_ref_vector xs(m), original(m);
    for (unsigned i = 0; i <= 48; ++i)
        xs.push_back(m.mk_const(symbol(("chain" + std::to_string(i)).c_str()), arith.mk_int()));
    base_dependent_expr_state state(m);
    for (unsigned i = 48; i > 0; --i) {
        expr_ref rhs(arith.mk_add(xs.get(i - 1), arith.mk_int(1)), m);
        original.push_back(m.mk_eq(xs.get(i), rhs));
    }
    original.push_back(m.mk_eq(xs.get(0), arith.mk_int(0)));
    original.push_back(arith.mk_gt(xs.get(48), arith.mk_int(47)));
    for (expr* f : original) add(m, state, f);
    params_ref params;
    params.set_bool("arena_check", true);
    propagate_values_arena2 pass(m, params, state);
    pass.reduce();
    ENSURE(m.is_true(state[49].fml()));
    ENSURE(counter(pass, "arena-propagate-values-substitutions") >= 49);
    ENSURE(counter(pass, "arena-propagate-values-visits") < 2000);
    ENSURE(counter(pass, "arena-propagate-values-user-visits") < 1000);
    validate(m, state, original);
}

void compound_and_conflict(bool proofs, bool conflict, bool retained, bool nested = false) {
    ast_manager m(ast_config{proofs ? PGM_ENABLED : PGM_DISABLED});
    reg_decl_plugins(m);
    scoped_rlimit budget(m.limit(), 3000000);
    arith_util arith(m);
    expr_ref x(m.mk_const("x", arith.mk_int()), m);
    func_decl_ref f(m.mk_func_decl(symbol("f"), arith.mk_int(), arith.mk_int()), m);
    expr_ref fx(m.mk_app(f.get(), x.get()), m);
    expr_ref f1(m.mk_app(f.get(), arith.mk_int(1)), m);
    if (nested) {
        fx = m.mk_app(f.get(), fx.get());
        f1 = m.mk_app(f.get(), f1.get());
    }
    expr_ref_vector original(m);
    original.push_back(m.mk_eq(fx, arith.mk_int(2)));
    original.push_back(arith.mk_gt(f1, arith.mk_int(conflict ? 2 : 1)));
    original.push_back(m.mk_eq(x, arith.mk_int(1)));
    if (retained) original.push_back(arith.mk_lt(fx, arith.mk_int(3)));
    base_dependent_expr_state state(m);
    for (expr* e : original) add(m, state, e);
    propagate_values_arena2 pass(m, params_ref(), state);
    pass.reduce();
    ENSURE(conflict ? state.inconsistent() : m.is_true(state[1].fml()));
    validate(m, state, original);

}

void boolean_facts(bool proofs) {
    ast_manager m(ast_config{proofs ? PGM_ENABLED : PGM_DISABLED});
    reg_decl_plugins(m);
    scoped_rlimit budget(m.limit(), 3000000);
    expr_ref p(m.mk_const("p", m.mk_bool_sort()), m), q(m.mk_const("q", m.mk_bool_sort()), m);
    expr_ref equality(m.mk_eq(p, q), m), negative(m.mk_not(p), m);
    expr_ref_vector original(m);
    original.push_back(equality);
    original.push_back(m.mk_or(equality, q));
    original.push_back(negative);
    original.push_back(m.mk_or(negative, q));
    base_dependent_expr_state state(m);
    for (expr* e : original) add(m, state, e);
    propagate_values_arena2 pass(m, params_ref(), state);
    pass.reduce();
    ENSURE(m.is_true(state[1].fml()) && m.is_true(state[3].fml()));
    validate(m, state, original);

    for (bool positive : {false, true}) {
        base_dependent_expr_state literals(m);
        original.reset();
        original.push_back(positive ? p.get() : negative.get());
        original.push_back(m.mk_or(original.get(0), q));
        for (expr* e : original) add(m, literals, e);
        propagate_values_arena2 literal_pass(m, params_ref(), literals);
        literal_pass.reduce();
        ENSURE(m.is_true(literals[1].fml()));
        validate(m, literals, original);
    }
}

void retained_arithmetic_conflict(bool proofs) {
    ast_manager m(ast_config{proofs ? PGM_ENABLED : PGM_DISABLED});
    reg_decl_plugins(m);
    scoped_rlimit budget(m.limit(), 3000000);
    arith_util arith(m);
    expr_ref x(m.mk_const("x", arith.mk_int()), m);
    expr_ref sum(arith.mk_add(x, arith.mk_int(1)), m);
    expr_ref_vector original(m);
    original.push_back(m.mk_eq(sum, arith.mk_int(3)));
    original.push_back(arith.mk_gt(sum, arith.mk_int(2)));
    original.push_back(m.mk_eq(x, arith.mk_int(1)));
    base_dependent_expr_state state(m);
    for (expr* e : original) add(m, state, e);
    propagate_values_arena2 pass(m, params_ref(), state);
    pass.reduce();
    ENSURE(state.inconsistent());
    validate(m, state, original);
}

void dependencies_and_prefix(bool proofs) {
    ast_manager m(ast_config{proofs ? PGM_ENABLED : PGM_DISABLED});
    reg_decl_plugins(m);
    scoped_rlimit budget(m.limit(), 3000000);
    arith_util arith(m);
    expr_ref x(m.mk_const("x", arith.mk_int()), m), y(m.mk_const("y", arith.mk_int()), m);
    expr_ref z(m.mk_const("z", arith.mk_int()), m);
    expr_ref a(m.mk_const("a", m.mk_bool_sort()), m), b(m.mk_const("b", m.mk_bool_sort()), m);
    expr_ref unrelated(m.mk_const("unrelated", m.mk_bool_sort()), m);
    expr_ref_vector original(m);
    original.push_back(m.mk_eq(x, arith.mk_int(1)));
    expr_ref sum(arith.mk_add(x, arith.mk_int(2)), m);
    original.push_back(m.mk_eq(y, sum));
    original.push_back(arith.mk_gt(z, arith.mk_int(0)));
    base_dependent_expr_state state(m);
    add(m, state, original.get(0), a);
    state.advance_qhead();
    add(m, state, original.get(1), b);
    add(m, state, original.get(2), unrelated);
    propagate_values_arena2 pass(m, params_ref(), state);
    pass.reduce();
    ENSURE(state[0].fml() == original[0]);
    expr_ref expected(m.mk_eq(y, arith.mk_int(3)), m);
    ENSURE(state[1].fml() == expected);
    ptr_vector<expr> leaves;
    m.linearize(state[1].dep(), leaves);
    ENSURE(leaves.size() == 2 && leaves.contains(a) && leaves.contains(b));
    ENSURE(!leaves.contains(unrelated));
    validate(m, state, original);

    base_dependent_expr_state conflict(m);
    add(m, conflict, original.get(1), b);
    conflict.advance_qhead();
    add(m, conflict, original.get(0), a);
    expr_ref wrong(m.mk_eq(y, arith.mk_int(4)), m);
    add(m, conflict, wrong);
    propagate_values_arena2 prefix_conflict(m, params_ref(), conflict);
    prefix_conflict.reduce();
    ENSURE(conflict[0].fml() == original[1] && conflict.inconsistent());
    expr_ref_vector contradictory(m);
    contradictory.push_back(original.get(1));
    contradictory.push_back(original.get(0));
    contradictory.push_back(wrong);
    validate(m, conflict, contradictory);
}

void limits_and_noop() {
    ast_manager m;
    reg_decl_plugins(m);
    scoped_rlimit budget(m.limit(), 3000000);
    arith_util arith(m);
    expr_ref x(m.mk_const("x", arith.mk_int()), m);
    expr_ref_vector original(m);
    original.push_back(m.mk_eq(x, arith.mk_int(1)));
    original.push_back(arith.mk_gt(x, arith.mk_int(0)));
    base_dependent_expr_state state(m);
    for (expr* f : original) add(m, state, f);
    params_ref params;
    propagate_values_arena2 pass(m, params, state);
    for (unsigned limit : {0u, 1u}) {
        params.set_uint("arena_max_steps", limit);
        pass.updt_params(params);
        bool limited = false;
        try { pass.reduce(); } catch (rewriter_exception const&) { limited = true; }
        ENSURE(limited && state[0].fml() == original[0] && state[1].fml() == original[1]);
    }
    m.limit().cancel();
    bool cancelled = false;
    try { pass.reduce(); } catch (rewriter_exception const&) { cancelled = true; }
    m.limit().reset_cancel();
    ENSURE(cancelled && state[0].fml() == original[0] && state[1].fml() == original[1]);
    params.set_uint("arena_max_steps", 100);
    pass.updt_params(params);
    pass.reduce();
    ENSURE(m.is_true(state[1].fml()));
    validate(m, state, original);
    pass.reset_statistics();
    pass.reduce();
    ENSURE(counter(pass, "arena-propagate-values-substitutions") == 0);

    base_dependent_expr_state plain(m);
    expr_ref formula(arith.mk_gt(arith.mk_add(x, arith.mk_int(0)), arith.mk_int(0)), m);
    add(m, plain, formula);
    propagate_values_arena2 no_facts(m, params_ref(), plain);
    no_facts.reduce();
    ENSURE(plain[0].fml() == formula);

    base_dependent_expr_state open(m);
    for (expr* f : original) add(m, open, f);
    expr_ref free(m.mk_eq(m.mk_var(0, arith.mk_int()), arith.mk_int(7)), m);
    add(m, open, free);
    propagate_values_arena2 guarded(m, params_ref(), open);
    guarded.reduce();
    ENSURE(open[0].fml() == original[0] && open[1].fml() == original[1] && open[2].fml() == free);
    ENSURE(counter(guarded, "arena-propagate-values-skipped") == 1);
}

}

void tst_propagate_values_arena2() {
    for (bool proofs : {false, true}) {
        reverse_chain(proofs);
        for (bool retained : {false, true}) {
            compound_and_conflict(proofs, false, retained);
            compound_and_conflict(proofs, true, retained);
        }
        compound_and_conflict(proofs, false, true, true);
        boolean_facts(proofs);
        retained_arithmetic_conflict(proofs);
        dependencies_and_prefix(proofs);
    }
    limits_and_noop();
}
