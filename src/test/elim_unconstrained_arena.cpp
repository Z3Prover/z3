/*++
Copyright (c) 2026 Microsoft Corporation
--*/
#include "ast/arena/rewrite_arena_bridge.h"
#include "ast/arith_decl_plugin.h"
#include "ast/bv_decl_plugin.h"
#include "ast/reg_decl_plugins.h"
#include "ast/simplifiers/elim_unconstrained_arena.h"
#include "model/model.h"
#include "smt/smt_solver.h"
#include "solver/solver.h"
#include <stdexcept>
#include <string>

namespace {

unsigned counter(elim_unconstrained_arena const& pass, char const* key) {
    statistics st;
    pass.collect_statistics(st);
    for (unsigned i = 0; i < st.size(); ++i)
        if (std::string(st.get_key(i)) == key) return st.get_uint_value(i);
    return 0;
}

void validate(ast_manager& m, base_dependent_expr_state& state, expr_ref_vector const& originals,
              lbool expected = l_true) {
    solver_ref solver = mk_smt_solver(m, params_ref(), symbol::null);
    for (unsigned i = 0; i < state.qtail(); ++i) solver->assert_expr(state[i].fml());
    scoped_rlimit budget(m.limit(), 2000000);
    ENSURE(solver->check_sat(0, nullptr) == expected);
    if (expected != l_true) return;
    model_ref model;
    solver->get_model(model);
    auto converter = state.model_trail().get_model_converter();
    if (converter) (*converter)(model);
    model->reset_eval_cache();
    for (expr* original : originals) {
        expr_ref value(m);
        ENSURE(model->eval_expr(original, value, true) && m.is_true(value));
    }
}

void cascading_models() {
    ast_manager m;
    reg_decl_plugins(m);
    bv_util bv(m);
    expr_ref x(m.mk_const("cascade_x", bv.mk_sort(8)), m), term(x, m);
    for (unsigned i = 0; i < 64; ++i) term = bv.mk_bv_not(term);
    expr_ref original(m.mk_eq(term, bv.mk_numeral(rational(13), 8)), m);
    base_dependent_expr_state state(m);
    state.add(dependent_expr(m, original, nullptr, nullptr));
    params_ref params;
    params.set_bool("arena_check", true);
    elim_unconstrained_arena pass(m, params, state);
    pass.reduce();
    ENSURE(is_uninterp_const(state[0].fml()));
    ENSURE(counter(pass, "arena-elim-unconstrained") == 65);
    expr_ref_vector originals(m);
    originals.push_back(original);
    validate(m, state, originals);
}

void orphan_cascade() {
    ast_manager m;
    reg_decl_plugins(m);
    arith_util arith(m);
    auto* integer = arith.mk_int();
    expr_ref x(m.mk_const("orphan_x", integer), m), y(m.mk_const("orphan_y", integer), m);
    func_decl_ref f(m.mk_func_decl(symbol("orphan_f"), integer, integer), m);
    expr_ref fy(m.mk_app(f.get(), y.get()), m), sum(arith.mk_add(x, fy), m);
    expr_ref_vector originals(m);
    originals.push_back(m.mk_eq(sum, arith.mk_int(7)));
    originals.push_back(m.mk_eq(y, arith.mk_int(4)));
    base_dependent_expr_state state(m);
    for (expr* original : originals) state.add(dependent_expr(m, original, nullptr, nullptr));
    params_ref params;
    params.set_bool("arena_check", true);
    elim_unconstrained_arena pass(m, params, state);
    pass.reduce();
    ENSURE(is_uninterp_const(state[0].fml()) && is_uninterp_const(state[1].fml()));
    ENSURE(counter(pass, "arena-elim-unconstrained") >= 3);
    ENSURE(counter(pass, "arena-elim-unconstrained.orphaned") > 0);
    validate(m, state, originals);
}

void sharing_and_prefix() {
    ast_manager m;
    reg_decl_plugins(m);
    arith_util arith(m);
    expr_ref x(m.mk_const("shared_x", arith.mk_int()), m);
    expr_ref_vector originals(m);
    originals.push_back(m.mk_eq(arith.mk_add(x, x), arith.mk_int(1)));
    base_dependent_expr_state repeated(m);
    repeated.add(dependent_expr(m, originals.get(0), nullptr, nullptr));
    elim_unconstrained_arena pass(m, params_ref(), repeated);
    pass.reduce();
    ENSURE(counter(pass, "arena-elim-unconstrained") == 0);
    validate(m, repeated, originals, l_false);

    originals.reset();
    originals.push_back(m.mk_eq(x, arith.mk_int(0)));
    originals.push_back(m.mk_eq(x, arith.mk_int(1)));
    base_dependent_expr_state prefix(m);
    prefix.add(dependent_expr(m, originals.get(0), nullptr, nullptr));
    prefix.advance_qhead();
    prefix.add(dependent_expr(m, originals.get(1), nullptr, nullptr));
    elim_unconstrained_arena incremental(m, params_ref(), prefix);
    incremental.reduce();
    ENSURE(prefix[0].fml() == originals[0] && prefix[1].fml() == originals[1]);
    validate(m, prefix, originals, l_false);
}

void replay_and_limits() {
    ast_manager m;
    reg_decl_plugins(m);
    arith_util arith(m);
    expr_ref x(m.mk_const("replay_x", arith.mk_int()), m);
    expr_ref y(m.mk_const("replay_y", arith.mk_int()), m);
    expr_ref sum(arith.mk_add(x, y), m);
    expr_ref original(m.mk_eq(sum, arith.mk_int(5)), m);
    base_dependent_expr_state state(m);
    state.add(dependent_expr(m, original, nullptr, nullptr));
    params_ref params;
    params.set_uint("arena_max_steps", 1);
    elim_unconstrained_arena pass(m, params, state);
    bool limited = false;
    try { pass.reduce(); }
    catch (rewriter_exception const&) { limited = true; }
    ENSURE(limited && state[0].fml() == original);
    params.set_uint("arena_max_steps", 100);
    pass.updt_params(params);
    pass.reduce();
    expr_ref_vector originals(m);
    originals.push_back(original);
    validate(m, state, originals);
    state.advance_qhead();
    originals.push_back(m.mk_eq(x, arith.mk_int(1)));
    originals.push_back(m.mk_eq(y, arith.mk_int(1)));
    state.add(dependent_expr(m, originals.get(1), nullptr, nullptr));
    state.add(dependent_expr(m, originals.get(2), nullptr, nullptr));
    expr_ref_vector assumptions(m);
    state.replay(state.qhead(), assumptions);
    pass.reduce();
    validate(m, state, originals, l_false);
}

void changes_and_proof_guard() {
    ast_manager m;
    reg_decl_plugins(m);
    arena::rewrite_arena a(m);
    arena::rewrite_arena_bridge bridge(a);
    expr_ref x(m.mk_const("use_x", m.mk_bool_sort()), m), y(m.mk_const("use_y", m.mk_bool_sort()), m);
    expr_ref conjunction(m.mk_and(x, y), m);
    auto parent = bridge.import_expr(conjunction), child = bridge.import_expr(x);
    unsigned first = a.add_root(parent);
    a.add_root(child);
    auto mark = a.mark();
    a.remove_root(first);
    vector<arena::rewrite_arena::node_id> changes;
    a.query_changes(mark, changes);
    ENSURE(changes.contains(child) && a.query_uses(child) == 1 && a.check_query_state());
    a.rollback(mark);
    a.query_changes(mark, changes);
    ENSURE(changes.empty() && a.query_uses(child) == 2 && a.check_query_state());

    ast_manager proofs(ast_config{PGM_ENABLED});
    reg_decl_plugins(proofs);
    arena::rewrite_arena protected_arena(proofs);
    auto p = protected_arena.mk_app(proofs.mk_fresh_func_decl("p", 0, nullptr, proofs.mk_bool_sort()), {});
    auto q = protected_arena.mk_app(proofs.mk_fresh_func_decl("q", 0, nullptr, proofs.mk_bool_sort()), {});
    bool rejected = false;
    try { protected_arena.eliminate(p, q); }
    catch (std::invalid_argument const&) { rejected = true; }
    ENSURE(rejected && !protected_arena.is_replaced(p));
}
}

void tst_elim_unconstrained_arena() {
    cascading_models();
    orphan_cascade();
    sharing_and_prefix();
    replay_and_limits();
    changes_and_proof_guard();
}
