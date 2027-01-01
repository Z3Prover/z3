/*++
Copyright (c) 2026 Microsoft Corporation
--*/
#include "ast/arena/rewrite_arena.h"
#include "ast/arith_decl_plugin.h"
#include "ast/bv_decl_plugin.h"
#include "ast/for_each_expr.h"
#include "ast/reg_decl_plugins.h"
#include "ast/simplifiers/elim_unconstrained.h"
#include "ast/simplifiers/elim_unconstrained_arena.h"
#include "cmd_context/cmd_context.h"
#include "parsers/smt2/smt2parser.h"
#include "solver/simplifier_solver.h"
#include "tactic/core/arena_simplify_tactic.h"
#include "model/model.h"
#include "smt/smt_solver.h"
#include "solver/solver.h"
#include <set>
#include <sstream>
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

// Names of the uninterpreted constants in the formulas, including binder bodies and patterns.
std::set<std::string> constants(base_dependent_expr_state& state) {
    std::set<std::string> result;
    ptr_buffer<expr> todo;
    expr_mark seen;
    for (unsigned i = 0; i < state.qtail(); ++i) todo.push_back(state[i].fml());
    while (!todo.empty()) {
        expr* e = todo.back();
        todo.pop_back();
        if (seen.is_marked(e)) continue;
        seen.mark(e);
        if (is_uninterp_const(e)) result.insert(to_app(e)->get_decl()->get_name().str());
        if (is_app(e)) for (expr* arg : *to_app(e)) todo.push_back(arg);
        else if (is_quantifier(e)) {
            auto* q = to_quantifier(e);
            todo.push_back(q->get_expr());
            for (unsigned k = 0; k < q->get_num_patterns(); ++k) todo.push_back(q->get_pattern(k));
            for (unsigned k = 0; k < q->get_num_no_patterns(); ++k) todo.push_back(q->get_no_pattern(k));
        }
    }
    return result;
}

struct fixture_result {
    std::set<std::string> eliminated;
    bool changed = false;
};

// Runs one pass on a fixture whose first `prefix` assertions are already processed, then checks
// satisfiability and, when satisfiable, that the reconstructed model satisfies the input.
fixture_result run_fixture(char const* text, bool arena, unsigned prefix, lbool expected,
                           std::function<void(base_dependent_expr_state&)> const& check = nullptr) {
    ast_manager m;
    reg_decl_plugins(m);
    cmd_context ctx(false, &m);
    std::istringstream stream(text);
    ENSURE(parse_smt2_commands(ctx, stream));
    expr_ref_vector originals(m);
    originals.append(ctx.assertions().size(), ctx.assertions().data());
    base_dependent_expr_state state(m);
    for (unsigned i = 0; i < originals.size(); ++i) {
        state.add(dependent_expr(m, originals.get(i), nullptr, nullptr));
        if (i + 1 == prefix) state.advance_qhead();
    }
    auto before = constants(state);
    scoped_ptr<dependent_expr_simplifier> pass;
    if (arena) pass = alloc(elim_unconstrained_arena, m, params_ref(), state);
    else pass = alloc(elim_unconstrained, m, state);
    pass->reduce();
    fixture_result result;
    for (unsigned i = 0; i < originals.size(); ++i) result.changed |= state[i].fml() != originals.get(i);
    auto after = constants(state);
    for (auto const& name : before)
        if (!after.count(name)) result.eliminated.insert(name);
    if (check) check(state);
    validate(m, state, originals, expected);
    return result;
}

// Both passes must accept the same candidates: they eliminate the same constants, and each
// output is equisatisfiable with a model that reconstructs to a model of the input.
std::set<std::string> differential(char const* text, lbool expected, unsigned prefix = 0,
                                   std::function<void(base_dependent_expr_state&)> const& check = nullptr) {
    auto legacy = run_fixture(text, false, prefix, expected, check);
    auto arena = run_fixture(text, true, prefix, expected, check);
    ENSURE(legacy.eliminated == arena.eliminated);
    return arena.eliminated;
}

void binder_scope() {
    // Only the constant under the binder is disabled, not the whole formula.
    auto eliminated = differential(R"(
        (declare-const x (_ BitVec 8)) (declare-const c Int) (declare-fun p (Int Int) Bool)
        (assert (and (= (bvnot x) #x03) (forall ((y Int)) (p y c)))))", l_true);
    ENSURE(eliminated.count("x") && !eliminated.count("c"));
    // A single occurrence under a binder is not unconstrained.
    eliminated = differential(R"(
        (declare-const c (_ BitVec 8)) (declare-fun p ((_ BitVec 8)) Bool)
        (assert (forall ((y (_ BitVec 8))) (p (bvadd y (bvnot c))))))", l_true);
    ENSURE(eliminated.empty());
    eliminated = differential(R"(
        (declare-const x (_ BitVec 8)) (declare-fun q ((_ BitVec 8) Int) Bool)
        (assert (= (bvnot x) #x03)) (assert (forall ((y Int)) (q x y))))", l_true);
    ENSURE(!eliminated.count("x"));
    // A constant that occurs only in a pattern stays, and the pattern is preserved.
    eliminated = differential(R"(
        (declare-const x (_ BitVec 8)) (declare-const c Int)
        (declare-fun p (Int) Bool) (declare-fun g (Int Int) Int)
        (assert (and (= (bvnot x) #x03) (forall ((y Int)) (! (p y) :pattern ((g y c)))))))", l_true, 0,
        [](base_dependent_expr_state& state) {
            unsigned patterns = 0;
            ptr_buffer<expr> todo;
            todo.push_back(state[0].fml());
            while (!todo.empty()) {
                expr* e = todo.back();
                todo.pop_back();
                if (is_app(e)) for (expr* arg : *to_app(e)) todo.push_back(arg);
                else if (is_quantifier(e)) patterns += to_quantifier(e)->get_num_patterns();
            }
            ENSURE(patterns == 1);
        });
    ENSURE(eliminated.count("x") && !eliminated.count("c"));
    eliminated = differential(R"(
        (declare-const z Int) (declare-const c Int)
        (assert (= (select (lambda ((i Int)) (+ i c)) 0) z)))", l_true);
    ENSURE(!eliminated.count("c"));
    eliminated = differential(R"(
        (declare-const x (_ BitVec 8)) (declare-const d Int) (declare-fun p (Int Int) Bool)
        (assert (and (= (bvnot x) #x03) (exists ((y Int)) (forall ((w Int)) (p w (+ y d)))))))", l_true);
    ENSURE(eliminated.count("x") && !eliminated.count("d"));
}

void recursive_functions_and_parameters() {
    // Symbols in recursive-function bodies are frozen.
    auto eliminated = differential(R"(
        (declare-const c Int) (declare-const e Int)
        (define-fun-rec r ((n Int)) Int (ite (<= n 0) c (r (- n 1))))
        (assert (= (r 3) 5)) (assert (> c e)))", l_true);
    ENSURE(!eliminated.count("c"));
    // A recursive function application has no inverse.
    eliminated = differential(R"(
        (declare-const c Int) (declare-const x Int)
        (define-fun-rec r ((n Int)) Int (ite (<= n 0) c (r (- n 1))))
        (assert (= (r x) 4)))", l_true);
    ENSURE(!eliminated.count("x"));
    // Declaration parameters are frozen: g and h stay interpreted by the model.
    differential(R"(
        (declare-fun g (Int) Int) (declare-const y Int)
        (assert (= (select (_ as-array g) 0) 3)) (assert (= (g y) 7)))", l_true);
    differential(R"(
        (declare-fun h (Int) Int) (declare-const a (Array Int Int))
        (assert (= (select ((_ map h) a) 0) 1)) (assert (= (h 2) 9)))", l_true);
    // A recursive definition added in a later scope freezes its body's symbols incrementally.
    for (bool arena : {false, true}) {
        ast_manager m;
        reg_decl_plugins(m);
        cmd_context ctx(false, &m);
        std::istringstream first("(declare-const x (_ BitVec 8)) (assert (= (bvnot x) #x03))");
        ENSURE(parse_smt2_commands(ctx, first));
        base_dependent_expr_state state(m);
        state.add(dependent_expr(m, ctx.assertions().get(0), nullptr, nullptr));
        scoped_ptr<dependent_expr_simplifier> pass;
        if (arena) pass = alloc(elim_unconstrained_arena, m, params_ref(), state);
        else pass = alloc(elim_unconstrained, m, state);
        pass->reduce();
        state.advance_qhead();
        std::istringstream second(R"(
            (declare-const c Int)
            (define-fun-rec r2 ((n Int)) Int (ite (<= n 0) c (r2 (- n 1))))
            (assert (= (r2 1) 2)) (assert (> c 7)))");
        ENSURE(parse_smt2_commands(ctx, second));
        unsigned head = state.qtail();
        for (unsigned i = 1; i < ctx.assertions().size(); ++i)
            state.add(dependent_expr(m, ctx.assertions().get(i), nullptr, nullptr));
        pass->reduce();
        for (unsigned i = head; i < state.qtail(); ++i)
            ENSURE(state[i].fml() == ctx.assertions().get(i - head + 1));
    }
}

void polymorphic_instances() {
    // The instance c<(_ BitVec 8)> is constrained through the prefix's polymorphic axiom.
    auto eliminated = differential(R"(
        (declare-type-var A) (declare-fun c () A) (declare-fun q (A) Bool)
        (assert (q c))
        (assert (= (bvnot (as c (_ BitVec 8))) #x03))
        (assert (not (q #xfc))))", l_false, 1);
    ENSURE(eliminated.empty());
    // A monomorphic constant in the same position is still eliminated.
    eliminated = differential(R"(
        (declare-type-var A) (declare-fun c () A) (declare-fun q (A) Bool)
        (declare-const d (_ BitVec 8))
        (assert (q c))
        (assert (= (bvnot d) #x03)))", l_true, 1);
    ENSURE(eliminated.count("d"));
    // A suffix with a type-variable term is left unchanged by both passes.
    for (bool arena : {false, true}) {
        auto result = run_fixture(R"(
            (declare-type-var A) (declare-fun c () A) (declare-fun q (A) Bool)
            (declare-const d (_ BitVec 8))
            (assert (q c))
            (assert (= (bvnot d) #x03)))", arena, 0, l_true);
        ENSURE(!result.changed);
    }
    // The original repro, through the simplifier-solver path used by the CLI.
    for (bool arena : {false, true}) {
        ast_manager m;
        reg_decl_plugins(m);
        cmd_context ctx(false, &m);
        simplifier_factory legacy = [](ast_manager& m, params_ref const&, dependent_expr_state& s) {
            return static_cast<dependent_expr_simplifier*>(alloc(elim_unconstrained, m, s));
        };
        simplifier_factory arena_factory = [](ast_manager& m, params_ref const& p, dependent_expr_state& s) {
            return static_cast<dependent_expr_simplifier*>(alloc(elim_unconstrained_arena, m, p, s));
        };
        solver_ref s(mk_simplifier_solver(mk_smt_solver(m, params_ref(), symbol::null), arena ? &arena_factory : &legacy));
        std::istringstream first("(declare-type-var A) (declare-fun c () A) (declare-fun q (A) Bool) (assert (q c))");
        ENSURE(parse_smt2_commands(ctx, first));
        for (expr* f : ctx.assertions()) s->assert_expr(f);
        ENSURE(s->check_sat() == l_true);
        std::istringstream second("(assert (= (bvnot (as c (_ BitVec 8))) #x03)) (assert (not (q #xfc)))");
        ENSURE(parse_smt2_commands(ctx, second));
        for (unsigned i = 1; i < ctx.assertions().size(); ++i) s->assert_expr(ctx.assertions().get(i));
        ENSURE(s->check_sat() == l_false);
    }
}

void proof_mode_pass_through() {
    ast_manager m(ast_config{PGM_ENABLED});
    reg_decl_plugins(m);
    bv_util bv(m);
    expr_ref x(m.mk_const("proof_x", bv.mk_sort(8)), m);
    expr_ref f(m.mk_eq(bv.mk_bv_not(x), bv.mk_numeral(rational(3), 8)), m);
    proof_ref pr(m.mk_asserted(f), m);
    goal_ref g = alloc(goal, m, true, false, false);
    g->assert_expr(f, pr, nullptr);
    tactic_ref t = mk_elim_unconstrained_arena_tactic(m);
    goal_ref_buffer result;
    (*t)(g, result);
    ENSURE(result.size() == 1 && result[0]->size() == 1);
    ENSURE(result[0]->form(0) == f && result[0]->pr(0) == pr);

    base_dependent_expr_state state(m);
    state.add(dependent_expr(m, f, pr, nullptr));
    elim_unconstrained_arena pass(m, params_ref(), state);
    ENSURE(!pass.supports_proofs());
    pass.reduce();
    ENSURE(state[0].fml() == f && state[0].pr() == pr);
}}

void even_multiplier_models() {
    // x * 2: x is reconstructed from the fresh variable, not from the shifted result fresh[6:0] ++ 0.
    auto eliminated = differential(R"(
        (declare-const a (_ BitVec 8)) (declare-const b (_ BitVec 8)) (declare-const c (_ BitVec 8))
        (assert (= (bvadd (bvmul #x02 a) (bvmul #xff b)) c)) (assert (not (= c b))))", l_true);
    ENSURE(eliminated.count("a"));
}

void arena_linear_step() {
    // The standalone arena-linear tactic rewrites ground linear equalities to equivalent
    // forms and leaves formulas with quantifiers, and proof-producing goals, unchanged.
    ast_manager m;
    reg_decl_plugins(m);
    cmd_context ctx(false, &m);
    std::istringstream in(R"(
        (declare-const x (_ BitVec 8)) (declare-const y (_ BitVec 8)) (declare-const z (_ BitVec 8))
        (assert (= (bvadd x y) (bvadd y z)))
        (assert (forall ((a (_ BitVec 8))) (= (bvadd a y) (bvadd y a x)))))");
    ENSURE(parse_smt2_commands(ctx, in));
    ENSURE(ctx.assertions().size() == 2);
    goal_ref g = alloc(goal, m, false, true, false);
    for (expr* f : ctx.assertions()) g->assert_expr(f);
    tactic_ref t = mk_arena_linear_tactic(m);
    goal_ref_buffer result;
    (*t)(g, result);
    ENSURE(result.size() == 1 && result[0]->size() == 2);
    expr* before = ctx.assertions().get(0);
    expr* after = result[0]->form(0);
    ENSURE(after != before);
    ENSURE(result[0]->form(1) == ctx.assertions().get(1));
    solver_ref s = mk_smt_solver(m, params_ref(), symbol::null);
    s->assert_expr(m.mk_not(m.mk_eq(before, after)));
    ENSURE(s->check_sat() == l_false);

    ast_manager pm(ast_config{PGM_ENABLED});
    reg_decl_plugins(pm);
    bv_util bv(pm);
    expr_ref px(pm.mk_const("lin_x", bv.mk_sort(8)), pm), py(pm.mk_const("lin_y", bv.mk_sort(8)), pm);
    expr_ref pz(pm.mk_const("lin_z", bv.mk_sort(8)), pm);
    expr_ref lhs(bv.mk_bv_add(px, py), pm);
    expr_ref rhs(bv.mk_bv_add(py, pz), pm);
    expr_ref f(pm.mk_eq(lhs, rhs), pm);
    proof_ref pr(pm.mk_asserted(f), pm);
    goal_ref pg = alloc(goal, pm, true, false, false);
    pg->assert_expr(f, pr, nullptr);
    tactic_ref pt = mk_arena_linear_tactic(pm);
    goal_ref_buffer presult;
    (*pt)(pg, presult);
    ENSURE(presult.size() == 1 && presult[0]->size() == 1 && presult[0]->form(0) == f);
}

void query_order() {
    // Fresh constants are created in assertion order, as by the legacy pass: their creation
    // order decides the bit-blaster's variable order.
    ast_manager m;
    reg_decl_plugins(m);
    bv_util bv(m);
    expr_ref_vector originals(m), inputs(m);
    base_dependent_expr_state state(m);
    for (unsigned i = 0; i < 4; ++i) {
        expr_ref x(m.mk_const(symbol(("order_x" + std::to_string(i)).c_str()), bv.mk_sort(8)), m);
        expr_ref y(m.mk_const(symbol(("order_y" + std::to_string(i)).c_str()), bv.mk_sort(8)), m);
        inputs.push_back(x);
        inputs.push_back(y);
        originals.push_back(m.mk_not(m.mk_eq(bv.mk_bv_add(bv.mk_bv_not(x), y), y)));
        state.add(dependent_expr(m, originals.back(), nullptr, nullptr));
    }
    elim_unconstrained_arena pass(m, params_ref(), state);
    pass.reduce();
    ENSURE(counter(pass, "arena-elim-unconstrained") > 0);
    unsigned previous = 0;
    for (unsigned i = 0; i < state.qtail(); ++i) {
        unsigned first = UINT_MAX;
        expr_ref_vector root(m);
        root.push_back(state[i].fml());
        for (expr* e : subterms::all(root))
            if (is_uninterp_const(e) && !inputs.contains(e)) first = std::min(first, e->get_id());
        ENSURE(first != UINT_MAX && first > previous);
        previous = first;
    }
    validate(m, state, originals);
}

void tst_elim_unconstrained_arena() {
    cascading_models();
    orphan_cascade();
    sharing_and_prefix();
    replay_and_limits();
    changes_and_proof_guard();
    binder_scope();
    recursive_functions_and_parameters();
    polymorphic_instances();
    proof_mode_pass_through();
    even_multiplier_models();
    query_order();
    arena_linear_step();
}
