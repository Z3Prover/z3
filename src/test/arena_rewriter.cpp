/*++
Copyright (c) 2026 Microsoft Corporation

--*/
#include "ast/arena/arena_proof_trace.h"
#include "ast/arena/arena_rewriter.h"
#include "ast/arena/arena_bv_rewriter.h"
#include "ast/arena/arena_lookahead_rewriter.h"
#include "ast/arena/arena_query_view.h"
#include "ast/arena/arena_basic_rewriter.h"
#include "ast/arena/arena_legacy_rewriter.h"
#include "ast/arena/arena_der_rewriter.h"
#include "ast/arena/arena_rewriter_plugin.h"
#include "ast/arena/arena_bv_rewriter.h"
#include "ast/arena/rewrite_arena.h"
#include "ast/arena/arena_proof.h"
#include "ast/arena/arena_session.h"
#include "ast/arena/arena_solve_eqs.h"
#include "ast/arena/arena_solve_eqs_plugin.h"
#include "ast/simplifiers/solve_eqs_arena.h"
#include "ast/simplifiers/max_bv_sharing.h"
#include "ast/reg_decl_plugins.h"
#include "ast/array_decl_plugin.h"
#include "ast/datatype_decl_plugin.h"
#include "ast/finite_set_decl_plugin.h"
#include "ast/ff_decl_plugin.h"
#include "ast/fpa_decl_plugin.h"
#include "ast/seq_decl_plugin.h"
#include "ast/ast_pp.h"
#include "ast/ast_smt2_pp.h"
#include "ast/occurs.h"
#include "ast/for_each_expr.h"
#include "util/memory_manager.h"
#include "ast/proofs/proof_checker.h"
#include "ast/rewriter/th_rewriter.h"
#include "ast/rewriter/bv_rewriter.h"
#include "ast/rewriter/der.h"
#include "ast/rewriter/expr_safe_replace.h"
#include "ast/rewriter/var_subst.h"
#include "ast/scoped_proof.h"
#include "ast/rewriter/bit_blaster/bit_blaster_rewriter.h"
#include "ast/rewriter/bit_blaster/bit_blaster.h"
#include "ast/expr_substitution.h"
#include "ast/converters/generic_model_converter.h"
#include "tactic/core/arena_simplify_tactic.h"
#include "tactic/tactic.h"
#include "model/model.h"
#include "solver/solver.h"
#include "smt/smt_solver.h"
#include "smt/smt_context.h"
#include "sat/sat_solver.h"
#include "sat/tactic/goal2sat.h"
#include <iostream>
#include <filesystem>
#include <fstream>
#include <limits>
#include <sstream>
#include <chrono>

using arena::rewrite_arena;
using arena::rewrite_arena_bridge;
using arena::arena_rewriter;

static void valid(ast_manager& m, expr* formula, ptr_vector<expr> const* finite = nullptr) {
    expr_ref simplified(m);
    th_rewriter reference(m);
    if (finite) {
        bv_util bv(m);
        unsigned bits = 0;
        for (auto variable : *finite) bits += bv.get_bv_size(variable);
        ENSURE(bits <= 8);
        for (unsigned assignment = 0; assignment < (1u << bits); ++assignment) {
            expr_safe_replace substitute(m);
            unsigned offset = 0;
            for (auto variable : *finite) {
                unsigned width = bv.get_bv_size(variable);
                expr_ref value(bv.mk_numeral(rational((assignment >> offset) & ((1u << width) - 1)), width), m);
                substitute.insert(variable, value);
                offset += width;
            }
            substitute(formula, simplified);
            reference(simplified);
            ENSURE(m.is_true(simplified));
        }
        return;
    }
    reference(formula, simplified);
    if (m.is_true(simplified)) return;
    expr_free_vars free_vars;
    free_vars(simplified);
    if (!free_vars.empty()) {
        ptr_vector<sort> sorts;
        svector<symbol> names;
        for (unsigned i = free_vars.size(); i-- > 0;) {
            sorts.push_back(free_vars[i] ? free_vars[i] : m.mk_bool_sort());
            names.push_back(symbol(i));
        }
        simplified = m.mk_forall(sorts.size(), sorts.data(), names.data(), simplified);
    }
    solver_ref s = mk_smt_solver(m, params_ref(), symbol::null);
    expr_ref negated(m.mk_not(simplified), m);
    s->assert_expr(negated);
    scoped_rlimit limit(m.limit(), 1000000);
    auto status = s->check_sat(0, nullptr);
    if (status != l_false) std::cerr << "native rewrite equivalence " << (status == l_undef ? "unknown" : "counterexample")
                                  << " (" << s->reason_unknown() << "): " << mk_pp(formula, m) << "\n";
    ENSURE(status == l_false);
}

static void check(ast_manager& m, expr* source, expr* expected = nullptr, params_ref const& params = params_ref(),
                  ptr_vector<expr> const* finite = nullptr) {
    expr_ref before(source, m);
    rewrite_arena a(m);
    rewrite_arena_bridge bridge(a);
    params_ref cached(params);
    cached.set_bool("cache_all", true);
    // These fixtures specify legacy normal forms, not DAG-economy policy.
    cached.set_bool("arena_dag_aware", params.get_bool("arena_dag_aware", false));
    arena_rewriter rewriter(a, cached);
    auto id = bridge.import_expr(before);
    auto mark = a.mark();
    auto nodes = a.num_nodes();
    auto records = a.num_undo_records();
    auto proof_records = a.num_proof_records();
    expr_ref after(m), again(m);
    proof_ref proof(m);
    rewriter(before, after, proof);
    if (expected && after != expected) {
        std::cerr << "native arena result: " << mk_pp(before, m) << " -> " << mk_pp(after, m)
                  << ", expected " << mk_pp(expected, m) << "\n";
        ENSURE(after == expected);
    }
    expr_ref equality(m.mk_eq(before, after), m);
    valid(m, equality, finite);
    ENSURE(a.check_invariant());
    ENSURE(a.num_nodes() == nodes && a.num_undo_records() == records);
    ENSURE(a.num_proof_records() == proof_records);
    rewriter(before, again);
    ENSURE(again == after && rewriter.get_num_steps() == 0);
    if (m.proofs_enabled()) {
        ENSURE(m.get_fact(proof) == equality);
        proof_checker checker(m);
        expr_ref_vector conditions(m);
        ENSURE(checker.check(proof, conditions));
        for (expr* condition : conditions) valid(m, condition, finite);
    }
    a.rollback(mark);
    ENSURE(bridge.export_expr(id) == before);
    ENSURE(a.num_nodes() == nodes);
    ENSURE(a.check_invariant());
    rewriter.reset();
    rewriter(before, again);
    ENSURE(again == after && rewriter.get_num_steps() == 0);
}

// Arithmetic fixtures that specified arena's own normal forms: arithmetic now uses the legacy
// rules (ARENA2_PLAN.md 19.9 N3b.9), so only equivalence with the expected term is checked.
static void check_equivalent(ast_manager& m, expr* source, expr* expected) {
    expr_ref s(source, m), t(expected, m);
    check(m, s);
    valid(m, m.mk_eq(s, t));
}

static unsigned lookahead_stat(arena_rewriter const& rw, char const* name) {
    statistics st;
    rw.collect_statistics(st);
    for (unsigned i = 0; i < st.size(); ++i)
        if (std::string(st.get_key(i)) == name) return st.get_uint_value(i);
    return 0;
}

static void structured_arena_parameters() {
    struct reset_globals { ~reset_globals() { gparams::reset(); } } reset;
    gparams::set("rewriter.arena_max_trials", "0");
    gparams::set("rewriter.elim_sign_ext", "false");
    ast_manager m;
    reg_decl_plugins(m);
    rewrite_arena a(m);
    arena::rewrite_builder b(a);
    auto x = b.mk_var(0, b.bv.mk_sort(4));
    ENSURE(b.mk_var(0, b.bv.mk_sort(4)) == x);
    params_ref local;

    arena::rewrite_session bounded(m);
    bounded.add_root(m.mk_true());
    ENSURE(bounded.compress_bv() == arena::rewrite_session::compression_status::trial_limit);
    local.set_uint("arena_max_trials", 1);
    arena::rewrite_session unbounded(m, local);
    unbounded.add_root(m.mk_true());
    ENSURE(unbounded.compress_bv() == arena::rewrite_session::compression_status::complete);

    parameter count(1);
    auto source = b.mk_bv(OP_SIGN_EXT, {x}, 1, &count);
    arena::bv_rewriter native(b);
    arena::node_id result;
    ENSURE(native.reduce(source, result).first != BR_FAILED && b.equal(source, result));
    local.set_bool("elim_sign_ext", true);
    native.updt_params(local);
    ENSURE(native.reduce(source, result).first != BR_FAILED && b.is_bv(result, OP_CONCAT));
    native.updt_params(params_ref());
    ENSURE(native.reduce(source, result).first != BR_FAILED && b.equal(source, result));

    auto c = b.mk_var(0, m.mk_bool_sort());
    auto t = b.mk_var(1, m.mk_bool_sort());
    auto e = b.mk_var(2, m.mk_bool_sort());
    auto conditional = b.mk_basic(OP_ITE, {c, t, e});
    arena::basic_rewriter boolean(b);
    ENSURE(boolean.reduce(conditional, result).first == BR_FAILED);
    gparams::set("rewriter.elim_ite", "true");
    ENSURE(boolean.reduce(conditional, result).first != BR_FAILED && b.is_basic(result, OP_OR));
    params_ref keep_ite;
    keep_ite.set_bool("elim_ite", false);
    boolean.updt_params(keep_ite);
    ENSURE(boolean.reduce(conditional, result).first == BR_FAILED);
}

static void structured_arena_drop_definitions() {
    struct reset_globals { ~reset_globals() { gparams::reset(); } } reset;
    ast_manager m;
    reg_decl_plugins(m);
    arith_util arith(m);
    expr_ref x(m.mk_const("structured_arena_x", arith.mk_int()), m);
    expr_ref value(arith.mk_int(7), m);
    expr_ref definition(m.mk_eq(x, value), m);
    func_decl_ref predicate(m.mk_func_decl(symbol("structured_arena_p"), arith.mk_int(), m.mk_bool_sort()), m);
    expr_ref assertion(m.mk_app(predicate, x.get()), m);
    arena::solve_eqs_arena engine(m);
    engine.assert_expr(definition);
    engine.assert_expr(assertion);
    engine.reduce();
    ENSURE(!m.is_true(engine.read(0).fml()) && engine.num_definitions() == 0);

    for (unsigned mode = 0; mode < 3; ++mode) {
        if (mode == 1) gparams::set("rewriter.arena_solve_eqs_drop_defs", "false");
        params_ref params;
        if (mode == 2) params.set_bool("arena_solve_eqs_drop_defs", true);
        base_dependent_expr_state state(m);
        state.add(dependent_expr(m, definition, nullptr, nullptr));
        state.add(dependent_expr(m, assertion, nullptr, nullptr));
        solve_eqs_arena_simplifier simplify(m, params, state);
        simplify.reduce();
        ENSURE(m.is_true(state[0].fml()) == (mode != 1));
    }
}

static void builder_hash_consing() {
    ast_manager m;
    reg_decl_plugins(m);
    rewrite_arena a(m);
    arena::rewrite_builder shared(a);
    auto x = shared.mk_var(0, m.mk_bool_sort());
    ENSURE(shared.mk_var(0, m.mk_bool_sort()) == x);
    auto first = shared.mk_basic(OP_NOT, {x});
    ENSURE(shared.mk_basic(OP_NOT, {x}) == first);
    ENSURE(shared.mk_app(a.get_decl(first), shared.args_view(first)) == first);
    auto mark = a.mark();
    auto fresh = shared.mk_var(7, m.mk_bool_sort());
    auto temporary = shared.mk_basic(OP_NOT, {fresh});
    ENSURE(shared.mk_basic(OP_NOT, {fresh}) == temporary);
    a.rollback(mark);
    auto recycled = a.mk_var(8, m.mk_bool_sort());
    ENSURE(recycled == fresh);
    auto restored = shared.mk_var(7, m.mk_bool_sort());
    ENSURE(restored != recycled && a.get_var_index(restored) == 7);
    ENSURE(shared.mk_basic(OP_NOT, {x}) == first);
    ENSURE(a.check_invariant());

    for (bool proofs : {false, true}) {
        ast_manager manager(ast_config{proofs ? PGM_ENABLED : PGM_DISABLED});
        reg_decl_plugins(manager);
        arith_util arith(manager);
        auto* s = arith.mk_int();
        expr_ref one(arith.mk_numeral(rational(1), true), manager);
        expr_ref two(arith.mk_numeral(rational(2), true), manager);
        expr_ref sum(arith.mk_add(one, one), manager);
        func_decl_ref f(manager.mk_func_decl(symbol("hash_consing_f"), s, s, s), manager);
        expr_ref input(manager.mk_app(f.get(), sum.get(), two.get()), manager);
        expr_ref expected(manager.mk_app(f.get(), two.get(), two.get()), manager);
        rewrite_arena terms(manager);
        rewrite_arena::statistics stats;
        terms.set_statistics(&stats);
        params_ref params;
        params.set_bool("cache_all", true);
        arena_rewriter rw(terms, params);
        for (unsigned round = 0; round < 2; ++round) {
            rw.updt_params(params);
            stats = {};
            expr_ref result(manager);
            proof_ref proof(manager);
            rw(input, result, proof);
            ENSURE(result == expected && rw.get_num_steps() > 0);
            ENSURE(stats.shared_hits > 0);
            ENSURE(terms.check_invariant());
            if (proofs) {
                proof_checker checker(manager);
                expr_ref_vector conditions(manager);
                ENSURE(manager.get_fact(proof) == manager.mk_eq(input, result));
                ENSURE(checker.check(proof, conditions));
                for (auto condition : conditions) valid(manager, condition);
            }
            rw(input, result);
            ENSURE(result == expected && rw.get_num_steps() == 0);
        }
    }
}

static void basic_ite_rules() {
    for (bool proofs : {false, true}) {
        ast_manager m(ast_config{proofs ? PGM_ENABLED : PGM_DISABLED});
        reg_decl_plugins(m);
        arith_util arith(m);
        bv_util bv(m);
        expr_ref c(m.mk_const(symbol("ite_c"), m.mk_bool_sort()), m);
        expr_ref d(m.mk_const(symbol("ite_d"), m.mk_bool_sort()), m);
        expr_ref z(m.mk_const(symbol("ite_z"), m.mk_bool_sort()), m);
        params_ref params;
        auto ite = [&](expr* condition, expr* t, expr* e) { return expr_ref(m.mk_ite(condition, t, e), m); };
        auto expect = [&](expr* source, expr* target, params_ref const& settings) {
            expr_ref expected(m);
            arena_rewriter normalize(m, settings);
            normalize(target, expected);
            check(m, source, expected, settings);
        };
        sort_ref uninterpreted(m.mk_uninterpreted_sort(symbol("ite_sort")), m);
        for (sort* s : {arith.mk_int(), bv.mk_sort(4), uninterpreted.get(), m.mk_bool_sort()}) {
            expr_ref x(m.mk_const(symbol("ite_x"), s), m), y(m.mk_const(symbol("ite_y"), s), m);
            auto inner = ite(d, x, y);
            auto left = ite(c, inner, y), right = ite(c, x, inner);
            expr_ref both(m.mk_and(c, d), m), either(m.mk_or(c, d), m);
            auto merged_left = ite(both, x, y), merged_right = ite(either, x, y);
            expect(left, merged_left, params);
            expect(right, merged_right, params);
            for (char const* flag : {"ite_extra_rules", "elim_ite"}) {
                params_ref disabled(params);
                disabled.set_bool(flag, false);
                check(m, left, left, disabled);
                check(m, right, right, disabled);
            }
            params_ref eliminate_and(params);
            eliminate_and.set_bool("elim_and", true);
            check(m, left, left, eliminate_and);
            expr_ref negated(m.mk_not(c), m);
            auto reversed = ite(negated, x, y), oriented = ite(c, y, x);
            expect(reversed, oriented, params);
            auto repeated = ite(c, x, y), prune_left = ite(c, repeated, y), prune_right = ite(c, x, repeated);
            expect(prune_left, repeated, params);
            expect(prune_right, repeated, params);
            auto collapse = ite(c, repeated, x);
            expect(collapse, x, params);
            func_decl_ref pair(m.mk_func_decl(symbol("ite_pair"), s, s, s), m);
            expr_ref shared_left(m.mk_app(pair.get(), left.get(), inner.get()), m);
            expr_ref shared_right(m.mk_app(pair.get(), right.get(), inner.get()), m);
            check(m, shared_left, shared_left, params);
            check(m, shared_right, shared_right, params);
            func_decl_ref predicate(m.mk_func_decl(symbol("ite_guard"), s, m.mk_bool_sort()), m);
            auto state = ite(z, x, y);
            expr_ref condition(m.mk_app(predicate.get(), state.get()), m);
            auto guarded_left = ite(condition, inner, y), guarded_right = ite(condition, x, inner);
            check(m, guarded_left, guarded_left, params);
            check(m, guarded_right, guarded_right, params);

            rewrite_arena a(m);
            rewrite_arena_bridge bridge(a);
            arena::rewrite_builder builder(a, params);
            arena::basic_rewriter basic(builder, params);
            auto root = bridge.import_expr(left), retained = bridge.import_expr(inner);
            auto mark = a.mark();
            a.add_root(retained);
            arena::node_id result;
            ENSURE(basic.reduce(root, result).first == BR_FAILED);
            a.rollback(mark);
            ENSURE(basic.reduce(root, result).first != BR_FAILED);
            ENSURE(bridge.export_expr(result) == merged_left);
            ENSURE(a.check_invariant());
        }
        expr_ref not_d(m.mk_not(d), m), not_c(m.mk_not(c), m);
        auto complement = ite(c, d, not_d);
        expr_ref same(m.mk_eq(c, d), m);
        expect(complement, same, params);
        auto inverse = ite(c, not_d, d);
        expr_ref opposite(m.mk_eq(c, not_d), m);
        expect(inverse, opposite, params);
        for (bool conjunction : {false, true}) {
            expr_ref group(conjunction ? m.mk_and(c, d) : m.mk_or(c, d), m);
            expr_ref complement_group(m.mk_not(group), m);
            expr* args[] = {c, d, complement_group, z};
            expr_ref source(m.mk_app(m.get_basic_family_id(), conjunction ? OP_AND : OP_OR, 4, args), m);
            expect(source, conjunction ? m.mk_false() : m.mk_true(), params);
            expr* partial_args[] = {c, complement_group};
            expr_ref partial(m.mk_app(m.get_basic_family_id(), conjunction ? OP_AND : OP_OR, 2, partial_args), m);
            check(m, partial, nullptr, params);
        }
    }
}

static void arithmetic_porting_rules() {
    for (bool proofs : {false, true}) {
        ast_manager m(ast_config{proofs ? PGM_ENABLED : PGM_DISABLED});
        reg_decl_plugins(m);
        arith_util arith(m);
        expr_ref x(m.mk_const(symbol("port_x"), arith.mk_int()), m);
        expr_ref y(m.mk_const(symbol("port_y"), arith.mk_int()), m);
        expr_ref z(m.mk_const(symbol("port_z"), arith.mk_int()), m);
        expr_ref r(m.mk_const(symbol("port_r"), arith.mk_real()), m);
        expr_ref c(m.mk_const(symbol("port_c"), m.mk_bool_sort()), m);
        auto num = [&](int value) { return expr_ref(arith.mk_int(value), m); };
        auto real = [&](int value) { return expr_ref(arith.mk_real(value), m); };
        auto add = [&](expr* a, expr* b) { return expr_ref(arith.mk_add(a, b), m); };
        auto mul = [&](expr* a, expr* b) { return expr_ref(arith.mk_mul(a, b), m); };
        auto mod = [&](expr* a, expr* b) { return expr_ref(arith.mk_mod(a, b), m); };
        auto eq = [&](expr* a, expr* b) { return expr_ref(m.mk_eq(a, b), m); };
        auto power = [&](expr* a, expr* b) { return expr_ref(arith.mk_power(a, b), m); };
        // These fixtures specified arena's own arithmetic normal forms. Arithmetic now uses the
        // legacy rules (ARENA2_PLAN.md 19.9 N3b.9), so only equivalence with the target is checked.
        auto expect = [&](expr* source, expr* target, params_ref const& params = params_ref()) {
            params_ref settings(params);
            settings.set_bool("arena_dag_aware", false);
            expr_ref s(source, m), t(target, m);
            check(m, s, nullptr, settings);
            valid(m, m.mk_eq(s, t));
        };
        expr_ref zero = num(0), one = num(1), two = num(2), three = num(3), five = num(5), seven = num(7);
        expr_ref xx = mul(x, x), yy = mul(y, y);
        expr_ref xy = add(x, y), scaled = mul(two, xy);
        expr_ref tx = mul(two, x), ty = mul(two, y), distributed = add(tx, ty);
        expect(scaled, distributed);
        params_ref hoist;
        hoist.set_bool("hoist_mul", true);
        auto x_squared_y = mul(xx, y), x_squared_z = mul(xx, z);
        auto subset = add(add(x_squared_y, x_squared_z), one);
        auto factored_subset = add(mul(xx, add(y, z)), one);
        expect(subset, factored_subset, hoist);
        params_ref unhoisted;
        expect(subset, subset, unhoisted);
        auto odd_power = power(r, real(11)), even_power = power(r, real(12));
        auto power_zero = real(0), square = power(r, real(2));
        expect(arith.mk_le(odd_power, power_zero), arith.mk_le(r, power_zero));
        expect(arith.mk_lt(even_power, power_zero), m.mk_false());
        expect(arith.mk_gt(even_power, power_zero), arith.mk_gt(square, power_zero));
        params_ref oriented;
        oriented.set_bool("arith_lhs", true);
        oriented.set_bool("sort_sums", true);
        auto negative_twice_x = mul(num(-2), x), positive_thrice_y = mul(three, y);
        auto negative_thrice_y = mul(num(-3), y), lhs = add(negative_twice_x, positive_thrice_y);
        auto oriented_lhs = add(tx, negative_thrice_y);
        expr_ref oriented_source(arith.mk_le(lhs, seven), m), oriented_target(arith.mk_ge(oriented_lhs, num(-7)), m);
        expect(oriented_source, oriented_target, oriented);
        for (int divisor : {3, -3}) {
            auto d = num(divisor);
            auto remainder = mod(x, d);
            expect(arith.mk_ge(remainder, zero), m.mk_true());
            expect(arith.mk_le(remainder, two), m.mk_true());
            expect(arith.mk_gt(remainder, two), m.mk_false());
            auto negative = num(-1);
            expect(eq(remainder, negative), m.mk_false());
        }
        auto mx = mod(x, five), my = mod(y, five);
        auto m3y = mul(three, my), nested_sum = add(mx, m3y);
        auto y3 = mul(three, y), plain_sum = add(x, y3);
        auto stripped = mod(plain_sum, five);
        expect(mod(nested_sum, five), stripped);
        auto symbolic_sum = add(x, y3), symbolic_remainder = mod(x, y);
        expect(mod(symbolic_sum, y), symbolic_remainder);
        auto negative_y = mul(num(-1), y);
        expect(mod(x, negative_y), symbolic_remainder);
        auto small_mod = mod(x, three), factored_mod = mul(two, small_mod);
        expect(mod(tx, num(6)), factored_mod);
        expr_ref choice(m.mk_ite(c, three, five), m);
        auto m3 = mod(x, three), m5 = mod(x, five);
        expr_ref choice_result(m.mk_ite(c, m3, m5), m);
        expect(mod(x, choice), choice_result);
        auto symbolic_nested = mod(symbolic_remainder, y);
        auto inner_zero = mod(x, zero), outer_zero = mod(inner_zero, zero), y_zero = eq(y, zero);
        expr_ref guarded(m.mk_ite(y_zero, outer_zero, symbolic_remainder), m);
        expect(symbolic_nested, guarded);
        auto coefficient = mul(three, x), inverse_left = mod(coefficient, seven), inverse_right = mod(x, seven);
        auto modular_equation = eq(inverse_left, two), solved_equation = eq(inverse_right, three);
        expect(modular_equation, solved_equation);
        auto six_x = mul(num(6), x), numerator = add(six_x, num(12));
        auto reduced_numerator = add(tx, num(4));
        for (int divisor : {9, -9}) {
            expr_ref quotient(arith.mk_idiv(numerator, num(divisor)), m);
            expr_ref reduced_quotient(arith.mk_idiv(reduced_numerator, num(divisor / 3)), m);
            expect(quotient, reduced_quotient);
        }
        expect(arith.mk_ge(xx, zero), m.mk_true());
        auto successor = add(x, one), consecutive = mul(x, successor);
        expect(arith.mk_ge(consecutive, zero), m.mk_true());
        auto squares = add(xx, yy);
        expect(arith.mk_lt(squares, zero), m.mk_false());
        auto x_zero = eq(x, zero), y_is_zero = eq(y, zero);
        expr_ref both_zero(m.mk_and(x_zero, y_is_zero), m);
        expect(eq(squares, zero), both_zero);
        expr_ref either_zero(m.mk_or(x_zero, y_is_zero), m);
        auto product = mul(x, y);
        expect(eq(product, zero), either_zero);
        auto negative_x = mul(num(-1), x), factored_sum = add(product, negative_x), y_one = eq(y, one);
        expr_ref factor_result(m.mk_or(x_zero, y_one), m);
        expect(eq(factored_sum, zero), factor_result);
        auto n8 = num(8);
        expect(power(two, three), n8);
        expect(power(x, two), xx);
        auto even_negative = power(x, num(-2));
        auto x_one = eq(x, one), x_minus_one = eq(x, num(-1));
        expr_ref minus_branch(m.mk_ite(x_minus_one, one, zero), m);
        expr_ref negative_result(m.mk_ite(x_one, one, minus_branch), m);
        expect(even_negative, negative_result);
        auto parity = mod(y, two), parity_zero = eq(parity, zero);
        expr_ref parity_result(m.mk_ite(parity_zero, one, num(-1)), m);
        expect(power(num(-1), y), parity_result);
        auto inner_power = power(x, y), nested_power = power(inner_power, z);
        check(m, nested_power);
        params_ref compress;
        compress.set_bool("mul_to_power", true);
        auto xxx = mul(xx, x), x_cubed = power(x, three);
        expect(xxx, x_cubed, compress);
        auto fourth = power(x, num(4)), fifth = power(x, five), nine = power(x, num(9));
        expect(mul(fourth, fifth), nine, compress);
        rational large = ::power(rational(2), 65);
        expr_ref large_exponent(arith.mk_int(large), m), next_exponent(arith.mk_int(large + rational(1)), m);
        expr_ref combined_exponent(arith.mk_int(large * rational(2) + rational(1)), m);
        auto large_power = power(x, large_exponent), next_power = power(x, next_exponent);
        auto large_product = mul(large_power, next_power), combined_power = power(x, combined_exponent);
        expect(large_product, combined_power, compress);
        compress.set_bool("som", true);
        check(m, power(xy, two), nullptr, compress);
        expr_ref rx(arith.mk_to_real(x), m), ry(arith.mk_to_real(y), m);
        auto integer_sum = add(rx, ry), real_sum = add(integer_sum, r);
        expr_ref floor_sum(arith.mk_to_int(real_sum), m), floor_r(arith.mk_to_int(r), m);
        auto floor_expected = add(xy, floor_r);
        expect(floor_sum, floor_expected);
        auto integer_product = mul(rx, ry);
        expr_ref floor_product(arith.mk_to_int(integer_product), m);
        expect(floor_product, product);
        expect(arith.mk_is_int(integer_sum), m.mk_true());
        expr_ref restored_real(arith.mk_to_real(floor_r), m);
        expr_ref integrality(arith.mk_is_int(r), m);
        auto integrality_equation = eq(restored_real, r);
        expect(integrality, integrality_equation);
        auto real_two = real(2), real_three = real(3);
        expr_ref lower(arith.mk_ge(r, real_two), m), upper(arith.mk_lt(r, real_three), m);
        expr_ref interval(m.mk_and(lower, upper), m);
        expect(eq(floor_r, two), interval);
        expect(arith.mk_le(floor_r, two), upper);
        params_ref eliminate;
        eliminate.set_bool("elim_to_real", true);
        expr_ref half(arith.mk_numeral(rational(3, 2), false), m);
        expr_ref integer_bound(arith.mk_le(xy, one), m);
        expect(arith.mk_le(integer_sum, half), integer_bound, eliminate);
        auto real_zero = real(0), real_one = real(1), negative_two = real(-2);
        auto reciprocal_power = power(r, negative_two);
        expr_ref inverse_base(arith.mk_div(real_one, r), m);
        auto inverse = power(inverse_base, real_two);
        auto r_zero = eq(r, real_zero);
        expr_ref real_guard(m.mk_ite(r_zero, real_zero, inverse), m);
        expect(reciprocal_power, real_guard);
        expr_ref negative_half(arith.mk_numeral(rational(-1, 2), false), m);
        check(m, power(r, negative_half));
        expr_ref numeral_choice(m.mk_ite(c, one, x), m);
        expr_ref other_bound(arith.mk_le(x, zero), m);
        expr_ref not_c(m.mk_not(c), m), choice_bound(m.mk_and(not_c, other_bound), m);
        expect(arith.mk_le(numeral_choice, zero), choice_bound);
        expr_ref d(m.mk_const(symbol("port_d"), m.mk_bool_sort()), m);
        expr_ref nested_choice(m.mk_ite(d, two, numeral_choice), m);
        auto nested_comparison = eq(nested_choice, three);
        check_equivalent(m, nested_comparison, nested_comparison);
        expr_ref real_successor(arith.mk_add(r, real_one), m), real_consecutive(arith.mk_mul(r, real_successor), m);
        check(m, arith.mk_ge(real_consecutive, real_zero));
        arena_rewriter rw(m);
        expr_ref undefined(m), nonnegative_zero(m);
        undefined = arith.mk_mod(x, zero);
        rw(arith.mk_ge(undefined, zero), nonnegative_zero);
        ENSURE(!m.is_true(nonnegative_zero) && !m.is_false(nonnegative_zero));
    }
}

static void arena_ite_value_tree_distinct() {
    // nec-smt program counters: (= pc k) where pc is a shared ite DAG of several hundred
    // nodes over values and k is none of them folds to false, as legacy simplify_eq_ite does.
    ast_manager m;
    reg_decl_plugins(m);
    arith_util arith(m);
    expr_ref pc(arith.mk_int(0), m);
    expr_ref_vector keep(m);
    for (unsigned i = 0; i < 300; ++i) {
        expr_ref c(m.mk_const(symbol(("pc_c" + std::to_string(i)).c_str()), m.mk_bool_sort()), m);
        pc = m.mk_ite(c, arith.mk_int(2 * i + 1), pc);
        keep.push_back(pc);
    }
    arena_rewriter rw(m);
    expr_ref result(m);
    // Several users keep the ite shared; 100000 is none of its leaves.
    rw(m.mk_and(m.mk_eq(pc, arith.mk_int(100000)), m.mk_eq(keep.get(10), arith.mk_int(5))), result);
    ENSURE(m.is_false(result));
    rw(m.mk_eq(pc, arith.mk_int(7)), result);
    ENSURE(!m.is_false(result));
    // A shared conjunction's operand complementary to an outer literal decides the junction.
    expr_ref p(m.mk_const("shared_and_p", m.mk_bool_sort()), m), q(m.mk_const("shared_and_q", m.mk_bool_sort()), m);
    expr_ref pq(m.mk_and(p, q), m);
    rw(m.mk_and(m.mk_not(p), pq, m.mk_or(pq, q)), result);
    ENSURE(m.is_false(result));
}

static void bounded_lookahead() {
    for (bool proofs : {false, true}) {
        ast_manager m(ast_config{proofs ? PGM_ENABLED : PGM_DISABLED});
        reg_decl_plugins(m);
        bv_util bv(m);
        params_ref enabled;
        enabled.set_bool("arena_lookahead", true);
        for (unsigned width = 1; width <= 4; ++width) {
            expr_ref x(m.mk_const(symbol("lookahead_x"), bv.mk_sort(width)), m);
            expr_ref y(m.mk_const(symbol("lookahead_y"), bv.mk_sort(width)), m);
            ptr_vector<expr> finite; finite.push_back(x); finite.push_back(y);
            expr_ref zero(bv.mk_numeral(rational(0), width), m);
            expr_ref high(bv.mk_concat(zero, x), m), low(bv.mk_concat(y, zero), m);
            expr_ref source(bv.mk_bv_and(high, low), m), target(bv.mk_numeral(rational(0), 2 * width), m);
            check(m, source, target, enabled, &finite);
            expr_ref packed(bv.mk_concat(y, x), m);
            check(m, bv.mk_bv_or(high, low), packed, enabled, &finite);
            check(m, bv.mk_bv_xor(high, low), packed, enabled, &finite);
            expr_ref ny(bv.mk_bv_not(y), m);
            expr_ref xy(bv.mk_bv_or(x, y), m), xny(bv.mk_bv_or(x, ny), m);
            check(m, bv.mk_bv_and(xy, xny), x, enabled, &finite);
            xy = bv.mk_bv_and(x, y); xny = bv.mk_bv_and(x, ny);
            check(m, bv.mk_bv_or(xy, xny), x, enabled, &finite);
            if (width > 1) {
                expr_ref two(bv.mk_numeral(rational(2), width), m);
                expr_ref lower(bv.mk_extract(width - 2, 0, x), m), bit_zero(bv.mk_numeral(rational(0), 1), m);
                expr_ref shifted(bv.mk_concat(lower, bit_zero), m);
                check(m, bv.mk_bv_mul(two, x), shifted, enabled, &finite);
                expr_ref sum(bv.mk_bv_add(x, y), m), other(bv.mk_extract(width - 2, 0, y), m);
                expr_ref narrow(bv.mk_bv_add(lower, other), m);
                check(m, bv.mk_extract(width - 2, 0, sum), narrow, enabled, &finite);
                expr_ref product(bv.mk_bv_mul(x, y), m), narrow_product(bv.mk_bv_mul(lower, other), m);
                check(m, bv.mk_extract(width - 2, 0, product), narrow_product, enabled, &finite);
                expr_ref negated(bv.mk_bv_neg(x), m), narrow_negated(bv.mk_bv_neg(lower), m);
                check(m, bv.mk_extract(width - 2, 0, negated), width == 2 ? lower.get() : narrow_negated.get(), enabled, &finite);
                check(m, bv.mk_extract(width - 1, 1, sum), nullptr, enabled, &finite);
                expr_ref complemented(bv.mk_bv_not(x), m), upper(bv.mk_extract(width - 1, 1, x), m);
                expr_ref narrow_complement(bv.mk_bv_not(upper), m);
                check(m, bv.mk_extract(width - 1, 1, complemented), narrow_complement, enabled, &finite);
            }
            arena_rewriter ordinary(m);
            expr_ref baseline(m);
            ordinary(source, baseline);
            ENSURE(baseline != target);
            for (char const* budget : {"arena_lookahead_max_candidates", "arena_lookahead_max_steps",
                                       "arena_lookahead_max_depth", "arena_lookahead_max_nodes"}) {
                params_ref disabled(enabled);
                disabled.set_uint(budget, 0);
                check(m, source, baseline, disabled, &finite);
            }
            params_ref limited(enabled);
            limited.set_uint("arena_lookahead_max_nodes", 1);
            check(m, source, baseline, limited, &finite);
            for (char const* budget : {"arena_lookahead_max_steps", "arena_lookahead_max_depth"}) {
                params_ref tiny(enabled);
                tiny.set_uint(budget, 1);
                check(m, source, baseline, tiny, &finite);
            }
            expr_ref z(m.mk_const(symbol("lookahead_opaque_z"), bv.mk_sort(2 * width)), m);
            expr_ref joined(bv.mk_concat(x, y), m), no_gain(bv.mk_bv_and(joined, z), m);
            ordinary(no_gain, baseline);
            arena_rewriter rejected(m, enabled);
            expr_ref rejected_result(m);
            rejected(no_gain, rejected_result);
            ENSURE(rejected_result == baseline && lookahead_stat(rejected, "arena-lookahead.tried") > 0);
            ENSURE(lookahead_stat(rejected, "arena-lookahead.accepted") == 0);
            ordinary(source, baseline);
            params_ref caching(enabled);
            caching.set_bool("cache_all", true);
            arena_rewriter cached(m, caching);
            expr_ref result(m);
            cached(source, result);
            ENSURE(result == target && lookahead_stat(cached, "arena-lookahead.accepted") > 0);
            unsigned trials = lookahead_stat(cached, "arena-lookahead.tried");
            cached(source, result);
            ENSURE(cached.get_num_steps() == 0 && lookahead_stat(cached, "arena-lookahead.tried") == trials);
            params_ref off;
            off.set_bool("arena_lookahead", false);
            cached.updt_params(off); cached(source, result);
            ENSURE(result == baseline);
            cached.updt_params(enabled); cached(source, result);
            ENSURE(result == target);
            cached.reset_statistics(); cached(source, result);
            ENSURE(result == target && cached.get_num_steps() == 0 && lookahead_stat(cached, "arena-lookahead.tried") == 0);

            arena::rewrite_session session(m, enabled);
            auto slot = session.add_root(source);
            session.push(); session.rewrite();
            ENSURE(session.export_root(slot) == target);
            session.pop();
            ENSURE(session.export_root(slot) == source && session.arena().check_invariant());
            session.rewrite();
            ENSURE(session.export_root(slot) == target);
            if (proofs) {
                proof_ref proof = session.proof(slot);
                proof_checker checker(m);
                expr_ref_vector conditions(m);
                ENSURE(checker.check(proof, conditions));
                for (auto condition : conditions) valid(m, condition, &finite);
            }
        }
        {
            expr_ref x(m.mk_const(symbol("lookahead_cut_x"), bv.mk_sort(2)), m);
            expr_ref y(m.mk_const(symbol("lookahead_cut_y"), bv.mk_sort(2)), m);
            expr_ref zero(bv.mk_numeral(rational(0), 1), m);
            expr_ref high(bv.mk_concat(zero, x), m), low(bv.mk_concat(y, zero), m);
            expr_ref source(bv.mk_bv_and(high, low), m);
            expr_ref xbit(bv.mk_extract(1, 1, x), m), ybit(bv.mk_extract(0, 0, y), m);
            expr_ref middle(bv.mk_bv_and(xbit, ybit), m);
            expr* pieces[] = {zero, middle, zero};
            expr_ref expected(bv.mk_concat(3, pieces), m);
            ptr_vector<expr> finite; finite.push_back(x); finite.push_back(y);
            params_ref unsorted(enabled);
            unsorted.set_bool("bv_sort_ac", false);
            check(m, source, expected, unsorted, &finite);
            arena_rewriter rw(m, unsorted);
            expr_ref result(m);
            rw(source, result);
            ENSURE(result == expected && lookahead_stat(rw, "arena-lookahead.tried") >= 3);
        }
        {
            sort* sorts[] = {bv.mk_sort(4), bv.mk_sort(4)};
            symbol names[] = {symbol("lookahead_bound_x"), symbol("lookahead_bound_y")};
            expr_ref x(m.mk_var(0, sorts[0]), m), y(m.mk_var(1, sorts[1]), m);
            expr_ref zero(bv.mk_numeral(rational(0), 4), m);
            expr_ref high(bv.mk_concat(zero, x), m), low(bv.mk_concat(y, zero), m);
            expr_ref masked(bv.mk_bv_and(high, low), m), result(bv.mk_numeral(rational(0), 8), m);
            expr_ref body(m.mk_eq(masked, result), m);
            expr_ref source(m.mk_forall(2, sorts, names, body), m);
            check(m, source, m.mk_true(), enabled);
        }
        expr_ref x(m.mk_const(symbol("lookahead_cancel_x"), bv.mk_sort(4)), m);
        expr_ref y(m.mk_const(symbol("lookahead_cancel_y"), bv.mk_sort(4)), m);
        expr_ref zero(bv.mk_numeral(rational(0), 4), m);
        expr_ref high(bv.mk_concat(zero, x), m), low(bv.mk_concat(y, zero), m);
        expr_ref source(bv.mk_bv_and(high, low), m);
        params_ref checked(enabled);
        checked.set_bool("arena_check", true);
        bool interrupted = false;
        for (unsigned budget = 10; budget <= 800 && !interrupted; budget += 10) {
            rewrite_arena a(m); rewrite_arena_bridge bridge(a);
            auto root = bridge.import_expr(source);
            auto nodes = a.num_nodes(), undo = a.num_undo_records();
            arena_rewriter rw(a, checked);
            expr_ref output(m); proof_ref proof(m);
            bool canceled = false;
            {
                scoped_rlimit limit(m.limit(), budget);
                try { rw(source, output, proof); canceled = m.limit().is_canceled(); }
                catch (rewriter_exception const&) { canceled = true; }
            }
            if (!canceled) continue;
            interrupted = lookahead_stat(rw, "arena-lookahead.tried") > 0;
            ENSURE(output == source && !proof && rw.get_cache_size() == 0);
            ENSURE(a.num_nodes() == nodes && a.num_undo_records() == undo && a.check_invariant() && a.check_query_state());
            rw(source, output, proof);
            ENSURE(bv.is_zero(output) && bridge.export_expr(root) == source);
        }
        ENSURE(interrupted);
    }
}

class lookahead_probe : public arena::rewriter_plugin, public arena::lookahead_rewriter::reducer {
    arena::rewrite_builder& b;
    arena::bv_rewriter native;
    bool reverse, cancel_replay;
    unsigned mismatch;
    unsigned applications = 0;
public:
    lookahead_probe(arena::rewrite_builder& b, bool reverse, unsigned mismatch, bool cancel_replay = false):
        b(b), native(b), reverse(reverse), cancel_replay(cancel_replay), mismatch(mismatch) {}
    family_id get_family_id() const override { return b.bv.get_family_id(); }
    std::pair<br_status, symbol> reduce(arena::node_id n, arena::node_id& result) override { return native.reduce(n, result); }
    std::pair<br_status, symbol> reduce_core(arena::node_id n, arena::node_id& result) override {
        if (mismatch != 4) return native.reduce(n, result);
        auto zero = b.bv_number(rational(0), b.bv.get_bv_size(b.a.get_sort(n)));
        result = b.mk_bv(OP_BXOR, {n, zero});
        return {BR_REWRITE_FULL, symbol::null};
    }
    void get_candidates(arena::node_id, candidate_ids& ids) const override {
        ids.push_back(reverse ? 7 : 3); ids.push_back(reverse ? 3 : 7);
    }
    bool apply_candidate(arena::node_id n, unsigned id, arena::node_id& result, symbol& rule) override {
        ++applications;
        if (mismatch == 3) {
            // Five distinct nodes exceed the four-node budget under hash-consing.
            result = n;
            for (unsigned i = 0; i < 5; ++i) result = b.mk_bv(OP_BOR, {result, n});
            return true;
        }
        if (mismatch == 5 && applications == 3) {
            result = b.mk_bv(OP_BOR, {n, n});
            return false;
        }
        if ((mismatch == 1 || mismatch == 2) && applications == 3) {
            if (mismatch == 1) result = b.mk_bv(OP_BAND, {n, n});
            else result = b.bv_number(rational(1), b.bv.get_bv_size(b.a.get_sort(n)));
        }
        else if (id == 3) {
            auto zero = b.bv_number(rational(0), b.bv.get_bv_size(b.a.get_sort(n)));
            result = b.mk_bv(OP_BAND, {n, zero});
        }
        else result = b.mk_bv(OP_BXOR, {n, n});
        rule = symbol(id == 3 ? "lookahead.test.3" : "lookahead.test.7");
        if (mismatch == 6 && applications == 3) rule = symbol("lookahead.changed.label");
        if (cancel_replay && applications == 3) b.m.limit().cancel();
        return true;
    }
};

static void lookahead_trial_isolation() {
    ast_manager m(ast_config{PGM_ENABLED});
    reg_decl_plugins(m);
    bv_util bv(m);
    expr_ref x(m.mk_const(symbol("lookahead_trial_x"), bv.mk_sort(4)), m);
    expr_ref y(m.mk_const(symbol("lookahead_trial_y"), bv.mk_sort(4)), m);
    expr_ref zero(bv.mk_numeral(rational(0), 4), m), zero8(bv.mk_numeral(rational(0), 8), m);
    expr_ref high(bv.mk_concat(zero, x), m), low(bv.mk_concat(y, zero), m);
    expr_ref source(bv.mk_bv_and(high, low), m), warm(bv.mk_bv_xor(source, source), m);
    rewrite_arena a(m); rewrite_arena_bridge bridge(a); arena::rewrite_builder b(a);
    auto root = bridge.import_expr(source);
    rewrite_arena::statistics counters;
    a.set_statistics(&counters);
    arena::proof_trace trace(m, bridge);
    auto original_nodes = a.num_nodes(), original_undo = a.num_undo_records();
    for (unsigned mismatch : {0u, 1u, 2u, 5u, 6u}) for (bool reverse : {false, true}) {
        auto mark = a.mark();
        auto proof_mark = trace.mark();
        params_ref params;
        arena::lookahead_rewriter engine(b, params);
        lookahead_probe plugin(b, reverse, mismatch);
        arena::node_id result;
        symbol rule;
        unsigned reason = arena::proof_trace::none;
        // Proof steps export their terms when recorded, so trials may build ASTs.
        bool accepted = engine.select(root, plugin, plugin, result, rule, &trace, reason);
        ENSURE(accepted == (mismatch == 0));
        if (accepted) {
            ENSURE(rule == symbol("lookahead.test.3") && b.equal(result, b.bv_number(rational(0), 8)));
            proof_ref proof = trace.extract(reason);
            expr_ref equality(m.mk_eq(source, zero8), m);
            ENSURE(m.get_fact(proof) == equality);
            proof_checker checker(m); expr_ref_vector conditions(m);
            ENSURE(checker.check(proof, conditions));
            for (auto condition : conditions) valid(m, condition);
        }
        else ENSURE(trace.mark() == proof_mark && a.num_nodes() == original_nodes && a.num_undo_records() == original_undo);
        trace.rollback(proof_mark);
        a.rollback(mark);
        ENSURE(a.num_nodes() == original_nodes && a.num_undo_records() == original_undo && a.check_invariant());
        // The next branch deliberately reuses rolled-back row indices.
        auto scratch_mark = a.mark();
        b.mk_bv(OP_BOR, {root, root});
        a.rollback(scratch_mark);
        counters.materializations = 0;
    }
    for (unsigned failure : {3u, 4u}) {
        params_ref params;
        params.set_uint("arena_lookahead_max_nodes", failure == 3 ? 4 : 32);
        params.set_uint("arena_lookahead_max_steps", failure == 3 ? 64 : 4);
        arena::lookahead_rewriter engine(b, params);
        lookahead_probe plugin(b, false, failure);
        arena::node_id result;
        symbol rule;
        unsigned reason = arena::proof_trace::none, proof_mark = trace.mark();
        ENSURE(!engine.select(root, plugin, plugin, result, rule, &trace, reason));
        statistics st;
        engine.collect_statistics(st);
        bool exhausted = false;
        for (unsigned i = 0; i < st.size(); ++i)
            exhausted |= std::string(st.get_key(i)) == "arena-lookahead.over-budget" && st.get_uint_value(i) > 0;
        ENSURE(exhausted && trace.mark() == proof_mark);
        ENSURE(a.num_nodes() == original_nodes && a.num_undo_records() == original_undo && a.check_invariant());
    }
    {
        params_ref params;
        params.set_uint("arena_lookahead_max_nodes", 8);
        arena::lookahead_rewriter engine(b, params);
        lookahead_probe plugin(b, false, 0, true);
        arena::node_id result;
        symbol rule;
        unsigned reason = arena::proof_trace::none, proof_mark = trace.mark();
        bool canceled = false;
        {
            scoped_rlimit limit(m.limit(), 0);
            try { engine.select(root, plugin, plugin, result, rule, &trace, reason); }
            catch (rewriter_exception const&) { canceled = true; }
        }
        ENSURE(canceled && trace.mark() == proof_mark);
        ENSURE(a.num_nodes() == original_nodes && a.num_undo_records() == original_undo);
        auto mark = a.mark();
        for (unsigned i = 0; i < 9; ++i) b.mk_bv(OP_BOR, {root, root});
        a.rollback(mark);
        ENSURE(a.check_invariant());
    }
    a.set_statistics(nullptr);
}

static void boolean_rules() {
    ast_manager m(ast_config{PGM_ENABLED});
    reg_decl_plugins(m);
    expr_ref p(m.mk_const(symbol("p"), m.mk_bool_sort()), m);
    expr_ref q(m.mk_const(symbol("q"), m.mk_bool_sort()), m);
    expr_ref np(m.mk_not(p), m), nq(m.mk_not(q), m);
    expr_ref both(m.mk_and(p, q), m), either(m.mk_or(p, q), m);
    check(m, m.mk_and(p, np), m.mk_false());
    check(m, m.mk_or(p, np), m.mk_true());
    check(m, m.mk_and(p, either), p);
    check(m, m.mk_or(p, both), p);
    check(m, m.mk_eq(np, nq), m.mk_eq(p, q));
    check(m, m.mk_ite(np, m.mk_false(), m.mk_true()), p);
    check(m, m.mk_implies(p, q));
    check(m, m.mk_xor(p, p), m.mk_false());
    expr* distinct[] = {p, q, np};
    check(m, m.mk_distinct(3, distinct), m.mk_false());
    bv_util bv(m);
    expr_ref bit_zero(m.mk_app(bv.get_family_id(), OP_BIT0), m), numeral_zero(bv.mk_numeral(rational(0), 1), m);
    expr_ref bit_one(m.mk_app(bv.get_family_id(), OP_BIT1), m);
    expr* equal_literals[] = {bit_zero, numeral_zero, bit_one};
    check(m, m.mk_distinct(3, equal_literals), m.mk_false());
    func_decl_ref f(m.mk_func_decl(symbol("f"), m.mk_bool_sort(), m.mk_bool_sort(), m.mk_bool_sort()), m);
    expr_ref shared(m.mk_and(p, m.mk_true()), m);
    expr_ref shared_parent(m.mk_app(f.get(), shared.get(), shared.get()), m);
    expr_ref expected_parent(m.mk_app(f.get(), p.get(), p.get()), m);
    check(m, shared_parent, expected_parent);
    params_ref params;
    params.set_bool("elim_and", true);
    params.set_bool("elim_ite", true);
    check(m, both, nullptr, params);
    check(m, m.mk_ite(p, q, nq), nullptr, params);
}

static void arithmetic_rules() {
    ast_manager m(ast_config{PGM_ENABLED});
    reg_decl_plugins(m);
    arith_util arith(m);
    expr_ref x(m.mk_const(symbol("x"), arith.mk_int()), m);
    expr_ref y(m.mk_const(symbol("y"), arith.mk_int()), m);
    expr_ref z(m.mk_const(symbol("z"), arith.mk_real()), m);
    expr_ref zero(arith.mk_int(0), m), one(arith.mk_int(1), m), two(arith.mk_int(2), m);
    expr_ref five(arith.mk_int(5), m), seven(arith.mk_int(7), m);
    expr_ref minus_seven(arith.mk_int(-7), m), minus_three(arith.mk_int(-3), m), three(arith.mk_int(3), m);
    expr_ref sum(arith.mk_add(x, y), m), negx(arith.mk_uminus(x), m), twice(arith.mk_mul(two, x), m);
    check(m, arith.mk_add(sum, negx), y);
    check(m, arith.mk_sub(sum, y), x);
    check(m, arith.mk_mul(zero, sum), zero);
    check(m, arith.mk_lt(twice, five), m.mk_not(arith.mk_ge(x, three)));
    check(m, m.mk_eq(twice, five), m.mk_false());
    check(m, arith.mk_idiv(minus_seven, three), minus_three);
    check(m, arith.mk_mod(minus_seven, minus_three), two);
    check(m, arith.mk_rem(minus_seven, minus_three), arith.mk_int(-2));
    check(m, arith.mk_idiv(x, x));
    check(m, arith.mk_mod(x, x));
    check(m, arith.mk_div(z, z));
    expr_ref fraction(arith.mk_numeral(rational(-7, 2), false), m);
    check(m, arith.mk_to_int(fraction), arith.mk_int(-4));
    check(m, arith.mk_is_int(fraction), m.mk_false());
    params_ref params;
    params.set_bool("som", true);
    check(m, arith.mk_mul(sum, sum), nullptr, params);
    params.reset();
    params.set_bool("hoist_mul", true);
    expr_ref xz(arith.mk_mul(x, y), m), xx(arith.mk_mul(x, x), m);
    check(m, arith.mk_add(xz, xx), nullptr, params);
    params.reset();
    params.set_bool("mul_to_power", true);
    check(m, xx, nullptr, params);
}

static void mined_bv_gaps() {
    for (bool proofs : {false, true}) {
        ast_manager m(ast_config{proofs ? PGM_ENABLED : PGM_DISABLED});
        reg_decl_plugins(m);
        bv_util bv(m);
        for (unsigned width = 2; width <= 5; ++width) {
            expr_ref x(m.mk_const(symbol("mined_x"), bv.mk_sort(width)), m);
            expr_ref y(m.mk_const(symbol("mined_y"), bv.mk_sort(width)), m);
            expr_ref zero(bv.mk_numeral(rational(0), width), m);
            expr_ref fill(bv.mk_numeral(rational(0), 2), m);
            expr* fields[] = {fill, x, fill, y};
            expr_ref joined(bv.mk_concat(4, fields), m), unknown(bv.mk_concat(x, y), m);
            rational target = rational(3) * rational::power_of_two(width + 2) + rational(1);
            expr_ref numeral(bv.mk_numeral(target, 2 * width + 4), m);
            expr_ref compact(bv.mk_numeral(rational(3) * rational::power_of_two(width) + rational(1), 2 * width), m);
            expr_ref equality(m.mk_eq(joined, numeral), m), expected(m.mk_eq(unknown, compact), m);
            check(m, equality, expected);
            numeral = bv.mk_numeral(target + rational::power_of_two(2 * width + 2), 2 * width + 4);
            check(m, m.mk_eq(numeral, joined), m.mk_false());

            expr_ref wide_x(bv.mk_sign_extend(width + 2, x), m);
            expr_ref wide_y(bv.mk_sign_extend(width + 2, y), m);
            expr_ref product(bv.mk_bv_mul(wide_x, wide_y), m);
            expr_ref low(bv.mk_extract(2 * width - 1, 0, product), m);
            expr_ref narrow_x(bv.mk_sign_extend(width, x), m);
            expr_ref narrow_y(bv.mk_sign_extend(width, y), m);
            expr_ref narrow_product(bv.mk_bv_mul(narrow_x, narrow_y), m);
            check(m, m.mk_eq(low, narrow_product), m.mk_true());

            ptr_vector<expr> finite;
            finite.push_back(x);
            for (unsigned shift = 1; shift < width; ++shift) {
                expr_ref factor(bv.mk_numeral(rational::power_of_two(shift), width), m);
                expr_ref mask(bv.mk_numeral(rational::power_of_two(shift) - rational(1), width), m);
                expr_ref multiplied(bv.mk_bv_mul(factor, x), m);
                expr_ref masked(bv.mk_bv_and(multiplied, mask), m);
                check(m, masked, zero, params_ref(), &finite);
                mask = factor;
                masked = bv.mk_bv_and(multiplied, mask);
                check(m, masked, nullptr, params_ref(), &finite);
            }
        }
    }
}

// SEA_MLIR_FEATURES.md sections 1-6: each rewrite is checked for equivalence and must not grow
// the expression.
static void sea_feature_rules() {
    ast_manager m;
    reg_decl_plugins(m);
    bv_util bv(m);
    expr_ref x(m.mk_const("sea_x", bv.mk_sort(8)), m), y(m.mk_const("sea_y", bv.mk_sort(8)), m);
    expr_ref z(m.mk_const("sea_z", bv.mk_sort(4)), m);
    expr_ref c(m.mk_const("sea_c", m.mk_bool_sort()), m), d(m.mk_const("sea_d", m.mk_bool_sort()), m);
    auto n8 = [&](unsigned v) { return expr_ref(bv.mk_numeral(rational(v), 8), m); };
    auto simplify = [&](expr* raw) {
        expr_ref e(raw, m);
        arena_rewriter rw(m, params_ref());
        expr_ref r(m);
        rw(e, r);
        check(m, e);
        ENSURE(get_num_exprs(r) <= get_num_exprs(e));
        return r;
    };
    auto contains = [&](expr* e, std::function<bool(expr*)> const& p) {
        for (expr* s : subterms::all(expr_ref(e, m))) if (p(s)) return true;
        return false;
    };
    auto has_ite = [&](expr* e) { return contains(e, [&](expr* s) { return m.is_ite(s); }); };
    // Section 1: ite trees of numerals compared with numerals or with each other.
    expr_ref r = simplify(m.mk_eq(m.mk_ite(c, n8(1), n8(2)), n8(1)));
    ENSURE(r == c);
    r = simplify(m.mk_eq(m.mk_ite(c, n8(1), n8(2)), n8(3)));
    ENSURE(m.is_false(r));
    r = simplify(m.mk_eq(m.mk_ite(c, n8(1), n8(2)), m.mk_ite(d, n8(1), n8(3))));
    ENSURE(!has_ite(r) && !contains(r, [&](expr* s) { return m.is_eq(s) && bv.is_bv(to_app(s)->get_arg(0)); }));
    // The values may have any sort.
    arith_util arith(m);
    seq_util seq(m);
    r = simplify(m.mk_eq(m.mk_ite(c, arith.mk_int(1), arith.mk_int(2)), arith.mk_int(2)));
    ENSURE(r == m.mk_not(c));
    expr_ref a(seq.str.mk_string("a"), m), bstr(seq.str.mk_string("b"), m);
    r = simplify(m.mk_eq(m.mk_ite(c, a, bstr), a));
    ENSURE(r == c);
    r = simplify(m.mk_eq(m.mk_ite(c, a, bstr), seq.str.mk_string("c")));
    ENSURE(m.is_false(r));
    // n-ary xor cancels equal pairs and folds negations into the parity.
    {
        expr* xs[] = {c, d, c};
        r = simplify(m.mk_app(m.get_basic_family_id(), OP_XOR, 3, xs));
        ENSURE(r == d);
        expr* ys[] = {c, m.mk_not(c)};
        r = simplify(m.mk_app(m.get_basic_family_id(), OP_XOR, 2, ys));
        ENSURE(m.is_true(r));
    }
    // Section 6: swapped repeated ite arms.
    // They apply when the inner condition is a negation, so that no node is added.
    r = simplify(m.mk_ite(c, x, m.mk_ite(m.mk_not(d), y, x)));
    ENSURE(m.is_ite(r) && to_app(r)->get_arg(1) == x && to_app(r)->get_arg(2) == y);
    r = simplify(m.mk_ite(c, m.mk_ite(m.mk_not(d), x, y), x));
    ENSURE(m.is_ite(r) && to_app(r)->get_arg(1) == y && to_app(r)->get_arg(2) == x);
    // Section 2: comparisons against numerals as slice or sign-bit tests.
    auto is_slice_eq = [&](expr* e) { return m.is_eq(e) && bv.is_extract(to_app(e)->get_arg(0)); };
    // A slice test is used only when the query already has the slice.
    expr_ref h(m.mk_const("sea_h", bv.mk_sort(4)), m);
    expr_ref high(m.mk_eq(bv.mk_extract(7, 4, x), h), m);
    r = simplify(m.mk_and(bv.mk_ule(x, n8(0x0f)), high));
    ENSURE(!contains(r, [&](expr* s) { return bv.is_bv_ule(s); }));
    r = simplify(m.mk_and(bv.mk_ule(n8(0xf0), x), high));
    ENSURE(!contains(r, [&](expr* s) { return bv.is_bv_ule(s); }));
    r = simplify(bv.mk_ule(x, n8(0x0f)));
    ENSURE(!is_slice_eq(r));
    expr_ref sign(m.mk_eq(bv.mk_extract(7, 7, x), m.mk_const("sea_s", bv.mk_sort(1))), m);
    r = simplify(m.mk_and(bv.mk_sle(x, n8(0xff)), sign));
    ENSURE(!contains(r, [&](expr* s) { return bv.is_bv_sle(s); }));
    r = simplify(m.mk_and(bv.mk_sle(n8(0), x), sign));
    ENSURE(!contains(r, [&](expr* s) { return bv.is_bv_sle(s); }));
    // Without the sign-bit slice the comparison is kept.
    r = simplify(bv.mk_sle(n8(0), x));
    ENSURE(contains(r, [&](expr* s) { return bv.is_bv_sle(s); }));
    // Section 3: an offset sum compared with a numeral becomes one bound on the summand.
    r = simplify(bv.mk_ule(bv.mk_bv_add(x, n8(5)), n8(4)));
    ENSURE(!contains(r, [&](expr* s) { return bv.is_bv_add(s); }));
    r = simplify(bv.mk_ule(n8(5), bv.mk_bv_add(x, n8(5))));
    ENSURE(!contains(r, [&](expr* s) { return bv.is_bv_add(s); }));
    r = simplify(bv.mk_sle(bv.mk_bv_add(x, n8(5)), n8(0x84)));
    // Two bounds would grow the term, so a sum with a wrapping interval is kept.
    r = simplify(bv.mk_ule(bv.mk_bv_add(x, n8(5)), n8(0x12)));
    ENSURE(contains(r, [&](expr* s) { return bv.is_bv_add(s); }));
    // Section 4: known low zero bits refute equalities.
    r = simplify(m.mk_eq(bv.mk_bv_mul(n8(2), x), n8(3)));
    ENSURE(m.is_false(r));
    r = simplify(m.mk_eq(bv.mk_bv_add(bv.mk_bv_mul(n8(4), x), n8(1)), bv.mk_bv_mul(n8(2), y)));
    ENSURE(m.is_false(r));
    // Section 5: sign-extension equalities are narrowed or refuted.
    r = simplify(m.mk_eq(bv.mk_sign_extend(4, z), n8(0x70)));
    ENSURE(m.is_false(r));
    r = simplify(m.mk_eq(bv.mk_sign_extend(4, z), n8(0xf8)));
    ENSURE(r == m.mk_eq(z, bv.mk_numeral(rational(8), 4)));
}

static void bv_nary_subtraction() {
    ast_manager m;
    reg_decl_plugins(m);
    bv_util bv(m);
    for (unsigned width : {1u, 8u, 65u}) {
        expr_ref x(m.mk_const(symbol("sub_x"), bv.mk_sort(width)), m);
        expr_ref y(m.mk_const(symbol("sub_y"), bv.mk_sort(width)), m);
        expr_ref z(m.mk_const(symbol("sub_z"), bv.mk_sort(width)), m);
        expr_ref_vector args(m);
        expr_ref folded(x, m);
        for (expr* operand : {x.get(), y.get(), z.get(), y.get()}) {
            if (!args.empty())
                folded = bv.mk_bv_sub(folded, operand);
            args.push_back(operand);
            expr_ref source(m.mk_app(bv.get_family_id(), OP_BSUB, args.size(), args.data()), m);
            ENSURE(to_app(source)->get_num_args() == args.size());
            ENSURE(!to_app(source)->get_decl()->is_associative());
            valid(m, m.mk_eq(source, folded));
            check(m, source);
        }
        bool rejected = false;
        try {
            expr_ref invalid(m.mk_app(bv.get_family_id(), OP_BSUB, 0, static_cast<expr* const*>(nullptr)), m);
        }
        catch (default_exception const&) { rejected = true; }
        ENSURE(rejected);
        expr_ref wrong_width(bv.mk_numeral(rational(0), width + 1), m);
        expr* mixed[] = {x, y, wrong_width};
        rejected = false;
        try {
            expr_ref invalid(m.mk_app(bv.get_family_id(), OP_BSUB, 3, mixed), m);
        }
        catch (default_exception const&) { rejected = true; }
        ENSURE(rejected);
    }
}

static void bv_nary_nand_nor() {
    ast_manager m;
    reg_decl_plugins(m);
    bv_util bv(m);
    scoped_rlimit limit(m.limit(), 10000000);
    for (unsigned width : {1u, 8u, 65u}) {
        expr_ref x(m.mk_const("nand_x", bv.mk_sort(width)), m);
        expr_ref y(m.mk_const("nand_y", bv.mk_sort(width)), m);
        expr_ref z(m.mk_const("nand_z", bv.mk_sort(width)), m);
        for (auto op : {OP_BNAND, OP_BNOR}) {
            expr_ref_vector args(m);
            for (expr* operand : {x.get(), y.get(), z.get(), y.get()}) {
                args.push_back(operand);
                expr_ref source(m.mk_app(bv.get_family_id(), op, args.size(), args.data()), m);
                expr_ref base(m.mk_app(bv.get_family_id(), op == OP_BNAND ? OP_BAND : OP_BOR,
                                      args.size(), args.data()), m);
                expr_ref expected(bv.mk_bv_not(base), m);
                ENSURE(to_app(source)->get_decl()->get_arity() == args.size());
                ENSURE(!to_app(source)->get_decl()->is_associative());
                valid(m, m.mk_eq(source, expected));
                check(m, source);
            }
            bool rejected = false;
            try {
                expr_ref invalid(m.mk_app(bv.get_family_id(), op, 0, static_cast<expr* const*>(nullptr)), m);
            }
            catch (default_exception const&) { rejected = true; }
            ENSURE(rejected);
            expr_ref wrong_width(bv.mk_numeral(rational(0), width + 1), m);
            expr* mixed[] = {x, y, wrong_width};
            rejected = false;
            try {
                expr_ref invalid(m.mk_app(bv.get_family_id(), op, 3, mixed), m);
            }
            catch (default_exception const&) { rejected = true; }
            ENSURE(rejected);

            for (unsigned arity = 1; arity <= 4; ++arity) {
                for (unsigned assignment = 0; assignment < (1u << arity); ++assignment) {
                    expr_ref_vector constants(m);
                    bool bit = op == OP_BNAND;
                    rational all = rational::power_of_two(width) - rational(1);
                    for (unsigned i = 0; i < arity; ++i) {
                        bool value = (assignment & (1u << i)) != 0;
                        bit = op == OP_BNAND ? bit && value : bit || value;
                        constants.push_back(bv.mk_numeral(value ? all : rational(0), width));
                    }
                    expr_ref source(m.mk_app(bv.get_family_id(), op, arity, constants.data()), m);
                    expr_ref expected(bv.mk_numeral(bit ? rational(0) : all, width), m);
                    expr_ref equality(m.mk_eq(source, expected), m);

                    // Internalize the raw application before any rewriting can hide its fold.
                    smt_params params;
                    smt::context ctx(m, params);
                    ctx.push();
                    ctx.internalize(equality, true);
                    ctx.mark_as_relevant(equality.get());
                    ctx.assign(~ctx.get_literal(equality), smt::b_justification::mk_axiom());
                    ENSURE(ctx.check() == l_false);

                    params_ref p;
                    p.set_bool("euf", true);
                    sat::solver sat(p, m.limit());
                    atom2bool_var atoms(m);
                    goal2sat::dep2asm_map dependencies;
                    goal2sat compiler;
                    compiler.init(m, p, sat, atoms, dependencies, false);
                    auto literal = compiler.internalize(equality);
                    sat.add_clause(~literal, sat::status::asserted());
                    ENSURE(sat.check() == l_false);
                }
            }
        }
    }
}

static void bv_smod_zero_dividend() {
    ast_manager m;
    reg_decl_plugins(m);
    bv_util bv(m);
    for (unsigned width : {1u, 8u, 32u}) {
        expr_ref zero(bv.mk_numeral(rational(0), width), m);
        expr_ref one(bv.mk_numeral(rational(1), width), m);
        expr_ref all(bv.mk_numeral(rational::power_of_two(width) - rational(1), width), m);
        expr_ref y(m.mk_const(symbol("smod_divisor"), bv.mk_sort(width)), m);
        expr_ref at_zero(bv.mk_bv_smod0(zero), m);
        expr_ref remainder(bv.mk_bv_urem(zero, y), m);
        expr_ref condition(m.mk_eq(y, zero), m);
        expr_ref guarded(m.mk_ite(condition, at_zero, remainder), m);
        for (bool hi_div0 : {false, true}) {
            params_ref params;
            params.set_bool("hi_div0", hi_div0);
            bv_rewriter reducer(m, params);
            expr_ref result(m), source(bv.mk_bv_smod(zero, y), m);
            expr* args[] = {zero, y};
            ENSURE(reducer.mk_app_core(to_app(source)->get_decl(), 2, args, result) != BR_FAILED);
            ENSURE(result == (hi_div0 ? remainder : guarded));
            expr_ref internal(m.mk_app(bv.get_family_id(), OP_BSMOD_I, zero, y), m);
            ENSURE(reducer.mk_app_core(to_app(internal)->get_decl(), 2, args, result) != BR_FAILED);
            ENSURE(result == remainder);

            th_rewriter reference(m, params);
            expr_ref expected(m);
            reference(source, result);
            reference(hi_div0 ? remainder : guarded, expected);
            ENSURE(result == expected);
            for (expr* divisor : {zero.get(), one.get(), all.get()}) {
                source = bv.mk_bv_smod(zero, divisor);
                reference(source, result);
                ENSURE(result == (!hi_div0 && divisor == zero.get() ? at_zero : zero));
            }
        }
    }
}

static void prioritized_bv_gaps() {
    for (bool proofs : {false, true}) {
        ast_manager m(ast_config{proofs ? PGM_ENABLED : PGM_DISABLED});
        reg_decl_plugins(m);
        bv_util bv(m);
        for (unsigned w : {2u, 3u, 4u}) {
            expr_ref x(m.mk_const(symbol("priority_x"), bv.mk_sort(w)), m);
            expr_ref y(m.mk_const(symbol("priority_y"), bv.mk_sort(w)), m);
            ptr_vector<expr> finite;
            finite.push_back(x); finite.push_back(y);
            expr_ref zero(bv.mk_numeral(rational(0), w), m), one(bv.mk_numeral(rational(1), w), m);
            expr_ref two(bv.mk_numeral(rational(2), w), m), three(bv.mk_numeral(rational(3), w), m);
            expr_ref left(bv.mk_bv_add(x, y), m), right(bv.mk_bv_add(y, three), m);
            expr_ref expected(m.mk_eq(x, three), m);
            check(m, m.mk_eq(left, right), expected, params_ref(), &finite);
            left = bv.mk_bv_add(x, three);
            right = bv.mk_bv_add(y, one);
            expr_ref shifted(bv.mk_bv_add(y, bv.mk_numeral(rational(-2), w)), m);
            expected = m.mk_eq(x, shifted);
            check(m, m.mk_eq(left, right), expected, params_ref(), &finite);
            expr_ref even(bv.mk_bv_mul(two, x), m), sum(bv.mk_bv_add(even, y), m);
            expected = m.mk_eq(even, zero);
            check(m, m.mk_eq(sum, y), expected, params_ref(), &finite);
            check(m, expected, expected, params_ref(), &finite);
            expr_ref product(bv.mk_bv_mul(x, y), m);
            left = bv.mk_bv_add(product, x);
            right = bv.mk_bv_add(product, y);
            expected = m.mk_eq(x, y);
            check(m, m.mk_eq(left, right), expected, params_ref(), &finite);
            left = bv.mk_bv_add(x, y);
            right = bv.mk_bv_add(left, one);
            check(m, m.mk_eq(left, right), m.mk_false(), params_ref(), &finite);

            expr_ref_vector placed(m);
            for (unsigned i = 0; i < 4; ++i) {
                expr_ref_vector pieces(m);
                for (unsigned j = 0; j < 4; ++j)
                    pieces.push_back(j == i ? (i % 2 ? y : x).get() : zero.get());
                placed.push_back(bv.mk_concat(pieces.size(), pieces.data()));
            }
            expr* fields[] = {x, y, x, y};
            expr_ref packed(bv.mk_concat(4, fields), m);
            for (auto op : {OP_BOR, OP_BXOR}) {
                expr_ref source(m.mk_app(bv.get_family_id(), op, placed.size(), placed.data()), m);
                check(m, source, packed, params_ref(), &finite);
                params_ref non_ac;
                non_ac.set_bool("bv_sort_ac", false);
                check(m, source, packed, non_ac, &finite);
            }
            expr_ref high_x(bv.mk_concat(x, zero), m), high_y(bv.mk_concat(y, zero), m);
            expr_ref overlap(bv.mk_bv_or(high_x, high_y), m), after(m);
            arena_rewriter rw(m);
            rw(overlap, after);
            ENSURE(is_app(after) && to_app(after)->get_decl_kind() == OP_BOR);
            check(m, overlap, nullptr, params_ref(), &finite);
            expr_ref signed_x(bv.mk_sign_extend(w, x), m);
            check(m, bv.mk_bv_or(signed_x, high_y), nullptr, params_ref(), &finite);
        }
        expr_ref x(m.mk_const("priority_mask_x", bv.mk_sort(8)), m);
        expr_ref y(m.mk_const("priority_mask_y", bv.mk_sort(8)), m);
        expr_ref high(bv.mk_bv_and(x, bv.mk_numeral(rational(240), 8)), m);
        expr_ref low(bv.mk_bv_and(y, bv.mk_numeral(rational(15), 8)), m);
        expr_ref masked(bv.mk_bv_or(high, low), m), after(m);
        arena_rewriter rw(m);
        rw(masked, after);
        ENSURE(bv.is_concat(after));
        check(m, masked);

        unsigned wide = 65536;
        expr_ref a(m.mk_const("priority_wide_a", bv.mk_sort(wide)), m);
        expr_ref c(m.mk_const("priority_wide_c", bv.mk_sort(wide)), m);
        expr_ref zero(bv.mk_numeral(rational(0), wide), m);
        high = bv.mk_concat(a, zero);
        low = bv.mk_concat(zero, c);
        expr_ref source(bv.mk_bv_or(high, low), m), expected(bv.mk_concat(a, c), m);
        rewrite_arena memory(m);
        rewrite_arena_bridge bridge(memory);
        arena::rewrite_builder builder(memory);
        arena::bv_rewriter plugin(builder);
        auto input = bridge.import_expr(source), want = bridge.import_expr(expected);
        auto mark = memory.mark();
        auto nodes = memory.num_nodes();
        arena::node_id result;
        {
            scoped_rlimit limit(m.limit(), 1000);
            ENSURE(plugin.reduce(input, result).first != BR_FAILED && builder.equal(result, want));
        }
        ENSURE(memory.num_nodes() - nodes < 16 && memory.check_invariant());
        memory.rollback(mark);
        ENSURE(memory.num_nodes() == nodes && memory.check_invariant());
    }
}

// Lookahead splits a bitwise operator over concatenations at the cuts of both sides (1), only
// the left side (4) or only the right side (5). One-sided splits that coincide with the
// two-sided split are not offered: they would cost a duplicate trial.
static void bv_lookahead_concat_candidates() {
    ast_manager m;
    reg_decl_plugins(m);
    bv_util bv(m);
    auto var = [&](char const* name, unsigned w) { return expr_ref(m.mk_const(name, bv.mk_sort(w)), m); };
    auto split = [&](std::initializer_list<unsigned> widths, char const* prefix) {
        expr_ref_vector parts(m);
        unsigned i = 0;
        for (unsigned w : widths)
            parts.push_back(var((std::string(prefix) + std::to_string(i++)).c_str(), w));
        return expr_ref(bv.mk_concat(parts.size(), parts.data()), m);
    };
    auto run = [&](std::initializer_list<unsigned> left, std::initializer_list<unsigned> right,
                   std::initializer_list<unsigned> expected) {
        rewrite_arena memory(m);
        rewrite_arena_bridge bridge(memory);
        arena::rewrite_builder builder(memory);
        arena::bv_rewriter plugin(builder);
        expr_ref source(bv.mk_bv_and(split(left, "cl"), split(right, "cr")), m);
        auto input = bridge.import_expr(source);
        arena::rewriter_plugin::candidate_ids ids;
        plugin.get_candidates(input, ids);
        std::sort(ids.begin(), ids.end());
        ENSURE(ids.size() == expected.size() && std::equal(ids.begin(), ids.end(), expected.begin()));
        vector<arena::node_id> targets;
        for (unsigned id : ids) {
            arena::node_id target;
            symbol rule;
            ENSURE(plugin.apply_candidate(input, id, target, rule));
            for (auto t : targets) ENSURE(!builder.equal(t, target));
            targets.push_back(target);
        }
    };
    run({4, 4}, {4, 4}, {1});
    run({2, 2, 4}, {4, 4}, {1, 5});
    run({4, 4}, {2, 2, 4}, {1, 4});
    run({2, 6}, {6, 2}, {1, 4, 5});
}

static void bv_constants() {
    ast_manager m;
    reg_decl_plugins(m);
    bv_util bv(m);
    th_rewriter reference(m);
    decl_kind kinds[] = {OP_BADD, OP_BSUB, OP_BMUL, OP_BAND, OP_BOR, OP_BXOR, OP_BUDIV, OP_BSDIV,
        OP_BUREM, OP_BSREM, OP_BSMOD, OP_BSHL, OP_BLSHR, OP_BASHR, OP_ULEQ, OP_SLEQ,
        OP_ULT, OP_SLT, OP_EXT_ROTATE_LEFT, OP_EXT_ROTATE_RIGHT, OP_BUADD_OVFL, OP_BSADD_OVFL,
        OP_BUSUB_OVFL, OP_BSSUB_OVFL, OP_BSMUL_NO_OVFL, OP_BSMUL_NO_UDFL, OP_BUMUL_NO_OVFL};
    for (unsigned width : {1u, 3u}) {
        for (unsigned x = 0; x < (1u << width); ++x) {
            expr_ref lhs(bv.mk_numeral(rational(x), width), m);
            for (unsigned y = 0; y < (1u << width); ++y) {
                expr_ref rhs(bv.mk_numeral(rational(y), width), m);
                for (auto kind : kinds) {
                    expr_ref source(m.mk_app(bv.get_family_id(), kind, lhs, rhs), m), expected(m);
                    reference(source, expected);
                    check(m, source, expected);
                }
            }
        }
    }
}

static void bv_symbolic() {
    ast_manager m(ast_config{PGM_ENABLED});
    reg_decl_plugins(m);
    bv_util bv(m);
    arith_util arith(m);
    expr_ref x(m.mk_const(symbol("x"), bv.mk_sort(8)), m), y(m.mk_const(symbol("y"), bv.mk_sort(8)), m);
    expr_ref i(m.mk_const(symbol("i"), arith.mk_int()), m);
    expr_ref zero(bv.mk_numeral(rational(0), 8), m), two(bv.mk_numeral(rational(2), 8), m);
    expr_ref all(bv.mk_numeral(rational(255), 8), m);
    expr_ref nx(bv.mk_bv_not(x), m), sum(bv.mk_bv_add(x, y), m), neg(bv.mk_bv_neg(x), m);
    check(m, bv.mk_bv_and(x, nx), zero);
    check(m, bv.mk_bv_or(x, nx), all);
    check(m, bv.mk_bv_add(sum, neg), y);
    check(m, bv.mk_bv_udiv(x, two));
    check(m, bv.mk_bv_urem(x, two));
    check(m, bv.mk_bv_sdiv(x, zero));
    check(m, bv.mk_bv_ashr(x, all));
    expr_ref high(bv.mk_extract(7, 4, x), m), low(bv.mk_extract(3, 0, x), m);
    check(m, bv.mk_concat(high, low), x);
    expr_ref joined(bv.mk_concat(x, y), m);
    check(m, bv.mk_extract(11, 4, joined));
    check(m, bv.mk_zero_extend(8, x));
    check(m, bv.mk_sign_extend(8, x));
    check(m, bv.mk_bit2bool(sum, 2));
    expr_ref small_x(bv.mk_extract(2, 0, x), m), small_y(bv.mk_extract(2, 0, y), m);
    check(m, bv.mk_bvsmul_no_ovfl(small_x, small_y));
    check(m, bv.mk_bvsmul_no_udfl(small_x, small_y));
    check(m, bv.mk_bvumul_no_ovfl(small_x, small_y));
    expr_ref cx(m.mk_const(symbol("cx"), bv.mk_sort(3)), m), cy(m.mk_const(symbol("cy"), bv.mk_sort(3)), m);
    ptr_vector<expr> finite;
    finite.push_back(cx);
    finite.push_back(cy);
    expr_ref ix(bv.mk_ubv2int(cx), m), iy(bv.mk_ubv2int(cy), m), isum(arith.mk_add(ix, iy), m);
    check(m, bv.mk_int2bv(3, isum), nullptr, params_ref(), &finite);
    check(m, bv.mk_int2bv(8, i));
    expr_ref bit(m.mk_const(symbol("bit"), bv.mk_sort(1)), m), bit_one(bv.mk_numeral(rational(1), 1), m);
    check(m, m.mk_eq(bit, bit_one), bv.mk_bit2bool(bit, 0));
    params_ref params;
    params.set_bool("bv_sort_ac", false);
    check(m, bv.mk_bv_and(x, y), nullptr, params);
    check(m, sum, nullptr, params);
}

static void driver_state() {
    ast_manager m;
    reg_decl_plugins(m);
    rewrite_arena a(m);
    rewrite_arena_bridge bridge(a);
    params_ref params;
    params.set_bool("cache_all", true);
    arena_rewriter rewriter(a, params);
    expr_ref p(m.mk_const(symbol("p"), m.mk_bool_sort()), m);
    func_decl_ref f(m.mk_func_decl(symbol("f"), m.mk_bool_sort(), m.mk_bool_sort()), m);
    expr_ref deep(p, m);
    for (unsigned i = 0; i < 4096; ++i) deep = m.mk_app(f.get(), deep.get());
    bridge.import_expr(deep);
    auto nodes = a.num_nodes();
    expr_ref result(m);
    proof_ref proof(m);
    rewriter(deep, result, proof);
    ENSURE(result == deep);
    ENSURE(a.num_nodes() == nodes);
    ENSURE(rewriter.get_num_steps() > 0);
    rewriter(deep, result);
    ENSURE(rewriter.get_num_steps() == 0);
    rewriter.updt_params(params_ref());
    rewriter(deep, result);
    ENSURE(result == deep && rewriter.get_num_steps() > 0);
    expr_ref source(m.mk_and(p, m.mk_true()), m);
    auto parent = bridge.import_expr(source);
    auto mark = a.mark();
    auto records = a.num_undo_records();
    auto proof_records = a.num_proof_records();
    {
        struct restore_max_steps {
            std::string value = gparams::get_value("rewriter.max_steps");
            ~restore_max_steps() { gparams::set("rewriter.max_steps", value.c_str()); }
        } restore;
        gparams::set("rewriter.max_steps", "0");
        bool rejected = false;
        try { rewriter(source, result, proof); }
        catch (rewriter_exception const&) { rejected = true; }
        ENSURE(rejected && result == source && !proof);
    }
    params.set_uint("max_steps", 1);
    rewriter.updt_params(params);
    bool rejected = false;
    try { rewriter(source, result, proof); }
    catch (rewriter_exception const&) { rejected = true; }
    ENSURE(rejected);
    ENSURE(result == source && !proof);
    ENSURE(a.num_undo_records() == records);
    ENSURE(a.num_proof_records() == proof_records);
    ENSURE(bridge.export_expr(parent) == source);
    ENSURE(a.check_invariant());
    params.set_uint("max_steps", std::numeric_limits<unsigned>::max());
    rewriter.updt_params(params);
    {
        scoped_rlimit limit(m.limit(), 2);
        rewriter(source, result, proof);
    }
    ENSURE(result == source && !proof);
    ENSURE(a.num_undo_records() == records);
    ENSURE(a.num_proof_records() == proof_records);
    ENSURE(bridge.export_expr(parent) == source);
    rewriter(source, result);
    ENSURE(result == p);
    a.rollback(mark);
    ENSURE(bridge.export_expr(parent) == source);
}

static void nested_replacements() {
    ast_manager m(ast_config{PGM_ENABLED});
    reg_decl_plugins(m);
    expr_ref p(m.mk_const(symbol("p"), m.mk_bool_sort()), m);
    expr_ref q(m.mk_const(symbol("q"), m.mk_bool_sort()), m);
    func_decl_ref f(m.mk_func_decl(symbol("f"), m.mk_bool_sort(), m.mk_bool_sort(), m.mk_bool_sort()), m);
    expr_ref deep(p, m);
    for (unsigned i = 0; i < 4; ++i) deep = m.mk_not(deep);
    expr_ref shallow(m.mk_and(q, m.mk_true()), m);
    expr_ref source(m.mk_app(f.get(), deep.get(), shallow.get()), m);
    expr_ref expected(m.mk_app(f.get(), p.get(), q.get()), m);
    check(m, source, expected);
}

static void depth_growing_replacement() {
    ast_manager m(ast_config{PGM_ENABLED});
    reg_decl_plugins(m);
    expr_ref p(m.mk_const(symbol("p"), m.mk_bool_sort()), m);
    expr_ref q(m.mk_const(symbol("q"), m.mk_bool_sort()), m);
    expr_ref r(m.mk_const(symbol("r"), m.mk_bool_sort()), m);
    func_decl_ref f(m.mk_func_decl(symbol("f"), m.mk_bool_sort(), m.mk_bool_sort(), m.mk_bool_sort()), m);
    expr_ref conjunction(m.mk_and(p, q), m), left(conjunction, m), right(r, m);
    for (unsigned i = 0; i < 2; ++i) left = m.mk_not(left);
    for (unsigned i = 0; i < 4; ++i) right = m.mk_not(right);
    expr_ref source(m.mk_app(f.get(), left.get(), right.get()), m);
    expr_ref np(m.mk_not(p), m), nq(m.mk_not(q), m);
    expr_ref disjunction(m.mk_or(np, nq), m), normalized(m.mk_not(disjunction), m);
    expr_ref expected(m.mk_app(f.get(), normalized.get(), r.get()), m);
    params_ref params;
    params.set_bool("elim_and", true);
    params.set_bool("sort_disjunctions", false);
    check(m, source, expected, params);
}

// Test-only family keeps registration tests independent of built-in plugins.
class test_seq_util {
    ast_manager& m;
    family_id family;
public:
    explicit test_seq_util(ast_manager& m): m(m), family(m.mk_family_id("arena_test_seq")) {
        m.register_plugin(family, alloc(seq_decl_plugin));
    }
    family_id get_family_id() const { return family; }
    sort* mk_seq(sort* element) {
        parameter p(element);
        return m.mk_sort(family, SEQ_SORT, 1, &p);
    }
    expr* mk_unit(expr* element) { return m.mk_app(family, OP_SEQ_UNIT, element); }
    expr* mk_concat(expr* first, expr* second) { return m.mk_app(family, OP_SEQ_CONCAT, first, second); }
    expr* mk_length(expr* sequence) { return m.mk_app(family, OP_SEQ_LENGTH, sequence); }
    expr* mk_empty(sort* s) { return m.mk_app(family, OP_SEQ_EMPTY, 0, nullptr, 0, nullptr, s); }
};

class test_seq_plugin : public arena::rewriter_plugin {
    arena::rewrite_builder b;
    family_id m_family;
    bool m_enabled = false;
    unsigned& m_destroyed;
public:
    test_seq_plugin(rewrite_arena& a, family_id family, unsigned& destroyed):
        b(a), m_family(family), m_destroyed(destroyed) {}
    ~test_seq_plugin() override { ++m_destroyed; }
    family_id get_family_id() const override { return m_family; }
    void updt_params(params_ref const& params) override { m_enabled = params.get_bool("test_seq_rewriting", false); }
    std::pair<br_status, symbol> reduce(arena::node_id n, arena::node_id& result) override {
        if (!m_enabled || !b.is(n, m_family, OP_SEQ_CONCAT) || !b.is(b.a.arg(n, 0), m_family, OP_SEQ_EMPTY))
            return {BR_FAILED, symbol::null};
        result = b.a.arg(n, 1);
        return {BR_REWRITE_FULL, symbol("test.native.concat_empty")};
    }
    std::pair<br_status, symbol> reduce_eq(arena::node_id lhs, arena::node_id rhs, arena::node_id& result) override {
        if (!m_enabled || !b.is(lhs, m_family, OP_SEQ_UNIT) || !b.is(rhs, m_family, OP_SEQ_UNIT)) return {BR_FAILED, symbol::null};
        result = b.mk_basic(OP_EQ, {b.a.arg(lhs, 0), b.a.arg(rhs, 0)});
        return {BR_REWRITE_FULL, symbol("test.native.unit_eq")};
    }
};

class cyclic_seq_plugin : public arena::rewriter_plugin {
    family_id m_family;
    expr* m_first;
    expr* m_second;
    arena::node_id first, second;
public:
    cyclic_seq_plugin(family_id family, expr* first, expr* second):
        m_family(family), m_first(first), m_second(second) {}
    family_id get_family_id() const override { return m_family; }
    bool prepare(arena::rewrite_arena_bridge& bridge) override {
        first = bridge.import_expr(m_first);
        second = bridge.import_expr(m_second);
        return false;
    }
    std::pair<br_status, symbol> reduce(arena::node_id n, arena::node_id& result) override {
        if (n == first) { result = second; return {BR_REWRITE_FULL, symbol::null}; }
        if (n == second) { result = first; return {BR_REWRITE_FULL, symbol::null}; }
        return {BR_FAILED, symbol::null};
    }
};

class candidate_cache_seq_plugin : public arena::rewriter_plugin {
    family_id m_family;
    expr* m_first;
    expr* m_second;
    arena::node_id first, second;
public:
    candidate_cache_seq_plugin(family_id family, expr* first, expr* second):
        m_family(family), m_first(first), m_second(second) {}
    family_id get_family_id() const override { return m_family; }
    bool prepare(arena::rewrite_arena_bridge& bridge) override {
        first = bridge.import_expr(m_first);
        second = bridge.import_expr(m_second);
        return false;
    }
    std::pair<br_status, symbol> reduce(arena::node_id n, arena::node_id& result) override {
        if (n != first) return {BR_FAILED, symbol::null};
        result = second;
        return {BR_REWRITE_FULL, symbol::null};
    }
};

static void cached_rewrite_candidate() {
    ast_manager m;
    reg_decl_plugins(m);
    test_seq_util seq(m);
    auto* element = m.mk_bool_sort();
    sort_ref sequence(seq.mk_seq(element), m);
    expr_ref p(m.mk_const(symbol("candidate_p"), element), m);
    expr_ref q(m.mk_const(symbol("candidate_q"), element), m);
    expr_ref empty(seq.mk_empty(sequence), m);
    expr_ref first(seq.mk_concat(empty, seq.mk_unit(p)), m);
    expr_ref second(seq.mk_concat(empty, seq.mk_unit(q)), m);
    expr_ref source(seq.mk_concat(second, first), m);
    expr_ref expected(seq.mk_concat(second, second), m);
    rewrite_arena arena(m);
    rewrite_arena::statistics counters;
    arena.set_statistics(&counters);
    arena_rewriter rw(arena);
    rw.register_plugin(alloc(candidate_cache_seq_plugin, seq.get_family_id(), first, second));
    expr_ref result(m);
    rw(source, result);
    ENSURE(result == expected);
    ENSURE(counters.normalization_cache_hits > 0);
    ENSURE(counters.normalization_fast_hits > 0);
    ENSURE(counters.normalization_revisits == 1);
    ENSURE(counters.ast_child_visits == 8);
}

static void cyclic_candidate_rewrite() {
    ast_manager m;
    reg_decl_plugins(m);
    test_seq_util seq(m);
    auto* element = m.mk_bool_sort();
    sort_ref sequence(seq.mk_seq(element), m);
    expr_ref p(m.mk_const(symbol("cycle_p"), element), m);
    expr_ref q(m.mk_const(symbol("cycle_q"), element), m);
    expr_ref empty(seq.mk_empty(sequence), m);
    expr_ref first(seq.mk_concat(empty, seq.mk_unit(p)), m);
    expr_ref second(seq.mk_concat(empty, seq.mk_unit(q)), m);
    rewrite_arena arena(m);
    rewrite_arena::statistics counters;
    arena.set_statistics(&counters);
    arena_rewriter rw(arena);
    rw.register_plugin(alloc(cyclic_seq_plugin, seq.get_family_id(), first, second));
    expr_ref result(m);
    rw(first, result);
    ENSURE(result == second);
    ENSURE(counters.normalization_revisit_cycles == 1);
}

// first -> concat(second, r) and second -> concat(first, s): each rule is well formed, but
// together they meet the active-rewrite guard.
class interacting_seq_plugin : public arena::rewriter_plugin {
    family_id m_family;
    expr_ref_vector m_terms;
    arena::node_id first, second, first_result, second_result;
public:
    interacting_seq_plugin(family_id family, expr_ref_vector const& terms):
        m_family(family), m_terms(terms) {}
    family_id get_family_id() const override { return m_family; }
    bool prepare(arena::rewrite_arena_bridge& bridge) override {
        first = bridge.import_expr(m_terms.get(0));
        second = bridge.import_expr(m_terms.get(1));
        first_result = bridge.import_expr(m_terms.get(2));
        second_result = bridge.import_expr(m_terms.get(3));
        return false;
    }
    std::pair<br_status, symbol> reduce(arena::node_id n, arena::node_id& result) override {
        if (n == first) { result = first_result; return {BR_REWRITE_FULL, symbol::null}; }
        if (n == second) { result = second_result; return {BR_REWRITE_FULL, symbol::null}; }
        return {BR_FAILED, symbol::null};
    }
};

static void guard_cut_not_memoized() {
    // Results built on a node cut by the active-rewrite guard are not normal forms; caching
    // them would make later normalization depend on the order of the requests.
    ast_manager m;
    reg_decl_plugins(m);
    test_seq_util seq(m);
    auto* element = m.mk_bool_sort();
    sort_ref sequence(seq.mk_seq(element), m);
    expr_ref empty(seq.mk_empty(sequence), m);
    auto unit = [&](char const* name) { return expr_ref(seq.mk_unit(m.mk_const(symbol(name), element)), m); };
    expr_ref first(seq.mk_concat(empty, unit("cut_p")), m);
    expr_ref second(seq.mk_concat(empty, unit("cut_q")), m);
    expr_ref_vector terms(m);
    terms.push_back(first);
    terms.push_back(second);
    terms.push_back(seq.mk_concat(second, unit("cut_r")));
    terms.push_back(seq.mk_concat(first, unit("cut_s")));
    auto normalize = [&](rewrite_arena& arena, expr* e) {
        arena_rewriter rw(arena);
        rw.register_plugin(alloc(interacting_seq_plugin, seq.get_family_id(), terms));
        expr_ref result(m);
        rw(e, result);
        return result;
    };
    rewrite_arena fresh(m);
    expr_ref expected = normalize(fresh, second);
    rewrite_arena arena(m);
    rewrite_arena::statistics counters;
    arena.set_statistics(&counters);
    arena_rewriter rw(arena);
    rw.register_plugin(alloc(interacting_seq_plugin, seq.get_family_id(), terms));
    expr_ref result(m);
    rw(first, result);
    ENSURE(counters.normalization_guard_cuts > 0);
    rw(second, result);
    std::cout << "guard cut: " << mk_pp(result, m) << " fresh: " << mk_pp(expected, m) << "\n";
    ENSURE(result == expected);
    ENSURE(arena.check_invariant());
}

static void plugin_registration() {
    ast_manager m(ast_config{PGM_ENABLED});
    reg_decl_plugins(m);
    test_seq_util seq(m);
    array_util arrays(m);
    sort_ref s(seq.mk_seq(m.mk_bool_sort()), m);
    expr_ref p(m.mk_const(symbol("p"), m.mk_bool_sort()), m);
    expr_ref value(seq.mk_unit(p), m), empty(seq.mk_empty(s), m);
    expr_ref source(seq.mk_concat(empty, value), m);
    rewrite_arena a(m);
    rewrite_arena_bridge bridge(a);
    unsigned destroyed = 0;
    {
        params_ref params;
        params.set_bool("test_seq_rewriting", true);
        arena_rewriter rewriter(a, params);
        auto id = bridge.import_expr(source);
        auto mark = a.mark();
        expr_ref result(m);
        proof_ref proof(m);
        rewriter(source, result, proof);
        ENSURE(result == source);
        ENSURE(bridge.export_expr(id) == source);
        rewriter.register_plugin(alloc(test_seq_plugin, a, seq.get_family_id(), destroyed));
        rewriter(source, result, proof);
        ENSURE(result == value && rewriter.get_num_steps() > 0);
        auto* application = to_app(source);
        ENSURE(rewriter.mk_app(application->get_decl(), application->get_num_args(), application->get_args()) == value);
        ENSURE(m.get_fact(proof) == m.mk_eq(source, value));
        proof_checker checker(m);
        expr_ref_vector conditions(m);
        ENSURE(checker.check(proof, conditions));
        a.rollback(mark);
        params.set_bool("test_seq_rewriting", false);
        rewriter.updt_params(params);
        rewriter(source, result);
        ENSURE(result == source);
        params.set_bool("test_seq_rewriting", true);
        rewriter.updt_params(params);
        ENSURE(params.get_bool("test_seq_rewriting", false));
        rewriter(source, result);
        ENSURE(result == value);
        params_ref later;
        later.set_bool("sort_disjunctions", false);
        rewriter.updt_params(later);
        rewriter(source, result);
        ENSURE(result == value);
        rewriter.cleanup();
        rewriter(source, result);
        ENSURE(result == value && destroyed == 0);
        ENSURE(bridge.export_expr(id) == source);

        expr_ref lhs(seq.mk_unit(m.mk_true()), m), rhs(value, m);
        expr_ref equality(m.mk_eq(lhs, rhs), m);
        rewriter(equality, result);
        ENSURE(result == p);
        bool rejected = false;
        try { rewriter.register_plugin(alloc(test_seq_plugin, a, seq.get_family_id(), destroyed)); }
        catch (std::invalid_argument const&) { rejected = true; }
        ENSURE(rejected && destroyed == 1);
        rejected = false;
        try { rewriter.register_plugin(alloc(test_seq_plugin, a, null_family_id, destroyed)); }
        catch (std::invalid_argument const&) { rejected = true; }
        ENSURE(rejected && destroyed == 2);
        unsigned array_destroyed = 0;
        rejected = false;
        try { rewriter.register_plugin(alloc(test_seq_plugin, a, arrays.get_family_id(), array_destroyed)); }
        catch (std::invalid_argument const&) { rejected = true; }
        ENSURE(rejected && array_destroyed == 1);
        rewriter.updt_params(params);
        rewriter(equality, result);
        ENSURE(result == p);
        ENSURE(a.check_invariant());
    }
    ENSURE(destroyed == 3);
}

class counted_seq_plugin : public test_seq_plugin {
    arena::rewrite_builder b;
    family_id m_family;
    unsigned& m_concats;
    unsigned& m_equalities;
public:
    counted_seq_plugin(rewrite_arena& a, family_id family, unsigned& destroyed,
                       unsigned& concats, unsigned& equalities):
        test_seq_plugin(a, family, destroyed), b(a), m_family(family), m_concats(concats), m_equalities(equalities) {}
    std::pair<br_status, symbol> reduce(arena::node_id n, arena::node_id& result) override {
        if (b.is(n, m_family, OP_SEQ_CONCAT)) ++m_concats;
        return test_seq_plugin::reduce(n, result);
    }
    std::pair<br_status, symbol> reduce_eq(arena::node_id lhs, arena::node_id rhs, arena::node_id& result) override {
        ++m_equalities;
        return test_seq_plugin::reduce_eq(lhs, rhs, result);
    }
};


static void labeled_proofs() {
    ast_manager m(ast_config{PGM_ENABLED});
    reg_decl_plugins(m);
    expr_ref p(m.mk_const(symbol("p"), m.mk_bool_sort()), m), np(m.mk_not(p), m);
    expr_ref source(m.mk_not(np), m);
    rewrite_arena a(m);
    arena_rewriter rewriter(a);
    expr_ref result(m);
    proof_ref proof(m);
    rewriter(source, result, proof);
    ENSURE(result == p && a.num_nodes() == 0 && a.num_proof_records() == 0);
    ENSURE(m.get_rewrite_rule(proof) == to_app(source)->get_decl()->get_name());
    ENSURE(m.get_fact(proof) == m.mk_eq(source, p));
    std::ostringstream serialized;
    serialized << mk_ismt2_pp(proof, m);
    ENSURE(serialized.str().find("(_ rewrite not)") != std::string::npos);
}


static void array_rules() {
    ast_manager m(ast_config{PGM_ENABLED});
    reg_decl_plugins(m);
    arith_util arith(m);
    array_util arrays(m);
    sort_ref s(arrays.mk_array_sort(arith.mk_int(), arith.mk_int()), m);
    expr_ref base(m.mk_const(symbol("array_base"), s), m);
    expr_ref i(m.mk_const(symbol("array_i"), arith.mk_int()), m), j(m.mk_const(symbol("array_j"), arith.mk_int()), m);
    expr_ref zero(arith.mk_int(0), m), one(arith.mk_int(1), m);
    expr_ref v(arith.mk_int(7), m), w(arith.mk_int(9), m), sum(arith.mk_int(16), m);
    auto store = [&](expr* a, expr* index, expr* value) {
        expr* args[] = {a, index, value};
        return expr_ref(arrays.mk_store(3, args), m);
    };
    expr_ref saved = store(base, zero, v);
    check(m, arrays.mk_select(saved, zero), v);
    expr_ref missed(arrays.mk_select(base, one), m);
    check(m, arrays.mk_select(saved, one), missed);
    expr_ref symbolic = store(base, i, v);
    expr_ref symbolic_read(arrays.mk_select(symbolic, j), m);
    params_ref blast;
    blast.set_bool("blast_select_store", true);
    arena_rewriter rw(m, blast);
    expr_ref expanded(m);
    rw(symbolic_read, expanded);
    ENSURE(expanded != symbolic_read);
    valid(m, m.mk_eq(symbolic_read, expanded));
    check(m, symbolic_read, nullptr, blast);

    expr_ref constant(arrays.mk_const_array(s, v), m), constant2(arrays.mk_const_array(s, w), m);
    check(m, arrays.mk_select(constant, i), v);
    check(m, store(constant, i, v), constant);
    expr_ref original_read(arrays.mk_select(base, i), m);
    check(m, store(base, i, original_read), base);
    expr_ref overwritten = store(saved, zero, w), last = store(base, zero, w);
    check(m, overwritten, last);
    expr_ref equal_store(m.mk_eq(symbolic, base), m);
    check(m, equal_store);
    check(m, m.mk_eq(constant, constant2), m.mk_false());

    expr_ref addition(arith.mk_add(v, w), m);
    parameter function(to_app(addition)->get_decl());
    expr* map_args[] = {constant, constant2};
    expr_ref mapped(m.mk_app(arrays.get_family_id(), OP_ARRAY_MAP, 1, &function, 2, map_args), m);
    expr_ref expected(arrays.mk_const_array(s, sum), m);
    check(m, mapped, expected);
    map_args[0] = base;
    mapped = m.mk_app(arrays.get_family_id(), OP_ARRAY_MAP, 1, &function, 2, map_args);
    check(m, arrays.mk_select(mapped, i));

    ptr_vector<sort> domains(2, arith.mk_int());
    sort_ref multi_sort(arrays.mk_array_sort(2, domains.data(), arith.mk_int()), m);
    expr_ref multi(m.mk_const(symbol("multi_array"), multi_sort), m);
    expr* multi_store_args[] = {multi, i, zero, v};
    expr_ref multi_store(arrays.mk_store(4, multi_store_args), m);
    expr* indices[] = {multi_store, j, one};
    expr_ref multi_read(arrays.mk_select(3, indices), m);
    indices[0] = multi;
    expr_ref multi_expected(arrays.mk_select(3, indices), m);
    check(m, multi_read, multi_expected);

    // squash_store (N10.1): a store under provably different indices is overwritten.
    expr_ref u(arith.mk_int(11), m);
    expr_ref layered = store(store(saved, one, w), zero, u);
    check(m, layered, store(store(base, one, w), zero, u));
    expr_ref blocked = store(store(saved, i, w), zero, u);
    check(m, blocked, blocked);

    // Value indices (N10.2): a concatenation and a unit are values that are neither
    // identical nor separated by distinct(), so the select expands like legacy's are_values.
    {
        seq_util sq(m);
        sort_ref seq_sort(sq.str.mk_seq(arith.mk_int()), m);
        sort_ref seq_array_sort(arrays.mk_array_sort(seq_sort, arith.mk_int()), m);
        expr_ref seq_array(m.mk_const(symbol("seq_array"), seq_array_sort), m);
        expr_ref unit1(sq.str.mk_unit(arith.mk_int(1)), m);
        expr_ref unit2(sq.str.mk_unit(arith.mk_int(2)), m);
        expr_ref pair(sq.str.mk_concat(unit1, unit2), m);
        expr_ref three(sq.str.mk_unit(arith.mk_int(3)), m);
        expr* value_store_args[] = {seq_array, pair, v};
        expr_ref value_store(arrays.mk_store(3, value_store_args), m);
        expr_ref value_read(arrays.mk_select(value_store, three), m);
        check(m, value_read, arrays.mk_select(seq_array, three));
    }

    params_ref order;
    order.set_bool("sort_store", true);
    expr_ref different = store(saved, one, w);
    check(m, different, nullptr, order);
    order.set_bool("expand_store_eq", true);
    expr_ref swapped = store(store(base, one, w), zero, v);
    check(m, m.mk_eq(different, swapped), m.mk_true(), order);
    expr_ref first_chain = store(symbolic, j, w);
    expr_ref alternate = store(base, i, w), second_chain = store(alternate, j, w);
    expr_ref chain_equality(m.mk_eq(first_chain, second_chain), m);
    order.set_bool("blast_select_store", true);
    rw.updt_params(order);
    rw(chain_equality, expanded);
    ENSURE(expanded != chain_equality);
    valid(m, m.mk_eq(chain_equality, expanded));
    check(m, chain_equality, nullptr, order);

    func_decl_ref function_array(m.mk_func_decl(symbol("array_function"), arith.mk_int(), arith.mk_int()), m);
    parameter as_function(function_array.get());
    expr_ref as_array(m.mk_app(arrays.get_family_id(), OP_AS_ARRAY, 1, &as_function, 0, nullptr), m);
    expr_ref application(m.mk_app(function_array, i.get()), m);
    check(m, arrays.mk_select(as_array, i), application);
    expr_ref guard(m.mk_const(symbol("array_guard"), m.mk_bool_sort()), m);
    expr_ref conditional(m.mk_ite(guard, base, constant), m), base_read(arrays.mk_select(base, i), m);
    expr_ref conditional_expected(m.mk_ite(guard, base_read, v), m);
    params_ref expand_ite;
    expand_ite.set_bool("expand_select_ite", true);
    check(m, arrays.mk_select(conditional, i), conditional_expected, expand_ite);

    sort_ref set_sort(arrays.mk_array_sort(arith.mk_int(), m.mk_bool_sort()), m);
    expr_ref empty(arrays.mk_const_array(set_sort, m.mk_false()), m), full(arrays.mk_const_array(set_sort, m.mk_true()), m);
    check(m, arrays.mk_setminus(full, full), empty);
    check(m, m.mk_app(arrays.get_family_id(), OP_SET_SUBSET, empty.get(), full.get()), m.mk_true());
    check(m, m.mk_app(arrays.get_family_id(), OP_SET_UNION, full.get()), full);
    expr* set_args[] = {empty, full, empty};
    check(m, m.mk_app(arrays.get_family_id(), OP_SET_UNION, 0, nullptr, 3, set_args), full);

    // map rules (N10.3).
    {
        auto fid = arrays.get_family_id();
        expr_ref sa(m.mk_const(symbol("set_a"), set_sort), m), sb(m.mk_const(symbol("set_b"), set_sort), m);
        auto map2 = [&](func_decl* f, expr* x, expr* y) {
            parameter p(f);
            expr* xs[] = {x, y};
            return expr_ref(m.mk_app(fid, OP_ARRAY_MAP, 1, &p, 2, xs), m);
        };
        auto map_not = [&](expr* x) {
            parameter p(m.mk_not_decl());
            return expr_ref(m.mk_app(fid, OP_ARRAY_MAP, 1, &p, 1, &x), m);
        };
        check(m, map_not(map_not(sa)), sa);
        expr_ref not_a = map_not(sa);
        check(m, map2(m.mk_and_decl(), sa, not_a), empty);
        check(m, map2(m.mk_or_decl(), not_a, sa), full);
        expr_ref ab = map2(m.mk_and_decl(), sa, sb);
        check(m, map2(m.mk_and_decl(), sa, ab), ab);
        check(m, map2(m.mk_or_decl(), sa, sa), sa);
        expr_ref not_ab = map_not(ab), not_b = map_not(sb);
        check(m, map2(m.mk_and_decl(), sa, not_ab), map2(m.mk_and_decl(), sa, not_b));
        expr_ref p(m.mk_const(symbol("map_p"), m.mk_bool_sort()), m), q(m.mk_const(symbol("map_q"), m.mk_bool_sort()), m);
        expr_ref store_a = store(sa, i, p), store_b = store(sb, i, q);
        expr_ref pq(m.mk_and(p, q), m);
        check(m, map2(m.mk_and_decl(), store_a, store_b), store(ab, i, pq));
        expr_ref store_j = store(sb, j, q);
        expr_ref mixed = map2(m.mk_and_decl(), store_a, store_j);
        check(m, mixed, mixed);
        sort* int_sort = arith.mk_int();
        symbol x_name("x");
        expr_ref positive(arith.mk_gt(m.mk_var(0, int_sort), zero), m);
        expr_ref lambda(m.mk_lambda(1, &int_sort, &x_name, positive), m);
        expr_ref constant_p(arrays.mk_const_array(set_sort, p), m);
        expr_ref mapped_lambda = map2(m.mk_and_decl(), lambda, constant_p), reduced(m);
        arena_rewriter lambda_rw(m, params_ref());
        lambda_rw(mapped_lambda, reduced);
        ENSURE(is_lambda(reduced));
        check(m, mapped_lambda);
    }

    // Equality rules (N10.4).
    {
        sort* int_sort = arith.mk_int();
        symbol x_name("x");
        expr_ref x0(m.mk_var(0, int_sort), m);
        auto changes = [&](expr* e, params_ref const& ps = params_ref()) {
            expr_ref source(e, m);
            arena_rewriter rw(m, ps);
            expr_ref r(m);
            rw(source, r);
            ENSURE(r != source);
            check(m, source, nullptr, ps);
            return r;
        };
        expr_ref seven_lambda(m.mk_lambda(1, &int_sort, &x_name, v), m);
        check(m, m.mk_eq(constant, seven_lambda), m.mk_true());
        expr_ref succ1(arith.mk_add(x0, one), m), succ2(arith.mk_add(one, x0), m);
        expr_ref lambda1(m.mk_lambda(1, &int_sort, &x_name, succ1), m), lambda2(m.mk_lambda(1, &int_sort, &x_name, succ2), m);
        check(m, m.mk_eq(lambda1, lambda2), m.mk_true());
        expr_ref plus_x(arith.mk_add(x0, x0), m);
        expr_ref lambda3(m.mk_lambda(1, &int_sort, &x_name, plus_x), m);
        changes(m.mk_eq(lambda1, lambda3));
        // Stores over constant arrays on an infinite index domain split pointwise.
        expr_ref at_zero = store(constant, zero, w), at_one = store(constant, one, w);
        check(m, m.mk_eq(at_zero, at_one), m.mk_false());
        expr_ref at_i = store(constant, i, w), at_j = store(constant, j, w);
        changes(m.mk_eq(at_i, at_j));
        // An uninterpreted index domain may be covered by the stores: expand to lambdas.
        sort_ref u(m.mk_uninterpreted_sort(symbol("index_u")), m);
        sort_ref us(arrays.mk_array_sort(u, arith.mk_int()), m);
        expr_ref cu(arrays.mk_const_array(us, v), m);
        expr_ref ua(m.mk_const(symbol("index_a"), u), m), ub(m.mk_const(symbol("index_b"), u), m);
        expr_ref ustore_a = store(cu, ua, w), ustore_b = store(cu, ub, w);
        changes(m.mk_eq(ustore_a, ustore_b));
        // Nested stores expand under expand_nested_stores.
        params_ref nested;
        nested.set_bool("expand_nested_stores", true);
        expr_ref deep = store(store(store(base, i, v), j, w), zero, v);
        changes(m.mk_eq(deep, symbolic), nested);
    }
}

static void native_quantifier_rules() {
    ast_manager m(ast_config{PGM_ENABLED});
    reg_decl_plugins(m);
    sort_ref s(m.mk_uninterpreted_sort(symbol("der_sort")), m);
    expr_ref x(m.mk_var(0, s), m), t(m.mk_const(symbol("der_t"), s), m);
    symbol name("x");
    auto* sort = s.get();
    expr_ref equality(m.mk_eq(x, t), m), disequality(m.mk_not(equality), m);
    quantifier_ref existential(m.mk_exists(1, &sort, &name, equality), m);
    quantifier_ref universal(m.mk_forall(1, &sort, &name, disequality), m);
    check(m, existential, m.mk_true());
    check(m, universal, m.mk_false());
    params_ref disabled;
    disabled.set_bool("enable_der", false);
    check(m, existential, existential, disabled);
    func_decl_ref f(m.mk_func_decl(symbol("der_f"), s, s), m);
    expr_ref dependent(m.mk_app(f, x.get()), m), cyclic(m.mk_eq(x, dependent), m);
    quantifier_ref occurs(m.mk_exists(1, &sort, &name, cyclic), m);
    check(m, occurs, occurs);
    // Lambda eta (legacy mk_lambda_core, N10.6): lambda x. a[x] = a, unless a captures x.
    {
        array_util arrays(m);
        sort_ref array_sort(arrays.mk_array_sort(s, s), m);
        expr_ref eta_array(m.mk_const(symbol("eta_a"), array_sort), m);
        expr_ref eta_read(arrays.mk_select(eta_array, x), m);
        quantifier_ref eta(m.mk_lambda(1, &sort, &name, eta_read), m);
        check(m, eta, eta_array);
        func_decl_ref g(m.mk_func_decl(symbol("eta_g"), s, array_sort), m);
        expr_ref captured_array(m.mk_app(g, x.get()), m);
        expr_ref captured_read(arrays.mk_select(captured_array, x), m);
        quantifier_ref captured(m.mk_lambda(1, &sort, &name, captured_read), m);
        check(m, captured, captured);
    }
    quantifier_ref singleton_sensitive(m.mk_forall(1, &sort, &name, equality), m);
    check(m, singleton_sensitive, singleton_sensitive);
}

static void check_arena_der(ast_manager& m, expr* source, expr* expected = nullptr, bool use_oracle = true) {
    expr_ref before(source, m);
    rewrite_arena a(m);
    rewrite_arena_bridge bridge(a);
    arena::arena_der_rewriter rw(a);
    auto root = bridge.import_expr(before);
    auto variable = bridge.import_expr(m.mk_var(0, m.mk_bool_sort()));
    auto mark = a.mark();
    auto nodes = a.num_nodes(), records = a.num_undo_records();
    arena::node_id candidate;
    rw.reduce(root, candidate);
    ENSURE(a.find(root) == root && a.find(variable) == variable);
    a.rollback(mark);
    ENSURE(a.num_nodes() == nodes && a.num_undo_records() == records);
    a.push();
    auto result = rw(root);
    expr_ref after = bridge.export_expr(result);
    if (expected && after != expected) {
        std::cerr << "arena DER: " << mk_pp(before, m) << " -> " << mk_pp(after, m)
                  << ", expected " << mk_pp(expected, m) << "\n";
        ENSURE(after == expected);
    }
    valid(m, m.mk_eq(before, after));
    if (use_oracle) {
        der_rewriter reference(m);
        expr_ref legacy(m);
        proof_ref legacy_proof(m);
        reference(before, legacy, legacy_proof);
        valid(m, m.mk_eq(after, legacy));
    }
    ENSURE(a.find(variable) == variable && a.check_invariant());
    bool proofs = m.proofs_enabled();
    if (!proofs) m.toggle_proof_mode(PGM_ENABLED);
    proof_ref proof = a.extract_proof(root);
    ENSURE(m.get_fact(proof) == m.mk_eq(before, after));
    proof_checker checker(m);
    expr_ref_vector conditions(m);
    ENSURE(checker.check(proof, conditions));
    for (auto* condition : conditions) valid(m, condition);
    if (!proofs) m.toggle_proof_mode(PGM_DISABLED);
    auto rewritten_nodes = a.num_nodes(), rewritten_records = a.num_undo_records();
    a.push();
    ENSURE(rw(root) == a.find(result));
    ENSURE(a.num_nodes() == rewritten_nodes && a.num_undo_records() == rewritten_records);
    a.pop();
    a.pop();
    ENSURE(bridge.export_expr(root) == before && a.find(variable) == variable);
    ENSURE(a.num_nodes() == nodes && a.num_undo_records() == records && a.check_invariant());
    rw(root);
    a.rollback(mark);
    ENSURE(bridge.export_expr(root) == before && a.num_nodes() == nodes && a.check_invariant());
}

static void standalone_arena_der() {
    for (bool proofs : {false, true}) {
        ast_manager m(ast_config{proofs ? PGM_ENABLED : PGM_DISABLED});
        reg_decl_plugins(m);
        auto* s = m.mk_uninterpreted_sort(symbol("arena_der_sort"));
        auto* bs = m.mk_bool_sort();
        symbol names[] = {symbol("x"), symbol("y"), symbol("z")};
        sort* sorts[] = {s, s, s};
        expr_ref x(m.mk_var(0, s), m), y(m.mk_var(1, s), m), z(m.mk_var(2, s), m);
        expr_ref t(m.mk_const(symbol("der_value"), s), m), u(m.mk_const(symbol("der_other"), s), m);
        func_decl_ref p(m.mk_func_decl(symbol("der_pred"), s, bs), m);
        func_decl_ref f(m.mk_func_decl(symbol("der_fun"), s, s), m);
        func_decl_ref pair(m.mk_func_decl(symbol("der_pair"), s, s, bs), m);
        expr_ref px(m.mk_app(p, x.get()), m), py(m.mk_app(p, y.get()), m), pt(m.mk_app(p, t.get()), m);
        expr_ref xt(m.mk_eq(x, t), m), xy(m.mk_eq(x, y), m), yt(m.mk_eq(y, t), m);
        expr_ref not_xt(m.mk_not(xt), m), not_xy(m.mk_not(xy), m), not_yt(m.mk_not(yt), m);
        expr_ref exists_body(m.mk_and(xt, px), m), forall_body(m.mk_or(not_xt, px), m);
        quantifier_ref existential(m.mk_exists(1, &s, names, exists_body), m);
        quantifier_ref universal(m.mk_forall(1, &s, names, forall_body), m);
        check_arena_der(m, existential, pt);
        check_arena_der(m, universal, pt);
        check_arena_der(m, m.mk_forall(1, &s, names, xt));
        expr* dependent[] = {xy, yt, px};
        expr_ref conjunction(m.mk_and(dependent), m);
        check_arena_der(m, m.mk_exists(2, sorts, names, conjunction), pt);
        dependent[0] = not_xy; dependent[1] = not_yt;
        expr_ref disjunction(m.mk_or(3, dependent), m);
        check_arena_der(m, m.mk_forall(2, sorts, names, disjunction), pt);
        expr_ref yx(m.mk_eq(y, x), m);
        expr* cycle[] = {xy, yx, px};
        expr_ref cycle_body(m.mk_and(cycle), m);
        check_arena_der(m, m.mk_exists(2, sorts, names, cycle_body));
        expr_ref fx(m.mk_app(f, x.get()), m), self_eq(m.mk_eq(x, fx), m);
        expr_ref self_body(m.mk_and(self_eq, px), m);
        quantifier_ref self(m.mk_exists(1, &s, names, self_body), m);
        check_arena_der(m, self, self);
        expr_ref xu(m.mk_eq(x, u), m), tu(m.mk_eq(t, u), m);
        expr* duplicate[] = {xt, xu, px};
        expr* duplicate_result[] = {tu, pt};
        expr_ref duplicate_body(m.mk_and(duplicate), m), expected_duplicate(m.mk_and(duplicate_result), m);
        check_arena_der(m, m.mk_exists(1, &s, names, duplicate_body), expected_duplicate);

        // All Boolean definition polarities, including negated variables on either side.
        expr_ref boolean(m.mk_var(0, bs), m), rhs(m.mk_const(symbol("der_bool_rhs"), bs), m);
        expr_ref not_boolean(m.mk_not(boolean), m);
        func_decl_ref bp(m.mk_func_decl(symbol("der_bool_pred"), bs, bs), m);
        expr_ref bpv(m.mk_app(bp, boolean.get()), m);
        for (bool exists : {false, true}) {
            for (bool negative : {false, true}) {
                expr_ref literal(negative ? not_boolean : boolean, m);
                expr_ref body(exists ? m.mk_and(literal, bpv) : m.mk_or(literal, bpv), m);
                expr_ref value(m.mk_bool_val(exists != negative), m);
                expr_ref expected(m.mk_app(bp, value.get()), m);
                check_arena_der(m, m.mk_quantifier(exists ? exists_k : forall_k, 1, &bs, names, body), expected);
                for (bool swap : {false, true}) {
                    expr_ref equality(swap ? m.mk_eq(rhs, literal) : m.mk_eq(literal, rhs), m);
                    for (bool negate : {false, true}) {
                        expr_ref defining(negate ? m.mk_not(equality) : equality.get(), m);
                        body = exists ? m.mk_and(defining, bpv) : m.mk_or(defining, bpv);
                        value = ((exists != negate) != negative) ? rhs.get() : m.mk_not(rhs);
                        expected = m.mk_app(bp, value.get());
                        check_arena_der(m, m.mk_quantifier(exists ? exists_k : forall_k, 1, &bs, names, body), expected);
                    }
                }
            }
        }

        // Replacement y must stay free when it is inserted underneath z's binder.
        expr_ref inner_pair(m.mk_app(pair, y.get(), x.get()), m);
        quantifier_ref inner(m.mk_forall(1, &s, names + 2, inner_pair), m);
        expr_ref capture_body(m.mk_and(xy, inner), m);
        expr_ref expected_pair(m.mk_app(pair, y.get(), x.get()), m);
        quantifier_ref expected_capture(m.mk_forall(1, &s, names + 2, expected_pair), m);
        check_arena_der(m, m.mk_exists(1, &s, names, capture_body), expected_capture);

        array_util arrays(m);
        expr_ref lambda_body(m.mk_app(f, y.get()), m);
        quantifier_ref lambda(m.mk_lambda(1, &s, names + 2, lambda_body), m);
        expr_ref read(arrays.mk_select(lambda, t), m);
        expr_ref lambda_use(m.mk_app(p, read.get()), m);
        expr_ref lambda_scope(m.mk_and(xy, lambda_use), m);
        check_arena_der(m, m.mk_exists(1, &s, names, lambda_scope));
        check_arena_der(m, lambda, lambda);

        // Quantified Boolean definitions are safe with binder-aware dependency analysis.
        quantifier_ref quantified_rhs(m.mk_forall(1, &s, names, px), m);
        expr_ref quantified_eq(m.mk_eq(boolean, quantified_rhs), m);
        expr_ref quantified_body(m.mk_and(quantified_eq, bpv), m);
        expr_ref quantified_expected(m.mk_app(bp, quantified_rhs.get()), m);
        check_arena_der(m, m.mk_exists(1, &bs, names, quantified_body), quantified_expected);

        // Declaration order, mixed sorts, outer-index lowering, and annotation substitution.
        sort* mixed[] = {s, bs};
        expr_ref mixed_x(m.mk_var(1, s), m), mixed_eq(m.mk_eq(mixed_x, t), m);
        expr_ref mixed_pred(m.mk_app(p, mixed_x.get()), m);
        expr_ref mixed_kept(m.mk_and(boolean, mixed_pred), m), mixed_body(m.mk_and(mixed_eq, mixed_kept), m);
        expr_ref mixed_expected_body(m.mk_and(boolean, pt), m);
        quantifier_ref mixed_expected(m.mk_forall(1, &bs, names + 1, mixed_expected_body), m);
        expr_ref mixed_not_eq(m.mk_not(mixed_eq), m);
        mixed_body = m.mk_or(mixed_not_eq, mixed_kept);
        check_arena_der(m, m.mk_forall(2, mixed, names, mixed_body), mixed_expected);
        expr_ref outer_eq(m.mk_eq(x, z), m), outer_body(m.mk_and(outer_eq, px), m);
        expr_ref outer_expected(m.mk_app(p, y.get()), m);
        check_arena_der(m, m.mk_exists(1, &s, names, outer_body), outer_expected);

        app_ref pat_term(m.mk_app(pair, y.get(), x.get()), m), pattern(m.mk_pattern(pat_term.get()), m);
        expr* patterns[] = {pattern};
        expr_ref negated_yt(m.mk_not(yt), m), annotated_body(m.mk_or(negated_yt, px), m);
        quantifier_ref annotated(m.mk_forall(2, sorts, names, annotated_body, 7, symbol("arena_der_qid"),
                                            symbol("arena_der_skid"), 1, patterns), m);
        app_ref new_pat_term(m.mk_app(pair, t.get(), x.get()), m), new_pattern(m.mk_pattern(new_pat_term.get()), m);
        expr* new_patterns[] = {new_pattern};
        quantifier_ref annotated_expected(m.mk_forall(1, &s, names + 1, px, 7, symbol("arena_der_qid"),
                                                     symbol("arena_der_skid"), 1, new_patterns), m);
        check_arena_der(m, annotated, annotated_expected);
        expr* no_patterns[] = {pat_term};
        expr* new_no_patterns[] = {new_pat_term};
        quantifier_ref no_pattern(m.mk_forall(2, sorts, names, annotated_body, 5, symbol("arena_der_nopat"),
                                             symbol::null, 0, nullptr, 1, no_patterns), m);
        quantifier_ref no_pattern_expected(m.mk_forall(1, &s, names + 1, px, 5, symbol("arena_der_nopat"),
                                                      symbol::null, 0, nullptr, 1, new_no_patterns), m);
        check_arena_der(m, no_pattern, no_pattern_expected);
        quantifier_ref annotated_terminal(m.mk_forall(2, sorts, names, negated_yt, 7, symbol::null,
                                                     symbol::null, 1, patterns), m);
        check_arena_der(m, annotated_terminal, m.mk_false());

        expr_ref shared_scope(m.mk_app(bp, existential.get()), m);
        check_arena_der(m, shared_scope, m.mk_app(bp, pt.get()));
        expr_ref shared_junction(exists_body, m);
        for (unsigned i = 0; i < 32; ++i) shared_junction = m.mk_and(shared_junction, shared_junction);
        check_arena_der(m, m.mk_exists(1, &s, names, shared_junction), pt, false);

        // Native bodies need not match the pinned metadata template's AST body.
        {
            rewrite_arena native(m);
            rewrite_arena_bridge native_bridge(native);
            arena::rewrite_builder b(native);
            arena::arena_der_rewriter native_rw(native);
            rewrite_arena::statistics statistics;
            native.set_statistics(&statistics);
            auto variable = native.mk_var(0, s), value = native_bridge.import_expr(t);
            auto equality = b.mk_basic(OP_EQ, {variable, value});
            auto guard = b.negate(equality);
            auto predicate = native.mk_app(p, {variable});
            auto body = b.mk_basic(OP_OR, {guard, predicate});
            quantifier_ref metadata(m.mk_forall(1, &s, names, m.mk_false()), m);
            auto root = native.mk_quantifier(metadata, body);
            auto outside = native.mk_app(f, {variable});
            auto result = native_rw(root);
            if (!proofs) ENSURE(statistics.materializations == 0);
            ENSURE(native.find(variable) == variable && native_bridge.export_expr(outside) == fx);
            ENSURE(native_bridge.export_expr(result) == pt && native.check_invariant());
            native.set_statistics(nullptr);
        }

        // Cancellation must restore partially built candidates and allow a clean retry.
        rewrite_arena a(m);
        rewrite_arena_bridge bridge(a);
        arena::arena_der_rewriter rw(a);
        auto root = bridge.import_expr(annotated);
        auto nodes = a.num_nodes(), records = a.num_undo_records();
        unsigned cancellations = 0;
        for (unsigned budget : {1u, 20u, 80u, 200u, 600u}) {
            auto mark = a.mark();
            arena::node_id result;
            try {
                scoped_rlimit limit(m.limit(), budget);
                rw(root, result);
            }
            catch (rewriter_exception const&) {
                ++cancellations;
                ENSURE(result == root && a.find(root) == root);
                ENSURE(a.num_nodes() == nodes && a.num_undo_records() == records);
            }
            a.rollback(mark);
            ENSURE(a.check_invariant());
        }
        ENSURE(cancellations > 0);
        ENSURE(bridge.export_expr(rw(root)) == annotated_expected);

        // Integration retains the facade's enable_der switch.
        check(m, existential, pt);
        check(m, universal, pt);
        params_ref disabled;
        disabled.set_bool("enable_der", false);
        check(m, existential, existential, disabled);
    }
}

class proof_barrier_plugin : public arena::rewriter_plugin {
    arena::rewrite_builder b;
    family_id family;
    unsigned const& expected_asts;
    unsigned& calls;
    bool const& cancel;
public:
    proof_barrier_plugin(rewrite_arena& a, family_id family, unsigned const& asts, unsigned& calls, bool const& cancel):
        b(a), family(family), expected_asts(asts), calls(calls), cancel(cancel) {}
    family_id get_family_id() const override { return family; }
    std::pair<br_status, symbol> reduce(arena::node_id n, arena::node_id&) override {
        if (b.is(n, family, OP_SEQ_UNIT)) {
            // Proof steps export their terms when recorded, so only proof-free runs defer ASTs.
            ++calls;
            if (cancel) b.m.limit().cancel();
        }
        return {BR_FAILED, symbol::null};
    }
};

static void shared_proof_trace() {
    ast_manager m(ast_config{PGM_ENABLED});
    reg_decl_plugins(m);
    arith_util arith(m);
    expr_ref x(m.mk_const(symbol("trace_x"), arith.mk_int()), m);
    expr_ref zero(arith.mk_int(0), m), sum(arith.mk_add(x, zero), m);
    expr_ref p(m.mk_const(symbol("trace_p"), m.mk_bool_sort()), m);
    expr_ref negated(m.mk_not(p), m), doubled(m.mk_not(negated), m);
    rewrite_arena a(m);
    rewrite_arena_bridge bridge(a);
    arena::rewrite_builder builder(a);
    scoped_ptr<arena::rewriter_plugin> arithmetic = arena::mk_legacy_plugin(builder, arith.get_family_id(), params_ref());
    arena::basic_rewriter boolean(builder);
    arena::proof_trace trace(m, bridge);
    auto sum_node = bridge.import_expr(sum), boolean_node = bridge.import_expr(doubled);
    arena::node_id sum_result, boolean_result;
    unsigned asts = m.get_num_asts();
    ENSURE(arithmetic->reduce(sum_node, sum_result).first != BR_FAILED);
    auto sum_reason = trace.rewrite(sum_node, sum_result, symbol("trace.arith"));
    ENSURE(boolean.reduce(boolean_node, boolean_result).first != BR_FAILED);
    auto boolean_reason = trace.rewrite(boolean_node, boolean_result, symbol("trace.basic"));
    ENSURE(m.get_num_asts() == asts);
    proof_ref sum_proof = trace.extract(sum_reason);
    proof_ref boolean_proof = trace.extract(boolean_reason);
    ENSURE(m.get_fact(sum_proof) == m.mk_eq(sum, x));
    ENSURE(m.get_fact(boolean_proof) == m.mk_eq(doubled, p));
    proof_checker checker(m);
    for (auto* proof : {sum_proof.get(), boolean_proof.get()}) {
        expr_ref_vector conditions(m);
        ENSURE(checker.check(proof, conditions));
        for (auto* condition : conditions) valid(m, condition);
    }
}

static void deferred_proof_extraction() {
    for (bool proofs : {false, true}) {
        ast_manager m(ast_config{proofs ? PGM_ENABLED : PGM_DISABLED});
        reg_decl_plugins(m);
        arith_util arith(m);
        test_seq_util seq(m);
        expr_ref x(m.mk_const(symbol("deferred_x"), arith.mk_int()), m);
        expr_ref y(m.mk_const(symbol("deferred_y"), arith.mk_int()), m);
        expr_ref zero(arith.mk_int(0), m), difference(arith.mk_sub(x, x), m);
        expr_ref product(arith.mk_mul(difference, y), m);
        func_decl_ref f(m.mk_func_decl(symbol("deferred_f"), arith.mk_int(), arith.mk_int()), m);
        expr_ref wrapped(m.mk_app(f, product.get()), m), source(seq.mk_unit(wrapped), m);
        rewrite_arena::statistics stats;
        rewrite_arena a(m);
        a.set_statistics(&stats);
        params_ref params;
        params.set_bool("cache_all", true);
        arena_rewriter rw(a, params);
        unsigned baseline = 0, calls = 0;
        bool cancel = false;
        rw.register_plugin(alloc(proof_barrier_plugin, a, seq.get_family_id(), baseline, calls, cancel));
        baseline = m.get_num_asts();
        expr_ref result(m);
        proof_ref proof(m);
        rw(source, result, proof);
        expr_ref simplified(m.mk_app(f, zero.get()), m);
        ENSURE(calls == 1 && result == seq.mk_unit(simplified));
        ENSURE(a.num_nodes() == 0 && a.num_undo_records() == 0 && stats.materializations == 0);
        if (proofs) {
            ENSURE(m.get_fact(proof) == m.mk_eq(source, result));
            proof_checker checker(m);
            expr_ref_vector conditions(m);
            ENSURE(checker.check(proof, conditions));
            for (auto* condition : conditions) valid(m, condition);
        }
        else ENSURE(!proof);
        rw(source, result, proof);
        ENSURE(calls == 1 && rw.get_num_steps() == 0);
        expr_ref length(seq.mk_length(source), m);
        expr_ref expected(seq.mk_length(result), m);
        rw(length, result, proof);
        ENSURE(calls == 1 && result == expected);
        if (proofs) {
            ENSURE(m.get_fact(proof) == m.mk_eq(length, expected));
            proof_checker checker(m);
            expr_ref_vector conditions(m);
            ENSURE(checker.check(proof, conditions));
            for (auto* condition : conditions) valid(m, condition);
        }
        if (proofs) {
            rw.cleanup();
            expr_ref canceled(source, m);
            source = nullptr;
            length = nullptr;
            proof = nullptr;
            ENSURE(canceled->get_ref_count() == 1);
            cancel = true;
            baseline = m.get_num_asts();
            rw(canceled, canceled, proof);
            ENSURE(calls == 2 && is_app(canceled) && to_app(canceled)->get_arg(0) == wrapped && !proof);
            ENSURE(a.num_nodes() == 0 && a.num_undo_records() == 0 && rw.get_cache_size() == 0);
        }
    }
}

static void arena_only_binder_normalization() {
    for (bool proofs : {false, true}) {
        ast_manager m(ast_config{proofs ? PGM_ENABLED : PGM_DISABLED});
        reg_decl_plugins(m);
        test_seq_util seq(m);
        arith_util arith(m);
        auto* integer = arith.mk_int();
        func_decl_ref predicate(m.mk_func_decl(symbol("binder_pred"), integer, m.mk_bool_sort()), m);
        func_decl_ref f(m.mk_func_decl(symbol("binder_f"), integer, integer), m);
        expr_ref variable(m.mk_var(1, integer), m), body(m.mk_app(predicate, variable.get()), m);
        app_ref term(m.mk_app(f, variable.get()), m), pattern(m.mk_pattern(term.get()), m);
        expr* patterns[] = {pattern};
        sort* sorts[] = {integer, integer};
        symbol names[] = {symbol("x"), symbol("unused")};
        quantifier_ref quantified(m.mk_forall(2, sorts, names, body, 7, symbol("arena_only"), symbol::null, 1, patterns), m);
        expr_ref source(seq.mk_unit(quantified), m), result(m);
        rewrite_arena a(m);
        arena_rewriter rw(a);
        unsigned baseline = 0, calls = 0;
        bool cancel = false;
        rw.register_plugin(alloc(proof_barrier_plugin, a, seq.get_family_id(), baseline, calls, cancel));
        baseline = m.get_num_asts();
        proof_ref proof(m);
        rw(source, result, proof);
        ENSURE(calls == 1 && a.num_nodes() == 0);
        variable = m.mk_var(0, integer);
        body = m.mk_app(predicate, variable.get());
        term = m.mk_app(f, variable.get());
        pattern = m.mk_pattern(term.get());
        patterns[0] = pattern;
        quantified = m.mk_forall(1, sorts, names, body, 7, symbol("arena_only"), symbol::null, 1, patterns);
        ENSURE(result == seq.mk_unit(quantified));
        if (proofs) {
            ENSURE(m.get_fact(proof) == m.mk_eq(source, result));
            proof_checker checker(m);
            expr_ref_vector conditions(m);
            ENSURE(checker.check(proof, conditions));
            for (auto* condition : conditions) valid(m, condition);
        }
    }
}

static void independent_ast_traversal() {
    for (bool proofs : {false, true}) {
        ast_manager m(ast_config{proofs ? PGM_ENABLED : PGM_DISABLED});
        reg_decl_plugins(m);
        params_ref params;
        params.set_bool("cache_all", true);
        arena_rewriter rw(m, params);
        auto* s = m.mk_bool_sort();
        expr_ref p(m.mk_const(symbol("walk_p"), s), m), q(m.mk_const(symbol("walk_q"), s), m);
        expr_ref bound(m.mk_var(0, s), m);
        symbol name("b");
        func_decl_ref pair(m.mk_func_decl(symbol("walk_pair"), s, s, s), m);

        expr_ref negated(m.mk_not(p), m), twice(m.mk_not(negated), m);
        expr_ref input(m.mk_app(pair, twice.get(), q.get()), m), result(m);
        expr_ref expected(m.mk_app(pair, p.get(), q.get()), m);
        proof_ref pr(m);
        rw(input, result, pr);
        ENSURE(result == expected && rw.get_num_steps() > 0);
        if (proofs) {
            ENSURE(m.get_fact(pr) == m.mk_eq(input, result));
            proof_checker checker(m);
            expr_ref_vector conditions(m);
            ENSURE(checker.check(pr, conditions));
            for (auto* condition : conditions) valid(m, condition);
        }
        rw(input, result, pr);
        ENSURE(result == expected && rw.get_num_steps() == 0 && rw.get_cache_size() > 0);
        rw.reset();
        expr_ref uncached(m.mk_app(pair, input.get(), p.get()), m);
        {
            scoped_rlimit limit(m.limit(), 2);
            rw(uncached, result, pr);
            ENSURE(result == uncached && !pr);
        }
        rw(input, result, pr);
        ENSURE(result == expected && rw.get_num_steps() == 0);

        func_decl_ref predicate(m.mk_func_decl(symbol("walk_predicate"), s, s), m);
        expr_ref atom(m.mk_app(predicate, bound.get()), m), not_atom(m.mk_not(atom), m);
        expr_ref twice_atom(m.mk_not(not_atom), m);
        quantifier_ref quantified(m.mk_forall(1, &s, &name, twice_atom), m);
        quantifier_ref simplified_quantifier(m.mk_forall(1, &s, &name, atom), m);
        rw(quantified, result, pr);
        ENSURE(result == simplified_quantifier);
        if (proofs) {
            ENSURE(m.get_fact(pr) == m.mk_eq(quantified, result));
            proof_checker checker(m);
            expr_ref_vector conditions(m);
            ENSURE(checker.check(pr, conditions));
            for (auto* condition : conditions) {
                expr_ref closed(m.mk_forall(1, &s, &name, condition), m);
                valid(m, closed);
            }
        }

        array_util arrays(m);
        sort_ref array_sort(arrays.mk_array_sort(s, s), m);
        expr_ref array(m.mk_const(symbol("walk_array"), array_sort), m);
        expr_ref read(arrays.mk_select(array, bound), m);
        quantifier_ref eta(m.mk_lambda(1, &s, &name, read), m);
        rw(eta, result, pr);
        ENSURE(result == array);

        func_decl_ref f(m.mk_func_decl(symbol("walk_f"), s, s), m);
        expr_ref deep(p, m);
        for (unsigned i = 0; i < 3000; ++i) deep = m.mk_app(f, deep.get());
        rw(deep, result, pr);
        ENSURE(result == deep);
    }
}

static void lazy_cache_contexts() {
    for (bool proofs : {false, true}) {
        ast_manager m(ast_config{proofs ? PGM_ENABLED : PGM_DISABLED});
        reg_decl_plugins(m);
        params_ref params;
        params.set_bool("cache_all", true);
        arena_rewriter rw(m, params);
        auto* sort = m.mk_bool_sort();
        expr_ref p(m.mk_const(symbol("cache_p"), sort), m), q(m.mk_const(symbol("cache_q"), sort), m);
        func_decl_ref pair(m.mk_func_decl(symbol("cache_pair"), sort, sort, sort), m);
        expr_ref source(m.mk_app(pair, p.get(), q.get()), m), result(m);
        proof_ref proof(m);
        rw(source, result, proof);
        auto size = rw.get_cache_size();
        rw.reset();
        ENSURE(rw.get_cache_size() == size);
        rw(source, result, proof);
        ENSURE(result == source && rw.get_num_steps() == 0);
    }
}

static void lazy_subterm_cache() {
    ast_manager m;
    reg_decl_plugins(m);
    rewrite_arena a(m);
    rewrite_arena::statistics counters;
    a.set_statistics(&counters);
    params_ref params;
    params.set_bool("cache_all", true);
    arena_rewriter rw(a, params);
    auto* sort = m.mk_bool_sort();
    expr_ref p(m.mk_const(symbol("lazy_cache_p"), sort), m);
    expr_ref inner(m.mk_not(p), m), source(m.mk_not(inner), m), result(m);
    rw(source, result);
    ENSURE(result == p);

    func_decl_ref wrap(m.mk_func_decl(symbol("lazy_cache_wrap"), sort, sort), m);
    expr_ref parent(m.mk_app(wrap.get(), source.get()), m);
    auto hits = counters.ast_cache_hits;
    auto child_visits = counters.ast_child_visits;
    rw(parent, result);
    expr_ref expected(m.mk_app(wrap.get(), p.get()), m);
    ENSURE(result == expected);
    ENSURE(counters.ast_cache_hits > hits);
    ENSURE(counters.ast_child_visits - child_visits == 1);
}

static void cache_insertion_rollback() {
    ast_manager m;
    reg_decl_plugins(m);
    rewrite_arena a(m);
    rewrite_arena::statistics statistics;
    a.set_statistics(&statistics);
    params_ref params;
    params.set_bool("cache_all", true);
    arena_rewriter rw(a, params);
    expr_ref saved(m.mk_const(symbol("saved_cache"), m.mk_bool_sort()), m);
    expr_ref negated(m.mk_not(saved), m), before(m.mk_not(negated), m);
    expr_ref x(m.mk_const(symbol("new_cache"), m.mk_bool_sort()), m), source(x, m), result(m);
    for (unsigned i = 0; i < 4; ++i) source = m.mk_not(source);
    proof_ref proof(m);
    rw(before, result, proof);
    ENSURE(result == saved);
    unsigned size = rw.get_cache_size();
    bool partial_insertions = false, completed = false;
    for (unsigned budget = 1; budget < 512; ++budget) {
        auto visits = statistics.export_visits;
        {
            scoped_rlimit limit(m.limit(), budget);
            rw(source, result, proof);
        }
        if (result != source) {
            ENSURE(result == x && rw.get_cache_size() > size);
            completed = true;
            break;
        }
        // A later export means at least one cache insertion has completed.
        partial_insertions |= statistics.export_visits > visits + 3;
        ENSURE(rw.get_cache_size() == size && a.num_nodes() == 0 && a.num_undo_records() == 0);
        rw(before, result, proof);
        ENSURE(result == saved && rw.get_num_steps() == 0);
    }
    ENSURE(partial_insertions && completed);
}

static void compatible_ast_interface() {
    ast_manager m(ast_config{PGM_ENABLED});
    reg_decl_plugins(m);
    arith_util arith(m);
    array_util arrays(m);
    arena_rewriter rw(m);
    th_rewriter reference(m);
    ENSURE(&rw.m() == &m);
    expr_ref x(m.mk_const(symbol("compat_x"), m.mk_bool_sort()), m);
    expr_ref y(m.mk_const(symbol("compat_y"), m.mk_bool_sort()), m);
    expr_ref z(m.mk_const(symbol("compat_z"), m.mk_bool_sort()), m);
    expr_ref truth(m.mk_true(), m), inner(m.mk_and(x, truth), m);
    func_decl_ref f(m.mk_func_decl(symbol("compat_f"), m.mk_bool_sort(), m.mk_bool_sort()), m);
    expr_ref source(m.mk_app(f, inner.get()), m), expected(m.mk_app(f, x.get()), m);
    expr* args[] = {inner};
    // Smart construction must not traverse an uninterpreted application's argument.
    ENSURE(rw.mk_app(f, 1, args) == source);
    ptr_vector<expr> vector_args;
    vector_args.push_back(inner);
    ENSURE(rw.mk_app(f, vector_args) == source);
    expr_ref_vector ref_args(m);
    ref_args.push_back(inner);
    ENSURE(rw.mk_app(f, ref_args) == source);
    expr_ref result(m), oracle(m);
    proof_ref proof(m), oracle_proof(m);
    rw(source, result, proof);
    reference(source, oracle, oracle_proof);
    ENSURE(result == expected && result == oracle);
    ENSURE(m.get_fact(proof) == m.mk_eq(source, result));
    proof_checker checker(m);
    expr_ref_vector conditions(m);
    ENSURE(checker.check(proof, conditions));
    expr_ref in_place(source, m);
    rw(in_place);
    ENSURE(in_place == expected);

    expr_ref index(arith.mk_int(0), m), value(arith.mk_int(7), m);
    sort_ref array_sort(arrays.mk_array_sort(arith.mk_int(), arith.mk_int()), m);
    expr_ref array(m.mk_const(symbol("compat_array"), array_sort), m);
    expr* store_args[] = {array, index, value};
    expr_ref stored(arrays.mk_store(3, store_args), m);
    expr_ref selected(arrays.mk_select(stored, index), m);
    rw(selected, result);
    ENSURE(result == value);
    ENSURE(rw.mk_app(to_app(selected)->get_decl(), to_app(selected)->get_num_args(),
                     to_app(selected)->get_args()) == reference.mk_app(to_app(selected)->get_decl(),
                     to_app(selected)->get_num_args(), to_app(selected)->get_args()));

    rw.set_flat_and_or(false);
    reference.set_flat_and_or(false);
    rw.set_order_eq(true);
    reference.set_order_eq(true);
    expr_ref disjunction(m.mk_or(inner, z), m);
    rw(disjunction, result);
    reference(disjunction, oracle);
    ENSURE(result == oracle && rw.mk_eq(y, x) == reference.mk_eq(y, x));
    params_ref params;
    params.set_bool("elim_and", true);
    rw.updt_params(params);
    reference.updt_params(params);
    params_ref later;
    later.set_bool("sort_disjunctions", false);
    rw.updt_params(later);
    reference.updt_params(later);
    rw(disjunction, result);
    reference(disjunction, oracle);
    ENSURE(result == oracle);

    auto* s = m.mk_bool_sort();
    symbol name("bound");
    expr_ref bound(m.mk_var(0, s), m), free(m.mk_var(1, s), m);
    expr_ref body(m.mk_eq(bound, free), m);
    quantifier_ref quantified(m.mk_forall(1, &s, &name, body), m);
    app_ref pat_term(m.mk_app(f, bound.get()), m), pattern(m.mk_pattern(pat_term.get()), m);
    expr* patterns[] = {pattern};
    quantifier_ref annotated(m.mk_forall(1, &s, &name, body, 3, symbol("compat_q"),
                                         symbol("compat_sk"), 1, patterns), m);
    rw(annotated, result, proof);
    reference(annotated, oracle, oracle_proof);
    var_subst close(m);
    expr* free_values[] = {x};
    expr_ref closed = close(m.mk_eq(result, oracle), 1, free_values);
    valid(m, closed);
    ENSURE(is_quantifier(result));
    auto* result_q = to_quantifier(result);
    ENSURE(result_q->get_qid() == annotated->get_qid() && result_q->get_skid() == annotated->get_skid());
    ENSURE(result_q->get_weight() == 3 && result_q->get_num_patterns() == 1);
    ENSURE(result_q->get_pattern(0) == pattern);
    ENSURE(m.get_fact(proof) == m.mk_eq(annotated, result));
    bool reduced = rw.reduce_quantifier(annotated, body, patterns, nullptr, result, proof);
    ENSURE(reduced == reference.reduce_quantifier(annotated, body, patterns, nullptr, oracle, oracle_proof));
    ENSURE(result == oracle);
    rw.cleanup();
    reference.cleanup();
    rw(source, result);
    reference(source, oracle);
    ENSURE(result == oracle);
    ENSURE(rw.get_num_steps() > 0);

    // The AST facade does not mutate an externally owned native arena.
    rewrite_arena native(m);
    arena_rewriter external(native);
    external.updt_params(params);
    external.updt_params(later);
    th_rewriter lazy_reference(m);
    lazy_reference.updt_params(params);
    lazy_reference.updt_params(later);
    external(disjunction, result);
    lazy_reference(disjunction, oracle);
    ENSURE(result == oracle);
    external(source, result);
    ENSURE(result == expected && native.num_nodes() == 0);
}

static void native_ast_reductions() {
    ast_manager m(ast_config{PGM_ENABLED});
    reg_decl_plugins(m);
    arena_rewriter rw(m);
    auto* s = m.mk_bool_sort();
    expr_ref p(m.mk_const(symbol("native_p"), s), m), q(m.mk_const(symbol("native_q"), s), m);
    expr_ref negated(m.mk_not(p), m), twice(m.mk_not(negated), m);
    expr_ref result(m);
    proof_ref pr(m);
    rw(twice, result, pr);
    ENSURE(result == p && m.get_rewrite_rule(pr) == symbol("not"));
    ENSURE(m.get_fact(pr) == m.mk_eq(twice, p));
    proof_checker checker(m);
    expr_ref_vector conditions(m);
    ENSURE(checker.check(pr, conditions));
    for (auto* condition : conditions) valid(m, condition);

    // The top-level junction alone cannot simplify this one (the AIG rules would fold
    // (=> p (and p true)) to true in one step), so it checks that mk_app does not rewrite children.
    expr_ref unsimplified(m.mk_and(q, m.mk_true()), m);
    expr_ref implication(m.mk_implies(p, unsimplified), m);
    auto* application = to_app(implication);
    expr_ref local = rw.mk_app(application->get_decl(), application->get_num_args(), application->get_args());
    ENSURE(!m.is_true(local) && get_num_exprs(local) > 4);
    valid(m, m.mk_eq(implication, local));
    rw(implication, result);
    ENSURE(get_num_exprs(result) == 4);
    valid(m, m.mk_eq(implication, result));

    expr_ref conjunction(m.mk_and(p, q), m);
    auto* junction = to_app(conjunction)->get_decl();
    ENSURE(m.is_true(rw.mk_app(junction, 0, nullptr)));

    rw.reset();

    params_ref limit;
    limit.set_uint("max_steps", 0);
    rw.updt_params(limit);
    bool failed = false;
    try { rw(twice, result, pr); }
    catch (rewriter_exception const&) { failed = true; }
    ENSURE(failed && result == twice && !pr);
    limit.set_uint("max_steps", std::numeric_limits<unsigned>::max());
    rw.updt_params(limit);
    rw(twice, result, pr);
    ENSURE(result == p && m.get_rewrite_rule(pr) == symbol("not"));
}

static void check_session_proof(ast_manager& m, proof* p, expr* before, expr* after) {
    ENSURE(m.get_fact(p) == m.mk_eq(before, after));
    proof_checker checker(m);
    expr_ref_vector conditions(m);
    ENSURE(checker.check(p, conditions));
    for (auto* condition : conditions) valid(m, condition);
}

static void session_ite_privacy() {
    for (auto mode : {PGM_DISABLED, PGM_ENABLED})
    for (bool checking : {false, true}) for (unsigned carrier : {0u, 1u, 2u, 3u}) {
        ast_manager m(ast_config{mode});
        reg_decl_plugins(m);
        params_ref params;
        params.set_bool("arena_check", checking);
        sort_ref s(m.mk_uninterpreted_sort(symbol("session-ite-sort")), m);
        if (carrier == 1) {
            array_util arrays(m);
            arith_util arith(m);
            s = arrays.mk_array_sort(s, arith.mk_int());
        }
        else if (carrier == 2) {
            datatype_util datatypes(m);
            func_decl_ref first(m), second(m), pair(m);
            s = datatypes.mk_pair_datatype(s, m.mk_bool_sort(), first, second, pair);
        }
        else if (carrier == 3) {
            finite_set_util sets(m);
            s = sets.mk_finite_set_sort(s);
        }
        expr_ref c(m.mk_const("session-ite-c", m.mk_bool_sort()), m);
        expr_ref d(m.mk_const("session-ite-d", m.mk_bool_sort()), m);
        expr_ref x(m.mk_const("session-ite-x", s), m), y(m.mk_const("session-ite-y", s), m);
        expr_ref inner(m.mk_ite(d, x, y), m), source(m.mk_ite(c, inner, y), m);
        expr_ref condition(m.mk_and(c, d), m), expected(m.mk_ite(condition, x, y), m);
        func_decl_ref predicate(m.mk_func_decl(symbol("session-ite-p"), s, m.mk_bool_sort()), m);
        func_decl_ref repeated(m.mk_func_decl(symbol("session-ite-pair"), s, s, m.mk_bool_sort()), m);
        expr_ref held(m.mk_app(predicate, inner.get()), m);
        expr_ref held_twice(m.mk_app(repeated, inner.get(), inner.get()), m);
        arena::rewrite_session fresh(m, params);
        auto fresh_root = fresh.add_root(source);
        fresh.rewrite();
        ENSURE(fresh.export_root(fresh_root) == expected);
        for (expr* user : {held.get(), held_twice.get()}) {
            arena::rewrite_session session(m, params);
            auto root = session.add_root(source), shared = session.add_root(user);
            session.rewrite();
            ENSURE(session.export_root(root) == source);
            session.push();
            session.remove_root(shared);
            session.push();
            session.add_root(user);
            session.rewrite();
            ENSURE(session.export_root(root) == source);
            session.pop();
            session.rewrite();
            ENSURE(session.export_root(root) == fresh.export_root(fresh_root));
            if (m.proofs_enabled()) check_session_proof(m, session.proof(root), source, expected);
            session.pop();
            ENSURE(session.export_root(root) == source && session.export_root(shared) == user);
            session.push();
            session.remove_root(shared);
            session.rewrite();
            ENSURE(session.export_root(root) == expected && session.arena().check_invariant());
            session.pop();
        }
        expr_ref w(m.mk_const("session-ite-w", s), m);
        expr_ref definition(m.mk_eq(w, inner), m), assertion(m.mk_app(predicate, source.get()), m);
        expr_ref result(m.mk_app(predicate, expected.get()), m);
        arena::solve_eqs_arena equations(m, params);
        equations.set_policy(w, arena::solve_eqs_arena::policy::must);
        equations.assert_expr(assertion);
        equations.assert_expr(definition);
        equations.reduce();
        ENSURE(equations.read(0).fml() == result && equations.read(1).fml() == definition);

        expr_ref trivial(m.mk_ite(m.mk_true(), x, x), m);
        expr_ref unsimplified_inner(m.mk_ite(d, trivial, y), m);
        expr_ref unsimplified(m.mk_ite(c, unsimplified_inner, y), m);
        expr_ref other(m.mk_app(predicate, unsimplified_inner.get()), m);
        expr* roots[] = {unsimplified, other};
        arena_rewriter facade(m, params);
        facade.set_query_roots(2, roots);
        expr_ref normalized(m);
        facade(unsimplified, normalized);
        ENSURE(normalized == source);
        valid(m, m.mk_eq(unsimplified, normalized));
    }
}

static void persistent_sessions() {
    for (auto mode : {PGM_DISABLED, PGM_ENABLED}) {
        ast_manager m(ast_config{mode});
        reg_decl_plugins(m);
        auto* s = m.mk_bool_sort();
        expr_ref x(m.mk_const(symbol("session-x"), s), m), y(m.mk_const(symbol("session-y"), s), m);
        expr_ref nx(m.mk_not(x), m), nnx(m.mk_not(nx), m);
        expr_ref ny(m.mk_not(y), m), nny(m.mk_not(ny), m);
        func_decl_ref f(m.mk_func_decl(symbol("session-f"), s, s, s), m);
        expr_ref input(m.mk_app(f, nnx.get(), nny.get()), m), expected(m.mk_app(f, x.get(), y.get()), m);
        arena::rewrite_session session(m);
        auto root = session.add_root(input), duplicate = session.add_root(input);
        auto imports = session.statistics().import_visits;
        session.push();
        session.rewrite();
        ENSURE(session.export_root(root) == expected && session.export_root(duplicate) == expected);
        ENSURE(session.statistics().import_visits == imports);
        proof_ref published(m);
        if (m.proofs_enabled()) {
            published = session.proof(root);
            check_session_proof(m, published, input, expected);
        }
        auto added_again = session.add_root(input);
        expr_ref parent(m.mk_app(f, input.get(), x.get()), m), parent_expected(m.mk_app(f, expected.get(), x.get()), m);
        auto added_parent = session.add_root(parent);
        ENSURE(session.export_root(added_again) == expected && session.export_root(added_parent) == parent_expected);
        if (m.proofs_enabled()) {
            check_session_proof(m, session.proof(added_again), input, expected);
            check_session_proof(m, session.proof(added_parent), parent, parent_expected);
        }
        session.pop();
        ENSURE(session.export_root(root) == input && session.arena().check_invariant());
        if (published) check_session_proof(m, published, input, expected);
        {
            scoped_rlimit limit(m.limit(), 2);
            bool canceled = false;
            try { session.rewrite(); }
            catch (rewriter_exception const&) { canceled = true; }
            ENSURE(canceled);
        }
        ENSURE(session.export_root(root) == input);
        params_ref limited;
        limited.set_uint("arena_max_steps", 1);
        arena::rewrite_session bounded(m, limited);
        auto r = bounded.add_root(input);
        auto nodes = bounded.arena().num_nodes(), undo = bounded.arena().num_undo_records();
        bool exhausted = false;
        try { bounded.rewrite(); }
        catch (rewriter_exception const&) { exhausted = true; }
        ENSURE(exhausted && bounded.export_root(r) == input);
        ENSURE(bounded.arena().num_nodes() == nodes && bounded.arena().num_undo_records() == undo);
        expr_ref variable(m.mk_var(0, s), m);
        bool rejected = false;
        try { session.add_root(variable); }
        catch (std::invalid_argument const&) { rejected = true; }
        ENSURE(rejected);
    }
}

static void session_private_store() {
    for (auto mode : {PGM_DISABLED, PGM_ENABLED}) {
        ast_manager m(ast_config{mode});
        reg_decl_plugins(m);
        array_util arrays(m);
        sort_ref index_sort(m.mk_uninterpreted_sort(symbol("private-index")), m);
        auto* s = index_sort.get();
        sort_ref array_sort(arrays.mk_array_sort(s, s), m);
        expr_ref a(m.mk_const(symbol("private-A"), array_sort), m);
        expr_ref i(m.mk_const(symbol("private-i"), s), m), j(m.mk_const(symbol("private-j"), s), m);
        expr_ref v(m.mk_const(symbol("private-v"), s), m);
        expr* args[] = {a, i, v};
        expr_ref store(arrays.mk_store(3, args), m), read(arrays.mk_select(store, j), m);
        expr_ref eq(m.mk_eq(i, j), m), fallback(arrays.mk_select(a, j), m);
        expr_ref expected(m.mk_ite(eq, v, fallback), m);
        params_ref p;
        p.set_bool("arena_private_store", true);
        arena::rewrite_session session(m, p);
        auto root = session.add_root(read), held = session.add_root(store);
        session.rewrite();
        ENSURE(session.export_root(root) == read);
        session.push();
        session.remove_root(held);
        auto before = session.measure();
        session.rewrite();
        auto actual = session.export_root(root);
        if (actual != expected || session.measure().nodes != before.nodes + 1)
            std::cerr << "private store: " << mk_pp(actual, m) << " expected " << mk_pp(expected, m)
                      << " nodes " << before.nodes << "->" << session.measure().nodes << '\n';
        ENSURE(actual == expected && session.measure().nodes == before.nodes + 1);
        if (m.proofs_enabled()) check_session_proof(m, session.proof(root), read, expected);
        session.pop();
        ENSURE(session.export_root(root) == read && session.export_root(held) == store);

        arena::rewrite_session siblings(m, p);
        auto first = siblings.add_root(read);
        expr_ref known(arrays.mk_select(store, i), m);
        auto second = siblings.add_root(known);
        siblings.rewrite();
        ENSURE(siblings.export_root(second) == v && siblings.export_root(first) == expected);
        if (m.proofs_enabled()) check_session_proof(m, siblings.proof(first), read, expected);

        arena::rewrite_session shared(m, p);
        shared.add_root(read);
        expr_ref k(m.mk_const(symbol("private-k"), s), m), other(arrays.mk_select(store, k), m);
        auto other_root = shared.add_root(other);
        shared.rewrite();
        ENSURE(shared.export_root(other_root) == other);
    }
}

static unsigned blasted_boolean_ops(ast_manager& m, expr* one, expr* two) {
    bit_blaster_rewriter blast(m, params_ref());
    expr_ref a(m), b(m);
    proof_ref proof(m);
    blast.start_rewrite();
    blast(one, a, proof);
    blast(two, b, proof);
    expr_fast_mark1 seen;
    ptr_vector<expr> todo;
    todo.push_back(a); todo.push_back(b);
    unsigned gates = 0;
    while (!todo.empty()) {
        auto* n = todo.back(); todo.pop_back();
        if (seen.is_marked(n)) continue;
        seen.mark(n);
        if (!is_app(n)) continue;
        auto* app = to_app(n);
        if (app->get_num_args() && app->get_family_id() == m.get_basic_family_id()) ++gates;
        for (auto* child : *app) todo.push_back(child);
    }
    return gates;
}

// The linear guard reuses one th_rewriter for operators without a blasting case
// (bvneg). Its circuits may order commutative arguments differently (the cache keeps
// nodes alive, shifting ids), but must be pure Boolean and equivalent to the fresh ones.
static void blast_reused_fallback() {
    ast_manager m;
    reg_decl_plugins(m);
    bv_util bv(m);
    // Named input bits keep both runs free of the blaster's fresh bit constants.
    expr_ref_vector xs(m), ys(m);
    for (unsigned i = 0; i < 8; ++i) {
        xs.push_back(m.mk_const(symbol(("bx" + std::to_string(i)).c_str()), m.mk_bool_sort()));
        ys.push_back(m.mk_const(symbol(("by" + std::to_string(i)).c_str()), m.mk_bool_sort()));
    }
    expr_ref x(bv.mk_bv(xs.size(), xs.data()), m), y(bv.mk_bv(ys.size(), ys.data()), m);
    expr_ref t(x, m);
    expr_ref_vector roots(m);
    for (unsigned i = 0; i < 6; ++i) {
        expr_ref neg(bv.mk_bv_neg(t), m);
        t = bv.mk_bv_add(neg, i % 2 ? y.get() : x.get());
        roots.push_back(m.mk_eq(bv.mk_bv_neg(neg), y));
    }
    auto blast = [&](bool reuse, expr_ref_vector& out) {
        params_ref p;
        p.set_bool("blast_reuse_fallback", reuse);
        bit_blaster_rewriter rw(m, p);
        expr_ref r(m);
        proof_ref pr(m);
        rw.start_rewrite();
        for (auto* root : roots) {
            rw(root, r, pr);
            out.push_back(r);
        }
    };
    expr_ref_vector fresh(m), reused(m);
    blast(false, fresh);
    blast(true, reused);
    ENSURE(fresh.size() == reused.size());
    for (unsigned i = 0; i < fresh.size(); ++i) {
        for (expr* t : subterms::all(expr_ref(reused.get(i), m)))
            ENSURE(m.is_bool(t));
        solver_ref s = mk_smt_solver(m, params_ref(), symbol::null);
        s->assert_expr(m.mk_not(m.mk_eq(fresh.get(i), reused.get(i))));
        ENSURE(s->check_sat() == l_false);
    }
}

static int64_t session_solve_us(ast_manager& m, expr* one, expr* two) {
    solver_ref solver = mk_smt_solver(m, params_ref(), symbol::null);
    solver->assert_expr(one); solver->assert_expr(two);
    auto start = std::chrono::steady_clock::now();
    scoped_rlimit budget(m.limit(), 1000000);
    ENSURE(solver->check_sat(0, nullptr) == l_true);
    return std::chrono::duration_cast<std::chrono::microseconds>(std::chrono::steady_clock::now() - start).count();
}

static void session_bv_compression(bool prefix) {
    using status = arena::rewrite_session::compression_status;
    for (auto mode : {PGM_DISABLED, PGM_ENABLED}) {
        ast_manager m(ast_config{mode});
        reg_decl_plugins(m);
        bv_util bv(m);
        auto* s = bv.mk_sort(8);
        expr_ref a(m.mk_const(symbol("compress-a"), s), m), b(m.mk_const(symbol("compress-b"), s), m);
        expr_ref c(m.mk_const(symbol("compress-c"), s), m), d(m.mk_const(symbol("compress-d"), s), m);
        expr_ref_vector left_args(m), right_args(m);
        left_args.push_back(a); left_args.push_back(prefix ? b.get() : c.get()); left_args.push_back(prefix ? c.get() : b.get());
        right_args.push_back(a); right_args.push_back(prefix ? b.get() : d.get()); right_args.push_back(prefix ? d.get() : b.get());
        expr_ref left(bv.mk_bv_add(left_args), m), right(bv.mk_bv_add(right_args), m);
        func_decl_ref f(m.mk_func_decl(symbol("compress-f"), s, m.mk_bool_sort()), m);
        expr_ref one(m.mk_app(f, left.get()), m), two(m.mk_app(f, right.get()), m);
        params_ref checks;
        checks.set_bool("arena_check", true);
        arena::rewrite_session session(m, checks);
        auto r0 = session.add_root(one), r1 = session.add_root(two);
        auto before = session.measure();
        session.push();
        ENSURE(session.compress_bv() == status::complete);
        auto after = session.measure();
        ENSURE(after.bv_gates == 24 && before.bv_gates == 32 && after < before);
        expr_ref result0 = session.export_root(r0), result1 = session.export_root(r1);
        valid(m, m.mk_eq(one, result0));
        valid(m, m.mk_eq(two, result1));
        if (m.proofs_enabled()) {
            check_session_proof(m, session.proof(r0), one, result0);
            check_session_proof(m, session.proof(r1), two, result1);
        }
        auto nodes = session.arena().num_nodes(), undo = session.arena().num_undo_records();
        ENSURE(session.compress_bv() == status::complete);
        ENSURE(session.measure() == after && session.arena().num_nodes() == nodes);
        ENSURE(session.arena().num_undo_records() == undo);
        session.pop();
        ENSURE(session.measure() == before && session.export_root(r0) == one);
        ENSURE(session.arena().check_invariant());

        params_ref one_trial(checks);
        unsigned trial_limit = prefix ? 1 : 2;
        one_trial.set_uint("arena_max_trials", trial_limit);
        arena::rewrite_session bounded(m, one_trial);
        bounded.add_root(one); bounded.add_root(two);
        ENSURE(bounded.compress_bv() == status::trial_limit);
        ENSURE(bounded.measure() < before && bounded.num_trials() == trial_limit);
        one_trial.set_uint("arena_max_trials", 0);
        arena::rewrite_session no_trials(m, one_trial);
        auto unchanged = no_trials.add_root(one);
        no_trials.add_root(two);
        ENSURE(no_trials.compress_bv() == status::trial_limit);
        ENSURE(no_trials.measure() == before && no_trials.export_root(unchanged) == one);

        for (unsigned limit : {2u, 3u}) {
            params_ref exact(checks);
            exact.set_uint("arena_max_trials", limit);
            arena::rewrite_session single(m, exact);
            auto root = single.add_root(one);
            ENSURE(single.compress_bv() == (limit == 3 ? status::complete : status::trial_limit));
            ENSURE(single.num_trials() == limit && single.export_root(root) == one);
        }
        {
            // Every pair of a lone operand list is shared by that list only: no trial can
            // improve the cost, so none of them measures the whole query.
            arena::rewrite_session lone(m, checks);
            auto root = lone.add_root(one);
            ENSURE(lone.compress_bv() == status::complete);
            ENSURE(lone.num_trials() == 3 && lone.num_skipped_measures() == 3);
            ENSURE(lone.export_root(root) == one);
        }
        {
            // add(a, b) already occurs in the query, so sharing it in add(a, b, c) reuses that
            // node: the trial is measured and improves the cost.
            expr_ref ab(bv.mk_bv_add(a, b), m);
            expr_ref existing(m.mk_app(f, ab.get()), m);
            arena::rewrite_session reuse(m, checks);
            auto root = reuse.add_root(one);
            reuse.add_root(existing);
            auto initial = reuse.measure();
            ENSURE(reuse.compress_bv() == status::complete);
            ENSURE(reuse.num_skipped_measures() < reuse.num_trials() && reuse.measure() < initial);
            valid(m, m.mk_eq(one, reuse.export_root(root)));
        }        params_ref full_pass(checks);
        full_pass.set_uint("arena_max_trials", 6);
        arena::rewrite_session improved(m, full_pass);
        improved.add_root(one); improved.add_root(two);
        ENSURE(improved.compress_bv() == status::trial_limit && improved.measure() == after);
        ENSURE(improved.compress_bv() == status::complete && improved.measure() == after);

        bool interrupted_trial = false;
        for (unsigned budget = 20; budget <= 400 && !interrupted_trial; budget += 20) {
            arena::rewrite_session canceled(m, checks);
            auto saved = canceled.add_root(one);
            canceled.add_root(two);
            auto saved_nodes = canceled.arena().num_nodes(), saved_undo = canceled.arena().num_undo_records();
            bool failed = false;
            {
                scoped_rlimit limit(m.limit(), budget);
                try { canceled.compress_bv(); }
                catch (rewriter_exception const&) { failed = true; }
            }
            if (failed) {
                interrupted_trial = canceled.statistics().replacements > 0;
                ENSURE(canceled.export_root(saved) == one && canceled.measure() == before);
                ENSURE(canceled.arena().num_nodes() == saved_nodes && canceled.arena().num_undo_records() == saved_undo);
                ENSURE(canceled.arena().check_query_state());
                if (interrupted_trial) {
                    ENSURE(canceled.compress_bv() == status::complete);
                    ENSURE(canceled.export_root(saved) == result0);
                }
            }
        }
        ENSURE(interrupted_trial);

        base_dependent_expr_state state(m);
        proof_ref p0(m.mk_asserted(one), m), p1(m.mk_asserted(two), m);
        expr_dependency_ref dependency(m.mk_leaf(one), m);
        state.add(dependent_expr(m, one, p0, dependency));
        state.add(dependent_expr(m, two, p1, nullptr));
        params_ref p;
        p.set_bool("arena", true);
        p.set_bool("arena_check", true);
        scoped_ptr<dependent_expr_simplifier> simplify(mk_max_bv_sharing(m, p, state));
        simplify->reduce();
        ENSURE(state[0].fml() == result0 && state[1].fml() == result1);
        ENSURE(state[0].dep() == dependency);
        statistics stats;
        auto counter = [&](char const* key) {
            for (unsigned i = 0; i < stats.size(); ++i)
                if (std::string(stats.get_key(i)) == key) return stats.get_uint_value(i);
            return 0u;
        };
        simplify->collect_statistics(stats);
        ENSURE(counter("max-sharing-arena-completed") == 1 && counter("max-sharing-arena-trial-limit") == 0);
        p.set_uint("arena_max_trials", 0);
        simplify->updt_params(p);
        simplify->reduce();
        stats.reset();
        simplify->collect_statistics(stats);
        ENSURE(counter("max-sharing-arena-completed") == 1 && counter("max-sharing-arena-trial-limit") == 1);
        ENSURE(state[0].fml() == result0 && state[1].fml() == result1);
        simplify->reset_statistics();
        stats.reset();
        simplify->collect_statistics(stats);
        ENSURE(counter("max-sharing-arena-completed") == 0 && counter("max-sharing-arena-trial-limit") == 0);
        if (m.proofs_enabled()) {
            ENSURE(m.get_fact(state[0].pr()) == result0);
            ENSURE(m.get_fact(state[1].pr()) == result1);
        }
        auto original_ops = blasted_boolean_ops(m, one, two);
        auto compressed_ops = blasted_boolean_ops(m, result0, result1);
        auto original_us = session_solve_us(m, one, two);
        auto compressed_us = session_solve_us(m, result0, result1);
        std::cout << "arena compression proof=" << m.proofs_enabled() << " prefix=" << prefix << " bv-cost=" << before.bv_gates
                  << "->" << after.bv_gates << " nodes=" << before.nodes << "->" << after.nodes
                  << " Boolean-ops=" << original_ops << "->" << compressed_ops
                  << " solve-us=" << original_us << "->" << compressed_us
                  << " undo-bytes=" << session.arena().num_undo_bytes()
                  << " history-bytes=" << session.arena().num_history_bytes() << '\n';
    }
}

static void assertion_payload_rollback() {
    for (auto mode : {PGM_DISABLED, PGM_ENABLED}) {
        ast_manager m(ast_config{mode});
        reg_decl_plugins(m);
        rewrite_arena a(m);
        arena::assertion_bridge assertions(m, a);
        expr_ref_vector terms(m);
        proof_ref_vector proofs(m);
        for (unsigned i = 0; i < 64; ++i) {
            terms.push_back(m.mk_fresh_const("assertion-payload", m.mk_bool_sort()));
            proofs.push_back(m.proofs_enabled() ? m.mk_asserted(terms.back()) : nullptr);
        }
        expr_ref dependency(m.mk_fresh_const("assertion-dependency", m.mk_bool_sort()), m);
        expr_dependency_ref dep(m.mk_leaf(dependency), m);
        unsigned original = assertions.assert_expr(terms[0].get(), proofs[0].get(), dep);
        assertions.read(0);
        unsigned_vector references, proof_references;
        for (expr* e : terms) references.push_back(e->get_ref_count());
        for (proof* p : proofs) proof_references.push_back(p ? p->get_ref_count() : 0);
        unsigned dependency_refs = dep->get_ref_count();
        unsigned next_id = assertions.log_size();
        for (unsigned iteration = 0; iteration < 32; ++iteration) {
            auto mark = assertions.mark();
            auto nodes = a.num_nodes();
            auto history = a.num_proof_records();
            auto undo = a.num_undo_records();
            unsigned_vector discarded;
            auto append = [&](unsigned i) {
                unsigned id = assertions.assert_expr(terms[i].get(), proofs[i].get(), dep);
                ENSURE(id == next_id++);
                discarded.push_back(id);
                assertions.read_version(id);
            };
            for (unsigned i = 0; i < terms.size(); ++i) append(i);
            assertions.push();
            append(1);
            assertions.push();
            append(2);
            assertions.pop(2);
            assertions.rollback(mark);
            ENSURE(assertions.size() == 1 && assertions.current(0) == original);
            ENSURE(assertions.at(original).active && assertions.read(0).dep() == dep);
            ENSURE(a.num_nodes() == nodes && a.num_proof_records() == history && a.num_undo_records() == undo);
            ENSURE(a.check_invariant() && dep->get_ref_count() == dependency_refs);
            for (unsigned i = 0; i < terms.size(); ++i) {
                ENSURE(terms[i]->get_ref_count() == references[i]);
                if (proofs[i].get()) ENSURE(proofs[i]->get_ref_count() == proof_references[i]);
            }
            for (unsigned id : discarded) {
                bool stale = false;
                try { assertions.read_version(id); }
                catch (std::out_of_range const&) { stale = true; }
                ENSURE(stale);
            }
        }
        auto mark = assertions.mark();
        unsigned id = assertions.assert_expr(terms[1].get(), proofs[1].get(), dep);
        auto const& transient = assertions.read_version(id);
        expr_ref published(transient.fml(), m);
        proof_ref published_proof(transient.pr(), m);
        expr_dependency_ref published_dep(transient.dep(), m);
        assertions.rollback(mark);
        ENSURE(published == terms[1].get() && published_dep == dep);
        if (m.proofs_enabled()) ENSURE(m.get_fact(published_proof) == published);
    }
}

static void scoped_arena_equations() {
    for (auto mode : {PGM_DISABLED, PGM_ENABLED}) {
        ast_manager m(ast_config{mode});
        reg_decl_plugins(m);
        arith_util arith(m);
        params_ref params;
        expr_ref x(m.mk_const("solve-arena-x", arith.mk_int()), m);
        expr_ref y(m.mk_const("solve-arena-y", arith.mk_int()), m);
        expr_ref zero(arith.mk_int(0), m), one(arith.mk_int(1), m), two(arith.mk_int(2), m);
        expr_ref positive(arith.mk_gt(x, zero), m);
        expr_ref definition(m.mk_eq(x, one), m), other(m.mk_eq(x, two), m);
        expr_ref d0(m.mk_const("solve-arena-d0", m.mk_bool_sort()), m);
        expr_ref d1(m.mk_const("solve-arena-d1", m.mk_bool_sort()), m);
        expr_ref d2(m.mk_const("solve-arena-d2", m.mk_bool_sort()), m);
        auto add = [&](arena::solve_eqs_arena& s, expr* e, expr* dep) {
            proof_ref p(m.proofs_enabled() ? m.mk_asserted(e) : nullptr, m);
            expr_dependency_ref d(m.mk_leaf(dep), m);
            s.assert_expr(e, p, d);
        };
        auto contains_dep = [&](dependent_expr const& d, expr* expected) {
            ptr_vector<expr> leaves;
            m.linearize(d.dep(), leaves);
            return leaves.contains(expected);
        };
        auto check_fact = [&](dependent_expr const& d) {
            if (!m.proofs_enabled()) { ENSURE(!d.pr()); return; }
            ENSURE(d.pr() && m.get_fact(d.pr()) == d.fml());
            proof_checker checker(m);
            expr_ref_vector side(m);
            ENSURE(checker.check(d.pr(), side));
            for (expr* e : side) valid(m, e);
        };
        arena::solve_eqs_arena s(m, params);
        add(s, positive, d0);
        unsigned original = s.assertions().current(0);
        s.push();
        add(s, definition, d1);
        rewrite_arena::statistics statistics;
        const_cast<rewrite_arena&>(s.arena()).set_statistics(&statistics);
        s.reduce();
        ENSURE(s.arena().num_scopes() == 1 && s.num_assertions() == 2);
        // Arithmetic uses the legacy rules, which export the terms they read (ARENA2_PLAN.md 19.9
        // N3b.9), so exports are no longer zero here.
        ENSURE(!s.assertions().at(original).active);
        ENSURE(m.is_true(s.read(0).fml()));
        ENSURE(contains_dep(s.read(0), d0) && contains_dep(s.read(0), d1));
        ENSURE(s.read(1).fml() == definition);
        check_fact(s.read(0)); check_fact(s.read(1));
        unsigned rewritten = s.assertions().current(0);
        unsigned log = s.assertions().log_size();
        s.reduce();
        ENSURE(s.assertions().log_size() == log);
        s.push();
        add(s, other, d2);
        s.reduce();
        ENSURE(m.is_false(s.read(2).fml()));
        ENSURE(contains_dep(s.read(2), d1) && contains_dep(s.read(2), d2));
        check_fact(s.read(2));
        s.pop();
        ENSURE(s.num_assertions() == 2 && s.assertions().current(0) == rewritten);
        s.pop();
        ENSURE(s.arena().num_scopes() == 0 && s.num_assertions() == 1);
        ENSURE(s.assertions().current(0) == original && s.assertions().at(original).active);
        ENSURE(s.read(0).fml() == positive && !contains_dep(s.read(0), d1));
        bool stale = false;
        try { s.assertions().at(rewritten); } catch (std::out_of_range const&) { stale = true; }
        ENSURE(stale);
        s.push();
        expr_ref negative(arith.mk_int(-1), m), negative_def(m.mk_eq(x, negative), m);
        add(s, negative_def, d2);
        s.reduce();
        ENSURE(m.is_false(s.read(0).fml()));
        ENSURE(contains_dep(s.read(0), d2) && !contains_dep(s.read(0), d1));
        ENSURE(s.assertions().current(0) > rewritten);
        check_fact(s.read(0));
        s.pop();
        ENSURE(s.arena().check_invariant());

        arena::solve_eqs_arena chain(m, params);
        expr_ref xy(m.mk_eq(x, y), m), y_one(m.mk_eq(y, one), m);
        add(chain, positive, d0); add(chain, xy, d1); add(chain, y_one, d2);
        chain.reduce();
        ENSURE(m.is_true(chain.read(0).fml()));
        ENSURE(contains_dep(chain.read(0), d0) && contains_dep(chain.read(0), d1) && contains_dep(chain.read(0), d2));
        for (unsigned i = 0; i < chain.num_assertions(); ++i) check_fact(chain.read(i));

        arena::solve_eqs_arena conjunction(m, params);
        expr_ref both(m.mk_and(definition, positive), m);
        add(conjunction, both, d0);
        conjunction.reduce();
        ENSURE(conjunction.num_assertions() == 2);
        bool found_true = false;
        for (unsigned i = 0; i < conjunction.num_assertions(); ++i) {
            auto const& d = conjunction.read(i);
            found_true |= m.is_true(d.fml());
            check_fact(d);
        }
        ENSURE(found_true && conjunction.arena().check_invariant());

        arena::solve_eqs_arena cyclic(m, params);
        func_decl_ref f(m.mk_func_decl(symbol("solve-arena-f"), arith.mk_int(), arith.mk_int()), m);
        expr_ref fx(m.mk_app(f, x.get()), m), cycle(m.mk_eq(x, fx), m);
        add(cyclic, cycle, d0); add(cyclic, positive, d1);
        cyclic.reduce();
        ENSURE(cyclic.arena().check_invariant());
        for (unsigned i = 0; i < cyclic.num_assertions(); ++i) check_fact(cyclic.read(i));

        arena::solve_eqs_arena literals(m, params);
        expr_ref p(m.mk_const("solve-arena-p", m.mk_bool_sort()), m);
        expr_ref np(m.mk_not(p), m);
        add(literals, p, d0); add(literals, np, d1);
        literals.reduce();
        ENSURE(m.is_false(literals.read(1).fml()));
        check_fact(literals.read(0)); check_fact(literals.read(1));

        base_dependent_expr_state state(m);
        proof_ref pd(m.proofs_enabled() ? m.mk_asserted(definition) : nullptr, m);
        proof_ref pp(m.proofs_enabled() ? m.mk_asserted(positive) : nullptr, m);
        state.add(dependent_expr(m, definition, pd, nullptr));
        state.add(dependent_expr(m, positive, pp, nullptr));
        solve_eqs_arena_simplifier simplifier(m, params, state);
        simplifier.reduce();
        ENSURE(m.is_true(state[1].fml()));
        check_fact(state[0]); check_fact(state[1]);
    }
}

static void arena_bv_equations() {
    for (auto mode : {PGM_DISABLED, PGM_ENABLED}) {
        ast_manager m(ast_config{mode});
        reg_decl_plugins(m);
        bv_util bv(m);
        params_ref params;
        params.set_bool("bit2bool", false);
        params.set_bool("arena_solve_eqs_cost", false);
        params_ref algebra;
        algebra.set_bool("som", true);
        th_rewriter normalize(m, algebra);
        for (unsigned width : {1u, 4u, 65u}) {
            sort_ref sort(bv.mk_sort(width), m);
            expr_ref x(m.mk_const("solve-bv-x", sort), m), y(m.mk_const("solve-bv-y", sort), m);
            expr_ref z(m.mk_const("solve-bv-z", sort), m);
            expr_ref three(bv.mk_numeral(rational(3), width), m), four(bv.mk_numeral(rational(4), width), m);
            func_decl_ref predicate(m.mk_func_decl(symbol("solve-bv-p"), sort, m.mk_bool_sort()), m);
            expr_ref use(m.mk_app(predicate, x.get()), m);
            expr_ref dep0(m.mk_const("solve-bv-d0", m.mk_bool_sort()), m);
            expr_ref dep1(m.mk_const("solve-bv-d1", m.mk_bool_sort()), m);
            auto check_valid = [&](expr* formula) {
                expr *left, *right, *a, *b;
                if (m.is_eq(formula, left, right) && m.is_eq(left) && m.is_eq(right)) {
                    // Check both implications by substitution instead of bit-blasting wide adders.
                    bool checked = true;
                    for (bool reverse : {false, true}) {
                        VERIFY(m.is_eq(reverse ? right : left, a, b));
                        if (!is_uninterp_const(a)) std::swap(a, b);
                        expr_safe_replace substitute(m);
                        substitute.insert(a, b);
                        expr_ref consequence(reverse ? left : right, m);
                        substitute(consequence);
                        normalize(consequence);
                        if (!m.is_true(consequence)) { checked = false; break; }
                    }
                    if (checked) return;
                }
                valid(m, formula);
            };
            auto check_proof = [&](dependent_expr const& d) {
                if (!m.proofs_enabled()) { ENSURE(!d.pr()); return; }
                ENSURE(d.pr() && m.get_fact(d.pr()) == d.fml());
                proof_checker checker(m);
                expr_ref_vector side(m);
                ENSURE(checker.check(d.pr(), side));
                for (expr* e : side) check_valid(e);
            };
            auto run = [&](expr* source, expr* expected, bool solved = true) {
                expr_ref equation(source, m), term(expected, m);
                if (solved) {
                    rewrite_arena raw(m);
                    rewrite_arena_bridge bridge(raw);
                    arena::rewrite_builder builder(raw, params);
                    auto input = bridge.import_original(equation);
                    scoped_ptr_vector<arena::solve_eqs_plugin> plugins;
                    arena::register_solve_eqs_plugins(plugins);
                    bool found = false;
                    for (auto* plugin : plugins) {
                        vector<arena::solve_eqs_plugin::candidate> candidates;
                        auto nodes = raw.num_nodes();
                        plugin->get_candidates(builder, input, candidates);
                        ENSURE(raw.num_nodes() == nodes);
                        for (auto const& c : candidates) {
                            if (c.rank != arena::solve_eqs_plugin::priority::theory ||
                                raw.get_decl(c.variable) != to_app(x)->get_decl()) continue;
                            found = true;
                            symbol rule;
                            auto result = plugin->solve(builder, input, c, rule);
                            expr_ref rhs(bridge.export_expr(result), m);
                            expr_ref extracted(m.mk_eq(x, rhs), m);
                            expr_ref equivalent(m.mk_eq(equation, extracted), m);
                            ENSURE(!rule.is_null());
                            check_valid(equivalent);
                        }
                    }
                    ENSURE(found);
                }
                arena::solve_eqs_arena s(m, params);
                s.assert_expr(use, nullptr, m.mk_leaf(dep0));
                s.push();
                s.assert_expr(equation, nullptr, m.mk_leaf(dep1));
                rewrite_arena::statistics statistics;
                const_cast<rewrite_arena&>(s.arena()).set_statistics(&statistics);
                s.reduce();
                // Legacy arithmetic rules export the terms they read (N3b.9): no zero-export check.
                expr_ref expected_use(m.mk_app(predicate, term.get()), m), actual(s.read(0).fml(), m);
                normalize(expected_use);
                normalize(actual);
                ENSURE(actual == expected_use);
                ptr_vector<expr> leaves;
                m.linearize(s.read(0).dep(), leaves);
                ENSURE(leaves.contains(dep0) && leaves.contains(dep1) == solved);
                check_proof(s.read(0)); check_proof(s.read(1));
                if (solved) {
                    expr_ref solved_eq(m.mk_eq(x, term), m);
                    expr_ref equivalent(m.mk_eq(equation, solved_eq), m);
                    check_valid(equivalent);
                }
                auto log = s.assertions().log_size();
                s.reduce();
                ENSURE(s.assertions().log_size() == log && s.arena().check_invariant());
                s.pop();
                ENSURE(s.num_assertions() == 1 && s.read(0).fml() == use && s.arena().check_invariant());
            };
            expr_ref sum(bv.mk_bv_add(x, y), m), difference(bv.mk_bv_sub(y, x), m);
            expr_ref product(bv.mk_bv_mul(three, x), m);
            expr_ref equation(m.mk_eq(sum, z), m), expected(bv.mk_bv_sub(z, y), m);
            run(equation, expected);
            equation = m.mk_eq(z, sum);
            run(equation, expected);
            equation = m.mk_eq(difference, z);
            expected = bv.mk_bv_sub(y, z);
            run(equation, expected);
            for (unsigned count : {1u, 3u}) {
                for (unsigned index = 0; index < count; ++index) {
                    expr_ref_vector args(m);
                    for (unsigned j = 0; j < count; ++j)
                        args.push_back(j == index ? x.get() : j == 0 ? y.get() : three.get());
                    expr_ref source(m.mk_app(bv.get_fid(), OP_BSUB, count, args.data()), m);
                    equation = m.mk_eq(source, z);
                    expected = z;
                    if (index != 0)
                        expected = bv.mk_bv_sub(args.get(0), expected);
                    for (unsigned j = 1; j < count; ++j)
                        if (j != index)
                            expected = index == 0 ? bv.mk_bv_add(expected, args.get(j)) :
                                                    bv.mk_bv_sub(expected, args.get(j));
                    run(equation, expected);
                }
            }
            expr_ref negated(bv.mk_bv_neg(x), m);
            equation = m.mk_eq(negated, z);
            expected = bv.mk_bv_neg(z);
            run(equation, expected);
            expr_ref complemented(bv.mk_bv_not(x), m);
            equation = m.mk_eq(complemented, z);
            expected = bv.mk_bv_not(z);
            run(equation, expected);
            expr_ref exclusive(bv.mk_bv_xor(x, y), m);
            equation = m.mk_eq(exclusive, z);
            expected = bv.mk_bv_xor(z, y);
            run(equation, expected);
            rational inverse;
            VERIFY(rational(3).mult_inverse(width, inverse));
            expr_ref factor(bv.mk_numeral(inverse, width), m);
            equation = m.mk_eq(product, z);
            expected = bv.mk_bv_mul(factor, z);
            run(equation, expected);
            expr_ref nested(bv.mk_bv_add(product, y), m);
            equation = m.mk_eq(nested, z);
            expr_ref residual(bv.mk_bv_sub(z, y), m);
            expected = bv.mk_bv_mul(factor, residual);
            run(equation, expected);
            if (width > 1) {
                expr_ref even(bv.mk_bv_mul(four, x), m);
                equation = m.mk_eq(even, z);
                run(equation, x, false);
            }
            expr_ref recursive(bv.mk_bv_xor(x, y), m);
            equation = m.mk_eq(sum, recursive);
            run(equation, x, false);

            arena::solve_eqs_arena alternative(m, params);
            func_decl_ref function(m.mk_func_decl(symbol("solve-bv-f"), sort, sort), m);
            expr_ref fx(m.mk_app(function, x.get()), m);
            expr_ref first_use(m.mk_app(predicate, y.get()), m);
            equation = m.mk_eq(sum, fx);
            alternative.assert_expr(use);
            alternative.assert_expr(first_use);
            alternative.assert_expr(equation);
            alternative.reduce();
            expected = bv.mk_bv_sub(fx, x);
            expr_ref alternative_use(m.mk_app(predicate, expected.get()), m);
            normalize(alternative_use);
            expr_ref actual(alternative.read(1).fml(), m);
            normalize(actual);
            ENSURE(actual == alternative_use && alternative.arena().check_invariant());
            for (unsigned i = 0; i < alternative.num_assertions(); ++i) check_proof(alternative.read(i));

            params_ref limited(params);
            limited.set_uint("arena_max_steps", 0);
            arena::solve_eqs_arena rollback(m, limited);
            equation = m.mk_eq(sum, z);
            rollback.assert_expr(use);
            rollback.assert_expr(equation);
            bool failed = false;
            try { rollback.reduce(); } catch (rewriter_exception const&) { failed = true; }
            ENSURE(failed && rollback.read(0).fml() == use && rollback.read(1).fml() == equation);
            ENSURE(rollback.arena().check_invariant());

            if (width > 1) {
                limited.set_uint("arena_max_steps", 1);
                arena::solve_eqs_arena committed_rollback(m, limited);
                equation = m.mk_eq(product, three);
                committed_rollback.assert_expr(use);
                committed_rollback.assert_expr(equation);
                committed_rollback.read(0); committed_rollback.read(1);
                unsigned use_refs = use->get_ref_count(), equation_refs = equation->get_ref_count();
                for (unsigned attempt = 0; attempt < 8; ++attempt) {
                    unsigned log = committed_rollback.assertions().log_size();
                    failed = false;
                    try { committed_rollback.reduce(); } catch (rewriter_exception const&) { failed = true; }
                    ENSURE(failed && committed_rollback.assertions().log_size() > log);
                    ENSURE(committed_rollback.read(0).fml() == use && committed_rollback.read(1).fml() == equation);
                    ENSURE(use->get_ref_count() == use_refs && equation->get_ref_count() == equation_refs);
                    ENSURE(committed_rollback.arena().check_invariant());
                }
            }
        }
    }
}

static void arena_pipeline_default_steps() {
    // Pipeline steps grow with the goal, so by default they are not capped: a goal needing
    // more than the generic arena step budget completes, and an explicit budget still applies.
    ast_manager m;
    reg_decl_plugins(m);
    bv_util bv(m);
    sort_ref bv_sort(bv.mk_sort(8), m);
    func_decl_ref p(m.mk_func_decl(symbol("pipeline-steps-p"), bv_sort, m.mk_bool_sort()), m);
    auto fill = [&](base_dependent_expr_state& state) {
        for (unsigned i = 0; i < 6000; ++i) {
            expr_ref x(m.mk_fresh_const("pipeline-steps-x", bv_sort), m), y(m.mk_fresh_const("pipeline-steps-y", bv_sort), m);
            expr_ref sum(bv.mk_bv_add(y, bv.mk_numeral(rational(i % 7 + 1), 8)), m);
            expr_ref eq(m.mk_eq(x, sum), m), use(m.mk_app(p, x.get()), m);
            state.add(dependent_expr(m, eq, nullptr, nullptr));
            state.add(dependent_expr(m, use, nullptr, nullptr));
        }
    };
    base_dependent_expr_state state(m);
    fill(state);
    solve_eqs_arena_simplifier pipeline(m, params_ref(), state, true);
    pipeline.reduce();
    statistics stats;
    pipeline.collect_statistics(stats);
    unsigned steps = 0;
    for (unsigned i = 0; i < stats.size(); ++i)
        if (std::string(stats.get_key(i)) == "arena-pipeline.steps") steps = stats.get_uint_value(i);
    std::cout << "arena pipeline steps: " << steps << "\n";
    ENSURE(steps > 10000);
    params_ref limited;
    limited.set_uint("arena_max_steps", 10000);
    base_dependent_expr_state capped(m);
    fill(capped);
    solve_eqs_arena_simplifier bounded(m, limited, capped, true);
    bool failed = false;
    try { bounded.reduce(); } catch (rewriter_exception const&) { failed = true; }
    ENSURE(failed);
}

static void arena_equation_term_use_scans() {
    // Uses of term candidates are counted from one index per phase, not by a walk of
    // the whole query per candidate.
    ast_manager m;
    reg_decl_plugins(m);
    bv_util bv(m);
    sort_ref bv_sort(bv.mk_sort(8), m);
    func_decl_ref f(m.mk_func_decl(symbol("term-scan-f"), bv_sort, bv_sort), m);
    func_decl_ref g(m.mk_func_decl(symbol("term-scan-g"), bv_sort, bv_sort), m);
    func_decl_ref p(m.mk_func_decl(symbol("term-scan-p"), bv_sort, m.mk_bool_sort()), m);
    params_ref params;
    params.set_bool("arena_solve_eqs_cost", false);
    arena::solve_eqs_arena solver(m, params);
    unsigned const count = 64;
    for (unsigned i = 0; i < count; ++i) {
        expr_ref x(m.mk_fresh_const("term-scan-x", bv_sort), m), y(m.mk_fresh_const("term-scan-y", bv_sort), m);
        expr_ref fx(m.mk_app(f, x.get()), m), gy(m.mk_app(g, y.get()), m);
        solver.assert_expr(m.mk_eq(fx, gy));
        solver.assert_expr(m.mk_app(p, fx.get()));
    }
    solver.reduce();
    ENSURE(solver.stats().substitutions > 0);
    std::cout << "arena term-use visits: " << solver.stats().term_use_visits << "\n";
    ENSURE(solver.stats().term_use_visits > 0);
    ENSURE(solver.stats().term_use_visits <= 16 * count * (solver.stats().phases + 1));
    ENSURE(solver.arena().check_invariant());
}

static void arena_equation_term_only_no_op() {
    // As a solve-eqs replacement, substitutions of compound terms without any solved variable
    // leave the formulas unchanged: publishing the arena normal form (bvmul #xff -> bvneg)
    // re-normalizes goals that later legacy steps decide in their own form (Sage2 QF_BV).
    ast_manager m;
    reg_decl_plugins(m);
    bv_util bv(m);
    sort_ref s(bv.mk_sort(8), m);
    func_decl_ref f(m.mk_func_decl(symbol("term-only-f"), s, s), m);
    func_decl_ref g(m.mk_func_decl(symbol("term-only-g"), s, s), m);
    func_decl_ref p(m.mk_func_decl(symbol("term-only-p"), s, m.mk_bool_sort()), m);
    expr_ref x(m.mk_const("term-only-x", s), m), y(m.mk_const("term-only-y", s), m);
    expr_ref fx(m.mk_app(f, x.get()), m), gy(m.mk_app(g, y.get()), m);
    expr_ref neg(bv.mk_bv_mul(bv.mk_numeral(rational(255), 8), fx), m);
    expr_ref_vector input(m);
    input.push_back(m.mk_eq(fx, gy));
    input.push_back(m.mk_app(p, neg.get()));
    input.push_back(m.mk_app(p, gy.get()));
    params_ref params;
    params.set_bool("arena_solve_eqs_cost", false);
    arena::solve_eqs_arena engine(m, params);
    for (expr* e : input) engine.assert_expr(e);
    engine.reduce();
    ENSURE(engine.stats().substitutions > 0 && engine.num_definitions() == 0);
    base_dependent_expr_state state(m);
    for (expr* e : input) state.add(dependent_expr(m, e, nullptr, nullptr));
    solve_eqs_arena_simplifier simplify(m, params, state);
    simplify.reduce();
    ENSURE(state.qtail() == input.size());
    for (unsigned i = 0; i < input.size(); ++i) ENSURE(state[i].fml() == input.get(i));
}
static void arena_equation_max_occs() {
    // solve_eqs.max_occs bounds optional eliminations of constants by their DAG occurrences,
    // as in legacy solve-eqs: a word used by many atoms is not replaced by its definition.
    ast_manager m;
    reg_decl_plugins(m);
    bv_util bv(m);
    sort_ref byte(bv.mk_sort(8), m), word(bv.mk_sort(16), m);
    func_decl_ref p(m.mk_func_decl(symbol("max-occs-p"), word, m.mk_bool_sort()), m);
    func_decl_ref q(m.mk_func_decl(symbol("max-occs-q"), word, m.mk_bool_sort()), m);
    func_decl_ref r(m.mk_func_decl(symbol("max-occs-r"), word, m.mk_bool_sort()), m);
    expr_ref x(m.mk_const("max-occs-x", word), m);
    expr_ref a(m.mk_const("max-occs-a", byte), m), b(m.mk_const("max-occs-b", byte), m);
    expr_ref def(m.mk_eq(x, bv.mk_concat(a, b)), m);
    for (unsigned limit : {UINT_MAX, 2u, 4u}) {
        params_ref params;
        if (limit != UINT_MAX) params.set_uint("solve_eqs.max_occs", limit);
        arena::solve_eqs_arena solver(m, params);
        solver.assert_expr(def);
        solver.assert_expr(m.mk_app(p, x.get()));
        solver.assert_expr(m.mk_app(q, x.get()));
        solver.assert_expr(m.mk_app(r, x.get()));
        solver.reduce();
        ENSURE((solver.stats().substitutions > 0) == (limit != 2));
        ENSURE(solver.arena().check_invariant());
    }
}
static void arena_equation_shared_use_scans() {
    // Assertions sharing a deep DAG: use counts come from one walk of the shared DAG,
    // not one walk per assertion.
    ast_manager m;
    reg_decl_plugins(m);
    bv_util bv(m);
    sort_ref bv_sort(bv.mk_sort(8), m);
    func_decl_ref f(m.mk_func_decl(symbol("shared-scan-f"), bv_sort, bv_sort, bv_sort), m);
    func_decl_ref p(m.mk_func_decl(symbol("shared-scan-p"), bv_sort, m.mk_bool_sort()), m);
    params_ref params;
    params.set_bool("arena_solve_eqs_cost", false);
    arena::solve_eqs_arena solver(m, params);
    unsigned const depth = 512, count = 64;
    expr_ref chain(m.mk_const("shared-scan-y", bv_sort), m);
    for (unsigned i = 0; i < depth; ++i)
        chain = m.mk_app(f, chain.get(), m.mk_const(symbol(("shared-scan-z" + std::to_string(i % 7)).c_str()), bv_sort));
    for (unsigned i = 0; i < count; ++i) {
        expr_ref x(m.mk_fresh_const("shared-scan-x", bv_sort), m);
        expr_ref rhs(m.mk_app(f, chain.get(), bv.mk_numeral(rational(i), 8)), m);
        solver.assert_expr(m.mk_eq(x, rhs));
        solver.assert_expr(m.mk_app(p, x.get()));
    }
    solver.reduce();
    ENSURE(solver.stats().substitutions > 0);
    auto visits = solver.stats().atom_use_visits;
    std::cout << "arena shared use visits: " << visits << " phases: " << solver.stats().phases << "\n";
    // One walk visits about 2 * (depth + 4 * count) nodes and edges; a walk per assertion
    // visits the chain for each of the 2 * count assertions.
    ENSURE(visits <= 4 * (depth + 4 * count) * (solver.stats().phases + 1));
    // The free-variable check also walks the shared chain once per phase, not once per
    // assertion.
    auto ground = solver.stats().ground_visits;
    std::cout << "arena ground visits: " << ground << "\n";
    ENSURE(ground > 0 && ground <= 4 * (depth + 4 * count) * (solver.stats().phases + 1));
    ENSURE(solver.arena().check_invariant());
}

static void arena_equation_wide_use_scans() {
    // Many assertions sharing a DAG whose per-node assertion bitsets exceed one block: the
    // counts are taken in assertion chunks, not by a walk of the DAG per assertion.
    ast_manager m;
    reg_decl_plugins(m);
    bv_util bv(m);
    sort_ref bv_sort(bv.mk_sort(16), m);
    func_decl_ref f(m.mk_func_decl(symbol("wide-scan-f"), bv_sort, bv_sort, bv_sort), m);
    func_decl_ref p(m.mk_func_decl(symbol("wide-scan-p"), bv_sort, m.mk_bool_sort()), m);
    params_ref params;
    params.set_bool("arena_solve_eqs_cost", false);
    arena::solve_eqs_arena solver(m, params);
    unsigned const leaves = 1u << 15, count = 2048;
    expr_ref_vector level(m);
    for (unsigned i = 0; i < leaves; ++i)
        level.push_back(m.mk_const(symbol(("wide-scan-z" + std::to_string(i)).c_str()), bv_sort));
    while (level.size() > 1) {
        expr_ref_vector next(m);
        for (unsigned i = 0; i + 1 < level.size(); i += 2) next.push_back(m.mk_app(f, level.get(i), level.get(i + 1)));
        level.swap(next);
    }
    expr_ref root(level.get(0), m);
    for (unsigned i = 0; i < count; ++i) {
        expr_ref x(m.mk_fresh_const("wide-scan-x", bv_sort), m);
        solver.assert_expr(m.mk_eq(x, m.mk_app(f, root.get(), bv.mk_numeral(rational(i), 16))));
        solver.assert_expr(m.mk_app(p, x.get()));
    }
    solver.reduce();
    ENSURE(solver.stats().substitutions == count);
    auto visits = solver.stats().atom_use_visits;
    std::cout << "arena wide use visits: " << visits << " phases: " << solver.stats().phases << "\n";
    // Two chunks of 2 * leaves + 4 * count nodes and edges; a walk per assertion visits
    // 2 * count times 2 * leaves.
    ENSURE(visits <= 8 * (2 * leaves + 4 * count) * (solver.stats().phases + 1));
    ENSURE(solver.arena().check_invariant());
}

static void arena_equation_inconsistent_stops() {
    // Once normalization makes an assertion false, no equation phases run.
    ast_manager m;
    reg_decl_plugins(m);
    bv_util bv(m);
    sort_ref bv_sort(bv.mk_sort(8), m);
    func_decl_ref p(m.mk_func_decl(symbol("stop-p"), bv_sort, m.mk_bool_sort()), m);
    expr_ref x(m.mk_const("stop-x", bv_sort), m), y(m.mk_const("stop-y", bv_sort), m);
    arena::solve_eqs_arena solver(m);
    solver.assert_expr(m.mk_eq(x, bv.mk_bv_add(y, bv.mk_numeral(rational(1), 8))));
    solver.assert_expr(m.mk_app(p, x.get()));
    solver.assert_expr(m.mk_not(m.mk_eq(y, y)));
    solver.reduce();
    ENSURE(solver.stats().phases == 0);
    ENSURE(solver.stats().substitutions == 0);
    bool found = false;
    for (unsigned i = 0; i < solver.num_assertions(); ++i) found |= m.is_false(solver.read(i).fml());
    ENSURE(found);
}

static void arena_linear_equations() {
    // ARENA2_PLAN.md 15.4: a variable on both sides of a linear equation is solved through
    // the equation's linear form; path candidates fail the occurs check there.
    for (bool proofs : {false, true}) {
        ast_manager m(ast_config{proofs ? PGM_ENABLED : PGM_DISABLED});
        reg_decl_plugins(m);
        arith_util arith(m);
        bv_util bv(m);
        sort_ref int_sort(arith.mk_int(), m), bv_sort(bv.mk_sort(8), m);
        func_decl_ref pi(m.mk_func_decl(symbol("linear-pi"), int_sort, m.mk_bool_sort()), m);
        func_decl_ref pb(m.mk_func_decl(symbol("linear-pb"), bv_sort, m.mk_bool_sort()), m);
        func_decl_ref f(m.mk_func_decl(symbol("linear-f"), int_sort, int_sort), m);
        expr_ref x(m.mk_const("linear-x", int_sort), m), y(m.mk_const("linear-y", int_sort), m);
        expr_ref b(m.mk_const("linear-b", bv_sort), m), c(m.mk_const("linear-c", bv_sort), m);
        auto check_fact = [&](dependent_expr const& d) {
            if (!proofs) return;
            ENSURE(d.pr() && m.get_fact(d.pr()) == d.fml());
            proof_checker checker(m);
            expr_ref_vector side(m);
            ENSURE(checker.check(d.pr(), side));
        };
        // Returns whether `variable` was eliminated from the use `p(variable)`.
        auto solved = [&](expr* equation, expr* use, expr* variable, bool linear) {
            params_ref params;
            params.set_bool("arena_solve_eqs_linear", linear);
            arena::solve_eqs_arena s(m, params);
            for (expr* e : {equation, use})
                s.assert_expr(e, proofs ? m.mk_asserted(e) : nullptr, nullptr);
            s.reduce();
            ENSURE(s.arena().check_invariant());
            bool eliminated = true;
            for (unsigned i = 0; i < s.num_assertions(); ++i) {
                auto const& d = s.read(i);
                check_fact(d);
                if (is_app_of(d.fml(), to_app(use)->get_decl()) && occurs(variable, d.fml())) eliminated = false;
            }
            std::cout << "linear " << linear << " proofs " << proofs << ": " << mk_pp(equation, m)
                      << " eliminated " << eliminated << "\n";
            return eliminated;
        };
        auto two = [&](expr* e) { return arith.mk_mul(arith.mk_int(2), e); };
        // x + 1 + 2 = 2x gives x = 3.
        expr_ref int_eq(m.mk_eq(arith.mk_add(x, arith.mk_int(1), arith.mk_int(2)), two(x)), m);
        expr_ref use_x(m.mk_app(pi, x.get()), m);
        ENSURE(solved(int_eq, use_x, x, true));
        // An odd merged coefficient across both sides: 4b + c = b + 5 gives b = 3^-1 (5 - c).
        expr_ref bv_eq(m.mk_eq(bv.mk_bv_add(bv.mk_bv_mul(bv.mk_numeral(rational(4), 8), b), c),
                               bv.mk_bv_add(b, bv.mk_numeral(rational(5), 8))), m);
        expr_ref use_b(m.mk_app(pb, b.get()), m);
        ENSURE(solved(bv_eq, use_b, b, true));
        // An even merged coefficient is not invertible: 3b + c = b + 5 keeps b.
        expr_ref even_eq(m.mk_eq(bv.mk_bv_add(bv.mk_bv_mul(bv.mk_numeral(rational(3), 8), b), c),
                                 bv.mk_bv_add(b, bv.mk_numeral(rational(5), 8))), m);
        ENSURE(!solved(even_eq, use_b, b, true));
        // Integers: 3x + y + f(y) = x + 1 has x coefficient 2, which does not divide 1.
        expr_ref fy(m.mk_app(f, y.get()), m);
        expr_ref nonunit(m.mk_eq(arith.mk_add(arith.mk_mul(arith.mk_int(3), x), y, fy), arith.mk_add(x, arith.mk_int(1))), m);
        ENSURE(!solved(nonunit, use_x, x, true));
        // Occurs check: x + f(x) = 2x + 1 has the atom f(x), which contains x.
        expr_ref fx(m.mk_app(f, x.get()), m);
        expr_ref cyclic(m.mk_eq(arith.mk_add(x, fx), arith.mk_add(two(x), arith.mk_int(1))), m);
        ENSURE(!solved(cyclic, use_x, x, true));
        solved(int_eq, use_x, x, false);
        solved(bv_eq, use_b, b, false);
        // The pipeline normalizes these equations before extraction, so the extractor is also
        // checked on the unnormalized nodes: offered variables, solved forms and leaves.
        rewrite_arena a(m);
        rewrite_arena_bridge bridge(a);
        arena::rewrite_builder builder(a);
        auto offered = [&](expr* equation, expr* variable) {
            vector<arena::solve_eqs_plugin::candidate> out;
            arena::linear_candidates(builder, bridge.import_expr(equation), out);
            for (auto const& c : out)
                if (bridge.export_expr(c.variable).get() == variable) return true;
            return false;
        };
        auto valid_solution = [&](expr* equation, expr* variable, char const* expected) {
            auto n = bridge.import_expr(equation);
            expr_ref term = bridge.export_expr(arena::linear_solve(builder, n, bridge.import_expr(variable)));
            std::cout << "linear solution " << mk_pp(variable, m) << " = " << mk_pp(term, m) << "\n";
            ENSURE(term != variable && !occurs(variable, term));
            std::ostringstream text;
            text << mk_pp(term, m);
            ENSURE(text.str() == expected);
            expr_safe_replace replace(m);
            replace.insert(variable, term);
            expr_ref instance(m);
            replace(equation, instance);
            th_rewriter simplify(m);
            simplify(instance);
            ENSURE(m.is_true(instance));
        };
        ENSURE(offered(int_eq, x));
        valid_solution(int_eq, x, "3");
        ENSURE(offered(bv_eq, b));
        valid_solution(bv_eq, b, "(bvadd (bvmul #x55 linear-c) #x57)");
        ENSURE(!offered(even_eq, b));
        ENSURE(!offered(nonunit, x));
        // The cyclic equation offers x, but its leaves contain f(x), so the occurs check rejects it.
        ENSURE(offered(cyclic, x));
        vector<arena::node_id> leaves;
        arena::linear_leaves(builder, bridge.import_expr(cyclic), bridge.import_expr(x), leaves);
        bool cycle = false;
        for (auto leaf : leaves) cycle |= occurs(x.get(), bridge.export_expr(leaf).get());
        ENSURE(cycle);
        // Reals divide by any nonzero coefficient: 3r + s = r + 1 gives r = -1/2 s + 1/2.
        expr_ref r(m.mk_const("linear-r", arith.mk_real()), m), s(m.mk_const("linear-s", arith.mk_real()), m);
        expr_ref real_eq(m.mk_eq(arith.mk_add(arith.mk_mul(arith.mk_real(3), r), s), arith.mk_add(r, arith.mk_real(1))), m);
        ENSURE(offered(real_eq, r));
        valid_solution(real_eq, r, "(+ (* (- (/ 1.0 2.0)) linear-s) (/ 1.0 2.0))");
    }
}

static void arena_assertion_read_premises() {
    // Without proofs and dependencies the justification of a rewritten assertion is empty,
    // so reading it does not extract the assertions its rewrites relied on.
    ast_manager m;
    reg_decl_plugins(m);
    bv_util bv(m);
    sort_ref bv_sort(bv.mk_sort(8), m);
    func_decl_ref p(m.mk_func_decl(symbol("read-premise-p"), bv_sort, m.mk_bool_sort()), m);
    expr_ref d(m.mk_fresh_const("read-premise-d", m.mk_bool_sort()), m);
    expr_dependency_ref dep(m.mk_leaf(d), m);
    for (bool justified : {false, true}) {
        arena::solve_eqs_arena solver(m);
        for (unsigned i = 0; i < 16; ++i) {
            expr_ref x(m.mk_fresh_const("read-premise-x", bv_sort), m), y(m.mk_fresh_const("read-premise-y", bv_sort), m);
            expr_ref sum(bv.mk_bv_add(y, bv.mk_numeral(rational(i + 1), 8)), m);
            expr_ref eq(m.mk_eq(x, sum), m), use(m.mk_app(p, x.get()), m);
            solver.assert_expr(eq, nullptr, justified ? dep.get() : nullptr);
            solver.assert_expr(use);
        }
        solver.reduce();
        ENSURE(solver.stats().substitutions > 0);
        unsigned dependent = 0;
        for (unsigned i = 0; i < solver.num_assertions(); ++i)
            if (solver.read(i).dep()) ++dependent;
        unsigned queries = solver.assertions().num_premise_queries();
        std::cout << "arena premise queries: " << queries << " justified: " << justified << "\n";
        ENSURE(justified ? dependent > 0 && queries > 0 : dependent == 0 && queries == 0);
        ENSURE(solver.arena().check_invariant());
    }
}

static void arena_equation_assertion_scans() {
    using equations = arena::solve_eqs_arena;
    for (auto mode : {PGM_DISABLED, PGM_ENABLED}) {
        ast_manager m(ast_config{mode});
        reg_decl_plugins(m);
        bv_util bv(m);
        sort_ref bv_sort(bv.mk_sort(8), m);
        func_decl_ref function(m.mk_func_decl(symbol("scan-f"), bv_sort, bv_sort), m);
        sort* domain[] = {bv_sort, bv_sort, bv_sort, bv_sort};
        func_decl_ref predicate(m.mk_func_decl(symbol("scan-p"), 4, domain, m.mk_bool_sort()), m);
        params_ref params;
        params.set_bool("arena_solve_eqs_cost", false);
        equations solver(m, params), expected(m, params);
        unsigned_vector predicate_slots, unused_slots;
        expr_ref_vector outputs(m), unused_definitions(m);
        unsigned const count = 32;
        solver.push();
        for (unsigned i = 0; i < count; ++i) {
            expr_ref x(m.mk_fresh_const("scan-x", bv_sort), m), unused(m.mk_fresh_const("scan-unused", bv_sort), m);
            expr_ref value(bv.mk_numeral(rational(i + 1), 8), m);
            expr_ref definition(m.mk_eq(x, value), m), unused_definition(m.mk_eq(unused, value), m);
            expr_ref fx(m.mk_app(function, x.get()), m), fv(m.mk_app(function, value.get()), m);
            expr* args[] = {fx, fx, x, x};
            expr_ref use(m.mk_app(predicate.get(), 4, args), m);
            expr* result_args[] = {fv, fv, value, value};
            expr_ref result(m.mk_app(predicate.get(), 4, result_args), m);
            expr* context_args[] = {unused, unused, unused, unused};
            expr_ref context(m.mk_app(predicate.get(), 4, context_args), m);
            solver.assert_expr(definition);
            predicate_slots.push_back(solver.num_assertions());
            solver.assert_expr(use);
            unused_slots.push_back(solver.num_assertions());
            solver.assert_expr(unused_definition);
            solver.assert_context(context);
            expected.assert_expr(result);
            expected.assert_expr(unused_definition);
            expected.assert_context(context);
            outputs.push_back(result);
            unused_definitions.push_back(unused_definition);
        }
        solver.reduce();
        ENSURE(solver.stats().substitutions == count);
        for (unsigned i = 0; i < count; ++i) {
            ENSURE(solver.read(predicate_slots[i]).fml() == outputs[i]);
            ENSURE(solver.read(unused_slots[i]).fml() == unused_definitions[i]);
        }
        ENSURE(solver.measure(true) == expected.measure(false));
        ENSURE(solver.measure(false).nodes > solver.measure(true).nodes);
        std::cout << "arena atom-use visits: " << solver.stats().atom_use_visits << "\n";
        ENSURE(solver.stats().atom_use_visits <= 32 * count);
        solver.pop();
        ENSURE(solver.num_assertions() == 0 && solver.arena().check_invariant());
        expr_ref fresh(m.mk_fresh_const("scan-retry", bv_sort), m), zero(bv.mk_numeral(rational(0), 8), m);
        expr_ref definition(m.mk_eq(fresh, zero), m);
        solver.assert_expr(definition);
        solver.reduce();
        ENSURE(solver.stats().substitutions == 0 && solver.read(0).fml() == definition);
    }
}

// Proposes x := y for r(x, y) but solves to x itself, an invalid solved form.
class invalid_solved_form_plugin : public arena::solve_eqs_plugin {
    func_decl* m_relation;
    unsigned& m_calls;
public:
    invalid_solved_form_plugin(func_decl* relation, unsigned& calls): m_relation(relation), m_calls(calls) {}
    void get_candidates(arena::rewrite_builder& b, arena::node_id n, vector<candidate>& out) override {
        if (b.a.get_kind(n) != AST_APP || b.a.get_decl(n) != m_relation) return;
        candidate c;
        c.variable = b.a.arg(n, 0);
        c.term = b.a.arg(n, 1);
        out.push_back(c);
    }
    arena::node_id solve(arena::rewrite_builder&, arena::node_id, candidate const& c, symbol& rule) override {
        ++m_calls;
        rule = symbol::null;
        return c.variable;
    }
};

static void arena_equation_planning() {
    using equations = arena::solve_eqs_arena;
    using policy = equations::policy;
    for (auto mode : {PGM_DISABLED, PGM_ENABLED}) {
        ast_manager m(ast_config{mode});
        reg_decl_plugins(m);
        bv_util bv(m);
        sort_ref sort(bv.mk_sort(4), m);
        expr_ref x(m.mk_const("plan-x", sort), m), y(m.mk_const("plan-y", sort), m), z(m.mk_const("plan-z", sort), m);
        expr_ref one(bv.mk_numeral(rational(1), 4), m), three(bv.mk_numeral(rational(3), 4), m);
        expr_ref four(bv.mk_numeral(rational(4), 4), m), zero(bv.mk_numeral(rational(0), 4), m);
        func_decl_ref predicate(m.mk_func_decl(symbol("plan-p"), sort, m.mk_bool_sort()), m);
        func_decl_ref function(m.mk_func_decl(symbol("plan-f"), sort, sort), m);
        expr_ref px(m.mk_app(predicate, x.get()), m), py(m.mk_app(predicate, y.get()), m);
        expr_ref product(bv.mk_bv_mul(three, x), m), sum(bv.mk_bv_add(product, y), m);
        expr_ref equation(m.mk_eq(sum, z), m);
        params_ref params;
        params.set_bool("arena_solve_eqs_drop_defs", true);
        auto check_fact = [&](dependent_expr const& d) {
            if (!m.proofs_enabled()) { ENSURE(!d.pr()); return; }
            ENSURE(d.pr() && m.get_fact(d.pr()) == d.fml());
            proof_checker checker(m);
            expr_ref_vector side(m);
            ENSURE(checker.check(d.pr(), side));
            for (expr* e : side) valid(m, e);
        };
        auto check_models = [&](equations& s, expr_ref_vector const& input) {
            solver_ref original = mk_smt_solver(m, params_ref(), symbol::null);
            solver_ref reduced = mk_smt_solver(m, params_ref(), symbol::null);
            for (expr* e : input) original->assert_expr(e);
            for (unsigned i = 0; i < s.num_assertions(); ++i) {
                check_fact(s.read(i));
                reduced->assert_expr(s.read(i).fml());
            }
            vector<dependent_expr> definitions;
            s.get_definitions(definitions);
            generic_model_converter converter(m, "arena-test");
            for (auto const& d : definitions) {
                expr *variable, *term;
                ENSURE(m.is_eq(d.fml(), variable, term) && is_uninterp_const(variable));
                check_fact(d);
                converter.add(variable, term);
            }
            scoped_rlimit budget(m.limit(), 2000000);
            auto result = original->check_sat(0, nullptr);
            ENSURE(result != l_undef && reduced->check_sat(0, nullptr) == result);
            if (result == l_true) {
                model_ref model;
                reduced->get_model(model);
                converter(model);
                model->reset_eval_cache();
                for (expr* e : input) {
                    expr_ref value(m);
                    ENSURE(model->eval_expr(e, value, true) && m.is_true(value));
                }
            }
            ENSURE(s.arena().check_invariant());
        };
        auto add = [&](equations& s, expr_ref_vector const& input) { for (expr* e : input) s.assert_expr(e); };
        expr_ref_vector input(m);
        input.push_back(equation); input.push_back(px); input.push_back(py);

        equations cheap(m, params);
        cheap.set_policy(z, policy::keep);
        add(cheap, input);
        cheap.reduce();
        ENSURE(cheap.stats().trials >= 2 && cheap.num_definitions() == 1);
        vector<dependent_expr> definitions;
        cheap.get_definitions(definitions);
        ENSURE(to_app(definitions[0].fml())->get_arg(0) == y);
        check_models(cheap, input);

        // A permanent solver (the arena-pipeline simplifier discards it) solves the same way,
        // and its full renormalizations and substitutions keep no undo journal behind.
        equations permanent(m, params);
        permanent.set_permanent(true);
        permanent.set_policy(z, policy::keep);
        add(permanent, input);
        ENSURE(permanent.arena().num_undo_records() == 0);
        permanent.reduce();
        ENSURE(permanent.num_definitions() == 1 && permanent.read(0).fml() == cheap.read(0).fml());
        ENSURE(permanent.arena().num_undo_records() < cheap.arena().num_undo_records());
        check_models(permanent, input);

        equations custom(m, params);
        custom.set_policy(z, policy::keep);
        custom.set_cost([&](equations const& s) {
            auto cost = s.measure(true);
            for (auto n : s.arena().query_nodes())
                if (s.arena().get_kind(n) == AST_APP && s.arena().get_decl(n) == to_app(x)->get_decl())
                    cost.gates += 1000;
            return cost;
        });
        add(custom, input);
        custom.reduce();
        definitions.reset(); custom.get_definitions(definitions);
        ENSURE(definitions.size() == 1 && to_app(definitions[0].fml())->get_arg(0) == x);
        check_models(custom, input);

        equations rejected(m, params);
        rejected.set_policy(z, policy::keep);
        rejected.set_cost([](equations const&) { return equations::cost{}; });
        arena_rewriter pre_normalize(m, params);
        expr_ref normalized(equation, m);
        pre_normalize(normalized);
        rejected.assert_expr(normalized); rejected.assert_expr(px); rejected.assert_expr(py);
        auto nodes = rejected.arena().num_nodes();
        auto versions = rejected.arena().num_proof_records();
        unsigned initial = rejected.assertions().current(0);
        rewrite_arena::statistics statistics;
        const_cast<rewrite_arena&>(rejected.arena()).set_statistics(&statistics);
        rejected.reduce();
        ENSURE(rejected.stats().cost_rejected >= 2 && rejected.num_definitions() == 0);
        ENSURE(rejected.arena().num_nodes() == nodes && rejected.arena().num_proof_records() == versions);
        ENSURE(rejected.assertions().current(0) == initial && statistics.materializations == 0);
        check_models(rejected, input);

        equations materialized(m, params);
        materialized.set_policy(z, policy::keep);
        materialized.set_cost([&](equations const& s) {
            for (unsigned i = 0; i < s.num_assertions(); ++i) materialized.read(i);
            return equations::cost{};
        });
        expr_dependency_ref dependency(m.mk_leaf(px), m);
        materialized.assert_expr(normalized, nullptr, dependency);
        for (unsigned i = 1; i < 64; ++i)
            materialized.assert_expr(i % 2 ? px.get() : py.get(), nullptr, dependency);
        for (unsigned i = 0; i < materialized.num_assertions(); ++i) materialized.read(i);
        unsigned normalized_refs = normalized->get_ref_count(), px_refs = px->get_ref_count(), py_refs = py->get_ref_count();
        for (unsigned attempt = 0; attempt < 32; ++attempt) {
            unsigned log = materialized.assertions().log_size();
            materialized.reduce();
            // The first reduction may fill bounded per-solver caches (released with the solver);
            // repeated reductions must not accumulate further references.
            if (attempt == 0) normalized_refs = normalized->get_ref_count(), px_refs = px->get_ref_count(), py_refs = py->get_ref_count();
            ENSURE(materialized.assertions().log_size() > log && materialized.num_definitions() == 0);
            ENSURE(normalized->get_ref_count() == normalized_refs && px->get_ref_count() == px_refs && py->get_ref_count() == py_refs);
            ENSURE(materialized.arena().check_invariant());
        }
        check_models(materialized, input);

        equations interrupted(m, params);
        interrupted.set_policy(z, policy::keep);
        interrupted.assert_expr(normalized); interrupted.assert_expr(px); interrupted.assert_expr(py);
        unsigned log = interrupted.assertions().log_size();
        interrupted.set_cost([&](equations const& s) {
            if (s.assertions().log_size() > log) throw rewriter_exception(Z3_CANCELED_MSG);
            return s.measure(true);
        });
        bool canceled = false;
        try { interrupted.reduce(); } catch (rewriter_exception const&) { canceled = true; }
        ENSURE(canceled && interrupted.num_definitions() == 0 && interrupted.read(0).fml() == normalized);
        ENSURE(interrupted.arena().num_nodes() == nodes && interrupted.arena().check_invariant());
        interrupted.set_cost({});
        interrupted.reduce();
        check_models(interrupted, input);

        params_ref no_trials(params);
        no_trials.set_uint("arena_solve_eqs_max_trials", 0);
        equations bounded(m, no_trials);
        bounded.set_policy(z, policy::keep);
        add(bounded, input); bounded.reduce();
        ENSURE(bounded.stats().trials == 0 && bounded.num_definitions() == 0);
        check_models(bounded, input);

        // A run of rejected trials ends the costed search; without the limit, the same
        // query costs at least two trials (see rejected above).
        params_ref one_rejection(params);
        one_rejection.set_uint("arena_solve_eqs_max_rejections", 1);
        equations budget(m, one_rejection);
        budget.set_policy(z, policy::keep);
        budget.set_cost([](equations const&) { return equations::cost{}; });
        budget.assert_expr(normalized); budget.assert_expr(px); budget.assert_expr(py);
        budget.reduce();
        ENSURE(budget.stats().trials == 1 && budget.stats().cost_rejected == 1 && budget.num_definitions() == 0);
        check_models(budget, input);

        params_ref projection(params);
        projection.set_bool("arena_solve_eqs_keep_others", true);
        projection.set_uint("arena_solve_eqs_max_trials", 0);
        equations required(m, projection);
        required.set_policy(x, policy::must);
        add(required, input);
        required.reduce();
        ENSURE(required.num_definitions() == 1 && required.stats().trials == 0);
        definitions.reset(); required.get_definitions(definitions);
        ENSURE(to_app(definitions[0].fml())->get_arg(0) == x);
        check_models(required, input);

        equations impossible(m, projection);
        impossible.set_policy(x, policy::must);
        impossible.set_policy(y, policy::may);
        expr_ref even(bv.mk_bv_mul(four, x), m), unsupported(m.mk_eq(even, z), m);
        expr_ref other_definition(m.mk_eq(y, one), m);
        impossible.assert_expr(unsupported); impossible.assert_expr(px); impossible.assert_expr(other_definition);
        bool failed = false;
        try { impossible.reduce(); } catch (default_exception const&) { failed = true; }
        ENSURE(failed && impossible.num_definitions() == 0 && impossible.read(0).fml() == unsupported);
        ENSURE(impossible.read(1).fml() == px && impossible.read(2).fml() == other_definition);
        ENSURE(impossible.arena().check_invariant());

        equations scoped(m, projection);
        scoped.assert_expr(equation); scoped.assert_expr(px);
        scoped.set_policy(x, policy::keep);
        scoped.push(); scoped.set_policy(x, policy::must);
        scoped.reduce();
        ENSURE(scoped.num_definitions() == 1);
        scoped.pop();
        ENSURE(scoped.num_definitions() == 0 && scoped.read(0).fml() == equation);
        scoped.reduce();
        ENSURE(scoped.num_definitions() == 0 && scoped.read(1).fml() == px);

        expr_ref fy(m.mk_app(function, y.get()), m), fz(m.mk_app(function, z.get()), m), fx(m.mk_app(function, x.get()), m);
        input.reset();
        input.push_back(m.mk_eq(x, fy)); input.push_back(m.mk_eq(y, fz)); input.push_back(m.mk_eq(z, fx)); input.push_back(px);
        equations cyclic(m, params);
        add(cyclic, input); cyclic.reduce();
        ENSURE(cyclic.stats().cycle_breaks > 0 && cyclic.stats().substitutions == 2 && cyclic.stats().phases == 1);
        check_models(cyclic, input);

        input.reset();
        input.push_back(m.mk_eq(x, fy)); input.push_back(m.mk_eq(y, fz)); input.push_back(px);
        equations batch(m, params);
        add(batch, input); batch.reduce();
        ENSURE(batch.stats().substitutions == 2 && batch.stats().phases == 1 && batch.num_definitions() == 2);
        check_models(batch, input);
        params_ref single_params(params);
        single_params.set_bool("arena_solve_eqs_batch", false);
        equations single(m, single_params);
        add(single, input); single.reduce();
        ENSURE(single.stats().phases == 2);
        check_models(single, input);

        {
            // Normalizing x + 0 retargets f(x + 0) to x without merging it into f(x): the atoms
            // over them are structurally equal copies. Both negated atoms define their atom
            // as false; the copy is merged into the planned atom instead of waiting a phase.
            expr_ref padded(bv.mk_bv_add(x, zero), m);
            expr_ref copy_atom(m.mk_eq(m.mk_app(function, padded.get()), one), m);
            expr_ref atom(m.mk_eq(fx, one), m);
            input.reset();
            input.push_back(m.mk_not(copy_atom)); input.push_back(m.mk_not(atom)); input.push_back(px);
            equations copies(m, params);
            add(copies, input); copies.reduce();
            ENSURE(copies.stats().merged_copies == 1 && copies.stats().phases == 1);
            check_models(copies, input);
        }

        {
            // A negated compound atom is kept as the definition atom = false. x = ite(atom, 1, 4)
            // is cyclic until then and is solved in a later phase as x = 4, which rewrites the
            // atom's argument f(x). The kept definition is exported over the current argument,
            // not the stale f(x) structure.
            expr_ref atom(m.mk_eq(fx, one), m);
            input.reset();
            input.push_back(m.mk_not(atom)); input.push_back(m.mk_eq(x, m.mk_ite(atom, one, four))); input.push_back(px);
            equations kept(m, params);
            add(kept, input); kept.reduce();
            expr_ref expected(m.mk_not(m.mk_eq(m.mk_app(function, four.get()), one)), m);
            bool found = false;
            for (unsigned i = 0; i < kept.num_assertions(); ++i) found |= kept.read(i).fml() == expected;
            ENSURE(found);
            check_models(kept, input);
        }

        {
            // As above, but the kept atom's argument becomes ground: the exported atom was rebuilt
            // as (= 0 1) over the folded argument instead of being normalized.
            expr_ref two(bv.mk_numeral(rational(2), 4), m);
            expr_ref atom(m.mk_eq(bv.mk_bv_and(x, two), one), m);
            input.reset();
            input.push_back(m.mk_not(atom)); input.push_back(m.mk_eq(x, m.mk_ite(atom, one, four))); input.push_back(px);
            equations kept(m, params);
            add(kept, input); kept.reduce();
            bool stale = false;
            for (unsigned i = 0; i < kept.num_assertions(); ++i) {
                ptr_vector<expr> todo;
                todo.push_back(kept.read(i).fml());
                while (!todo.empty()) {
                    expr* e = todo.back(); todo.pop_back();
                    expr *l = nullptr, *r = nullptr;
                    if (bv.is_bv_and(e) || (m.is_eq(e, l, r) && bv.is_numeral(l) && bv.is_numeral(r))) stale = true;
                    if (is_app(e)) for (expr* arg : *to_app(e)) todo.push_back(arg);
                }
            }
            ENSURE(!stale);
            check_models(kept, input);
        }

        {
            // In one batch, x := 4 substitutes into the compound atom (= x 4) before the atom is
            // defined as false: the stale (= 4 4) must not be kept as a definition.
            expr_ref two(bv.mk_numeral(rational(2), 4), m);
            input.reset();
            input.push_back(m.mk_eq(x, bv.mk_bv_mul(two, two))); input.push_back(m.mk_not(m.mk_eq(x, four)));
            equations batched(m, params);
            add(batched, input); batched.reduce();
            bool decided = false;
            for (unsigned i = 0; i < batched.num_assertions(); ++i) decided |= m.is_false(batched.read(i).fml());
            ENSURE(decided);
            check_models(batched, input);
        }

        {
            // (not (=> (= x 4) (not (p x)))) reaches the arena as one root and normalizes to a
            // negated disjunction; it is split so that x = 4 is solved into (p x).
            input.reset();
            input.push_back(m.mk_not(m.mk_implies(m.mk_eq(x, four), m.mk_not(px))));
            equations implied(m, params);
            add(implied, input); implied.reduce();
            ENSURE(implied.stats().substitutions == 1);
            check_models(implied, input);
        }

        expr_ref xy(bv.mk_bv_add(x, y), m), pxy(m.mk_app(predicate, xy.get()), m);
        input.reset();
        input.push_back(m.mk_eq(xy, zero)); input.push_back(pxy); input.push_back(m.mk_eq(x, one));
        equations closure(m, params);
        add(closure, input); closure.reduce();
        ENSURE(closure.num_definitions() == 0);
        check_models(closure, input);

        expr_ref flag(m.mk_const("plan-flag", m.mk_bool_sort()), m);
        expr_ref not_flag(m.mk_not(flag), m), equal_xy(m.mk_eq(x, y), m);
        expr_ref flag_or(m.mk_or(not_flag, equal_xy), m);
        input.reset();
        input.push_back(flag); input.push_back(flag_or); input.push_back(px); input.push_back(py);
        equations booleans(m, params);
        add(booleans, input); booleans.reduce();
        ENSURE(booleans.num_definitions() >= 1);
        check_models(booleans, input);

        for (unsigned i = 0; i < 12; ++i) {
            input.reset();
            expr_ref offset(bv.mk_numeral(rational(i), 4), m);
            expr_ref shifted(bv.mk_bv_add(y, offset), m), inverted(bv.mk_bv_sub(x, offset), m);
            input.push_back(m.mk_eq(x, shifted));
            input.push_back(m.mk_eq(y, inverted));
            input.push_back(m.mk_eq(x, shifted));
            input.push_back(m.mk_eq(product, z));
            if (i % 3 == 0) input.push_back(m.mk_eq(x, y));
            params_ref variant(params);
            variant.set_bool("arena_solve_eqs_batch", i % 2 == 0);
            variant.set_bool("arena_solve_eqs_drop_defs", i % 3 != 0);
            equations overlapping(m, variant);
            add(overlapping, input); overlapping.reduce();
            check_models(overlapping, input);
        }

        base_dependent_expr_state state(m);
        expr_ref definition(m.mk_eq(x, one), m), conflict(m.mk_not(definition), m);
        expr_ref d0(m.mk_const("plan-d0", m.mk_bool_sort()), m), d1(m.mk_const("plan-d1", m.mk_bool_sort()), m);
        state.add(dependent_expr(m, definition, m.mk_asserted(definition), m.mk_leaf(d0)));
        solve_eqs_arena_simplifier simplifier(m, params, state);
        simplifier.reduce();
        ENSURE(m.is_true(state[0].fml()));
        state.flatten_suffix(); state.advance_qhead();
        state.add(dependent_expr(m, conflict, m.mk_asserted(conflict), m.mk_leaf(d1)));
        expr_ref_vector assumptions(m);
        state.replay(state.qhead(), assumptions);
        simplifier.reduce();
        ENSURE(state.inconsistent());
        for (unsigned i = 0; i < state.qtail(); ++i) {
            check_fact(state[i]);
            if (m.is_false(state[i].fml())) {
                ptr_vector<expr> leaves;
                m.linearize(state[i].dep(), leaves);
                ENSURE(leaves.contains(d0) && leaves.contains(d1));
            }
        }

        base_dependent_expr_state frozen(m);
        frozen.add(dependent_expr(m, px, m.mk_asserted(px), nullptr));
        frozen.advance_qhead();
        frozen.add(dependent_expr(m, definition, m.mk_asserted(definition), nullptr));
        solve_eqs_arena_simplifier frozen_simplifier(m, params, frozen);
        frozen_simplifier.reduce();
        ENSURE(!m.is_true(frozen[1].fml()));
        check_fact(frozen[1]);

        // Stacked costed trials apply each optional equation once on top of the accepted plan;
        // replaying plan + choice from the phase start makes the trials quadratic.
        {
            unsigned const n = 12;
            expr_ref_vector chain(m);
            obj_hashtable<func_decl> penalized;
            for (unsigned i = 0; i < n; ++i) {
                expr_ref u(m.mk_const(symbol(("stack-u" + std::to_string(i)).c_str()), sort), m);
                expr_ref v(m.mk_const(symbol(("stack-v" + std::to_string(i)).c_str()), sort), m);
                penalized.insert(to_app(u)->get_decl());
                chain.push_back(m.mk_eq(u, bv.mk_bv_add(v, one)));
                chain.push_back(m.mk_app(predicate, u.get()));
                chain.push_back(m.mk_app(predicate, v.get()));
            }
            auto penalty = [&](equations const& s) {
                equations::cost c;
                for (auto k : s.arena().query_nodes())
                    if (s.arena().get_kind(k) == AST_APP && penalized.contains(s.arena().get_decl(k))) c.gates += 1000;
                return c;
            };
            params_ref replay_params(params);
            replay_params.set_bool("arena_solve_eqs_stack_trials", false);
            equations stacked(m, params), replayed(m, replay_params);
            for (auto* s : {&stacked, &replayed}) {
                s->set_cost(penalty);
                add(*s, chain);
                s->reduce();
                ENSURE(s->num_definitions() == n);
                check_models(*s, chain);
            }
            ENSURE(stacked.stats().trial_substitutions <= 2 * n);
            ENSURE(replayed.stats().trial_substitutions > 3 * stacked.stats().trial_substitutions);
        }

        // An invalid solved form from a plugin is declined, not a fatal error: the
        // equation stays and the remaining query is still simplified.
        {
            unsigned calls = 0;
            func_decl_ref relation(m.mk_func_decl(symbol("plan-r"), sort, sort, m.mk_bool_sort()), m);
            expr_ref_vector input(m);
            input.push_back(m.mk_app(relation, x.get(), y.get()));
            input.push_back(px);
            input.push_back(m.mk_eq(z, bv.mk_bv_add(y, one)));
            input.push_back(m.mk_app(predicate, z.get()));
            equations s(m, params);
            s.register_plugin(alloc(invalid_solved_form_plugin, relation, calls));
            add(s, input);
            s.reduce();
            ENSURE(calls > 0 && s.stats().declined == calls);
            ENSURE(s.num_definitions() == 1);
            check_models(s, input);
        }

        // One SCC pass orders a plan (no per-item leaf walks) and still finds its cycles.
        {
            unsigned const n = 8;
            expr_ref_vector chain(m), loop(m);
            vector<expr_ref> us;
            for (unsigned i = 0; i <= n; ++i)
                us.push_back(expr_ref(m.mk_const(symbol(("graph-u" + std::to_string(i)).c_str()), sort), m));
            for (unsigned i = 0; i < n; ++i) chain.push_back(m.mk_eq(us[i], bv.mk_bv_add(us[i + 1], one)));
            for (unsigned i = 0; i <= n; ++i) chain.push_back(m.mk_app(predicate, us[i].get()));
            expr_ref ga(m.mk_const("graph-a", sort), m), gb(m.mk_const("graph-b", sort), m);
            loop.push_back(m.mk_eq(ga, m.mk_app(function, gb.get())));
            loop.push_back(m.mk_eq(gb, m.mk_app(function, ga.get())));
            loop.push_back(m.mk_app(predicate, ga.get()));
            loop.push_back(m.mk_app(predicate, gb.get()));
            for (bool graph : {true, false}) {
                params_ref p(params);
                p.set_bool("arena_solve_eqs_phase_graph", graph);
                equations s(m, p);
                add(s, chain);
                s.reduce();
                ENSURE(s.num_definitions() == n);
                ENSURE(s.stats().order_calls > 0);
                ENSURE(graph == (s.stats().order_visits == 0) && graph == (s.stats().graph_visits > 0));
                check_models(s, chain);
                equations c(m, p);
                add(c, loop);
                c.reduce();
                ENSURE(c.stats().cycle_breaks > 0);
                check_models(c, loop);
                // Self-cyclic candidates are filtered exactly, also with signature pruning.
                expr_ref_vector self(m);
                self.push_back(m.mk_eq(ga, m.mk_app(function, ga.get())));
                self.push_back(m.mk_eq(gb, bv.mk_bv_add(m.mk_app(function, gb.get()), one)));
                self.push_back(m.mk_app(predicate, ga.get()));
                self.push_back(m.mk_app(predicate, gb.get()));
                equations e(m, p);
                add(e, self);
                e.reduce();
                ENSURE(e.stats().self_cyclic > 0 && e.arena().check_query_state());
                check_models(e, self);
            }
        }
    }
}

class query_enable_probe : public arena::rewriter_plugin {
    arena::rewrite_builder& b;
    bool reverse;
public:
    bool mismatch = false;
    mutable bool watch_budget = false;
    unsigned_vector applied;
    query_enable_probe(arena::rewrite_builder& b, bool reverse): b(b), reverse(reverse) {}
    family_id get_family_id() const override { return b.bv.get_family_id(); }
    std::pair<br_status, symbol> reduce(arena::node_id, arena::node_id&) override { return {BR_FAILED, symbol::null}; }
    void get_candidates(arena::node_id n, candidate_ids& ids) const override {
        if (!b.is_bv(n, OP_BAND) || b.a.num_args(n) != 2) return;
        auto x = b.a.arg(n, 0), y = b.a.arg(n, 1);
        if (b.is_bv(x, OP_BOR) && b.is_bv(y, OP_BOR) && b.a.num_args(x) == 2 && b.a.num_args(y) == 2 &&
            b.equal(b.a.arg(x, 0), b.a.arg(y, 0))) {
            ids.push_back(reverse ? 7 : 3); ids.push_back(reverse ? 3 : 7);
        }
        else if (b.is_bv(y, OP_BNOT) && b.equal(x, b.a.arg(y, 0))) {
            if (watch_budget) { watch_budget = false; throw arena::query_view::budget{}; }
            ids.push_back(1);
        }
    }
    bool apply_candidate(arena::node_id n, unsigned id, arena::node_id& target, symbol& rule) override {
        candidate_ids ids;
        get_candidates(n, ids);
        if (std::find(ids.begin(), ids.end(), id) == ids.end()) return false;
        applied.push_back(id);
        if (id == 1) {
            target = b.bv_number(rational(0), b.bv.get_bv_size(b.a.get_sort(n)));
            rule = symbol("arena.bv.bitwise");
        }
        else {
            auto x = b.a.arg(n, 0), y = b.a.arg(n, 1);
            auto rest = b.mk_bv(OP_BAND, {b.a.arg(x, 1), b.a.arg(y, 1)});
            target = b.mk_bv(OP_BOR, {b.a.arg(x, 0), rest});
            rule = symbol("arena.bv.lookahead.factor");
        }
        if (mismatch && applied.size() == 5) rule = symbol("arena.query.changed");
        return true;
    }
};

static void arena_query_chains() {
    using search = arena::query_lookahead;
    {
        ast_manager m;
        reg_decl_plugins(m);
        bv_util bv(m);
        expr_ref chain(m.mk_const("query-deep", bv.mk_sort(8)), m);
        for (unsigned i = 0; i < 10000; ++i) chain = bv.mk_extract(7, 0, chain);
        rewrite_arena a(m);
        arena::rewrite_builder b(a);
        arena::rewrite_arena_bridge bridge(a);
        a.add_root(bridge.import_expr(chain));
        ast_ref_vector pins(m);
        arena::query_view view(b, 20000, pins);
        ENSURE(view.sites.size() == 10001 && view.path(view.sites[0]).size() == 10000);
        ENSURE(a.check_query_state());
    }
    for (unsigned variant = 0; variant < 4; ++variant) {
        bool reverse = variant & 1, local = variant >> 1;
        ast_manager m(ast_config{PGM_ENABLED});
        reg_decl_plugins(m);
        bv_util bv(m);
        expr_ref x(m.mk_const("query-chain-x", bv.mk_sort(8)), m), y(m.mk_const("query-chain-y", bv.mk_sort(8)), m);
        expr_ref ny(bv.mk_bv_not(y), m), left(bv.mk_bv_or(x, y), m), right(bv.mk_bv_or(x, ny), m);
        expr_ref original(bv.mk_bv_and(left, right), m);
        params_ref params;
        params.set_bool("arena_query_lookahead", true);
        params.set_bool("arena_query_lookahead_local", local);
        rewrite_arena a(m);
        arena::rewrite_builder b(a, params);
        arena::rewrite_arena_bridge bridge(a);
        for (expr* root : {original.get(), left.get(), right.get()}) a.add_root(bridge.import_expr(root));
        auto count = a.num_nodes();
        uint64_t peak = 0;
        auto normalize = [&](std::function<void()> const& charge, rewrite_arena::checkpoint const*) {
            ast_ref_vector pins(m);
            arena::query_view view(b, 4096, pins);
            peak = std::max(peak, view.cost.gates);
            for (unsigned i = 0; i < a.num_root_slots(); ++i) {
                auto root = a.root(i);
                if (!b.is_bv(root, OP_BOR)) continue;
                for (unsigned j = 0; j < 2; ++j) {
                    rational value;
                    if (b.bv_numeral(a.arg(root, j), value) && value.is_zero()) {
                        auto target = a.arg(root, 1 - j);
                        charge(); a.replace(root, target, symbol("arena.bv.bitwise"));
                        break;
                    }
                }
            }
        };
        auto run = [&](query_enable_probe& plugin, params_ref const& p) {
            return search::run(b, p, [&](family_id family) -> arena::rewriter_plugin* {
                return family == plugin.get_family_id() ? &plugin : nullptr;
            }, normalize, [] {});
        };
        for (char const* budget : {"arena_query_lookahead_max_trials", "arena_query_lookahead_max_depth",
                                  "arena_lookahead_max_nodes", "arena_lookahead_max_steps"}) {
            params_ref limited(params); limited.set_uint(budget, 0);
            query_enable_probe plugin(b, reverse);
            ENSURE(run(plugin, limited).status == search::completion::trial_limit);
            ENSURE(bridge.export_expr(a.root(0)) == original && a.num_nodes() == count && a.check_query_state());
        }
        params_ref shallow(params); shallow.set_uint("arena_query_lookahead_max_depth", 1);
        query_enable_probe no_joint(b, reverse);
        ENSURE(run(no_joint, shallow).accepted == 0 && bridge.export_expr(a.root(0)) == original);
        params_ref capped(params); capped.set_uint("arena_query_lookahead_max_trials", 1);
        query_enable_probe no_budget(b, reverse);
        ENSURE(run(no_budget, capped).status == search::completion::trial_limit && a.num_nodes() == count);

        query_enable_probe lost_watch(b, reverse);
        lost_watch.watch_budget = true;
        a.push();
        search::result partial;
        bool replayed = true;
        try { partial = run(lost_watch, params); } catch (std::logic_error const&) { replayed = false; }
        ENSURE(replayed && partial.status == search::completion::trial_limit && partial.accepted == 1);
        ENSURE(partial.over_budget > 0 && bridge.export_expr(a.root(0)) == x && a.check_query_state());
        a.pop();
        ENSURE(bridge.export_expr(a.root(0)) == original && a.num_nodes() == count);

        query_enable_probe unstable(b, reverse);
        unstable.mismatch = true;
        if (local) {
            // Improving chains are committed where found: there is no replay to diverge.
            a.push();
            auto direct = run(unstable, params);
            ENSURE(direct.fallback == 0 && direct.accepted == 1 && direct.joint == 1);
            ENSURE(bridge.export_expr(a.root(0)) == x && a.check_query_state());
            a.pop();
            unstable.applied.reset();
        }
        else {
            auto declined = run(unstable, params);
            ENSURE(declined.fallback == 1 && declined.accepted == 0);
        }
        ENSURE(bridge.export_expr(a.root(0)) == original && a.num_nodes() == count && a.check_query_state());
        unstable.mismatch = false;
        a.push();
        auto result = run(unstable, params);
        ENSURE(result.status == search::completion::complete && result.accepted == 1 && result.joint == 1);
        ENSURE(result.actions == 2 && result.gates_before == 32 && result.gates_after == 24 && peak == 40);
        ENSURE(result.freed > 0 && result.watch_rebuilds > 1 && bridge.export_expr(a.root(0)) == x);
        ENSURE(unstable.applied[unstable.applied.size() - 2] == 3 && unstable.applied.back() == 1);
        expr_ref equality(m.mk_eq(original, x), m);
        valid(m, equality);
        a.pop();
        ENSURE(bridge.export_expr(a.root(0)) == original && a.num_nodes() == count && a.check_query_state());
        bool canceled = false;
        for (unsigned budget = 20; budget <= 2000 && !canceled; budget += 20) {
            query_enable_probe interrupted(b, reverse);
            bool failed = false;
            {
                scoped_rlimit limit(m.limit(), budget);
                try { run(interrupted, params); } catch (rewriter_exception const&) { failed = true; }
            }
            if (!failed) continue;
            ENSURE(bridge.export_expr(a.root(0)) == original && a.num_nodes() == count && a.check_query_state());
            canceled = !interrupted.applied.empty();
        }
        ENSURE(canceled);
        query_enable_probe retry(b, reverse);
        ENSURE(run(retry, params).joint == 1 && bridge.export_expr(a.root(0)) == x && a.check_query_state());
    }
}

static void arena_linear_forms() {
    using linear = arena::linear_bv;
    for (auto mode : {PGM_DISABLED, PGM_ENABLED}) {
        ast_manager m(ast_config{mode});
        reg_decl_plugins(m);
        bv_util bv(m);
        params_ref params;
        params.set_bool("arena_linear", true);
        params.set_bool("arena_solve_eqs_keep_others", true);
        params.set_bool("arena_check", true);
        // These cases pin the exact bit-blast guard; the default estimate is checked below.
        params.set_bool("arena_linear_exact_guard", true);
        auto exercise = [&](expr* source, linear::status expected, params_ref const& p,
                            bool frozen = false, bool fail_commit = false) {
            rewrite_arena a(m);
            rewrite_arena_bridge bridge(a);
            arena::rewrite_builder builder(a, p);
            rewrite_arena::statistics core;
            a.set_statistics(&core);
            auto n = bridge.import_expr(source);
            unsigned root = a.add_root(n);
            unsigned_vector context;
            if (frozen) context.push_back(a.proof_version(n));
            auto nodes = a.num_nodes();
            auto records = a.num_proof_records();
            auto imports = core.import_visits, materializations = core.materializations;
            unsigned steps = 0;
            a.push();
            linear::result result;
            bool failed = false;
            try {
                result = linear::run(builder, p, [&] {
                    if (fail_commit) throw rewriter_exception("linear commit test");
                    ++steps;
                }, context);
            }
            catch (rewriter_exception const&) { failed = true; }
            ENSURE(failed == fail_commit);
            ENSURE(core.import_visits == imports && core.materializations == materializations);
            if (!failed && result.completion != expected) {
                std::cerr << "linear status " << static_cast<unsigned>(result.completion)
                          << " expected " << static_cast<unsigned>(expected) << " gates "
                          << result.gates_before << "->" << result.gates_after << ": " << mk_pp(source, m) << "\n";
                ENSURE(result.completion == expected);
            }
            if (failed || result.completion != linear::status::accepted) {
                ENSURE(a.root(root) == n && a.num_nodes() == nodes && a.num_proof_records() == records);
                ENSURE(steps == 0);
            }
            else {
                ENSURE(steps == 1 && result.gates_after < result.gates_before);
                auto output = bridge.export_expr(a.root(root));
                expr_ref equality(m.mk_eq(source, output), m);
                valid(m, equality);
                if (m.proofs_enabled()) {
                    auto proof = a.extract_proof(n);
                    proof_checker checker(m);
                    expr_ref_vector side(m);
                    ENSURE(checker.check(proof, side));
                    for (expr* condition : side) valid(m, condition);
                }
            }
            ENSURE(a.check_query_state());
            a.pop();
            ENSURE(a.root(root) == n && a.num_nodes() == nodes && a.check_query_state());
            if (failed) ENSURE(linear::run(builder, p, [] {}).completion == linear::status::accepted);
            return result;
        };
        for (unsigned width : {2u, 4u, 8u, 72u}) {
            auto* s = bv.mk_sort(width);
            expr_ref x(m.mk_const("linear-x", s), m), y(m.mk_const("linear-y", s), m);
            expr_ref z(m.mk_const("linear-z", s), m), w(m.mk_const("linear-w", s), m);
            expr_ref xy(bv.mk_bv_add(x, y), m), yz(bv.mk_bv_add(y, z), m);
            expr_ref equality(m.mk_eq(xy, yz), m);
            auto balanced = exercise(equality, linear::status::accepted, params);
            ENSURE(balanced.equalities == 1);
            if (width == 8) {
                exercise(equality, linear::status::rejected, params, true);
                exercise(equality, linear::status::accepted, params, false, true);
                params_ref capped(params);
                capped.set_uint("arena_linear_max_form_entries", 1);
                exercise(equality, linear::status::over_cap, capped);
                params_ref bit_cap(params), node_cap(params);
                bit_cap.set_uint("arena_linear_size_guard_max_bits", 1);
                exercise(equality, linear::status::over_cap, bit_cap);
                node_cap.set_uint("arena_linear_max_query_nodes", 1);
                exercise(equality, linear::status::over_cap, node_cap);
                expr_ref zw(bv.mk_bv_add(z, w), m), difference(bv.mk_bv_sub(xy, zw), m);
                // Equal gate counts are not a strict circuit improvement.
                exercise(difference, linear::status::rejected, params);
                expr_ref nz(bv.mk_bv_neg(z), m), nw(bv.mk_bv_neg(w), m);
                expr_ref_vector distributed(m);
                distributed.push_back(x); distributed.push_back(y);
                distributed.push_back(nz); distributed.push_back(nw);
                expr_ref flat(bv.mk_bv_add(distributed), m);
                exercise(flat, linear::status::accepted, params);
                expr_ref low_bit(bv.mk_bit2bool(flat, 0), m);
                exercise(low_bit, linear::status::rejected, params);
            }
            expr_ref constant(bv.mk_numeral(rational(3), width), m);
            expr_ref product(bv.mk_bv_mul(constant, x), m);
            expr_ref plus(bv.mk_bv_add(product, y), m), minus(bv.mk_bv_sub(plus, product), m);
            exercise(minus, linear::status::accepted, params);
            expr_ref complement(bv.mk_bv_not(xy), m), negative(bv.mk_bv_neg(xy), m);
            expr_ref canceled(bv.mk_bv_add(complement, x), m);
            exercise(canceled, linear::status::accepted, params);
            expr_ref negated(bv.mk_bv_add(negative, x), m);
            exercise(negated, linear::status::accepted, params);
            expr_ref zero_extended(bv.mk_zero_extend(width, xy), m);
            expr_ref low(bv.mk_extract(width - 1, 0, zero_extended), m);
            expr_ref reduced(bv.mk_bv_sub(low, x), m);
            exercise(reduced, linear::status::accepted, params);
            if (width > 2) {
                expr_ref narrow(bv.mk_extract(width / 2 - 1, 0, xy), m);
                expr_ref narrow_x(bv.mk_extract(width / 2 - 1, 0, x), m);
                expr_ref narrow_difference(bv.mk_bv_sub(narrow, narrow_x), m);
                exercise(narrow_difference, linear::status::accepted, params);
            }
            // A non-unit multiple of a sum remains a leaf, rather than distributing.
            expr_ref scaled(bv.mk_bv_mul(constant, xy), m);
            expr_ref scaled_sum(bv.mk_bv_add(scaled, z), m);
            expr_ref cancel_scaled(bv.mk_bv_sub(scaled_sum, scaled), m);
            exercise(cancel_scaled, linear::status::accepted, params);
        }
        expr_ref bit(m.mk_const("linear-bit", bv.mk_sort(1)), m);
        expr_ref bit_sum(bv.mk_bv_add(bit, bit), m);
        exercise(bit_sum, linear::status::unchanged, params);

        // The default gate estimates AND gates per node over effective widths: it decides a
        // 20000-bit plan without bit-blasting, and still rejects plans that do not pay off.
        {
            params_ref estimated(params);
            estimated.set_bool("arena_linear_exact_guard", false);
            auto* wide = bv.mk_sort(20000);
            expr_ref x(m.mk_const("linear-wide-x", wide), m), y(m.mk_const("linear-wide-y", wide), m);
            expr_ref z(m.mk_const("linear-wide-z", wide), m), w(m.mk_const("linear-wide-w", wide), m);
            expr_ref xy(bv.mk_bv_add(x, y), m), yz(bv.mk_bv_add(y, z), m), zw(bv.mk_bv_add(z, w), m);
            expr_ref equality(m.mk_eq(xy, yz), m);
            auto accepted = exercise(equality, linear::status::accepted, estimated);
            ENSURE(accepted.bits == 0 && accepted.gates_after < accepted.gates_before);
            expr_ref difference(bv.mk_bv_sub(xy, zw), m);
            auto kept = exercise(difference, linear::status::rejected, estimated);
            ENSURE(kept.bits == 0);

            // The estimate selects per root: the equality's canonical form pays, the
            // difference's does not, and only the former is published.
            auto* s8 = bv.mk_sort(8);
            expr_ref a8(m.mk_const("linear-site-a", s8), m), b8(m.mk_const("linear-site-b", s8), m);
            expr_ref c8(m.mk_const("linear-site-c", s8), m), d8(m.mk_const("linear-site-d", s8), m);
            expr_ref ab(bv.mk_bv_add(a8, b8), m), bc(bv.mk_bv_add(b8, c8), m), cd(bv.mk_bv_add(c8, d8), m);
            expr_ref pays(m.mk_eq(ab, bc), m), stays(bv.mk_bv_sub(ab, cd), m);
            rewrite_arena a(m);
            rewrite_arena_bridge bridge(a);
            arena::rewrite_builder builder(a, estimated);
            auto np = bridge.import_expr(pays), ns = bridge.import_expr(stays);
            unsigned rp = a.add_root(np), rs = a.add_root(ns);
            a.push();
            auto sites = linear::run(builder, estimated, [] {});
            ENSURE(sites.completion == linear::status::accepted);
            ENSURE(sites.roots_kept == 1 && sites.roots_gated == 1);
            ENSURE(a.root(rs) == ns && a.root(rp) != np);
            expr_ref site_eq(m.mk_eq(pays, bridge.export_expr(a.root(rp))), m);
            valid(m, site_eq);
            ENSURE(a.check_query_state());
            a.pop();
            ENSURE(a.root(rp) == np && a.root(rs) == ns && a.check_query_state());
        }

        auto* sort = bv.mk_sort(8);
        expr_ref x(m.mk_const("linear-context-x", sort), m), y(m.mk_const("linear-context-y", sort), m);
        expr_ref z(m.mk_const("linear-context-z", sort), m);
        expr_ref lhs(bv.mk_bv_add(x, y), m), rhs(bv.mk_bv_add(y, z), m);
        expr_ref equality(m.mk_eq(lhs, rhs), m);
        base_dependent_expr_state state(m);
        state.add(dependent_expr(m, equality, m.proofs_enabled() ? m.mk_asserted(equality) : nullptr, nullptr));
        state.advance_qhead();
        state.add(dependent_expr(m, equality, m.proofs_enabled() ? m.mk_asserted(equality) : nullptr, nullptr));
        solve_eqs_arena_simplifier simplify(m, params, state, true);
        simplify.reduce();
        expr_ref simplified_equality(m.mk_eq(x, z), m);
        ENSURE(state[0].fml() == equality && state[1].fml() == simplified_equality);
        statistics stats;
        simplify.collect_statistics(stats);
        unsigned rejected = 0;
        for (unsigned i = 0; i < stats.size(); ++i)
            if (std::string(stats.get_key(i)) == "arena-pipeline.linear-rejected")
                rejected = stats.get_uint_value(i);
        ENSURE(rejected == 0);

        symbol bound_name("linear-bound");
        expr_ref variable(m.mk_var(0, sort), m), body(m.mk_eq(variable, variable), m);
        expr_ref quantified(m.mk_forall(1, &sort, &bound_name, body), m);
        base_dependent_expr_state unsupported(m);
        unsupported.add(dependent_expr(m, quantified, m.proofs_enabled() ? m.mk_asserted(quantified) : nullptr, nullptr));
        unsupported.advance_qhead();
        unsupported.add(dependent_expr(m, equality, m.proofs_enabled() ? m.mk_asserted(equality) : nullptr, nullptr));
        solve_eqs_arena_simplifier skip(m, params, unsupported, true);
        skip.reduce();
        ENSURE(unsupported[0].fml() == quantified && unsupported[1].fml() == simplified_equality);
        stats.reset();
        skip.collect_statistics(stats);
        bool skipped = false;
        for (unsigned i = 0; i < stats.size(); ++i)
            if (std::string(stats.get_key(i)) == "arena-pipeline.linear-prefix-skipped")
                skipped = stats.get_uint_value(i) == 1;
        ENSURE(skipped);

        rewrite_arena a(m);
        rewrite_arena_bridge bridge(a);
        arena::rewrite_builder builder(a, params);
        auto first = bridge.import_expr(equality);
        a.add_root(first);
        expr_ref negated_lhs(bv.mk_bv_not(lhs), m), second_source(bv.mk_bv_add(negated_lhs, x), m);
        auto second = bridge.import_expr(second_source);
        a.add_root(second);
        auto nodes = a.num_nodes();
        unsigned steps = 0;
        bool failed = false;
        try {
            linear::run(builder, params, [&] {
                if (++steps == 2) throw rewriter_exception("linear second publication");
            });
        }
        catch (rewriter_exception const&) { failed = true; }
        ENSURE(failed && steps == 2 && a.root(0) == first && a.root(1) == second);
        ENSURE(a.num_nodes() == nodes && a.check_query_state());
        bool canceled = false, guard_limited = false;
        for (unsigned budget = 1; budget < 512 && (!canceled || !guard_limited); budget += 8) {
            a.push();
            {
                scoped_rlimit limit(m.limit(), budget);
                try {
                    auto result = linear::run(builder, params, [] {});
                    guard_limited |= result.completion == linear::status::guard_limit;
                    if (result.completion != linear::status::accepted) {
                        ENSURE(a.root(0) == first && a.root(1) == second && a.num_nodes() == nodes);
                    }
                }
                catch (rewriter_exception const&) {
                    canceled = true;
                    ENSURE(a.root(0) == first && a.root(1) == second && a.num_nodes() == nodes);
                }
            }
            a.pop();
            ENSURE(a.root(0) == first && a.root(1) == second && a.check_query_state());
        }
        ENSURE(canceled && guard_limited);
        expr_ref huge(m.mk_const("linear-huge-output", bv.mk_sort(1000001)), m);
        auto huge_slot = a.add_root(bridge.import_expr(huge));
        auto with_huge = a.num_nodes();
        ENSURE(linear::run(builder, params, [] {}).completion == linear::status::over_cap);
        ENSURE(a.root(0) == first && a.root(1) == second && a.num_nodes() == with_huge && a.check_query_state());
        a.remove_root(huge_slot);
        ENSURE(linear::run(builder, params, [] {}).completion == linear::status::accepted);

        for (unsigned count : {16u, 64u, 256u}) {
            rewrite_arena fan(m);
            rewrite_arena_bridge imports(fan);
            arena::rewrite_builder build(fan, params);
            rewrite_arena::statistics core;
            fan.set_statistics(&core);
            for (unsigned i = 0; i < count; ++i) {
                expr_ref leaf(m.mk_fresh_const("linear-fan", sort), m);
                expr_ref pair(bv.mk_bv_add(leaf, x), m), sum(bv.mk_bv_add(pair, y), m);
                fan.add_root(imports.import_expr(sum));
            }
            auto result = linear::run(build, params, [] {});
            ENSURE(result.completion == linear::status::accepted);
            ENSURE(fan.query_nodes().size() <= 3 * count && core.peak_nodes <= 6 * count);
            ENSURE(result.form_entries <= 6 * count && fan.check_query_state());
        }

        for (unsigned count : {16u, 64u, 256u, 512u}) for (unsigned coefficient : {1u, 3u}) {
            if (coefficient != 1 && count != 64) continue;
            rewrite_arena a(m);
            rewrite_arena_bridge bridge(a);
            arena::rewrite_builder builder(a, params);
            rewrite_arena::statistics core;
            a.set_statistics(&core);
            expr_ref prefix(m.mk_const("linear-prefix", bv.mk_sort(8)), m);
            expr_ref scalar(bv.mk_numeral(rational(coefficient), 8), m);
            expr_ref_vector originals(m);
            for (unsigned i = 0; i < count; ++i) {
                expr_ref x(m.mk_fresh_const("linear-next", bv.mk_sort(8)), m);
                if (coefficient != 1) x = bv.mk_bv_mul(scalar, x);
                prefix = bv.mk_bv_sub(prefix, x);
                originals.push_back(prefix);
                a.add_root(bridge.import_expr(prefix));
            }
            auto result = linear::run(builder, params, [] {});
            if (count == 512) {
                ENSURE(result.completion == linear::status::over_cap);
            }
            else {
                // A subtraction chain blasts to one subtracter per link, which is cheaper than the
                // linear form; the gate comparison must keep it.
                ENSURE(result.completion == linear::status::rejected);
                ENSURE(result.gates_before < result.gates_after);
            }
            ENSURE(a.query_nodes().size() <= 8 * count);
            ENSURE(core.peak_nodes <= 10 * count);
            ENSURE(result.form_entries <= 65536 && a.check_query_state());
            if (count == 16) {
                expr_ref small(bridge.export_expr(a.root(2)), m);
                expr_ref equality(m.mk_eq(originals.get(2), small), m);
                valid(m, equality);
            }
            std::cout << "arena linear prefixes n=" << count << " coefficient=" << coefficient << " entries=" << result.form_entries
                      << " query-nodes=" << a.query_nodes().size() << " gates=" << result.gates_before
                      << "->" << result.gates_after << "\n";
        }
    }
}

// Costed solve-eqs trials renormalize only above their substitutions once the committed query
// is a fixpoint, instead of sweeping all independent assertions on every trial. With batched
// trials (the default), groups of equations are costed together: the same definitions result
// from fewer trials.
static void arena_solve_eqs_incremental_trials(unsigned batch, unsigned budget = 0) {
    using equations = arena::solve_eqs_arena;
    ast_manager m;
    reg_decl_plugins(m);
    bv_util bv(m);
    sort_ref sort(bv.mk_sort(4), m);
    expr_ref three(bv.mk_numeral(rational(3), 4), m);
    func_decl_ref predicate(m.mk_func_decl(symbol("incremental-plan-p"), sort, m.mk_bool_sort()), m);
    params_ref params;
    params.set_bool("arena_solve_eqs_drop_defs", true);
    params.set_uint("arena_solve_eqs_max_trials", 1000);
    params.set_uint("arena_solve_eqs_trial_batch", batch);
    params.set_uint("arena_solve_eqs_cost_budget", budget);
    unsigned const count = 32;
    equations s(m, params);
    rewrite_arena::statistics statistics;
    const_cast<rewrite_arena&>(s.arena()).set_statistics(&statistics);
    for (unsigned i = 0; i < count; ++i) {
        auto name = [&](char const* base) { return symbol((std::string(base) + std::to_string(i)).c_str()); };
        expr_ref x(m.mk_const(name("incremental-plan-x"), sort), m), y(m.mk_const(name("incremental-plan-y"), sort), m);
        expr_ref z(m.mk_const(name("incremental-plan-z"), sort), m);
        s.set_policy(z, equations::policy::keep);
        s.assert_expr(m.mk_eq(bv.mk_bv_add(bv.mk_bv_mul(three, x), y), z));
        s.assert_expr(m.mk_app(predicate, x.get()));
        s.assert_expr(m.mk_app(predicate, y.get()));
    }
    s.reduce();
    std::cout << "arena solve-eqs incremental trials n=" << count << " trials=" << s.stats().trials
              << " definitions=" << s.num_definitions() << " normalization-visits=" << statistics.normalization_visits << "\n";
    if (budget) {
        // Once the costing budget is spent, the remaining equations are solved without trials.
        ENSURE(s.stats().cost_budget_exhausted > 0 && s.num_definitions() == count && s.stats().trials < count);
        return;
    }
    if (batch > 1) {
        ENSURE(s.num_definitions() == count && s.stats().batches_accepted > 0 && s.stats().trials < count);
        return;
    }
    ENSURE(s.stats().trials >= 2 * count && s.num_definitions() == count);
    // Each trial replays the plan chosen so far, so both modes grow with it: whole-query sweeps
    // visit about 500 nodes per trial here, incremental renormalization about 310.
    ENSURE(statistics.normalization_visits < 400 * s.stats().trials);
}

// Lookahead trials renormalize only the ancestors of their edit once the committed query is
// a fixpoint, rather than sweeping all independent assertions on every trial.
static void arena_query_lookahead_incremental() {
    ast_manager m;
    reg_decl_plugins(m);
    bv_util bv(m);
    func_decl_ref q(m.mk_func_decl(symbol("incremental-q"), bv.mk_sort(4), m.mk_bool_sort()), m);
    unsigned const count = 48;
    params_ref params;
    params.set_bool("arena_query_lookahead", true);
    params.set_bool("arena_lookahead", true);
    params.set_uint("arena_query_lookahead_max_trials", 5000);
    params.set_uint("arena_query_lookahead_max_depth", 1);
    params.set_bool("arena_query_lookahead_pareto", false);
    arena::solve_eqs_arena pipeline(m, params);
    rewrite_arena::statistics core;
    pipeline.set_statistics(&core);
    expr_ref_vector expected(m);
    for (unsigned i = 0; i < count; ++i) {
        expr_ref x(m.mk_const(symbol(("incremental-x" + std::to_string(i)).c_str()), bv.mk_sort(8)), m);
        expr_ref y(m.mk_const(symbol(("incremental-y" + std::to_string(i)).c_str()), bv.mk_sort(8)), m);
        expr_ref sum(bv.mk_bv_add(x, y), m);
        expr_ref low(bv.mk_extract(3, 0, sum), m);
        expr_ref low_x(bv.mk_extract(3, 0, x), m);
        expr_ref low_y(bv.mk_extract(3, 0, y), m);
        expr_ref narrow(bv.mk_bv_add(low_x, low_y), m);
        pipeline.assert_expr(m.mk_app(q, low.get()));
        expected.push_back(m.mk_app(q, narrow.get()));
    }
    // Sites whose sum has another use are rejected in the first pass; no commit touches them,
    // so the later passes leave them waiting instead of trying them again.
    func_decl_ref p(m.mk_func_decl(symbol("incremental-p"), bv.mk_sort(8), m.mk_bool_sort()), m);
    unsigned const kept = 8;
    for (unsigned i = 0; i < kept; ++i) {
        expr_ref x(m.mk_const(symbol(("incremental-kx" + std::to_string(i)).c_str()), bv.mk_sort(8)), m);
        expr_ref y(m.mk_const(symbol(("incremental-ky" + std::to_string(i)).c_str()), bv.mk_sort(8)), m);
        expr_ref sum(bv.mk_bv_add(x, y), m);
        pipeline.assert_expr(m.mk_app(q, bv.mk_extract(3, 0, sum)));
        pipeline.assert_expr(m.mk_app(p, sum.get()));
    }
    auto result = pipeline.reduce_pipeline();
    ENSURE(result.lookahead.status == arena::query_lookahead::completion::complete);
    ENSURE(result.lookahead.accepted == count);
    for (unsigned i = 0; i < count; ++i)
        ENSURE(pipeline.read(i).fml() == expected.get(i));
    std::cout << "arena query lookahead incremental n=" << count << " trials=" << result.lookahead.trials
              << " normalization-visits=" << core.normalization_visits << "\n";
    // A whole-query sweep per trial would visit about 6 * count nodes per trial; the bounded
    // trials plus one final pass over the committed changes visit a few dozen.
    ENSURE(core.normalization_visits < 40 * result.lookahead.trials);
    // Commits happen in place during a pass: no quadratic rescans (count * (count + 1) / 2).
    ENSURE(result.lookahead.trials <= 3 * count + kept);
    ENSURE(result.lookahead.waiting >= kept && result.lookahead.rejected >= kept);
}

// ARENA2_PLAN.md 17 (N8.3): the arithmetic cost tier and the A2 candidate.
static bool arith_nonlinear(ast_manager& m, expr* e) {
    arith_util ar(m);
    struct finder {
        arith_util& ar; bool found = false;
        void operator()(app* n) {
            if (!ar.is_mul(n)) return;
            unsigned unknown = 0;
            for (expr* x : *n) unknown += !ar.is_numeral(x);
            found |= unknown >= 2;
        }
        void operator()(var*) {}
        void operator()(quantifier*) {}
    } f{ar};
    expr_mark visited;
    for_each_expr(f, visited, e);
    return f.found;
}

static void arena_lookahead_arith() {
    ast_manager m;
    reg_decl_plugins(m);
    arith_util ar(m);
    {
        rewrite_arena a(m); rewrite_arena_bridge bridge(a); arena::rewrite_builder b(a);
        params_ref on;
        on.set_bool("arena_lookahead_arith", true);
        arena_params ap(on);
        arena::arith_weights w(ap), off;
        expr_ref x(m.mk_const(symbol("la-x"), ar.mk_int()), m), y(m.mk_const(symbol("la-y"), ar.mk_int()), m);
        expr_ref z(m.mk_const(symbol("la-z"), ar.mk_int()), m), r(m.mk_const(symbol("la-r"), ar.mk_real()), m);
        expr_ref c(m.mk_const(symbol("la-c"), m.mk_bool_sort()), m);
        auto price = [&](expr* e, arena::arith_weights const& ww) {
            expr_ref pin(e, m);
            return arena::query_cost::arith_weight(b, bridge.import_expr(pin), ww);
        };
        expr* xyz[3] = {x, y, z};
        expr* xxy[3] = {x, x, y};
        ENSURE(price(ar.mk_add(x, y), w) == 0);
        ENSURE(price(ar.mk_mul(ar.mk_int(3), x), w) == 0);
        ENSURE(price(ar.mk_mul(x, y), w) == 64);
        ENSURE(price(ar.mk_mul(3, xyz), w) == 128);
        ENSURE(price(ar.mk_mul(3, xxy), w) == 128);
        ENSURE(price(ar.mk_power(x, ar.mk_int(3)), w) == 128);
        ENSURE(price(ar.mk_power(x, y), w) == 256);
        ENSURE(price(ar.mk_idiv(x, ar.mk_int(3)), w) == 16);
        ENSURE(price(ar.mk_mod(x, y), w) == 256);
        ENSURE(price(ar.mk_div(r, ar.mk_real(2)), w) == 0);
        ENSURE(price(ar.mk_to_int(r), w) == 16);
        ENSURE(price(ar.mk_sin(r), w) == 1024);
        // An unknown factor counts fully, even an ite over 0/1 (17.5 risks).
        ENSURE(price(ar.mk_mul(x, m.mk_ite(c, ar.mk_int(1), ar.mk_int(0))), w) == 64);
        ENSURE(price(ar.mk_mul(x, y), off) == 0 && price(ar.mk_sin(r), off) == 0);
    }
    // A2: a product with a numeral-branch ite factor becomes linear per branch. Without the
    // tier there is no candidate and the product stays.
    for (bool arith : {false, true}) {
        params_ref params;
        params.set_bool("arena_query_lookahead", true);
        params.set_bool("arena_lookahead_arith", arith);
        arena::solve_eqs_arena pipeline(m, params);
        expr_ref x(m.mk_const(symbol("la2-x"), ar.mk_int()), m), y(m.mk_const(symbol("la2-y"), ar.mk_int()), m);
        expr_ref c(m.mk_const(symbol("la2-c"), m.mk_bool_sort()), m);
        expr_ref product(ar.mk_mul(x, m.mk_ite(c, ar.mk_int(2), ar.mk_int(3))), m);
        pipeline.assert_expr(ar.mk_le(product, y));
        auto result = pipeline.reduce_pipeline();
        ENSURE(result.lookahead.status == arena::query_lookahead::completion::complete);
        bool nonlinear = false;
        for (unsigned i = 0; i < pipeline.num_assertions(); ++i)
            nonlinear |= arith_nonlinear(m, pipeline.read(i).fml());
        std::cout << "arena lookahead arith=" << arith << " accepted=" << result.lookahead.accepted
                  << " trials=" << result.lookahead.trials << " out=" << mk_pp(pipeline.read(0).fml(), m) << "\n";
        ENSURE(nonlinear == !arith);
        ENSURE(arith ? result.lookahead.accepted >= 1 : result.lookahead.trials == 0);
    }
}

// A rejected step whose result inherits many users reaches a follow-up site with more users
// than a chain may visit. sea-mlir skips such a site and counts it (fanout); it is not a budget
// overrun and must not end the lookahead passes.
static void arena_query_lookahead_fanout() {
    ast_manager m;
    reg_decl_plugins(m);
    bv_util bv(m);
    params_ref params;
    params.set_bool("arena_query_lookahead", true);
    params.set_bool("arena_lookahead", true);
    params.set_uint("arena_query_lookahead_max_depth", 2);
    arena::solve_eqs_arena pipeline(m, params);
    expr_ref x(m.mk_const(symbol("fanout-x"), bv.mk_sort(8)), m), y(m.mk_const(symbol("fanout-y"), bv.mk_sort(8)), m);
    expr_ref sum(bv.mk_bv_add(x, y), m), low(bv.mk_extract(3, 0, sum), m);
    func_decl_ref p(m.mk_func_decl(symbol("fanout-p"), bv.mk_sort(8), m.mk_bool_sort()), m);
    // The sum keeps another use, so narrowing the extract adds nodes and is rejected; its
    // result takes over the extract's 70 users.
    pipeline.assert_expr(m.mk_app(p, sum.get()));
    for (unsigned i = 0; i < 70; ++i) {
        func_decl_ref q(m.mk_func_decl(symbol(("fanout-q" + std::to_string(i)).c_str()), bv.mk_sort(4), m.mk_bool_sort()), m);
        pipeline.assert_expr(m.mk_app(q, low.get()));
    }
    auto result = pipeline.reduce_pipeline();
    ENSURE(result.lookahead.fanout > 0 && result.lookahead.over_budget == 0);
    ENSURE(result.lookahead.status == arena::query_lookahead::completion::complete);
}

// Local lookahead trials renormalize a bounded set of ancestors: a rejected candidate under a
// deep chain of uninterpreted ancestors does not walk the chain on every trial.
static void arena_query_lookahead_ancestors() {
    unsigned const count = 8, depth = 1000, fanout = 256;
    // Variants: bounded, unbounded, bounded with readers, and both bounded ones with one trial.
    uint64_t spent[5] = {0, 0, 0, 0, 0};
    unsigned trials[5] = {0, 0, 0, 0, 0};
    for (unsigned variant = 0; variant < 5; ++variant) {
        ast_manager m;
        reg_decl_plugins(m);
        bv_util bv(m);
        func_decl_ref q(m.mk_func_decl(symbol("ancestor-q"), bv.mk_sort(4), m.mk_bool_sort()), m);
        func_decl_ref p(m.mk_func_decl(symbol("ancestor-p"), bv.mk_sort(8), m.mk_bool_sort()), m);
        func_decl_ref g(m.mk_func_decl(symbol("ancestor-g"), m.mk_bool_sort(), m.mk_bool_sort()), m);
        func_decl_ref_vector readers(m);
        for (unsigned j = 0; j < fanout; ++j)
            readers.push_back(m.mk_func_decl(symbol(("ancestor-r" + std::to_string(j)).c_str()), bv.mk_sort(8), m.mk_bool_sort()));
        bool bounded = variant != 1, shared = variant == 2 || variant == 4, single = variant >= 3;
        params_ref params;
        params.set_bool("arena_query_lookahead", true);
        if (single) params.set_uint("arena_query_lookahead_max_trials", 1);
        params.set_bool("arena_query_lookahead_pareto", false);
        if (!bounded) params.set_uint("arena_query_lookahead_max_ancestors", UINT_MAX);
        arena::solve_eqs_arena pipeline(m, params);
        rewrite_arena::statistics core;
        pipeline.set_statistics(&core);
        expr_ref_vector inputs(m);
        for (unsigned i = 0; i < count; ++i) {
            expr_ref x(m.mk_const(symbol(("ancestor-x" + std::to_string(i)).c_str()), bv.mk_sort(8)), m);
            expr_ref y(m.mk_const(symbol(("ancestor-y" + std::to_string(i)).c_str()), bv.mk_sort(8)), m);
            expr_ref sum(bv.mk_bv_add(x, y), m);
            expr_ref chain(m.mk_app(q, bv.mk_extract(3, 0, sum)), m);
            for (unsigned d = 0; d < depth; ++d) chain = m.mk_app(g, chain.get());
            // The sum's other use makes narrowing the extract no improvement.
            inputs.push_back(chain);
            inputs.push_back(m.mk_app(p, sum.get()));
            // Many readers of x: a trial changes x's use count, but its users are not renormalized.
            if (shared)
                for (auto* r : readers) inputs.push_back(m.mk_app(r, x.get()));
        }
        for (expr* e : inputs) pipeline.assert_expr(e);
        auto visits = core.normalization_visits;
        auto result = pipeline.reduce_pipeline();
        visits = core.normalization_visits - visits;
        ENSURE(result.lookahead.trials >= (single ? 1 : count) && result.lookahead.accepted == 0);
        if (!shared && !single)
            for (unsigned i = 0; i < inputs.size(); ++i) ENSURE(pipeline.read(i).fml() == inputs.get(i));
        std::cout << "arena query lookahead ancestors bounded=" << bounded << " shared=" << shared << " trials=" << result.lookahead.trials
                  << " normalization-visits=" << visits << "\n";
        spent[variant] = visits;
        trials[variant] = result.lookahead.trials;
    }
    // Unbounded, every rejected trial walks its whole chain of ancestors.
    ENSURE(spent[0] + uint64_t(depth) * count / 2 < spent[1]);
    // A trial changes x's use count, but x's readers are not renormalized per trial: the extra
    // trials cost about the same with and without them.
    ENSURE(spent[2] >= spent[4] && spent[0] >= spent[3]);
    ENSURE(spent[2] - spent[4] < spent[0] - spent[3] + uint64_t(trials[2] - 1) * fanout / 2);
}

static void arena_query_pipeline() {
    for (auto mode : {PGM_DISABLED, PGM_ENABLED}) for (bool retained : {false, true}) {
        ast_manager m(ast_config{mode});
        reg_decl_plugins(m);
        bv_util bv(m);
        expr_ref x(m.mk_const("query-pipeline-x", bv.mk_sort(8)), m), y(m.mk_const("query-pipeline-y", bv.mk_sort(8)), m);
        expr_ref sum(bv.mk_bv_add(x, y), m), low(bv.mk_extract(3, 0, sum), m);
        expr_ref low_x(bv.mk_extract(3, 0, x), m), low_y(bv.mk_extract(3, 0, y), m);
        expr_ref narrow(bv.mk_bv_add(low_x, low_y), m);
        func_decl_ref p(m.mk_func_decl(symbol("query-p"), bv.mk_sort(8), m.mk_bool_sort()), m);
        func_decl_ref q(m.mk_func_decl(symbol("query-q"), bv.mk_sort(4), m.mk_bool_sort()), m);
        expr_ref source(m.mk_app(q, low.get()), m), kept(m.mk_app(p, sum.get()), m), expected(m.mk_app(q, narrow.get()), m);
        params_ref params;
        params.set_bool("arena_query_lookahead", true);
        params.set_bool("arena_lookahead", true);
        params.set_bool("arena_check", true);
        if (!retained) {
            // Narrowing saves gates but adds a node: Pareto admission (the default) declines it.
            arena::solve_eqs_arena pareto(m, params);
            pareto.assert_expr(source, m.proofs_enabled() ? m.mk_asserted(source) : nullptr);
            auto declined = pareto.reduce_pipeline().lookahead;
            ENSURE(declined.trials > 0 && declined.accepted == 0 && pareto.read(0).fml() == source);
        }
        params.set_bool("arena_query_lookahead_pareto", false);
        arena::solve_eqs_arena pipeline(m, params);
        rewrite_arena::statistics core;
        pipeline.set_statistics(&core);
        pipeline.assert_expr(source, m.proofs_enabled() ? m.mk_asserted(source) : nullptr);
        if (retained) pipeline.assert_expr(kept, m.proofs_enabled() ? m.mk_asserted(kept) : nullptr);
        auto imports = core.import_visits;
        pipeline.push();
        auto result = pipeline.reduce_pipeline();
        ENSURE(result.lookahead.status == arena::query_lookahead::completion::complete);
        ENSURE(result.lookahead.accepted == (retained ? 0 : 1));
        ENSURE(result.lookahead.trials > 0 && core.import_visits == imports && core.materializations == 0);
        ENSURE(pipeline.read(0).fml() == (retained ? source.get() : expected.get()));
        if (retained) {
            ENSURE(result.lookahead.rejected > 0 && pipeline.read(1).fml() == kept);
        }
        else {
            ENSURE(result.lookahead.gates_after < result.lookahead.gates_before);
        }
        if (m.proofs_enabled()) {
            proof_checker checker(m);
            expr_ref_vector side(m);
            ENSURE(checker.check(pipeline.read(0).pr(), side));
            for (expr* condition : side) valid(m, condition);
        }
        pipeline.pop();
        ENSURE(pipeline.read(0).fml() == source && pipeline.arena().check_query_state());
        ENSURE(pipeline.reduce_pipeline().lookahead.accepted == (retained ? 0 : 1));
        auto fresh = pipeline.reduce_pipeline().lookahead;
        ENSURE(fresh.accepted == 0);
        if (!retained) {
            ENSURE(fresh.trials == 0);
        }

        base_dependent_expr_state frozen(m);
        frozen.add(dependent_expr(m, kept, m.proofs_enabled() ? m.mk_asserted(kept) : nullptr, nullptr));
        expr_ref second_prefix(m.mk_app(q, low_x.get()), m);
        frozen.add(dependent_expr(m, second_prefix, m.proofs_enabled() ? m.mk_asserted(second_prefix) : nullptr, nullptr));
        frozen.advance_qhead();
        frozen.add(dependent_expr(m, source, m.proofs_enabled() ? m.mk_asserted(source) : nullptr, nullptr));
        solve_eqs_arena_simplifier with_context(m, params, frozen, true);
        with_context.reduce();
        ENSURE(frozen[0].fml() == kept && frozen[1].fml() == second_prefix && frozen[2].fml() == source);
        statistics stats;
        with_context.collect_statistics(stats);
        bool measured = false;
        for (unsigned i = 0; i < stats.size(); ++i)
            if (std::string(stats.get_key(i)) == "arena-pipeline.lookahead-gates-after")
                measured = stats.get_double_value(i) == 8;
        ENSURE(measured);

        sort* bound_sort = bv.mk_sort(8);
        symbol bound_name("query-bound");
        expr_ref variable(m.mk_var(0, bound_sort), m), body(m.mk_eq(variable, variable), m);
        expr_ref quantified(m.mk_forall(1, &bound_sort, &bound_name, body), m);
        base_dependent_expr_state unsupported(m);
        unsupported.add(dependent_expr(m, quantified, m.proofs_enabled() ? m.mk_asserted(quantified) : nullptr, nullptr));
        unsupported.advance_qhead();
        unsupported.add(dependent_expr(m, source, m.proofs_enabled() ? m.mk_asserted(source) : nullptr, nullptr));
        solve_eqs_arena_simplifier skip(m, params, unsupported, true);
        skip.reduce();
        ENSURE(unsupported[0].fml() == quantified && unsupported[1].fml() == source);
        stats.reset();
        skip.collect_statistics(stats);
        measured = false;
        for (unsigned i = 0; i < stats.size(); ++i)
            if (std::string(stats.get_key(i)) == "arena-pipeline.lookahead-prefix-skipped")
                measured = stats.get_uint_value(i) == 1;
        ENSURE(measured);
    }
}

static void arena_goal_pipeline() {
    using compression = arena::rewrite_session::compression_status;
    for (auto mode : {PGM_DISABLED, PGM_ENABLED}) {
        ast_manager m(ast_config{mode});
        reg_decl_plugins(m);
        bv_util bv(m);
        auto* sort = bv.mk_sort(8);
        expr_ref a(m.mk_const("pipeline-a", sort), m), b(m.mk_const("pipeline-b", sort), m);
        expr_ref c(m.mk_const("pipeline-c", sort), m), d(m.mk_const("pipeline-d", sort), m);
        expr_ref w(m.mk_const("pipeline-w", sort), m), pair(bv.mk_bv_add(a, b), m);
        func_decl_ref predicate(m.mk_func_decl(symbol("pipeline-p"), sort, m.mk_bool_sort()), m);
        expr_ref_vector arguments(m);
        arguments.push_back(a); arguments.push_back(b); arguments.push_back(d);
        expr_ref left(bv.mk_bv_add(w, c), m), right(bv.mk_bv_add(arguments), m);
        expr_ref one(m.mk_app(predicate, left.get()), m), two(m.mk_app(predicate, right.get()), m);
        expr_ref definition(m.mk_eq(w, pair), m);
        expr_ref_vector input(m), labels(m);
        input.push_back(one); input.push_back(two); input.push_back(definition);
        for (unsigned i = 0; i < input.size(); ++i)
            labels.push_back(m.mk_fresh_const("pipeline-dependency", m.mk_bool_sort()));
        params_ref params;
        params.set_bool("arena_check", true);
        params.set_bool("arena_solve_eqs_drop_defs", true);
        params.set_uint("arena_max_steps", 10000);
        auto initialize = [&](arena::solve_eqs_arena& solver) {
            for (unsigned i = 0; i < input.size(); ++i)
                solver.assert_expr(input.get(i), m.proofs_enabled() ? m.mk_asserted(input.get(i)) : nullptr, m.mk_leaf(labels.get(i)));
            solver.set_policy(w, arena::solve_eqs_arena::policy::must);
            for (expr* leaf : {a.get(), b.get(), c.get(), d.get()})
                solver.set_policy(leaf, arena::solve_eqs_arena::policy::keep);
        };
        auto check_fact = [&](dependent_expr const& value) {
            if (!m.proofs_enabled()) return;
            ENSURE(value.pr() && m.get_fact(value.pr()) == value.fml());
            proof_checker checker(m);
            expr_ref_vector side(m);
            ENSURE(checker.check(value.pr(), side));
            for (expr* condition : side) valid(m, condition);
        };
        rewrite_arena::statistics core;
        arena::solve_eqs_arena pipeline(m, params);
        pipeline.set_statistics(&core);
        initialize(pipeline);
        auto imports = core.import_visits;
        auto reachable = pipeline.arena().query_nodes().size();
        pipeline.push();
        auto result = pipeline.reduce_pipeline();
        ENSURE(result.sharing_completion == compression::complete && result.sharing_steps > 0);
        ENSURE(core.import_visits == imports && core.materializations == 0 && core.export_visits == 0);
        ENSURE(core.peak_query_nodes >= reachable && core.peak_nodes >= core.peak_query_nodes);
        expr_ref grouped_left(bv.mk_bv_add(pair, c), m), grouped_right(bv.mk_bv_add(pair, d), m);
        expr_ref expected_one(m.mk_app(predicate, grouped_left.get()), m);
        expr_ref expected_two(m.mk_app(predicate, grouped_right.get()), m);
        ENSURE(pipeline.read(0).fml() == expected_one && pipeline.read(1).fml() == expected_two);
        ENSURE(m.is_true(pipeline.read(2).fml()) && pipeline.num_definitions() == 1);
        for (unsigned i = 0; i < pipeline.num_assertions(); ++i) check_fact(pipeline.read(i));
        arena::solve_eqs_arena separate(m, params);
        initialize(separate);
        separate.reduce();
        arena::rewrite_session sharing(m, params);
        for (unsigned i = 0; i < separate.num_assertions(); ++i) sharing.add_root(separate.read(i).fml());
        ENSURE(sharing.compress_bv() == compression::complete);
        for (unsigned i = 0; i < input.size(); ++i) ENSURE(sharing.export_root(i) == pipeline.read(i).fml());
        ENSURE(sharing.statistics().import_visits > 0);
        pipeline.pop();
        for (unsigned i = 0; i < input.size(); ++i) ENSURE(pipeline.read(i).fml() == input[i]);
        ENSURE(pipeline.num_definitions() == 0 && pipeline.arena().check_query_state());
        ENSURE(pipeline.reduce_pipeline().sharing_completion == compression::complete && core.import_visits == imports);

        base_dependent_expr_state state(m);
        for (unsigned i = 0; i < input.size(); ++i)
            state.add(dependent_expr(m, input.get(i), m.proofs_enabled() ? m.mk_asserted(input.get(i)) : nullptr, m.mk_leaf(labels.get(i))));
        solve_eqs_arena_simplifier simplify(m, params, state, true);
        simplify.reduce();
        ENSURE(state[0].fml() == expected_one && state[1].fml() == expected_two && m.is_true(state[2].fml()));
        ptr_vector<expr> dependencies;
        m.linearize(state[0].dep(), dependencies);
        ENSURE(dependencies.contains(labels.get(0)) && dependencies.contains(labels.get(2)));
        for (unsigned i = 0; i < state.qtail(); ++i) check_fact(state[i]);
        solver_ref solver = mk_smt_solver(m, params_ref(), symbol::null);
        for (unsigned i = 0; i < state.qtail(); ++i) solver->assert_expr(state[i].fml());
        {
            scoped_rlimit budget(m.limit(), 2000000);
            ENSURE(solver->check_sat(0, nullptr) == l_true);
            model_ref model;
            solver->get_model(model);
            auto converter = state.model_trail().get_model_converter();
            (*converter)(model);
            model->reset_eval_cache();
            for (expr* original : input) {
                expr_ref value(m);
                ENSURE(model->eval_expr(original, value, true) && m.is_true(value));
            }
        }
        statistics stats;
        simplify.collect_statistics(stats);
        auto counter = [&](char const* key) {
            for (unsigned i = 0; i < stats.size(); ++i)
                if (std::string(stats.get_key(i)) == key)
                    return stats.is_uint(i) ? static_cast<double>(stats.get_uint_value(i)) : stats.get_double_value(i);
            return 0.0;
        };
        ENSURE(counter("arena-pipeline.imports") == input.size());
        ENSURE(counter("arena-pipeline.import-visits") == imports && counter("arena-pipeline.materializations") > 0);
        ENSURE(counter("arena-pipeline.sharing-completed") == 1);

        params_ref limited(params);
        limited.set_uint("arena_max_steps", result.steps - 1);
        base_dependent_expr_state unchanged(m);
        for (expr* e : input) unchanged.add(dependent_expr(m, e, nullptr, nullptr));
        solve_eqs_arena_simplifier failing(m, limited, unchanged, true);
        std::ostringstream before, after;
        unchanged.model_trail().display(before);
        bool failed = false;
        try { failing.reduce(); } catch (rewriter_exception const&) { failed = true; }
        unchanged.model_trail().display(after);
        ENSURE(failed && before.str() == after.str() && unchanged.qtail() == input.size());
        for (unsigned i = 0; i < input.size(); ++i) ENSURE(unchanged[i].fml() == input[i]);
        failing.updt_params(params);
        failing.reduce();
        ENSURE(unchanged[0].fml() == expected_one);

        arena::solve_eqs_arena interrupted(m, limited);
        initialize(interrupted);
        failed = false;
        try { interrupted.reduce_pipeline(); } catch (rewriter_exception const&) { failed = true; }
        ENSURE(failed && interrupted.stats().substitutions > 0 && interrupted.num_definitions() == 0);
        for (unsigned i = 0; i < input.size(); ++i) ENSURE(interrupted.read(i).fml() == input[i]);
        ENSURE(interrupted.arena().check_query_state());
        bool canceled = false;
        for (unsigned budget = 20; budget <= 1500 && !canceled; budget += 20) {
            arena::solve_eqs_arena trial(m, params);
            initialize(trial);
            failed = false;
            {
                scoped_rlimit limit(m.limit(), budget);
                try { trial.reduce_pipeline(); } catch (rewriter_exception const&) { failed = true; }
            }
            if (!failed) continue;
            canceled = trial.stats().substitutions > 0;
            ENSURE(trial.num_definitions() == 0 && trial.arena().check_query_state());
            for (unsigned i = 0; i < input.size(); ++i) ENSURE(trial.read(i).fml() == input[i]);
            if (canceled) {
                ENSURE(trial.reduce_pipeline().sharing_completion == compression::complete);
                ENSURE(trial.read(0).fml() == expected_one && trial.read(1).fml() == expected_two);
            }
        }
        ENSURE(canceled);

        expr_ref numeral(bv.mk_numeral(rational(1), 8), m), fixed(m.mk_eq(w, numeral), m);
        expr_ref prefix(m.mk_app(predicate, w.get()), m);
        base_dependent_expr_state frozen(m);
        frozen.add(dependent_expr(m, prefix, m.proofs_enabled() ? m.mk_asserted(prefix) : nullptr, nullptr));
        frozen.advance_qhead();
        frozen.add(dependent_expr(m, fixed, m.proofs_enabled() ? m.mk_asserted(fixed) : nullptr, nullptr));
        solve_eqs_arena_simplifier frozen_pipeline(m, params, frozen, true);
        frozen_pipeline.reduce();
        ENSURE(frozen[0].fml() == prefix && !m.is_true(frozen[1].fml()));
        check_fact(frozen[1]);
        base_dependent_expr_state replay(m);
        expr_ref conflict(m.mk_not(fixed), m);
        replay.add(dependent_expr(m, fixed, m.proofs_enabled() ? m.mk_asserted(fixed) : nullptr, m.mk_leaf(labels.get(0))));
        solve_eqs_arena_simplifier incremental(m, params, replay, true);
        incremental.reduce();
        replay.flatten_suffix(); replay.advance_qhead();
        replay.add(dependent_expr(m, conflict, m.proofs_enabled() ? m.mk_asserted(conflict) : nullptr, m.mk_leaf(labels.get(1))));
        expr_ref_vector assumptions(m);
        assumptions.push_back(fixed);
        replay.replay(replay.qhead(), assumptions);
        incremental.reduce();
        ENSURE(replay.inconsistent() && assumptions.get(0) == fixed);
        for (unsigned i = 0; i < replay.qtail(); ++i) {
            check_fact(replay[i]);
            if (!m.is_false(replay[i].fml())) continue;
            dependencies.reset();
            m.linearize(replay[i].dep(), dependencies);
            ENSURE(dependencies.contains(labels.get(0)) && dependencies.contains(labels.get(1)));
        }
        std::cout << "arena pipeline proof=" << m.proofs_enabled()
                  << " imports=" << imports << " avoided-imports=" << sharing.statistics().import_visits
                  << " sharing-steps=" << result.sharing_steps << " peak-query-nodes=" << core.peak_query_nodes << '\n';
    }
}

// Nested bvand prefixes flatten into already sorted operand lists; renormalizing
// them must not reorder operands into new nodes (brummayerbiere2 umulov shape).
static void test_bitwise_prefix_chain() {
    ast_manager m;
    reg_decl_plugins(m);
    bv_util bv(m);
    unsigned const n = 64;
    expr_ref v1(m.mk_const("chain_v1", bv.mk_sort(n)), m), v2(m.mk_const("chain_v2", bv.mk_sort(n)), m);
    expr_ref_vector prefixes(m);
    prefixes.push_back(bv.mk_bv_not(bv.mk_extract(n - 1, n - 1, v2)));
    for (unsigned k = 1; k + 1 < n; ++k)
        prefixes.push_back(bv.mk_bv_and(prefixes.back(), bv.mk_bv_not(bv.mk_extract(n - 1 - k, n - 1 - k, v2))));
    expr_ref e(bv.mk_bv_not(bv.mk_bv_and(bv.mk_extract(1, 1, v1), prefixes.get(0))), m);
    for (unsigned i = 2; i + 1 < n; ++i)
        e = bv.mk_bv_and(e, bv.mk_bv_not(bv.mk_bv_and(bv.mk_extract(i, i, v1), bv.mk_bv_not(prefixes.get(i - 1)))));
    arena_rewriter rw(m);
    expr_ref result(m);
    rw(e, result);
    ENSURE(rw.get_num_steps() < 40 * n);
}

// Like ast_lt, compare decides by depth before descending into unrolled terms.
static void test_compare_depth_cutoff() {
    ast_manager m;
    reg_decl_plugins(m);
    auto* s = m.mk_bool_sort();
    sort* domain[] = {s, s};
    func_decl_ref h(m.mk_func_decl(symbol("h"), 2, domain, s), m);
    rewrite_arena a(m);
    arena::rewrite_builder b(a);
    auto leaf = a.mk_var(0, s);
    auto x = leaf;
    auto y = a.mk_app(h, {leaf, leaf});
    for (unsigned i = 0; i < 64; ++i) {
        x = a.mk_app(h, {x, x});
        y = a.mk_app(h, {y, y});
    }
    rewrite_arena::statistics stats;
    a.set_statistics(&stats);
    ENSURE(b.compare(x, y) < 0 && b.compare(y, x) > 0);
    ENSURE(stats.comparison_pairs == 0);
}

// Small junction duplicate sets compare like the legacy pointer test: distinct deep
// operands that differ only at their leaves are not walked to the bottom.
static void test_small_set_bounded_dedup() {
    ast_manager m;
    reg_decl_plugins(m);
    auto* s = m.mk_bool_sort();
    func_decl_ref h(m.mk_func_decl(symbol("dedup_h"), 1, &s, s), m);
    rewrite_arena a(m);
    arena::rewrite_builder b(a);
    arena::basic_rewriter basic(b);
    unsigned const k = 6, depth = 50;
    vector<arena::node_id> chains;
    for (unsigned i = 0; i < k; ++i) {
        auto n = a.mk_var(i, s);
        for (unsigned j = 0; j < depth; ++j) n = a.mk_app(h, {n});
        chains.push_back(n);
    }
    chains.push_back(chains[0]);
    auto conjunction = b.mk_basic(OP_AND, chains);
    rewrite_arena::statistics stats;
    a.set_statistics(&stats);
    arena::node_id result;
    ENSURE(basic.reduce(conjunction, result).first != BR_FAILED && a.num_args(result) == k);
    ENSURE(stats.comparison_pairs < 4 * k * k);
    a.set_statistics(nullptr);
}

// The signature index is open-addressed by low hash bits. A batch of many small
// formulas over few constants (like 20210312-Bouvier_vlsat3_a84) once made every
// lookup scan tens of thousands of slots; lookups must inspect few slots.
static void test_signature_index_constants() {
    ast_manager m;
    reg_decl_plugins(m);
    bv_util bv(m);
    unsigned const n = 513, w = 11;
    sort_ref s(bv.mk_sort(w), m);
    expr_ref_vector ps(m), formulas(m);
    for (unsigned i = 0; i < n; ++i) ps.push_back(m.mk_const(symbol(("sig_p" + std::to_string(i)).c_str()), s));
    for (unsigned i = 0; i < n; ++i) {
        unsigned hi = i % w;
        formulas.push_back(m.mk_not(m.mk_eq(bv.mk_extract(hi, 0, ps.get(i)), bv.mk_numeral(0, hi + 1))));
    }
    for (unsigned k = 0; k < 20000; ++k)
        formulas.push_back(m.mk_eq(bv.mk_bv_and(ps.get(k % n), ps.get((7 * k + 1) % n)), bv.mk_numeral(0, w)));
    arena_rewriter rw(m);
    rw.set_query_roots(formulas.size(), formulas.data());
    rw.begin_batch();
    for (expr* e : formulas) {
        expr_ref r(m);
        rw(e, r);
    }
    rw.end_batch();
    statistics st;
    rw.collect_statistics(st);
    double finds = 0, probes = 0;
    for (unsigned i = 0; i < st.size(); ++i) {
        if (std::string(st.get_key(i)) == "arena.signature-finds") finds = st.get_double_value(i);
        if (std::string(st.get_key(i)) == "arena.signature-probes") probes = st.get_double_value(i);
    }
    std::cout << "signature index finds=" << finds << " probes=" << probes << '\n';
    // arena has no signature index: the manager hash-conses applications, and find_app
    // walks a child's use list without allocating (ARENA2_PLAN.md 10.3).
    ENSURE(finds == 0 && probes == 0);
}

// compare walks lexicographically with an inline stack; once a comparison becomes long it
// memoizes pairs, so unshared but structurally equal DAGs stay linear.
static void test_compare_unshared_dag() {
    ast_manager m;
    reg_decl_plugins(m);
    bv_util bv(m);
    sort_ref s(bv.mk_sort(8), m);
    func_decl_ref f(m.mk_func_decl(symbol("cmp_f"), s, s, s), m);
    func_decl_ref g(m.mk_func_decl(symbol("cmp_g"), s, s, s), m);
    rewrite_arena a(m);
    arena::rewrite_builder b(a);
    auto chain = [&]() {
        auto n = a.mk_var(0, s);
        for (unsigned i = 0; i < 40; ++i) n = a.mk_app(f, {n, n});
        return n;
    };
    auto x = a.mk_app(g, {chain(), a.mk_var(1, s)});
    auto y = a.mk_app(g, {chain(), a.mk_var(2, s)});
    rewrite_arena::statistics stats;
    a.set_statistics(&stats);
    ENSURE(b.compare(x, y) < 0 && b.compare(y, x) > 0);
    ENSURE(b.compare(x, x) == 0);
    ENSURE(stats.comparison_pairs < 1000);
    a.set_statistics(nullptr);
    // Small duplicate sets match hash-consed identities and duplicate leaves.
    arena::identity_index set(b);
    auto v = a.mk_var(3, s);
    ENSURE(set.insert(v) && !set.insert(a.mk_var(3, s)) && set.contains(v));
    ENSURE(set.insert(x) && set.contains(x) && !set.contains(y));
}

// Sum terms that agree on the bounded structural hash but differ deep in their cones
// (like the popcount variants in 20200415-Yurichev_t2) share one bucket. Rejecting
// bucket mates by a memoized whole-cone hash avoids one deep walk per candidate pair.
static void test_sum_deep_bucket_collisions() {
    ast_manager m;
    reg_decl_plugins(m);
    rewrite_arena a(m);
    arena::rewrite_builder b(a);
    arena::bv_rewriter bv(b);
    sort_ref s(b.bv.mk_sort(8), m);
    func_decl_ref f(m.mk_func_decl(symbol("deep_f"), s, s), m);
    unsigned const k = 32, depth = 12;
    vector<arena::node_id> terms;
    for (unsigned i = 0; i < k; ++i) {
        auto n = a.mk_var(i, s);
        for (unsigned j = 0; j < depth; ++j) n = a.mk_app(f, {n});
        terms.push_back(n);
    }
    terms.push_back(terms[0]);
    auto sum = b.mk_bv(OP_BADD, terms);
    rewrite_arena::statistics stats;
    a.set_statistics(&stats);
    arena::node_id result;
    ENSURE(bv.reduce(sum, result).first != BR_FAILED && a.num_args(result) == k);
    std::cout << "deep bucket comparisons=" << stats.comparison_pairs << '\n';
    // Canonical operand ordering still compares deep terms, about k log k * depth pairs;
    // one walk per bucket mate adds about k * k * depth / 2.
    ENSURE(stats.comparison_pairs < 4 * k * depth);
    a.set_statistics(nullptr);
}

// Allocation journals one undo record per new row, and rollback still restores the
// row's definition proof record and child versions.
static void test_allocation_undo_record() {
    ast_manager m;
    reg_decl_plugins(m);
    bv_util bv(m);
    sort_ref s(bv.mk_sort(8), m);
    func_decl_ref f(m.mk_func_decl(symbol("undo_f"), s, s, s), m);
    rewrite_arena a(m);
    auto x = a.mk_var(0, s);
    auto y = a.mk_var(1, s);
    auto mark = a.mark();
    size_t undo = a.num_undo_records(), history = a.num_history_bytes();
    unsigned proofs = a.num_proof_records();
    unsigned const n = 100;
    arena::node_id t = x;
    for (unsigned i = 0; i < n; ++i) t = a.mk_app(f, {t, y});
    ENSURE(a.num_undo_records() == undo + n);
    ENSURE(a.num_proof_records() == proofs + n);
    a.rollback(mark);
    ENSURE(a.num_undo_records() == undo && a.num_proof_records() == proofs && a.num_history_bytes() == history);
    ENSURE(a.num_nodes() == 2 && a.check_invariant());
    // Rows rebuilt after rollback get fresh, consistent proof versions.
    auto u = a.mk_app(f, {x, y});
    ENSURE(a.num_proof_records() == proofs + 1 && a.proof_version(u) == proofs);
    ENSURE(a.check_invariant());
}

// A batch imports subterms shared by several formulas once, then rolls them back.
static void test_batch_shared_import() {
    ast_manager m;
    reg_decl_plugins(m);
    bv_util bv(m);
    sort* s = bv.mk_sort(8);
    sort* domain[] = {s, s};
    func_decl_ref f(m.mk_func_decl(symbol("batch_f"), 2, domain, s), m);
    expr_ref shared(m.mk_const("batch_x", s), m);
    for (unsigned i = 0; i < 200; ++i) {
        expr_ref value(bv.mk_numeral(i, 8), m);
        expr* args[] = {shared.get(), value.get()};
        shared = m.mk_app(f.get(), 2u, args);
    }
    expr_ref_vector formulas(m);
    for (unsigned j = 0; j < 50; ++j)
        formulas.push_back(m.mk_eq(shared, m.mk_const(symbol(("batch_c" + std::to_string(j)).c_str()), s)));
    auto allocations = [&](bool batch, expr_ref_vector& results) {
        arena_rewriter rw(m);
        rw.set_query_roots(formulas.size(), formulas.data());
        if (batch) rw.begin_batch();
        for (expr* e : formulas) {
            expr_ref r(m);
            rw(e, r);
            results.push_back(r);
        }
        if (batch) rw.end_batch();
        statistics st;
        rw.collect_statistics(st);
        for (unsigned i = 0; i < st.size(); ++i)
            if (std::string(st.get_key(i)) == "arena.allocations") return st.get_double_value(i);
        return 0.0;
    };
    expr_ref_vector plain(m), batched(m);
    double unbatched = allocations(false, plain), batch = allocations(true, batched);
    ENSURE(plain.size() == batched.size());
    for (unsigned i = 0; i < plain.size(); ++i) ENSURE(plain.get(i) == batched.get(i));
    ENSURE(unbatched > 40 * 200);
    ENSURE(batch < 4 * 200);
}

// is_root tracks root slots by representative across replacement and rollback.
static void test_root_slot_counts() {
    ast_manager m;
    reg_decl_plugins(m);
    bv_util bv(m);
    sort_ref s(bv.mk_sort(8), m);
    func_decl_ref f(m.mk_func_decl(symbol("root_slot_f"), s, s), m);
    rewrite_arena a(m);
    auto x = a.mk_var(0, s), y = a.mk_var(1, s);
    auto fx = a.mk_app(f, {x});
    auto mark = a.mark();
    unsigned slot = a.add_root(fx);
    a.add_root(fx);
    ENSURE(a.is_root(fx) && !a.is_root(x) && a.query_uses(x) == 1);
    a.replace(fx, y);
    ENSURE(a.is_root(y) && a.is_root(fx) && a.check_query_state());
    a.remove_root(slot);
    ENSURE(a.is_root(y) && a.check_query_state());
    a.rollback(mark);
    ENSURE(!a.is_root(fx) && !a.is_root(y) && a.check_query_state() && a.check_invariant());
}

// Batched formulas register the goal's query roots once: formulas sharing a large cone
// must not each re-walk it.
static void test_batch_query_roots() {
    ast_manager m;
    reg_decl_plugins(m);
    bv_util bv(m);
    sort* s = bv.mk_sort(8);
    sort* domain[] = {s, s};
    func_decl_ref f(m.mk_func_decl(symbol("batch_root_f"), 2, domain, s), m);
    expr_ref shared(m.mk_const("batch_root_x", s), m);
    unsigned const depth = 500, count = 200;
    for (unsigned i = 0; i < depth; ++i) {
        expr_ref value(bv.mk_numeral(i, 8), m);
        expr* args[] = {shared.get(), value.get()};
        shared = m.mk_app(f.get(), 2u, args);
    }
    expr_ref_vector formulas(m);
    for (unsigned j = 0; j < count; ++j)
        formulas.push_back(m.mk_eq(shared, m.mk_const(symbol(("batch_root_c" + std::to_string(j)).c_str()), s)));
    auto run = [&](bool batch, expr_ref_vector& results) {
        arena_rewriter rw(m);
        rw.set_query_roots(formulas.size(), formulas.data());
        if (batch) rw.begin_batch();
        for (expr* e : formulas) {
            expr_ref r(m);
            rw(e, r);
            results.push_back(r);
        }
        if (batch) rw.end_batch();
        statistics st;
        rw.collect_statistics(st);
        for (unsigned i = 0; i < st.size(); ++i)
            if (std::string(st.get_key(i)) == "arena.query-visits") return st.get_double_value(i);
        return 0.0;
    };
    expr_ref_vector plain(m), batched(m);
    double unbatched = run(false, plain), visits = run(true, batched);
    for (unsigned i = 0; i < plain.size(); ++i) ENSURE(plain.get(i) == batched.get(i));
    ENSURE(unbatched > double(count) * depth);
    ENSURE(visits < 8.0 * (depth + count));
}

// Without proofs, a batch keeps each formula's rewrite records and shared-result marks.
// Previously a shared result was exported to the expression cache and imported again for
// later formulas. Here the formulas' extracts expose the rewritten chain under the shared
// concat; the reimported chain had no records and was normalized again.
static void test_batch_keeps_work() {
    ast_manager m;
    reg_decl_plugins(m);
    bv_util bv(m);
    sort* s = bv.mk_sort(8);
    sort* domain[] = {s, s};
    func_decl_ref f(m.mk_func_decl(symbol("batch_keep_f"), 2, domain, s), m);
    expr_ref chain(m.mk_const("batch_keep_x", s), m), zero(bv.mk_numeral(0, 8), m);
    unsigned const depth = 300;
    for (unsigned i = 0; i < depth; ++i) {
        expr_ref c(m.mk_const(symbol(("batch_keep_c" + std::to_string(i)).c_str()), s), m);
        expr_ref sum(bv.mk_bv_add(c, zero), m);
        expr* args[] = {chain.get(), sum.get()};
        chain = m.mk_app(f.get(), 2u, args);
    }
    expr_ref five(bv.mk_numeral(5, 8), m);
    expr_ref shared(bv.mk_concat(chain, five), m);
    expr_ref_vector formulas(m);
    for (unsigned high = 8; high < 16; ++high)
        for (unsigned low = 8; low <= high; ++low) {
            expr_ref slice(bv.mk_extract(high, low, shared), m);
            expr_ref y(m.mk_const(symbol(("batch_keep_y" + std::to_string(formulas.size())).c_str()),
                                  bv.mk_sort(high - low + 1)), m);
            formulas.push_back(m.mk_eq(slice, y));
        }
    unsigned const count = formulas.size();
    auto run = [&](bool batch, expr_ref_vector& results, bool invalidate = false) {
        arena_rewriter rw(m);
        rw.set_query_roots(formulas.size(), formulas.data());
        if (batch) rw.begin_batch();
        for (expr* e : formulas) {
            // An invalidation discards the kept work before the next formula.
            if (invalidate && results.size() == count / 2) rw.updt_params(params_ref());
            expr_ref r(m);
            rw(e, r);
            results.push_back(r);
        }
        if (batch) rw.end_batch();
        statistics st;
        rw.collect_statistics(st);
        for (unsigned i = 0; i < st.size(); ++i)
            if (std::string(st.get_key(i)) == "arena.normalization-frames") return st.get_double_value(i);
        return 0.0;
    };
    expr_ref_vector plain(m), batched(m), invalidated(m);
    run(false, plain);
    double frames = run(true, batched);
    run(true, invalidated, true);
    for (unsigned i = 0; i < plain.size(); ++i)
        ENSURE(plain.get(i) == batched.get(i) && plain.get(i) == invalidated.get(i));
    ENSURE(batched.size() == count && batched.get(0) != formulas.get(0));
    // Each chain level takes about four frames (1,348 in total). Normalizing the
    // reimported rewritten chain again took 2,017.
    ENSURE(frames < 5.0 * depth);
}

// Concatenation fuses runs of adjacent numerals and contiguous extracts of one term
// and builds each run once, instead of allocating every pairwise intermediate.
static void test_concat_run_fusion() {
    ast_manager m;
    reg_decl_plugins(m);
    bv_util bv(m);
    unsigned const count = 64;
    auto allocations = [&](arena_rewriter& rw) {
        statistics st;
        rw.collect_statistics(st);
        for (unsigned i = 0; i < st.size(); ++i)
            if (std::string(st.get_key(i)) == "arena.allocations") return st.get_double_value(i);
        return 0.0;
    };
    expr_ref zero(bv.mk_numeral(0, 1), m), result(m);
    parameter p(count);
    expr* zero_arg = zero.get();
    expr_ref repeated(m.mk_app(bv.get_fid(), OP_REPEAT, 1, &p, 1, &zero_arg), m);
    arena_rewriter rw(m);
    rw(repeated, result);
    ENSURE(bv.is_numeral(result) && bv.get_bv_size(result) == count);
    ENSURE(allocations(rw) < 8);

    expr_ref x(m.mk_const("fusion_x", bv.mk_sort(count)), m);
    expr_ref_vector bits(m);
    for (unsigned i = count; i-- > 0;) bits.push_back(bv.mk_extract(i, i, x));
    expr_ref joined(bv.mk_concat(bits.size(), bits.data()), m);
    arena_rewriter rw2(m);
    rw2(joined, result);
    ENSURE(result == x);
    // Importing the input allocates count + 2 nodes; pairwise fusion added count - 1 more.
    ENSURE(allocations(rw2) < count + 8);
}

// Like legacy, plugins report a term that normalizes to itself as BR_FAILED, without
// allocating: canonical junctions, equalities, negations and sums, including negated
// summands. Sums with duplicate or unordered summands, or width-1 negations, still change.
static void test_unchanged_reduce_reports_failed() {
    ast_manager m;
    reg_decl_plugins(m);
    rewrite_arena a(m);
    arena::rewrite_builder b(a);
    arena::basic_rewriter basic(b);
    arena::bv_rewriter bv(b);
    auto* s = m.mk_bool_sort();
    auto p = a.mk_var(0, s), q = a.mk_var(1, s);
    auto x = a.mk_var(2, b.bv.mk_sort(8)), y = a.mk_var(3, b.bv.mk_sort(8));
    auto u = a.mk_var(4, b.bv.mk_sort(1)), v = a.mk_var(5, b.bv.mk_sort(1));
    auto ordered = [&](arena::node_id l, arena::node_id r) {
        return b.compare(l, r) < 0 ? std::make_pair(l, r) : std::make_pair(r, l);
    };
    auto [p0, p1] = ordered(p, q);
    auto [x0, x1] = ordered(x, y);
    auto [u0, u1] = ordered(u, v);
    vector<arena::node_id> unchanged = {
        b.mk_basic(OP_OR, {p0, p1}), b.mk_basic(OP_AND, {p, q}), b.mk_basic(OP_NOT, {p}),
    };
    auto neg_x1 = b.mk_bv(OP_BNEG, {x1});
    auto sum = b.mk_bv(OP_BADD, {x0, x1});
    auto [n0, n1] = ordered(x0, neg_x1);
    auto ordered_negated_sum = b.mk_bv(OP_BADD, {n0, n1});
    auto [e0, e1] = ordered(x, y);
    unchanged.push_back(b.mk_basic(OP_EQ, {e0, e1}));
    arena::node_id result;
    for (auto n : unchanged) {
        auto nodes = a.num_nodes();
        ENSURE(basic.reduce(n, result).first == BR_FAILED && a.num_nodes() == nodes);
    }
    for (auto n : {sum, ordered_negated_sum}) {
        auto nodes = a.num_nodes();
        ENSURE(bv.reduce(n, result).first == BR_FAILED && a.num_nodes() == nodes);
    }
    // These still rewrite.
    ENSURE(basic.reduce(b.mk_basic(OP_NOT, {b.mk_basic(OP_NOT, {p})}), result).first != BR_FAILED && result == p);
    // N8.7: arena_sort_changed_only and arena_merge_clauses are on by default, so a reordered
    // clause is merged into the earlier kept clause over the same operands.
    ENSURE(basic.reduce(b.mk_basic(OP_OR, {p1, p0}), result).first != BR_FAILED && result == unchanged[0]);
    // With arena_sort_changed_only off, a reordered disjunction is rebuilt sorted (pre-N8.7).
    {
        arena::basic_rewriter sorted(b);
        params_ref off;
        off.set_bool("arena_sort_changed_only", false);
        sorted.updt_params(off);
        ENSURE(sorted.reduce(b.mk_basic(OP_OR, {p1, p0}), result).first != BR_FAILED && b.equal(result, unchanged[0]));
    }
    // With arena_sort_changed_only (a2t28, default) an existing disjunction is not rebuilt only
    // to reorder it; one built anyway, such as after dropping a duplicate, is still sorted. A
    // fresh rewriter has no kept clauses yet.
    {
        arena::basic_rewriter basic(b);
        params_ref keep;
        ENSURE(basic.reduce(b.mk_basic(OP_OR, {p1, p0}), result).first == BR_FAILED);
        // N8.4 arena_merge_clauses: the first kept clause over {p0, p1} is (or p1 p0). A clause
        // rebuilt after dropping a duplicate, and a later clause over the same operands in another
        // order, are merged into it instead of building or keeping another node.
        auto first = b.mk_basic(OP_OR, {p1, p0});
        ENSURE(basic.reduce(b.mk_basic(OP_OR, {p1, p0, p1}), result).first != BR_FAILED && result == first);
        ENSURE(basic.reduce(unchanged[0], result).first != BR_FAILED && result == first);
        // A clause over other operands is not merged.
        auto other = b.mk_basic(OP_OR, {p0, b.negate(p1)});
        ENSURE(basic.reduce(other, result).first == BR_FAILED);
        keep.set_bool("arena_merge_clauses", false);
        basic.updt_params(keep);
        ENSURE(basic.reduce(unchanged[0], result).first == BR_FAILED);
        // Without merging (a2t28), a clause built anyway is sorted.
        ENSURE(basic.reduce(b.mk_basic(OP_OR, {p1, p0, p1}), result).first != BR_FAILED && b.equal(result, unchanged[0]));
        basic.updt_params(params_ref());
    }
    ENSURE(bv.reduce(b.mk_bv(OP_BADD, {x1, x0}), result).first != BR_FAILED && b.equal(result, sum));
    ENSURE(bv.reduce(b.mk_bv(OP_BADD, {x, x}), result).first != BR_FAILED);
    ENSURE(bv.reduce(b.mk_bv(OP_BADD, {x, b.mk_bv(OP_BNEG, {x})}), result).first != BR_FAILED);
    rational zero;
    ENSURE(b.bv_numeral(result, zero) && zero.is_zero());
    // At width one, -v is v, so the negation is rewritten away.
    ENSURE(bv.reduce(b.mk_bv(OP_BADD, {u0, b.mk_bv(OP_BNEG, {u1})}), result).first != BR_FAILED);
}

// The cheap pre-check in BV equation normalization leaves only equations without
// numerals, products or equal summands unchanged; the others still normalize.
static void test_bv_eq_normalization_precheck() {
    ast_manager m;
    reg_decl_plugins(m);
    bv_util bv(m);
    expr_ref x(m.mk_const("precheck_x", bv.mk_sort(8)), m), y(m.mk_const("precheck_y", bv.mk_sort(8)), m),
        z(m.mk_const("precheck_z", bv.mk_sort(8)), m), result(m);
    arena_rewriter rw(m);
    expr_ref one(bv.mk_numeral(1, 8), m), xy(bv.mk_bv_add(x, y), m), x1(bv.mk_bv_add(x, one), m);
    expr_ref commuted(m.mk_eq(xy, bv.mk_bv_add(y, x)), m), cancel(m.mk_eq(xy, bv.mk_bv_add(x, z)), m),
        offset(m.mk_eq(x1, y), m), plain(m.mk_eq(xy, z), m);
    rw(commuted, result);
    ENSURE(m.is_true(result));
    rw(cancel, result);
    ENSURE(m.is_eq(result) && !occurs(x, result));
    rw(offset, result);
    ENSURE(!occurs(x1, result));
    rw(plain, result);
    ENSURE(m.is_eq(result) && occurs(x, result) && occurs(y, result) && occurs(z, result));
}

// Sorting a wide disjunction compares operands that differ along a chain of first
// differing children, like the large disjunctions of conjunctions in mcm. The operands'
// preorder keys decide these comparisons without walking the rows again.
static void test_compare_first_child_fast_path() {
    ast_manager m;
    reg_decl_plugins(m);
    unsigned const count = 200;
    sort* b = m.mk_bool_sort();
    func_decl_ref f(m.mk_func_decl(symbol("fast_compare_f"), b, b), m);
    func_decl_ref g(m.mk_func_decl(symbol("fast_compare_g"), b, b), m);
    expr_ref q(m.mk_const("fast_compare_q", b), m);
    expr_ref_vector conjunctions(m), reversed(m);
    for (unsigned i = 0; i < count; ++i) {
        expr_ref p(m.mk_const(symbol(("fast_compare_p" + std::to_string(i)).c_str()), b), m);
        expr_ref gp(m.mk_app(g, p.get()), m);
        conjunctions.push_back(m.mk_and(m.mk_app(f, gp.get()), q));
    }
    for (unsigned i = count; i-- > 0;) reversed.push_back(conjunctions.get(i));
    expr_ref disjunction(m.mk_or(reversed.size(), reversed.data()), m), result(m);
    // An unchanged disjunction is kept in input order by default (N8.7); sort it here.
    params_ref sort_all;
    sort_all.set_bool("arena_sort_changed_only", false);
    arena_rewriter rw(m, sort_all);
    rw(disjunction, result);
    ENSURE(m.is_or(result) && to_app(result)->get_num_args() == count);
    for (unsigned i = 0; i < count; ++i) ENSURE(to_app(result)->get_arg(i) == conjunctions.get(i));
    statistics st;
    rw.collect_statistics(st);
    double pairs = 0, walks = 0;
    for (unsigned i = 0; i < st.size(); ++i) {
        if (std::string(st.get_key(i)) == "arena.comparison-pairs") pairs = st.get_double_value(i);
        if (std::string(st.get_key(i)) == "arena.comparison-walks") walks = st.get_double_value(i);
    }
    ENSURE(pairs < count && walks == 0);
}

// arena-simplify discards its rewriter, with the open batch, at the end of each
// application instead of rolling the batch back; later applications and statistics
// still work.
static void test_arena_simplify_tactic_discard() {
    ast_manager m;
    reg_decl_plugins(m);
    bv_util bv(m);
    sort* s = bv.mk_sort(8);
    expr_ref x(m.mk_const("discard_x", s), m), y(m.mk_const("discard_y", s), m), zero(bv.mk_numeral(0, 8), m);
    expr_ref sum(bv.mk_bv_add(x, zero), m);
    expr_ref formula(m.mk_eq(sum, y), m), expected(m.mk_eq(x, y), m);
    tactic_ref t = mk_arena_simplify_tactic(m, params_ref());
    for (unsigned round = 0; round < 2; ++round) {
        goal_ref g = alloc(goal, m);
        g->assert_expr(formula);
        goal_ref_buffer result;
        (*t)(g, result);
        ENSURE(result.size() == 1 && result[0]->size() == 1 && result[0]->form(0) == expected);
        statistics st;
        t->collect_statistics(st);
        double allocations = 0;
        for (unsigned i = 0; i < st.size(); ++i)
            if (std::string(st.get_key(i)) == "arena.allocations") allocations = st.get_double_value(i);
        ENSURE(allocations > 0);
    }
}

// Arena rewriting must not enlarge a goal. A signed comparison against a literal grows by one
// node. When the rewrites together enlarge the goal, arena-simplify keeps the growing formulas
// and still applies a shrinking rewrite; when they do not (here they decide the goal), all are
// kept. arena-pipeline returns its input when its result is larger. arena_no_expand=false
// restores the unguarded results.
static void test_arena_tactics_no_expand() {
    ast_manager m;
    reg_decl_plugins(m);
    bv_util bv(m);
    arith_util arith(m);
    sort* s = bv.mk_sort(32);
    expr_ref a(m.mk_const("no_expand_a", s), m), x(m.mk_const("no_expand_x", s), m), y(m.mk_const("no_expand_y", s), m);
    expr_ref grows(bv.mk_slt(bv.mk_numeral(10, 32), a), m);
    expr_ref_vector growing(m);
    for (unsigned k = 0; k < 3; ++k) growing.push_back(bv.mk_slt(bv.mk_numeral(10 + k, 32), a));
    expr_ref shrinks(m.mk_eq(bv.mk_bv_add(x, bv.mk_numeral(0, 32)), y), m), shrunk(m.mk_eq(x, y), m);
    expr_ref n(m.mk_const("no_expand_n", arith.mk_int()), m), d(m.mk_const("no_expand_d", arith.mk_int()), m);
    expr_ref lt(arith.mk_lt(n, d), m), d_le_n(arith.mk_le(d, n), m);
    for (bool guard : {true, false}) {
        params_ref p;
        p.set_bool("arena_no_expand", guard);
        tactic_ref simp = mk_arena_simplify_tactic(m, p);
        goal_ref g = alloc(goal, m);
        for (expr* e : growing) g->assert_expr(e);
        g->assert_expr(shrinks);
        unsigned before = g->num_exprs();
        goal_ref_buffer result;
        (*simp)(g, result);
        ENSURE(result.size() == 1 && result[0]->size() == 4);
        ENSURE(result[0]->form(3) == shrunk);
        for (unsigned k = 0; k < 3; ++k) ENSURE((result[0]->form(k) == growing.get(k)) == guard);
        ENSURE((result[0]->num_exprs() <= before) == guard);

        goal_ref decided = alloc(goal, m);
        decided->assert_expr(lt);
        decided->assert_expr(d_le_n);
        result.reset();
        (*simp)(decided, result);
        ENSURE(result.size() == 1 && result[0]->inconsistent());

        tactic_ref pipe = mk_arena_pipeline_tactic(m, p);
        goal_ref h = alloc(goal, m);
        h->assert_expr(grows);
        before = h->num_exprs();
        result.reset();
        (*pipe)(h, result);
        ENSURE(result.size() == 1);
        ENSURE((result[0]->num_exprs() <= before) == guard);
        ENSURE(!guard || (result[0]->size() == 1 && result[0]->form(0) == grows));
    }

    // Pure arithmetic goals are not guarded: flattening a shared nested sum grows the DAG but
    // is the form the arithmetic solver needs (QF_LIA rings: 0.4 s legacy, timeout guarded).
    {
        params_ref p;
        p.set_bool("arena_no_expand", true);
        expr_ref_vector vs(m);
        for (unsigned k = 0; k < 4; ++k)
            vs.push_back(m.mk_const(symbol(("no_expand_v" + std::to_string(k)).c_str()), arith.mk_int()));
        expr_ref inner(arith.mk_sub(arith.mk_add(vs.get(0), vs.get(1)), vs.get(2)), m);
        expr_ref outer(arith.mk_sub(arith.mk_add(inner, vs.get(3)), arith.mk_int(1)), m);
        goal_ref g = alloc(goal, m);
        g->assert_expr(arith.mk_le(outer, arith.mk_int(7)));
        g->assert_expr(arith.mk_ge(arith.mk_add(inner, inner), arith.mk_int(3)));
        expr_ref_vector inputs(m);
        for (unsigned i = 0; i < g->size(); ++i) inputs.push_back(g->form(i));
        goal_ref_buffer result;
        tactic_ref simp = mk_arena_simplify_tactic(m, p);
        (*simp)(g, result);
        ENSURE(result.size() == 1 && result[0]->size() == 2);
        for (unsigned i = 0; i < 2; ++i) ENSURE(result[0]->form(i) != inputs.get(i));
    }

    // The bit-blaster needs the _i division forms: the guard must not keep any formula that
    // still contains a regular division, including divisions shared between formulas.
    expr_ref q(bv.mk_bv_udiv(x, y), m);
    expr_ref_vector divs(m);
    divs.push_back(bv.mk_ult(q, a));
    divs.push_back(bv.mk_slt(bv.mk_numeral(10, 32), q));
    divs.push_back(bv.mk_ult(a, bv.mk_bv_urem(y, x)));
    divs.push_back(bv.mk_slt(a, bv.mk_bv_sdiv(x, a)));
    // With blast_distinct (as the QF_BV tactic sets it) distinct must be removed too: goal2sat
    // rejects it. Binary distinct is otherwise kept, as (not (= x y)) is one node larger.
    expr* pair[2] = {x, y};
    expr* triple[3] = {x, y, a};
    divs.push_back(m.mk_distinct(2, pair));
    divs.push_back(m.mk_distinct(3, triple));
    for (bool guard : {true, false}) {
        params_ref p;
        p.set_bool("arena_no_expand", guard);
        p.set_bool("blast_distinct", true);
        tactic_ref simp = mk_arena_simplify_tactic(m, p);
        goal_ref g = alloc(goal, m);
        for (expr* e : growing) g->assert_expr(e);
        for (expr* e : divs) g->assert_expr(e);
        goal_ref_buffer result;
        (*simp)(g, result);
        ENSURE(result.size() == 1);
        bool division = false;
        expr_mark visited;
        ptr_vector<expr> todo;
        for (unsigned i = 0; i < result[0]->size(); ++i) todo.push_back(result[0]->form(i));
        while (!todo.empty()) {
            expr* e = todo.back();
            todo.pop_back();
            if (visited.is_marked(e)) continue;
            visited.mark(e, true);
            division |= bv.is_bv_udiv(e) || bv.is_bv_urem(e) || bv.is_bv_sdiv(e) || m.is_distinct(e);
            if (is_app(e)) todo.append(to_app(e)->get_num_args(), to_app(e)->get_args());
        }
        ENSURE(!division);
    }
}

// Under a process memory limit, arena_memory_budget percent of it bounds arena rewriting
// (ARENA2_PLAN.md N8.2). A goal that would not fit is kept unchanged and counted instead of
// running out of memory, which exits; 0 or 100 disables the budget.
static void test_arena_tactics_memory_budget() {
    ast_manager m;
    reg_decl_plugins(m);
    bv_util bv(m);
    sort* s = bv.mk_sort(32);
    expr_ref x(m.mk_const("budget_x", s), m), y(m.mk_const("budget_y", s), m);
    expr_ref shrinks(m.mk_eq(bv.mk_bv_add(x, bv.mk_numeral(0, 32)), y), m), shrunk(m.mk_eq(x, y), m);
    struct restore_limit {
        size_t old = memory::get_max_size();
        ~restore_limit() { memory::set_max_size(old); }
    } restore;
    memory::set_max_size(static_cast<size_t>(memory::get_allocation_size()) + (256u << 20));
    auto stat = [](tactic& t, char const* key) {
        statistics st;
        t.collect_statistics(st);
        for (unsigned i = 0; i < st.size(); ++i)
            if (std::string(st.get_key(i)) == key)
                return st.is_uint(i) ? static_cast<double>(st.get_uint_value(i)) : st.get_double_value(i);
        return 0.0;
    };
    for (unsigned percent : {1u, 0u, 100u}) {
        bool declines = percent == 1;
        params_ref p;
        p.set_uint("arena_memory_budget", percent);
        tactic_ref simp = mk_arena_simplify_tactic(m, p);
        goal_ref g = alloc(goal, m);
        g->assert_expr(shrinks);
        goal_ref_buffer result;
        (*simp)(g, result);
        ENSURE(result.size() == 1 && result[0]->size() == 1);
        ENSURE(result[0]->form(0) == (declines ? shrinks.get() : shrunk.get()));
        ENSURE(stat(*simp, "arena-simplify.memory-declines") == (declines ? 1 : 0));

        tactic_ref pipe = mk_arena_pipeline_tactic(m, p);
        goal_ref h = alloc(goal, m);
        h->assert_expr(shrinks);
        result.reset();
        (*pipe)(h, result);
        ENSURE(result.size() == 1);
        // Without the budget, solve-eqs may also eliminate the equation.
        ENSURE(!declines || (result[0]->size() == 1 && result[0]->form(0) == shrinks));
        ENSURE(declines || result[0]->size() == 0 || result[0]->form(0) != shrinks);
        ENSURE(stat(*pipe, "arena-pipeline.memory-declines") == (declines ? 1 : 0));
    }
}

// A processed request's query uses are read through its result, so kept batch work also
// keeps the marks of shared results. Otherwise a later formula decomposed the shared sum,
// which unbatched rewriting keeps intact.
static void test_batch_keeps_shared_marks() {
    ast_manager m;
    reg_decl_plugins(m);
    bv_util bv(m);
    sort* s = bv.mk_sort(8);
    sort* domain[] = {s, s};
    func_decl_ref f(m.mk_func_decl(symbol("batch_mark_f"), 2, domain, s), m);
    expr_ref chain(m.mk_const("batch_mark_x", s), m), zero(bv.mk_numeral(0, 8), m), five(bv.mk_numeral(5, 8), m);
    for (unsigned i = 0; i < 20; ++i) {
        expr_ref c(m.mk_const(symbol(("batch_mark_c" + std::to_string(i)).c_str()), s), m);
        expr_ref sum(bv.mk_bv_add(c, zero), m);
        expr* args[] = {chain.get(), sum.get()};
        chain = m.mk_app(f.get(), 2u, args);
    }
    expr_ref shared(bv.mk_bv_add(chain, five), m);
    expr_ref_vector formulas(m);
    for (unsigned j = 0; j < 10; ++j) {
        expr_ref y(m.mk_const(symbol(("batch_mark_y" + std::to_string(j)).c_str()), s), m);
        formulas.push_back(m.mk_eq(shared, y));
    }
    auto peak_undo = [](arena_rewriter const& rw) {
        statistics st;
        rw.collect_statistics(st);
        for (unsigned i = 0; i < st.size(); ++i)
            if (std::string(st.get_key(i)) == "arena.peak-undo-bytes") return st.get_double_value(i);
        return 0.0;
    };
    double undo_kept = 0, undo_dropped = 0;
    auto run = [&](bool batch, expr_ref_vector& results, bool keep_undo = true) {
        arena_rewriter rw(m);
        rw.set_query_roots(formulas.size(), formulas.data());
        if (batch) rw.begin_batch(keep_undo);
        for (expr* e : formulas) {
            expr_ref r(m);
            rw(e, r);
            results.push_back(r);
        }
        (keep_undo ? undo_kept : undo_dropped) = peak_undo(rw);
        if (batch && keep_undo) rw.end_batch();
        if (batch && !keep_undo) {
            bool rejected = false;
            try { rw.end_batch(); } catch (std::logic_error const&) { rejected = true; }
            ENSURE(rejected);
        }
    };
    expr_ref_vector plain(m), batched(m), permanent(m);
    run(false, plain);
    run(true, batched);
    run(true, permanent, false);
    for (unsigned i = 0; i < plain.size(); ++i) ENSURE(plain.get(i) == batched.get(i));
    // Without undo (arena-simplify) the results are the same, and each formula drops the
    // journal of the work kept before it.
    for (unsigned i = 0; i < plain.size(); ++i) ENSURE(plain.get(i) == permanent.get(i));
    ENSURE(undo_dropped > 0 && undo_dropped < undo_kept);

    // Checkpoints taken before the journal was dropped no longer validate; new ones do.
    rewrite_arena a(m);
    auto before = a.mark();
    func_decl_ref fx(m.mk_const_decl("forget_x", s), m), fy(m.mk_const_decl("forget_y", s), m);
    auto x = a.mk_app(fx, 0, nullptr);
    a.forget_undo();
    bool stale = false;
    try { a.rollback(before); } catch (std::invalid_argument const&) { stale = true; }
    ENSURE(stale && a.contains(x));
    auto after = a.mark();
    a.mk_app(fy, 0, nullptr);
    a.rollback(after);
    ENSURE(a.contains(x) && a.check_invariant());
    a.push();
    bool scoped = false;
    try { a.forget_undo(); } catch (std::logic_error const&) { scoped = true; }
    ENSURE(scoped);
    a.pop();
}

static unsigned dag_aware_size(ast_manager& m, expr* formula, bool dag_aware) {
    params_ref p;
    p.set_bool("arena_dag_aware", dag_aware);
    arena_rewriter rw(m, p);
    rw.set_query_roots(1, &formula);
    expr_ref r(m);
    rw(formula, r);
    return get_num_exprs(r);
}

// Rewrites the formulas as one batch over shared query roots, as the simplifier tactic does
// for the formulas of a goal, and counts the DAG of the results.
static unsigned dag_aware_batch_size(ast_manager& m, expr_ref_vector const& formulas, bool dag_aware) {
    params_ref p;
    p.set_bool("arena_dag_aware", dag_aware);
    arena_rewriter rw(m, p);
    rw.set_query_roots(formulas.size(), formulas.data());
    rw.begin_batch();
    expr_ref_vector results(m);
    for (expr* e : formulas) {
        expr_ref r(m);
        rw(e, r);
        results.push_back(r);
    }
    rw.end_batch();
    return get_num_exprs(m.mk_and(results));
}

// arena_aig_rules: the two-level AIG rules of aig.cpp in n-ary junctions.
static void test_aig_junction_rules() {
    ast_manager m;
    reg_decl_plugins(m);
    expr_ref x(m.mk_const("aig_x", m.mk_bool_sort()), m), y(m.mk_const("aig_y", m.mk_bool_sort()), m),
        z(m.mk_const("aig_z", m.mk_bool_sort()), m), w(m.mk_const("aig_w", m.mk_bool_sort()), m);
    expr_ref nx(m.mk_not(x), m), ny(m.mk_not(y), m);
    auto rewrite = [&](expr* e, bool aig) {
        expr_ref pinned(e, m);
        params_ref p;
        p.set_bool("arena_aig_rules", aig);
        arena_rewriter rw(m, p);
        rw.set_query_roots(1, &e);
        expr_ref r(m);
        rw(e, r);
        return r;
    };
    auto same = [&](expr* input, expr* expected) {
        expr_ref pinned_input(input, m), pinned_expected(expected, m);
        expr_ref r = rewrite(input, true), e = rewrite(expected, true);
        // A rebuilt disjunction is sorted, an unchanged one keeps its order: compare operand sets.
        auto operands = [&](expr* t) {
            ptr_vector<expr> args;
            if (is_app(t)) for (expr* arg : *to_app(t)) args.push_back(arg);
            std::sort(args.begin(), args.end(), [](expr* a, expr* b) { return a->get_id() < b->get_id(); });
            return args;
        };
        bool ok = r.get() == e.get() ||
            (is_app(r) && is_app(e) && to_app(r)->get_decl() == to_app(e)->get_decl() && operands(r) == operands(e));
        if (!ok) std::cerr << mk_pp(input, m) << "\n -> " << r << "\nexpected " << e << "\n";
        ENSURE(ok);
    };
    // Substitution: a sibling literal removes its complement from a clause.
    expr_ref clause(m.mk_or(nx, y, z), m);
    expr_ref strengthen(m.mk_and(x, clause), m);
    same(strengthen, m.mk_and(x, m.mk_or(y, z)));
    // Off, the clause is kept.
    ENSURE(get_num_exprs(rewrite(strengthen, false)) > get_num_exprs(rewrite(strengthen, true)));
    // A negated conjunction loses a literal that holds, and is absorbed by a refuted one.
    same(m.mk_and(x, m.mk_not(m.mk_and(x, y, z))), m.mk_and(x, m.mk_not(m.mk_and(y, z))));
    same(m.mk_and(x, m.mk_not(m.mk_and(nx, y))), x);
    // Collapsing to one literal enables the next round: x and (~x or y) and (~y or z) -> x, y, z.
    same(m.mk_and(x, m.mk_or(nx, y), m.mk_or(ny, z)), m.mk_and(x, y, z));
    // Binary resolution, in both forms.
    same(m.mk_and(m.mk_or(x, y), m.mk_or(x, ny)), x);
    same(m.mk_and(m.mk_not(m.mk_and(x, y)), m.mk_not(m.mk_and(x, ny))), nx);
    // Dual rules under or.
    same(m.mk_or(x, m.mk_and(nx, y, z)), m.mk_or(x, m.mk_and(y, z)));
    same(m.mk_or(x, m.mk_and(nx, y)), m.mk_or(x, y));
    // A shared clause is not rebuilt smaller: the result is no larger than without the rules.
    expr_ref shared(m.mk_and(m.mk_or(x, w), m.mk_or(m.mk_and(x, clause), m.mk_and(w, clause))), m);
    ENSURE(get_num_exprs(rewrite(shared, true)) <= get_num_exprs(rewrite(shared, false)));
}

// The bit-level view of a shared 1-bit conjunction chain is built while reducing, so its
// parents are not yet query uses. A conjunction read again by a later parent is shared
// and is not flattened into it (legacy flattening copies every prefix: quadratic edges).
static void test_bit_conjunction_chain_stays_shared() {
    ast_manager m;
    reg_decl_plugins(m);
    bv_util bv(m);
    unsigned const n = 30;
    expr_ref v(m.mk_const("chain_v", bv.mk_sort(n + 2)), m), one(bv.mk_numeral(1, 1), m);
    auto bit = [&](unsigned i) { return expr_ref(bv.mk_extract(i, i, v), m); };
    expr_ref prefix(bv.mk_bv_and(bv.mk_bv_not(bit(0)), bv.mk_bv_not(bit(1))), m);
    expr_ref_vector conjuncts(m);
    for (unsigned k = 2; k < n; ++k) {
        prefix = bv.mk_bv_and(prefix, bv.mk_bv_not(bit(k)));
        conjuncts.push_back(m.mk_eq(one, bv.mk_bv_or(prefix, bit(n + (k & 1)))));
    }
    expr_ref formula(m.mk_and(conjuncts), m);
    unsigned shared = dag_aware_size(m, formula, true), flattened = dag_aware_size(m, formula, false);
    ENSURE(2 * shared < flattened);
}

// A revisit that forwards a child's own rewritten result, (bvor 0 t) -> t, keeps that
// result's single use: marking it shared blocked folding (bvand c1 t) with t = (bvand x c2).
static void test_forwarded_child_stays_private() {
    ast_manager m;
    reg_decl_plugins(m);
    bv_util bv(m);
    expr_ref x(m.mk_const("fwd_x", bv.mk_sort(32)), m);
    expr_ref inner(bv.mk_bv_and(bv.mk_numeral(rational("4278255615"), 32), x), m);
    expr_ref forwarded(bv.mk_bv_or(bv.mk_numeral(rational(0), 32), inner), m);
    expr_ref outer(bv.mk_bv_and(bv.mk_numeral(rational(0x00ffffff), 32), forwarded), m);
    expr_ref formula(m.mk_eq(outer, bv.mk_numeral(rational(1), 32)), m);
    params_ref p;
    p.set_bool("arena_dag_aware", true);
    arena_rewriter rw(m, p);
    expr* root = formula;
    rw.set_query_roots(1, &root);
    expr_ref r(m);
    rw(formula, r);
    expr *lhs = nullptr, *rhs = nullptr;
    ENSURE(m.is_eq(r, lhs, rhs));
    if (bv.is_numeral(lhs)) std::swap(lhs, rhs);
    rational mask;
    bool folded = bv.is_bv_and(lhs) && to_app(lhs)->get_num_args() == 2 &&
        ((bv.is_numeral(to_app(lhs)->get_arg(0), mask) || bv.is_numeral(to_app(lhs)->get_arg(1), mask)) && mask == rational(0xffff));
    if (!folded) std::cerr << "forwarded child: " << mk_pp(r, m) << "\n";
    ENSURE(folded);
}

// Two chain links rebuilt to the same node, (and true false), make it shared, so the second
// link's parent cannot flatten it; it must then be reduced where it was rebuilt.
// (or q (and r (and s (and true (or S (and d (and true S))))))) with S = (and false d) is q.
static void test_shared_chain_link_is_reduced() {
    ast_manager m;
    reg_decl_plugins(m);
    expr_ref d(m.mk_const("link_d", m.mk_bool_sort()), m), q(m.mk_const("link_q", m.mk_bool_sort()), m);
    expr_ref r(m.mk_const("link_r", m.mk_bool_sort()), m), s(m.mk_const("link_s", m.mk_bool_sort()), m);
    expr_ref shared(m.mk_and(m.mk_false(), d), m);
    expr_ref inner(m.mk_and(m.mk_true(), m.mk_or(shared, m.mk_and(d, m.mk_and(m.mk_true(), shared)))), m);
    expr_ref formula(m.mk_or(q, m.mk_and(r, m.mk_and(s, inner))), m);
    params_ref p;
    p.set_bool("arena_dag_aware", true);
    arena_rewriter rw(m, p);
    expr* root = formula;
    rw.set_query_roots(1, &root);
    expr_ref result(m);
    rw(formula, result);
    if (result != q) std::cerr << "shared chain link: " << mk_pp(result, m) << "\n";
    ENSURE(result == q);
}

// Like legacy poly_rewriter with som, products of sums expand to sums of monomials, so the
// distributivity identity a*b + a*c = a*(b + c) is proved by rewriting.
static void test_bv_som_distributes() {
    ast_manager m;
    reg_decl_plugins(m);
    bv_util bv(m);
    expr_ref a(m.mk_const("som_a", bv.mk_sort(17)), m), b(m.mk_const("som_b", bv.mk_sort(17)), m);
    expr_ref c(m.mk_const("som_c", bv.mk_sort(17)), m);
    expr_ref lhs(bv.mk_bv_add(bv.mk_bv_mul(a, b), bv.mk_bv_mul(a, c)), m);
    expr_ref rhs(bv.mk_bv_mul(a, bv.mk_bv_add(b, c)), m);
    expr_ref fml(m.mk_eq(lhs, rhs), m);
    params_ref p;
    p.set_bool("som", true);
    arena_rewriter rw(m, p);
    expr_ref result(m);
    rw(fml, result);
    if (!m.is_true(result)) std::cerr << "som distribution: " << mk_pp(result, m) << "\n";
    ENSURE(m.is_true(result));
    arena_rewriter plain(m, params_ref());
    plain(rhs, result);
    ENSURE(bv.is_bv_mul(result));
    // (bvlshr a a) --> 0 and ~(-a) --> a - 1, as legacy.
    plain(m.mk_eq(bv.mk_bv_lshr(a, a), bv.mk_numeral(rational(0), 17)), result);
    ENSURE(m.is_true(result));
    plain(m.mk_eq(bv.mk_bv_not(bv.mk_bv_neg(a)), bv.mk_bv_sub(a, bv.mk_numeral(rational(1), 17))), result);
    if (!m.is_true(result)) std::cerr << "not-neg: " << mk_pp(result, m) << "\n";
    ENSURE(m.is_true(result));
    // hoist_mul: a*b + a*c --> a*(b + c).
    params_ref hp;
    hp.set_bool("hoist_mul", true);
    arena_rewriter hoist(m, hp);
    hoist(lhs, result);
    if (!bv.is_bv_mul(result)) std::cerr << "hoist_mul: " << mk_pp(result, m) << "\n";
    ENSURE(bv.is_bv_mul(result));
}

// A shared sum stays opaque to collect; like legacy flattening, its summands still cancel
// ((bvsub (bvadd x 16) x) --> 16) and merge offsets ((bvadd (bvadd x 1) 1) --> (bvadd x 2)).
static void test_shared_sum_cancels() {
    ast_manager m;
    reg_decl_plugins(m);
    bv_util bv(m);
    auto c = [&](char const* name) { return expr_ref(m.mk_const(name, bv.mk_sort(32)), m); };
    auto n = [&](unsigned v) { return expr_ref(bv.mk_numeral(rational(v), 32), m); };
    expr_ref x = c("sum_x"), y = c("sum_y"), z = c("sum_z"), w = c("sum_w");
    expr_ref s(bv.mk_bv_add(x, n(16)), m), t(bv.mk_bv_add(x, n(1)), m);
    expr_ref_vector fmls(m);
    fmls.push_back(m.mk_eq(y, bv.mk_bv_sub(s, x)));
    fmls.push_back(m.mk_eq(z, s));
    fmls.push_back(m.mk_eq(w, bv.mk_bv_add(t, n(1))));
    fmls.push_back(m.mk_eq(z, bv.mk_bv_mul(t, y)));
    params_ref p;
    p.set_bool("arena_dag_aware", true);
    arena_rewriter rw(m, p);
    rw.set_query_roots(fmls.size(), fmls.data());
    expr_ref result(m);
    rw(fmls.get(0), result);
    if (result != m.mk_eq(y, n(16))) std::cerr << "shared sum cancel: " << mk_pp(result, m) << "\n";
    ENSURE(result == m.mk_eq(y, n(16)) || result == m.mk_eq(n(16), y));
    rw(fmls.get(2), result);
    expr_ref merged(bv.mk_bv_add(x, n(2)), m), merged2(bv.mk_bv_add(n(2), x), m);
    expr_ref solved(m.mk_eq(x, bv.mk_bv_add(w, n(0xfffffffe))), m);
    bool ok = result == m.mk_eq(w, merged) || result == m.mk_eq(w, merged2) || result == solved;
    if (!ok) std::cerr << "shared sum merge: " << mk_pp(result, m) << "\n";
    ENSURE(ok);
}

// Shift-and-subtract popcount: v(k+1) = ite(c, v(k) >> 1, v(k)) and s(k+1) =
// ite(c, s(k) - v(k+1), s(k)). The shift lowers to an extract of v(k), which legacy
// rewriting pushes into the shared ite, building a new ite per level and width.
static void test_extract_keeps_shared_ite() {
    ast_manager m;
    reg_decl_plugins(m);
    bv_util bv(m);
    unsigned const w = 24;
    expr_ref v(m.mk_const("shift_x", bv.mk_sort(w)), m), zero(bv.mk_numeral(0, w), m), one(bv.mk_numeral(1, w), m);
    expr_ref s(v), bit_one(bv.mk_numeral(1, 1), m), bit_zero(bv.mk_numeral(0, 1), m);
    for (unsigned k = 0; k < w; ++k) {
        expr_ref c(m.mk_eq(bit_one, m.mk_ite(m.mk_not(m.mk_eq(v, zero)), bit_one, bit_zero)), m);
        v = m.mk_ite(c, bv.mk_bv_lshr(v, one), v);
        s = m.mk_ite(c, bv.mk_bv_sub(s, v), s);
    }
    expr_ref formula(m.mk_eq(s, m.mk_const("shift_y", bv.mk_sort(w))), m);
    unsigned shared = dag_aware_size(m, formula, true), pushed = dag_aware_size(m, formula, false);
    ENSURE(3 * shared < pushed);
}

// push_ite_bv lifts a conditional only out of binary applications, like legacy unify_core:
// lifting it out of unary extracts undid extract's distribution over single-use conditionals.
static void test_push_ite_skips_unary() {
    ast_manager m;
    reg_decl_plugins(m);
    bv_util bv(m);
    expr_ref x(m.mk_const("pushx", bv.mk_sort(32)), m), y(m.mk_const("pushy", bv.mk_sort(32)), m);
    expr_ref c(m.mk_const("pushc", m.mk_bool_sort()), m), z(m.mk_const("pushz", bv.mk_sort(8)), m);
    expr_ref choice(m.mk_ite(c, bv.mk_extract(7, 0, x), bv.mk_extract(7, 0, y)), m);
    expr_ref source(m.mk_eq(z, choice), m);
    params_ref p;
    p.set_bool("push_ite_bv", true);
    check(m, source, source, p);
    expr_ref one(bv.mk_numeral(1, 32), m);
    expr_ref sum(m.mk_ite(c, bv.mk_bv_add(x, one), bv.mk_bv_add(y, one)), m);
    expr_ref pushed(m.mk_eq(m.mk_const("pushw", bv.mk_sort(32)), sum), m);
    check(m, pushed, nullptr, p);
}

// Legacy bv product rules that QF_BV relies on: shifts are hoisted out of products
// (mk_mul_hoist), and a constant multiple of a single-use sum distributes within a sum.
static void test_bv_mul_normal_forms() {
    ast_manager m;
    reg_decl_plugins(m);
    bv_util bv(m);
    sort_ref s32(bv.mk_sort(32), m);
    expr_ref s(m.mk_const("mul_s", s32), m), t(m.mk_const("mul_t", s32), m), x(m.mk_const("mul_x", s32), m);
    expr_ref lhs(bv.mk_bv_mul(t, bv.mk_bv_mul(s, bv.mk_bv_shl(s, t))), m);
    expr_ref rhs(bv.mk_bv_mul(s, bv.mk_bv_mul(s, bv.mk_bv_shl(t, t))), m);
    check(m, m.mk_eq(lhs, rhs), m.mk_true());
    expr_ref three(bv.mk_numeral(3, 32), m), one(bv.mk_numeral(1, 32), m);
    expr_ref nested(bv.mk_bv_add(bv.mk_bv_mul(three, bv.mk_bv_add(x, one)), t), m);
    expr_ref flat(bv.mk_bv_add(bv.mk_bv_add(bv.mk_bv_mul(three, x), t), three), m);
    check(m, m.mk_eq(nested, flat), m.mk_true());
}

// squash_store (N10.1) rebuilds the stores above an overwritten one. When that chain is
// also read elsewhere, squashing copies it, so DAG-aware rewriting keeps the shared chain.
static void test_squash_store_keeps_shared_chain() {
    ast_manager m;
    reg_decl_plugins(m);
    arith_util arith(m);
    array_util arrays(m);
    sort_ref int_sort(arith.mk_int(), m);
    sort_ref array_sort(arrays.mk_array_sort(int_sort, int_sort), m);
    expr_ref chain(m.mk_const(symbol("squash_base"), array_sort), m);
    auto store = [&](expr* a, unsigned i, expr* v) {
        expr* args[] = {a, arith.mk_int(i), v};
        return expr_ref(arrays.mk_store(3, args), m);
    };
    chain = store(chain, 0, m.mk_const(symbol("squash_v"), int_sort));
    for (unsigned i = 1; i <= 8; ++i)
        chain = store(chain, i, m.mk_const(symbol(("squash_w" + std::to_string(i)).c_str()), int_sort));
    expr_ref overwrite = store(chain, 0, m.mk_const(symbol("squash_u"), int_sort));
    expr* read_args[] = {chain, m.mk_const(symbol("squash_k"), int_sort)};
    expr_ref read(arrays.mk_select(2, read_args), m);
    expr_ref formula(m.mk_and(m.mk_eq(m.mk_const(symbol("squash_y"), array_sort), overwrite),
                              m.mk_eq(m.mk_const(symbol("squash_x"), int_sort), read)), m);
    unsigned shared = dag_aware_size(m, formula, true), squashed = dag_aware_size(m, formula, false);
    ENSURE(shared + 8 <= squashed);
}

// N10.5: select over ite expands when a bounded lookahead shows progress; over a store chain only through a private base.
static void test_select_private_expansion() {
    ast_manager m;
    reg_decl_plugins(m);
    arith_util arith(m);
    array_util arrays(m);
    sort_ref int_sort(arith.mk_int(), m);
    sort_ref array_sort(arrays.mk_array_sort(int_sort, int_sort), m);
    expr_ref a(m.mk_const(symbol("private_a"), array_sort), m), other(m.mk_const(symbol("private_b"), array_sort), m);
    expr_ref c(m.mk_const(symbol("private_c"), m.mk_bool_sort()), m);
    expr_ref i(m.mk_const(symbol("private_i"), int_sort), m), j(m.mk_const(symbol("private_j"), int_sort), m);
    expr_ref k(m.mk_const(symbol("private_k"), int_sort), m), x(m.mk_const(symbol("private_x"), int_sort), m);
    expr_ref v(arith.mk_int(5), m), w(arith.mk_int(6), m);
    expr* inner_args[] = {a, i, v};
    expr_ref inner(arrays.mk_store(3, inner_args), m);
    auto rewrite = [&](expr* f, params_ref const& p) {
        expr_ref formula(f, m), r(m);
        arena_rewriter rw(m, p);
        expr* root = formula.get();
        rw.set_query_roots(1, &root);
        rw(formula, r);
        valid(m, m.mk_eq(formula, r));
        return r;
    };
    auto has_array_ite = [&](expr* e) {
        for (expr* s : subterms::all(expr_ref(e, m)))
            if (m.is_ite(s) && arrays.is_array(s)) return true;
        return false;
    };
    // The store branch is read only by the ite and resolves at i: the select moves into the branches.
    expr_ref choice(m.mk_ite(c, inner, other), m);
    expr_ref read(arrays.mk_select(choice, i), m);
    ENSURE(!has_array_ite(rewrite(m.mk_eq(x, read), params_ref())));
    // The ite is also read elsewhere and its other arm does not resolve: the ite stays.
    expr_ref other_read(arrays.mk_select(choice, j), m);
    expr_ref shared(m.mk_and(m.mk_eq(x, read), m.mk_eq(x, other_read)), m);
    ENSURE(has_array_ite(rewrite(shared, params_ref())));
    // An undecided index blocks the lookahead: the ite stays.
    expr_ref undecided(arrays.mk_select(choice, k), m);
    ENSURE(has_array_ite(rewrite(m.mk_eq(x, undecided), params_ref())));
    // expand_select_store over a store chain whose base store is private.
    params_ref expand;
    expand.set_bool("expand_select_store", true);
    expr* outer_args[] = {inner, j, w};
    expr_ref outer(arrays.mk_store(3, outer_args), m);
    expr_ref chain_read(arrays.mk_select(outer, k), m);
    expr_ref expanded = rewrite(m.mk_eq(x, chain_read), expand);
    auto has_select_store = [&](expr* e) {
        for (expr* s : subterms::all(expr_ref(e, m)))
            if (arrays.is_select(s) && arrays.is_store(to_app(s)->get_arg(0))) return true;
        return false;
    };
    ENSURE(!has_select_store(expanded));
    expr_ref kept = rewrite(m.mk_eq(x, chain_read), params_ref());
    ENSURE(kept != expanded);
}

// A shared 1-bit disjunction chain f(k) = f(k-1) | b(k), each prefix also read by
// (= #b1 f(k)) in its own goal formula. The Boolean projection of a shared prefix
// inherits its sharing, so a later prefix does not flatten every earlier disjunction.
static void test_bit_projection_inherits_sharing() {
    ast_manager m;
    reg_decl_plugins(m);
    bv_util bv(m);
    unsigned const n = 30;
    expr_ref x(m.mk_const("proj_x", bv.mk_sort(n)), m), zero(bv.mk_numeral(0, n), m);
    expr_ref bit_one(bv.mk_numeral(1, 1), m), bit_zero(bv.mk_numeral(0, 1), m), f(bit_zero);
    expr_ref_vector conjuncts(m);
    for (unsigned k = 0; k < n; ++k) {
        expr_ref mask(bv.mk_numeral(rational::power_of_two(k), n), m);
        expr_ref b(m.mk_ite(m.mk_eq(bv.mk_bv_and(x, mask), zero), bit_one, bit_zero), m);
        f = bv.mk_bv_or(f, b);
        expr_ref p(m.mk_const(symbol(("proj_p" + std::to_string(k)).c_str()), m.mk_bool_sort()), m);
        conjuncts.push_back(m.mk_xor(p, m.mk_eq(bit_one, f)));
    }
    expr_ref_vector last_first(m);
    for (unsigned i = conjuncts.size(); i-- > 0;) last_first.push_back(conjuncts.get(i));
    unsigned shared = dag_aware_batch_size(m, last_first, true), flattened = dag_aware_batch_size(m, last_first, false);
    ENSURE(2 * shared < flattened);
}

// Every bit of a shared wide XNOR is read by a 1-bit conjunction chain. Projecting each
// bit through the shared bitwise structure copies it once per position; the projection
// of the shared term is kept instead.
static void test_bit_projection_keeps_shared_bitwise() {
    ast_manager m;
    reg_decl_plugins(m);
    bv_util bv(m);
    unsigned const w = 32;
    expr_ref u(m.mk_const("xnor_u", bv.mk_sort(w)), m), v(m.mk_const("xnor_v", bv.mk_sort(w)), m);
    expr_ref same(bv.mk_bv_and(bv.mk_bv_not(bv.mk_bv_and(bv.mk_bv_not(u), bv.mk_bv_not(v))),
                               bv.mk_bv_not(bv.mk_bv_and(u, v))), m);
    expr_ref chain(bv.mk_bv_not(bv.mk_extract(0, 0, same)), m);
    for (unsigned k = 1; k < w; ++k) chain = bv.mk_bv_and(chain, bv.mk_bv_not(bv.mk_extract(k, k, same)));
    expr_ref formula(m.mk_eq(bv.mk_numeral(1, 1), chain), m);
    unsigned shared = dag_aware_size(m, formula, true), pushed = dag_aware_size(m, formula, false);
    ENSURE(2 * shared < pushed);
}

// Bitwise folds compute 2^w - 1. rational::power_of_two caches all smaller powers, which
// takes time and memory quadratic in w (about 225 MB at w = 60000) and is never released;
// very wide terms must not trigger that cache.
static void test_wide_bitwise_avoids_power_cache() {
    ast_manager m;
    reg_decl_plugins(m);
    bv_util bv(m);
    unsigned const w = 60000;
    expr_ref x(m.mk_const("wide_x", bv.mk_sort(w)), m), y(m.mk_const("wide_y", bv.mk_sort(w)), m);
    expr_ref z(m.mk_const("wide_z", bv.mk_sort(w)), m);
    expr_ref formula(m.mk_eq(bv.mk_bv_and(bv.mk_bv_and(x, y), z), m.mk_const("wide_u", bv.mk_sort(w))), m);
    auto before = memory::get_allocation_size();
    {
        arena_rewriter rw(m);
        expr* root = formula;
        rw.set_query_roots(1, &root);
        expr_ref r(m);
        rw(formula, r);
    }
    auto after = memory::get_allocation_size();
    ENSURE(after < before + 32ull * 1024 * 1024);
}

// Linear forms reduce coefficients modulo 2^w with mod2k: the process-wide power-of-two
// cache would hold every power up to 2^w (hundreds of MB at this width).
static void test_wide_linear_avoids_power_cache() {
    ast_manager m;
    reg_decl_plugins(m);
    bv_util bv(m);
    unsigned const w = 60000;
    expr_ref x(m.mk_const("wide_lin_x", bv.mk_sort(w)), m), y(m.mk_const("wide_lin_y", bv.mk_sort(w)), m);
    expr_ref z(m.mk_const("wide_lin_z", bv.mk_sort(w)), m);
    expr_ref xy(bv.mk_bv_add(x, y), m), yz(bv.mk_bv_add(y, z), m);
    expr_ref equality(m.mk_eq(xy, yz), m), shifted(m.mk_eq(z, bv.mk_bv_add(x, x)), m);
    params_ref params;
    params.set_bool("arena_linear", true);
    params.set_bool("arena_solve_eqs_keep_others", true);
    auto before = memory::get_allocation_size();
    {
        rewrite_arena a(m);
        rewrite_arena_bridge bridge(a);
        arena::rewrite_builder builder(a, params);
        a.add_root(bridge.import_expr(equality));
        a.add_root(bridge.import_expr(shifted));
        auto result = arena::linear_bv::run(builder, params, [] {});
        ENSURE(result.completion == arena::linear_bv::status::accepted);
    }
    auto after = memory::get_allocation_size();
    ENSURE(after < before + 32ull * 1024 * 1024);
}

// As in rewriter_tpl, normalization reads children that are already rewritten without
// pushing a frame for them, while still using their rewritten results.
static void test_completed_children_frames() {
    ast_manager m;
    reg_decl_plugins(m);
    bv_util bv(m);
    sort* s = bv.mk_sort(8);
    unsigned const k = 64;
    ptr_vector<sort> domain(k, s);
    func_decl_ref g(m.mk_func_decl(symbol("frames_g"), k, domain.data(), s), m);
    func_decl_ref g2(m.mk_func_decl(symbol("frames_g2"), k, domain.data(), s), m);
    sort* pair[] = {s, s};
    func_decl_ref h(m.mk_func_decl(symbol("frames_h"), 2, pair, s), m);
    expr_ref_vector children(m), simplified(m);
    expr_ref zero(bv.mk_numeral(0, 8), m);
    for (unsigned i = 0; i < k; ++i) {
        expr_ref c(m.mk_const(symbol(("frames_c" + std::to_string(i)).c_str()), s), m);
        children.push_back(bv.mk_bv_add(c, zero));
        simplified.push_back(c);
    }
    expr_ref left(m.mk_app(g, k, children.data()), m), right(m.mk_app(g2, k, children.data()), m);
    expr_ref term(m.mk_app(h, left.get(), right.get()), m), single(m.mk_app(h, left.get(), left.get()), m);
    expr_ref expected_left(m.mk_app(g, k, simplified.data()), m);
    expr_ref expected_right(m.mk_app(g2, k, simplified.data()), m);
    expr_ref expected(m.mk_app(h, expected_left.get(), expected_right.get()), m);
    auto run = [&](expr* e, expr_ref& result) {
        arena_rewriter rw(m);
        rw(e, result);
        statistics st;
        rw.collect_statistics(st);
        for (unsigned i = 0; i < st.size(); ++i)
            if (std::string(st.get_key(i)) == "arena.normalization-frames") return st.get_double_value(i);
        return 0.0;
    };
    expr_ref result(m), baseline(m);
    double frames = run(term, result), single_frames = run(single, baseline);
    ENSURE(result == expected);
    // g2's children were already rewritten under g: only g2 itself needs a frame,
    // where pushing frames for its children would add k more.
    ENSURE(single_frames > k && frames <= single_frames + 4);
}

static void test_wide_normalization() {
    for (unsigned size : {1000u, 10000u, 100000u}) {
        ast_manager m;
        reg_decl_plugins(m);
        scoped_rlimit limit(m.limit(), 100000000);
        rewrite_arena a(m);
        arena::rewrite_builder b(a);
        arena::basic_rewriter basic(b);
        arena::bv_rewriter bv(b);
        vector<arena::node_id> literals, words;
        for (unsigned i = 0; i < size; ++i) {
            literals.push_back(a.mk_var(i, m.mk_bool_sort()));
            words.push_back(a.mk_var(i, b.bv.mk_sort(8)));
        }
        auto conjunction = b.mk_basic(OP_AND, literals);
        auto sum = b.mk_bv(OP_BADD, words);
        auto product = b.mk_bv(OP_BMUL, words);
        rewrite_arena::statistics counters;
        a.set_statistics(&counters);
        arena::node_id result;
        // A canonical conjunction is unchanged, which the plugin reports as BR_FAILED.
        ENSURE(basic.reduce(conjunction, result).first == BR_FAILED);
        ENSURE(counters.comparison_pairs < 4ull * size);
        ENSURE(bv.reduce(sum, result).first != BR_FAILED && a.num_args(result) == size);
        ENSURE(bv.reduce(product, result).first != BR_FAILED && a.num_args(result) == size);
        ENSURE(counters.comparison_pairs < 128ull * size);
        if (size == 1000) {
            bool canceled = false;
            try {
                scoped_rlimit cancel(m.limit(), 1);
                basic.reduce(conjunction, result);
            }
            catch (rewriter_exception const&) { canceled = true; }
            ENSURE(canceled && a.check_invariant());
        }
        std::cout << "wide normalization n=" << size << " comparisons=" << counters.comparison_pairs << '\n';
        a.set_statistics(nullptr);
    }
    ast_manager m;
    reg_decl_plugins(m);
    rewrite_arena a(m);
    arena::rewrite_builder b(a);
    arena::basic_rewriter basic(b);
    auto x = a.mk_var(0, m.mk_bool_sort());
    auto equivalent_x = a.mk_var(0, m.mk_bool_sort());
    auto duplicate = b.mk_basic(OP_AND, {x, equivalent_x});
    arena::node_id result;
    ENSURE(basic.reduce(duplicate, result).first != BR_FAILED && result == x);
    auto not_x = b.negate(equivalent_x);
    auto contradiction = b.mk_basic(OP_AND, {x, not_x});
    ENSURE(basic.reduce(contradiction, result).first != BR_FAILED && b.is_false(result));
}

static void theory_equation_parity() {
    using equations = arena::solve_eqs_arena;
    for (auto mode : {PGM_DISABLED, PGM_ENABLED}) {
        ast_manager m(ast_config{mode});
        reg_decl_plugins(m);
        arith_util arith(m);
        params_ref params;
        params.set_bool("arena_solve_eqs_drop_defs", true);
        expr_ref x(m.mk_const("parity-real-x", arith.mk_real()), m);
        expr_ref y(m.mk_const("parity-real-y", arith.mk_real()), m);
        expr_ref one(arith.mk_real(1), m), two(arith.mk_real(2), m), zero(arith.mk_real(0), m);
        expr_ref c(m.mk_const("parity-condition", m.mk_bool_sort()), m);
        func_decl_ref p(m.mk_func_decl(symbol("parity-p"), arith.mk_real(), m.mk_bool_sort()), m);
        expr_ref px(m.mk_app(p, x.get()), m), py(m.mk_app(p, y.get()), m);
        auto add = [&](equations& s, expr* e) {
            proof_ref proof(m.proofs_enabled() ? m.mk_asserted(e) : nullptr, m);
            s.assert_expr(e, proof);
        };
        auto models = [&](equations& s, expr_ref_vector const& original) {
            solver_ref reduced = mk_smt_solver(m, params_ref(), symbol::null);
            for (unsigned i = 0; i < s.num_assertions(); ++i) reduced->assert_expr(s.read(i).fml());
            vector<dependent_expr> definitions;
            s.get_definitions(definitions);
            generic_model_converter converter(m, "arena-parity");
            for (auto const& d : definitions) {
                expr *variable, *term;
                ENSURE(m.is_eq(d.fml(), variable, term) && is_uninterp_const(variable));
                converter.add(variable, term);
                if (m.proofs_enabled()) {
                    proof_checker checker(m);
                    expr_ref_vector conditions(m);
                    ENSURE(d.pr() && checker.check(d.pr(), conditions));
                    for (auto* condition : conditions) valid(m, condition);
                }
            }
            scoped_rlimit budget(m.limit(), 2000000);
            ENSURE(reduced->check_sat(0, nullptr) == l_true);
            model_ref result;
            reduced->get_model(result);
            converter(result);
            result->reset_eval_cache();
            th_rewriter reference(m);
            for (auto* e : original) {
                expr_ref value(m);
                ENSURE(result->eval_expr(e, value, true));
                reference(value);
                ENSURE(m.is_true(value));
            }
            ENSURE(s.arena().check_invariant());
        };
        expr_ref left(m.mk_eq(x, one), m), right(m.mk_eq(x, two), m);
        expr_ref conditional(m.mk_ite(c, left, right), m);
        expr_ref_vector input(m);
        input.push_back(conditional); input.push_back(px);
        equations branches(m, params);
        for (auto* e : input) add(branches, e);
        branches.reduce();
        ENSURE(branches.num_definitions() == 1);
        models(branches, input);
        params_ref disabled(params);
        disabled.set_bool("ite_solver", false);
        equations no_branches(m, disabled);
        for (auto* e : input) add(no_branches, e);
        no_branches.reduce();
        ENSURE(no_branches.num_definitions() == 0);
        models(no_branches, input);

        expr_ref coefficient(arith.mk_mul(two, x), m);
        expr_ref sum(arith.mk_add(coefficient, y), m), linear(m.mk_eq(sum, one), m);
        input.reset(); input.push_back(linear); input.push_back(px); input.push_back(py);
        equations arithmetic(m, params);
        arithmetic.set_policy(x, equations::policy::must);
        arithmetic.set_policy(y, equations::policy::keep);
        for (auto* e : input) add(arithmetic, e);
        arithmetic.reduce();
        ENSURE(arithmetic.num_definitions() == 1);
        models(arithmetic, input);

        expr_ref lower(arith.mk_ge(x, two), m), upper(arith.mk_le(x, two), m);
        expr_ref d0(m.mk_const("parity-lower", m.mk_bool_sort()), m);
        expr_ref d1(m.mk_const("parity-upper", m.mk_bool_sort()), m);
        equations bounds(m, params);
        add(bounds, px);
        for (unsigned attempt = 0; attempt < 2; ++attempt) {
            bounds.push();
            proof_ref lp(m.proofs_enabled() ? m.mk_asserted(lower) : nullptr, m);
            proof_ref up(m.proofs_enabled() ? m.mk_asserted(upper) : nullptr, m);
            bounds.assert_expr(lower, lp, m.mk_leaf(d0));
            bounds.assert_expr(upper, up, m.mk_leaf(d1));
            input.reset(); input.push_back(px); input.push_back(lower); input.push_back(upper);
            bounds.reduce();
            ENSURE(bounds.num_definitions() == (m.proofs_enabled() ? 0u : 1u));
            if (!m.proofs_enabled()) {
                ptr_vector<expr> dependencies;
                m.linearize(bounds.read(0).dep(), dependencies);
                ENSURE(dependencies.contains(d0) && dependencies.contains(d1));
            }
            models(bounds, input);
            bounds.pop();
            ENSURE(bounds.num_assertions() == 1 && bounds.num_definitions() == 0 && bounds.read(0).fml() == px);
        }
        ff_util ff(m);
        sort_ref field(ff.mk_sort(rational(5)), m);
        expr_ref u(m.mk_const("parity-field-u", field), m), v(m.mk_const("parity-field-v", field), m);
        expr_ref factor(ff.mk_numeral(rational(2), field), m), field_zero(ff.mk_numeral(rational(0), field), m);
        expr_ref scaled(ff.mk_mul(factor, u), m), total(ff.mk_add(scaled, v), m);
        expr_ref field_equation(m.mk_eq(total, field_zero), m);
        func_decl_ref fp(m.mk_func_decl(symbol("parity-field-p"), field, m.mk_bool_sort()), m);
        expr_ref pu(m.mk_app(fp, u.get()), m), pv(m.mk_app(fp, v.get()), m);
        input.reset(); input.push_back(field_equation); input.push_back(pu); input.push_back(pv);
        equations fields(m, params);
        fields.set_policy(u, equations::policy::must);
        fields.set_policy(v, equations::policy::keep);
        for (auto* e : input) add(fields, e);
        fields.reduce();
        ENSURE(fields.num_definitions() == 1);
        models(fields, input);

        fpa_util floats(m);
        sort_ref float_sort(floats.mk_float_sort(8, 24), m);
        expr_ref fx(m.mk_const("parity-float-x", float_sort), m);
        expr_ref fy(m.mk_const("parity-float-y", float_sort), m);
        expr_ref negated(floats.mk_neg(fx), m), float_eq(m.mk_eq(negated, fy), m);
        expr_ref_vector float_values(m);
        float_values.push_back(floats.mk_nan(float_sort));
        float_values.push_back(floats.mk_pzero(float_sort));
        float_values.push_back(floats.mk_nzero(float_sort));
        for (auto* value : float_values) {
            equations floating(m, params);
            floating.set_policy(fx, equations::policy::must);
            floating.set_policy(fy, equations::policy::keep);
            input.reset(); input.push_back(float_eq); input.push_back(m.mk_eq(fy, value));
            for (auto* e : input) add(floating, e);
            floating.reduce();
            ENSURE(floating.num_definitions() == 1);
            models(floating, input);
        }

        datatype_util datatypes(m);
        svector<std::pair<symbol, sort*>> box_fields;
        box_fields.push_back({symbol("unbox"), arith.mk_int()});
        func_decl_ref box(m);
        func_decl_ref_vector accessors(m);
        sort_ref box_sort(datatypes.mk_tuple_datatype(
            box_fields, symbol("parity-box"), symbol("is-box"), box, accessors), m);
        expr_ref ix(m.mk_const("parity-int-x", arith.mk_int()), m);
        expr_ref iy(m.mk_const("parity-int-y", arith.mk_int()), m);
        expr_ref boxed(m.mk_const("parity-boxed", box_sort), m);
        for (bool projection : {false, true}) {
            expr_ref lhs(projection ? m.mk_app(accessors.get(0), boxed.get()) : m.mk_app(box, ix.get()), m);
            expr_ref eq(m.mk_eq(lhs, projection ? ix.get() : boxed.get()), m);
            equations records(m, params);
            records.set_policy(projection ? boxed.get() : ix.get(), equations::policy::must);
            records.set_policy(projection ? ix.get() : boxed.get(), equations::policy::keep);
            input.reset(); input.push_back(eq);
            for (auto* e : input) add(records, e);
            records.reduce();
            ENSURE(records.num_definitions() == 1);
            models(records, input);
        }

        if (m.proofs_enabled()) continue;
        auto unsatisfiable = [&](equations& s) {
            solver_ref reduced = mk_smt_solver(m, params_ref(), symbol::null);
            for (unsigned i = 0; i < s.num_assertions(); ++i) reduced->assert_expr(s.read(i).fml());
            scoped_rlimit budget(m.limit(), 2000000);
            ENSURE(reduced->check_sat(0, nullptr) == l_false);
            ENSURE(s.arena().check_invariant());
        };
        expr_ref iz(m.mk_const("parity-int-z", arith.mk_int()), m);
        // Integer quotient isolation is off by default; these cases enable it.
        params_ref quotients(params);
        quotients.set_uint("arena_solve_eqs_max_quotient_terms", UINT_MAX);
        for (int coefficient : {-3, 2, 3}) {
            expr_ref factor(arith.mk_int(coefficient), m);
            expr_ref scaled(arith.mk_mul(factor, ix), m), sum(arith.mk_add(scaled, iz), m);
            expr_ref eq(coefficient < 0 ? m.mk_eq(iy, sum) : m.mk_eq(sum, iy), m);
            if (coefficient == 2) {
                equations plain(m, params);
                plain.set_policy(iy, equations::policy::keep);
                plain.set_policy(iz, equations::policy::keep);
                add(plain, eq);
                plain.reduce();
                ENSURE(plain.num_definitions() == 0);
            }
            equations integral(m, quotients);
            integral.set_policy(ix, equations::policy::must);
            integral.set_policy(iy, equations::policy::keep);
            integral.set_policy(iz, equations::policy::keep);
            input.reset(); input.push_back(eq); input.push_back(arith.mk_gt(ix, arith.mk_int(0)));
            for (auto* e : input) add(integral, e);
            integral.reduce();
            ENSURE(integral.num_definitions() == 1);
            models(integral, input);
        }
        expr_ref twice(arith.mk_mul(arith.mk_int(2), ix), m);
        expr_ref even(m.mk_eq(twice, iy), m), odd(m.mk_eq(iy, arith.mk_int(3)), m);
        equations indivisible(m, quotients);
        indivisible.set_policy(ix, equations::policy::must);
        indivisible.set_policy(iy, equations::policy::keep);
        add(indivisible, even); add(indivisible, odd);
        indivisible.reduce();
        ENSURE(indivisible.num_definitions() == 1);
        unsatisfiable(indivisible);
        params_ref no_theory(params);
        no_theory.set_bool("theory_solver", false);
        equations disabled_integral(m, no_theory);
        disabled_integral.set_policy(iy, equations::policy::keep);
        add(disabled_integral, even);
        disabled_integral.reduce();
        ENSURE(disabled_integral.num_definitions() == 0);

        func_decl_ref cons(m), is_cons(m), head(m), tail(m), nil(m), is_nil(m);
        sort_ref list = datatypes.mk_list_datatype(
            arith.mk_int(), symbol("parity-list"), cons, is_cons, head, tail, nil, is_nil);
        expr_ref list_value(m.mk_const("parity-list-value", list), m), empty(m.mk_const(nil), m);
        expr_ref cell(m.mk_app(cons.get(), ix.get(), empty.get()), m), list_eq(m.mk_eq(cell, list_value), m);
        equations constructor_fields(m, params);
        constructor_fields.set_policy(ix, equations::policy::must);
        constructor_fields.set_policy(list_value, equations::policy::keep);
        input.reset(); input.push_back(list_eq);
        for (auto* e : input) add(constructor_fields, e);
        constructor_fields.reduce();
        ENSURE(constructor_fields.num_definitions() == 1);
        models(constructor_fields, input);
        equations wrong_constructor(m, params);
        wrong_constructor.set_policy(ix, equations::policy::must);
        wrong_constructor.set_policy(list_value, equations::policy::keep);
        add(wrong_constructor, list_eq); add(wrong_constructor, m.mk_eq(list_value, empty));
        wrong_constructor.reduce();
        unsatisfiable(wrong_constructor);
        expr_ref head_value(m.mk_app(head, list_value.get()), m);
        equations partial_accessor(m, params);
        partial_accessor.set_policy(ix, equations::policy::keep);
        add(partial_accessor, m.mk_eq(head_value, ix));
        partial_accessor.reduce();
        ENSURE(partial_accessor.num_definitions() == 0);

        seq_util sequences(m);
        for (bool strings : {false, true}) {
            expr_ref prefix(strings ? sequences.str.mk_string(zstring("ab")) :
                sequences.str.mk_unit(arith.mk_int(1)), m);
            expr_ref suffix(strings ? sequences.str.mk_string(zstring("yz")) :
                sequences.str.mk_unit(arith.mk_int(2)), m);
            expr_ref word(m.mk_const("parity-word", prefix->get_sort()), m);
            expr_ref target(m.mk_const("parity-word-target", prefix->get_sort()), m);
            expr_ref before(sequences.str.mk_concat(prefix, word), m);
            expr_ref concatenation(sequences.str.mk_concat(before, suffix), m);
            expr_ref equation(m.mk_eq(concatenation, target), m);
            equations words(m, params);
            words.set_policy(word, equations::policy::must);
            words.set_policy(target, equations::policy::keep);
            input.reset(); input.push_back(equation);
            input.push_back(arith.mk_gt(sequences.str.mk_length(word), arith.mk_int(0)));
            for (auto* e : input) add(words, e);
            words.reduce();
            ENSURE(words.num_definitions() == 1);
            models(words, input);
            equations impossible_word(m, params);
            impossible_word.set_policy(word, equations::policy::must);
            impossible_word.set_policy(target, equations::policy::keep);
            add(impossible_word, equation);
            add(impossible_word, m.mk_eq(target, sequences.str.mk_empty(target->get_sort())));
            impossible_word.reduce();
            unsatisfiable(impossible_word);
            equations frozen_word(m, params);
            frozen_word.set_policy(word, equations::policy::keep);
            frozen_word.set_policy(target, equations::policy::keep);
            add(frozen_word, equation);
            frozen_word.reduce();
            ENSURE(frozen_word.num_definitions() == 0);
            expr_ref repeated(sequences.str.mk_concat(word, word), m);
            equations cyclic_word(m, params);
            cyclic_word.set_policy(target, equations::policy::keep);
            add(cyclic_word, m.mk_eq(repeated, target));
            cyclic_word.reduce();
            ENSURE(cyclic_word.num_definitions() == 0);
        }
        expr_ref nonzero(m.mk_not(arith.mk_le(y, zero)), m);
        expr_ref product(arith.mk_mul(x, y), m), nonlinear(m.mk_eq(product, one), m);
        input.reset(); input.push_back(nonzero); input.push_back(nonlinear); input.push_back(px); input.push_back(py);
        equations contextual(m, params);
        contextual.set_policy(x, equations::policy::must);
        contextual.set_policy(y, equations::policy::keep);
        for (auto* e : input) add(contextual, e);
        contextual.reduce();
        ENSURE(contextual.num_definitions() == 1);
        models(contextual, input);

        array_util arrays(m);
        sort_ref array_sort(arrays.mk_array_sort(arith.mk_real(), arith.mk_real()), m);
        expr_ref a(m.mk_const("parity-array", array_sort), m), index(m.mk_var(0, arith.mk_real()), m);
        expr_ref read(arrays.mk_select(a, index), m), value(arith.mk_add(index, one), m);
        expr_ref definition(m.mk_eq(read, value), m);
        sort* domain = arith.mk_real();
        symbol name("i");
        quantifier_ref all(m.mk_forall(1, &domain, &name, definition), m);
        expr_ref sample(arrays.mk_select(a, two), m);
        expr_ref observation(m.mk_app(p, sample.get()), m);
        input.reset(); input.push_back(all); input.push_back(observation);
        equations pointwise(m, params);
        pointwise.set_policy(a, equations::policy::must);
        for (auto* e : input) add(pointwise, e);
        pointwise.reduce();
        ENSURE(pointwise.num_definitions() == 1);
        models(pointwise, input);

        sort_ref matrix_sort(arrays.mk_array_sort(m.mk_bool_sort(), arith.mk_int(), arith.mk_int()), m);
        expr_ref matrix(m.mk_const("parity-matrix", matrix_sort), m);
        expr_ref i(m.mk_var(1, arith.mk_int()), m), j(m.mk_var(0, m.mk_bool_sort()), m);
        expr_ref entry(arrays.mk_select(matrix, j, i), m);
        expr_ref next(arith.mk_add(i, arith.mk_int(1)), m);
        expr_ref expected(m.mk_ite(j, next, i), m), matrix_eq(m.mk_eq(entry, expected), m);
        sort* domains[] = {arith.mk_int(), m.mk_bool_sort()};
        symbol names[] = {symbol("i"), symbol("j")};
        for (bool guarded : {false, true}) {
            expr_ref body(guarded ? m.mk_implies(j, matrix_eq) : matrix_eq.get(), m);
            quantifier_ref all_entries(m.mk_forall(2, domains, names, body), m);
            equations reordered(m, params);
            reordered.set_policy(matrix, equations::policy::must);
            input.reset(); input.push_back(all_entries);
            for (auto* e : input) add(reordered, e);
            reordered.reduce();
            ENSURE(reordered.num_definitions() == 1);
            models(reordered, input);
        }
        sort_ref square_sort(arrays.mk_array_sort(arith.mk_int(), arith.mk_int(), arith.mk_int()), m);
        expr_ref square(m.mk_const("parity-square", square_sort), m);
        expr_ref inner(m.mk_var(0, arith.mk_int()), m);
        expr_ref diagonal(arrays.mk_select(square, inner, inner), m);
        expr_ref diagonal_eq(m.mk_eq(diagonal, arith.mk_int(0)), m);
        sort* same_domains[] = {arith.mk_int(), arith.mk_int()};
        quantifier_ref repeated_indices(m.mk_forall(2, same_domains, names, diagonal_eq), m);
        equations no_diagonal_definition(m, params);
        add(no_diagonal_definition, repeated_indices);
        no_diagonal_definition.reduce();
        ENSURE(no_diagonal_definition.num_definitions() == 0);
    }
}

static void xnor_bit_blaster_semantics() {
    ast_manager m;
    reg_decl_plugins(m);
    bv_util bv(m);
    bit_blaster_params params;
    bit_blaster blaster(m, params);
    for (unsigned width : {1u, 8u, 65u, 256u})
        for (unsigned arity = 1; arity <= 5; ++arity)
            for (unsigned valuation = 0; valuation < (1u << arity); ++valuation) {
                expr_ref_vector words(m), bits(m), argument(m), next(m);
                for (unsigned j = 0; j < arity; ++j) {
                    rational value(0);
                    argument.reset();
                    for (unsigned k = 0; k < width; ++k) {
                        bool bit = (valuation >> ((j + k) % arity)) & 1;
                        if (bit) value += rational::power_of_two(k);
                        argument.push_back(m.mk_bool_val(bit));
                    }
                    words.push_back(bv.mk_numeral(value, width));
                    if (j == 0) bits.append(argument);
                    else {
                        next.reset();
                        blaster.mk_xnor(width, bits.data(), argument.data(), next);
                        bits.swap(next);
                    }
                }
                if (arity == 1) {
                    next.reset();
                    blaster.mk_not(width, bits.data(), next);
                    bits.swap(next);
                }
                rational value(0);
                for (unsigned k = 0; k < width; ++k) {
                    ENSURE(m.is_true(bits.get(k)) || m.is_false(bits.get(k)));
                    if (m.is_true(bits.get(k))) value += rational::power_of_two(k);
                }
                expr_ref source(m.mk_app(bv.get_family_id(), OP_BXNOR, words.size(), words.data()), m);
                expr_ref expected(bv.mk_numeral(value, width), m);
                check(m, source, expected);
            }
}

static void public_parity_rules() {
    for (auto mode : {PGM_DISABLED, PGM_ENABLED}) {
        ast_manager m(ast_config{mode});
        reg_decl_plugins(m);
        bv_util bv(m);
        arith_util arith(m);
        expr_ref c(m.mk_const("parity-c", m.mk_bool_sort()), m);
        expr_ref bit(m.mk_const("parity-bit", bv.mk_sort(1)), m);
        expr_ref one(bv.mk_numeral(rational(1), 1), m), zero(bv.mk_numeral(rational(0), 1), m);
        expr_ref test(m.mk_eq(bit, one), m), choice(m.mk_ite(c, one, zero), m);
        expr_ref source(m.mk_eq(test, c), m), expected(m.mk_eq(bit, choice), m);
        check(m, source, expected);
        params_ref no_projection;
        no_projection.set_bool("bit2bool", false);
        check(m, source, expected, no_projection);
        check(m, m.mk_ite(test, one, zero), bit);
        expr_ref x(m.mk_const("parity-x", bv.mk_sort(8)), m);
        expr_ref y(m.mk_const("parity-y", bv.mk_sort(4)), m);
        expr_ref converted(bv.mk_ubv2int(x), m), five(arith.mk_int(5), m);
        expr_ref bv_five(bv.mk_numeral(rational(5), 8), m);
        check(m, m.mk_eq(converted, five), m.mk_eq(x, bv_five));
        check(m, m.mk_eq(converted, arith.mk_int(-1)), m.mk_false());
        expr_ref padding(bv.mk_numeral(rational(0), 4), m);
        expr_ref extended(bv.mk_concat(padding, y), m);
        check(m, m.mk_eq(converted, bv.mk_ubv2int(y)), m.mk_eq(x, extended));

        sort* domain = arith.mk_int();
        symbol i("i"), j("j"), k("k");
        expr_ref bound(m.mk_var(1, domain), m);
        quantifier_ref inner(m.mk_lambda(1, &domain, &j, bound), m);
        quantifier_ref outer(m.mk_lambda(1, &domain, &i, inner), m);
        array_util arrays(m);
        expr_ref argument(m.mk_var(0, domain), m);
        expr_ref partial(arrays.mk_select(outer, argument), m);
        expr_ref applied(arrays.mk_select(partial, arith.mk_int(7)), m);
        expr_ref body(m.mk_eq(applied, argument), m);
        quantifier_ref closed(m.mk_forall(1, &domain, &k, body), m);
        check(m, closed, m.mk_true());
    }
}

static void factor_backend_rules() {
    struct reset_globals { ~reset_globals() { gparams::reset(); } } reset;
    for (auto mode : {PGM_DISABLED, PGM_ENABLED}) {
        ast_manager m(ast_config{mode});
        reg_decl_plugins(m);
        arith_util arith(m);
        expr_ref x(m.mk_const("factor_backend_x", arith.mk_real()), m);
        expr_ref y(m.mk_const("factor_backend_y", arith.mk_real()), m);
        expr_ref product(arith.mk_mul(x, y), m), zero(arith.mk_real(0), m);
        expr_ref source(arith.mk_le(product, zero), m), baseline(m), factored(m), restored(m);
        params_ref enabled, disabled;
        enabled.set_bool("arena_factor", true);
        disabled.set_bool("arena_factor", false);
        arena_rewriter rewrite(m);
        rewrite(source, baseline);
        rewrite.updt_params(enabled);
        rewrite(source, factored);
        ENSURE(factored != baseline);
        for (auto* term : subterms::all(factored)) ENSURE(!arith.is_mul(term));
        check(m, source, factored, enabled);
        rewrite.updt_params(disabled);
        rewrite(source, restored);
        ENSURE(restored == baseline);
        gparams::set("rewriter.arena_factor", "true");
        arena_rewriter global(m), local(m, disabled);
        global(source, restored);
        ENSURE(restored == factored);
        local(source, restored);
        ENSURE(restored == baseline);
        gparams::reset();
        global.updt_params(params_ref());
        global(source, restored);
        ENSURE(restored == baseline);

        for (sort* s : {arith.mk_int(), arith.mk_real()}) {
            expr_ref a(m.mk_var(0, s), m), b(m.mk_var(1, s), m);
            expr_ref ab(arith.mk_mul(a, b), m), z(arith.mk_numeral(rational(0), s), m);
            expr_ref le(arith.mk_le(ab, z), m), gt(arith.mk_gt(ab, z), m);
            expr_ref body(m.mk_or(le, gt), m);
            sort* sorts[] = {s, s};
            symbol names[] = {symbol("a"), symbol("b")};
            quantifier_ref all(m.mk_forall(2, sorts, names, body), m);
            check(m, all, nullptr, enabled);
        }
    }
}

void tst_arena_rewrite_records() {
    driver_state();
    cyclic_candidate_rewrite();
    guard_cut_not_memoized();
    cached_rewrite_candidate();
    independent_ast_traversal();
    lazy_cache_contexts();
    lazy_subterm_cache();
    shared_proof_trace();
    deferred_proof_extraction();
    cache_insertion_rollback();
}

void tst_arena_rewriter() {
    // First: rational's power-of-two cache is process-wide and other tests grow it.
    test_wide_bitwise_avoids_power_cache();
    test_wide_linear_avoids_power_cache();
    lookahead_trial_isolation();
    tst_arena_rewrite_records();
    bv_nary_nand_nor();
    bv_nary_subtraction();
    sea_feature_rules();
    bv_smod_zero_dividend();
    prioritized_bv_gaps();
    structured_arena_parameters();
    structured_arena_drop_definitions();
    factor_backend_rules();
    arena_equation_assertion_scans();
    arena_equation_term_use_scans();
    arena_equation_max_occs();
    arena_equation_term_only_no_op();
    arena_equation_shared_use_scans();
    arena_equation_wide_use_scans();
    arena_equation_inconsistent_stops();
    arena_linear_equations();
    arena_assertion_read_premises();
    arena_pipeline_default_steps();
    arena_ite_value_tree_distinct();
    xnor_bit_blaster_semantics();
    blast_reused_fallback();
    public_parity_rules();
    theory_equation_parity();
    native_quantifier_rules();
    arena_only_binder_normalization();
    arena_linear_forms();
    arena_query_chains();
    arena_query_pipeline();
    arena_query_lookahead_incremental();
    arena_query_lookahead_ancestors();
    arena_query_lookahead_fanout();
    arena_lookahead_arith();
    arena_solve_eqs_incremental_trials(1);
    arena_solve_eqs_incremental_trials(8);
    arena_solve_eqs_incremental_trials(1, 1);
    arena_goal_pipeline();
    test_wide_normalization();
    test_bitwise_prefix_chain();
    test_compare_depth_cutoff();
    test_small_set_bounded_dedup();
    test_signature_index_constants();
    test_allocation_undo_record();
    test_completed_children_frames();
    test_compare_unshared_dag();
    test_sum_deep_bucket_collisions();
    test_batch_shared_import();
    test_batch_query_roots();
    test_batch_keeps_work();
    test_batch_keeps_shared_marks();
    test_bit_conjunction_chain_stays_shared();
    test_forwarded_child_stays_private();
    test_shared_chain_link_is_reduced();
    test_shared_sum_cancels();
    test_bv_som_distributes();
    test_extract_keeps_shared_ite();
    test_push_ite_skips_unary();
    test_bv_mul_normal_forms();
    test_squash_store_keeps_shared_chain();
    test_select_private_expansion();
    test_bit_projection_inherits_sharing();
    test_bit_projection_keeps_shared_bitwise();
    test_concat_run_fusion();
    test_bv_eq_normalization_precheck();
    test_aig_junction_rules();
    test_unchanged_reduce_reports_failed();
    test_compare_first_child_fast_path();
    test_arena_simplify_tactic_discard();
    test_arena_tactics_no_expand();
    test_arena_tactics_memory_budget();
    test_root_slot_counts();
    assertion_payload_rollback();
    arena_equation_planning();
    arena_bv_equations();
    scoped_arena_equations();
    basic_ite_rules();
    builder_hash_consing();
    arithmetic_porting_rules();
    bounded_lookahead();
    session_ite_privacy();
    persistent_sessions();
    session_private_store();
    session_bv_compression(false);
    session_bv_compression(true);
    array_rules();
    standalone_arena_der();
    native_ast_reductions();
    compatible_ast_interface();
    boolean_rules();
    arithmetic_rules();
    mined_bv_gaps();
    bv_constants();
    bv_lookahead_concat_candidates();
    bv_symbolic();
    nested_replacements();
    depth_growing_replacement();
    plugin_registration();
    labeled_proofs();
}

void tst_arena_proofs() {
    ast_manager m(ast_config{PGM_ENABLED});
    reg_decl_plugins(m);
    arith_util arith(m);
    bv_util bv(m);
    expr_ref x(m.mk_const(symbol("x"), arith.mk_int()), m), y(m.mk_const(symbol("y"), arith.mk_int()), m);
    expr_ref r(m.mk_const(symbol("r"), arith.mk_real()), m);
    expr_ref b(m.mk_const(symbol("b"), bv.mk_sort(8)), m), c(m.mk_const(symbol("c"), bv.mk_sort(8)), m);
    expr_ref s(m.mk_const(symbol("s"), bv.mk_sort(3)), m), t(m.mk_const(symbol("t"), bv.mk_sort(3)), m);
    ptr_vector<expr> variables;
    for (expr* variable : {x.get(), y.get(), r.get(), b.get(), c.get(), s.get(), t.get()}) variables.push_back(variable);
    ptr_vector<expr> finite;
    finite.push_back(s);
    finite.push_back(t);
    params_ref printing;
    printing.set_bool("flat_assoc", false);
    printing.set_uint("max_depth", std::numeric_limits<unsigned>::max());
    printing.set_uint("max_num_lines", std::numeric_limits<unsigned>::max());
    std::filesystem::path directory("arena_proofs");
    std::filesystem::create_directories(directory);
    auto open = [&](std::string const& name) {
        std::ofstream stream;
        stream.exceptions(std::ios::failbit | std::ios::badbit);
        stream.open(directory / name);
        return stream;
    };
    auto manifest = open("manifest.tsv");
    manifest << "example\tcategory\tinput\tproof\tequivalence\trewrite_steps\tproof_side_conditions\tvalidation\n";
    auto header = [&](std::ostream& out, char const* name) {
        out << "; Native arena rewriter example: " << name << "\n(set-logic ALL)\n";
        for (auto variable : variables)
            out << mk_ismt2_pp(to_app(variable)->get_decl(), m, printing) << "\n";
    };
    unsigned count = 0;
    auto example = [&](char const* name, char const* category, expr* source,
                       params_ref const& params = params_ref(), ptr_vector<expr> const* domain = nullptr,
                       expr* expected = nullptr) {
        expr_ref before(source, m);
        rewrite_arena a(m);
        arena_rewriter rewriter(a, params);
        expr_ref after(m);
        proof_ref proof(m);
        rewriter(before, after, proof);
        ENSURE(before != after);
        ENSURE(!expected || after == expected);
        expr_ref equality(m.mk_eq(before, after), m);
        ENSURE(m.get_fact(proof) == equality);
        proof_checker checker(m);
        expr_ref_vector conditions(m);
        ENSURE(checker.check(proof, conditions));
        valid(m, equality, domain);
        for (expr* condition : conditions) valid(m, condition, domain);
        ENSURE(a.check_invariant());
        std::string stem = (count + 1 < 10 ? "0" : "") + std::to_string(count + 1) + "_" + name;
        auto input = open(stem + ".input.smt2");
        header(input, name);
        input << "(assert " << mk_ismt2_pp(before, m, printing) << ")\n(check-sat)\n";
        auto output = open(stem + ".proof");
        output << "; Z3 native proof AST returned by the arena rewriter.\n"
               << "; Variable declarations are in the corresponding .input.smt2.\n"
               << "; Proof checker: PASS; discharged rewrite side conditions: " << conditions.size() << "\n"
               << mk_ismt2_pp(proof, m, printing) << "\n";
        auto equivalence = open(stem + ".equivalence.smt2");
        header(equivalence, name);
        equivalence << "; Negation of the proof's equality; expected result: unsat.\n"
                    << "(assert (not " << mk_ismt2_pp(equality, m, printing) << "))\n(check-sat)\n";
        manifest << stem << '\t' << category << '\t' << stem << ".input.smt2\t" << stem << ".proof\t"
                 << stem << ".equivalence.smt2\t" << rewriter.get_num_steps() << '\t' << conditions.size() << '\t'
                 << (domain ? "proof-checker+exhaustive-finite-domain" : "proof-checker+rewriter/SMT") << '\n';
        ++count;
    };

    expr_ref zero(arith.mk_int(0), m), one(arith.mk_int(1), m), two(arith.mk_int(2), m);
    expr_ref three(arith.mk_int(3), m), five(arith.mk_int(5), m), minus_three(arith.mk_int(-3), m);
    expr_ref minus_seven(arith.mk_int(-7), m), minus_two(arith.mk_int(-2), m), minus_four(arith.mk_int(-4), m);
    expr_ref sum(arith.mk_add(x, y), m), negx(arith.mk_uminus(x), m), canceled(arith.mk_add(sum, negx), m);
    example("linear_cancellation", "arithmetic", m.mk_eq(canceled, y));
    expr_ref twice(arith.mk_mul(two, x), m);
    example("integer_bound_rounding", "arithmetic", arith.mk_lt(twice, five));
    expr_ref quotient(arith.mk_idiv(minus_seven, three), m);
    example("negative_integer_division", "arithmetic", m.mk_eq(quotient, minus_three));
    expr_ref remainder(arith.mk_rem(minus_seven, minus_three), m);
    example("negative_divisor_remainder", "arithmetic", m.mk_eq(remainder, minus_two));
    expr_ref fraction(arith.mk_numeral(rational(-7, 2), false), m), floor_value(arith.mk_to_int(fraction), m);
    example("real_to_integer_floor", "arithmetic", m.mk_eq(floor_value, minus_four));
    expr_ref shifted(arith.mk_add(x, one), m), square(arith.mk_mul(shifted, shifted), m);
    expr_ref xx(arith.mk_mul(x, x), m), polynomial_part(arith.mk_add(xx, twice), m);
    expr_ref polynomial(arith.mk_add(polynomial_part, one), m);
    params_ref som;
    som.set_bool("som", true);
    example("polynomial_distribution", "arithmetic", m.mk_eq(square, polynomial), som);
    example("impossible_integer_equality", "arithmetic", m.mk_eq(twice, five));
    expr_ref six_real(arith.mk_numeral(rational(6), false), m), three_real(arith.mk_numeral(rational(3), false), m);
    expr_ref four_real(arith.mk_numeral(rational(4), false), m), six_r(arith.mk_mul(six_real, r), m);
    expr_ref divided(arith.mk_div(six_r, three_real), m);
    example("rational_coefficient_normalization", "arithmetic", arith.mk_gt(divided, four_real));

    expr_ref bv250(bv.mk_numeral(rational(250), 8), m), bv10(bv.mk_numeral(rational(10), 8), m);
    expr_ref bv4(bv.mk_numeral(rational(4), 8), m), wrapped(bv.mk_bv_add(bv250, bv10), m);
    example("modular_wraparound", "bit-vector", m.mk_eq(wrapped, bv4));
    expr_ref bv_minus_seven(bv.mk_numeral(rational(-7), 8), m), bv_three(bv.mk_numeral(rational(3), 8), m);
    expr_ref bv_minus_two(bv.mk_numeral(rational(-2), 8), m), bv_two(bv.mk_numeral(rational(2), 8), m);
    expr_ref signed_division(bv.mk_bv_sdiv(bv_minus_seven, bv_three), m);
    example("signed_bv_division", "bit-vector", m.mk_eq(signed_division, bv_minus_two));
    expr_ref signed_mod(m.mk_app(bv.get_family_id(), OP_BSMOD, bv_minus_seven, bv_three), m);
    example("signed_bv_modulus", "bit-vector", m.mk_eq(signed_mod, bv_two));
    expr_ref not_b(bv.mk_bv_not(b), m), contradiction(bv.mk_bv_and(b, not_b), m), bv_zero(bv.mk_numeral(rational(0), 8), m);
    example("bitwise_complement", "bit-vector", m.mk_eq(contradiction, bv_zero));
    expr_ref high(bv.mk_extract(7, 4, b), m), low(bv.mk_extract(3, 0, b), m), reassembled(bv.mk_concat(high, low), m);
    example("concat_extract_reassembly", "bit-vector", m.mk_eq(reassembled, b));
    expr_ref joined(bv.mk_concat(b, c), m), slice(bv.mk_extract(11, 4, joined), m);
    expr_ref low_b(bv.mk_extract(3, 0, b), m), high_c(bv.mk_extract(7, 4, c), m);
    expr_ref expected_slice(bv.mk_concat(low_b, high_c), m);
    example("extract_across_concat", "bit-vector", m.mk_eq(slice, expected_slice));
    expr_ref extended(bv.mk_sign_extend(3, s), m), sign(bv.mk_extract(2, 2, s), m);
    parameter repeat_count(3);
    expr* repeat_args[] = {sign};
    expr_ref fill(m.mk_app(bv.get_family_id(), OP_REPEAT, 1, &repeat_count, 1, repeat_args), m);
    expr_ref expected_extension(bv.mk_concat(fill, s), m);
    example("sign_extension", "bit-vector", m.mk_eq(extended, expected_extension));
    example("signed_multiplication_overflow", "bit-vector", bv.mk_bvsmul_no_ovfl(s, t));

    expr_ref si(bv.mk_ubv2int(s), m), ti(bv.mk_ubv2int(t), m), integer_sum(arith.mk_add(si, ti), m);
    expr_ref converted_sum(bv.mk_int2bv(3, integer_sum), m), bv_sum(bv.mk_bv_add(s, t), m);
    example("integer_bv_addition", "mixed", m.mk_eq(converted_sum, bv_sum), params_ref(), &finite);
    expr_ref minus_one_bv(bv.mk_numeral(rational(7), 3), m), signed_integer(bv.mk_sbv2int(minus_one_bv), m);
    expr_ref minus_one(arith.mk_int(-1), m);
    example("signed_bv_to_integer", "mixed", m.mk_eq(signed_integer, minus_one));
    expr_ref unsigned_b(bv.mk_ubv2int(b), m), roundtrip(bv.mk_int2bv(8, unsigned_b), m);
    example("integer_bv_roundtrip", "mixed", m.mk_eq(roundtrip, b));
    expr_ref st(bv.mk_concat(s, t), m), st_integer(bv.mk_ubv2int(st), m), eight(arith.mk_int(8), m);
    expr_ref scaled(arith.mk_mul(eight, si), m), expected_integer(arith.mk_add(scaled, ti), m);
    example("concat_to_integer", "mixed", m.mk_eq(st_integer, expected_integer), params_ref(), &finite);
    ENSURE(count == 20);

    fpa_util fp(m);
    sort_ref single(fp.mk_float_sort(8, 24), m), half(fp.mk_float_sort(5, 11), m);
    sort_ref small(fp.mk_float_sort(3, 3), m);
    expr_ref fx(m.mk_const("fp_x", single), m), fy(m.mk_const("fp_y", single), m);
    expr_ref condition(m.mk_const("fp_condition", m.mk_bool_sort()), m);
    expr_ref unknown(m.mk_const("fp_rounding", fp.mk_rm_sort()), m);
    for (expr* variable : {fx.get(), fy.get(), condition.get(), unknown.get()})
        variables.push_back(variable);
    auto fp_number = [&](int numerator, unsigned denominator = 1, sort* target = nullptr) {
        scoped_mpf value(fp.fm());
        rational q(numerator, denominator);
        sort* s = target ? target : single.get();
        fp.fm().set(value, fp.get_ebits(s), fp.get_sbits(s), MPF_ROUND_NEAREST_TEVEN, q.to_mpq());
        return expr_ref(fp.mk_value(value), m);
    };
    auto fp_example = [&](char const* name, expr* source, expr* expected) {
        expr_ref equality(m.mk_eq(source, expected), m);
        example(name, "floating-point", equality, params_ref(), nullptr, m.mk_true());
    };
    expr_ref rne(fp.mk_round_nearest_ties_to_even(), m), rna(fp.mk_round_nearest_ties_to_away(), m);
    expr_ref fp_one(fp_number(1)), fp_negative(fp_number(-2)), fp_byte(fp_number(254));
    expr_ref fp_fraction(fp_number(3, 2)), fp_six(fp_number(6)), fp_tie(fp_number(5, 2));
    expr_ref pzero(fp.mk_pzero(single), m), nzero(fp.mk_nzero(single), m);
    expr_ref nan(fp.mk_nan(single), m), infinity(fp.mk_pinf(single), m);
    expr_ref ieee_one(bv.mk_numeral(rational(1065353216), 32), m);
    expr_ref byte254(bv.mk_numeral(rational(254), 8), m), byte3(bv.mk_numeral(rational(3), 8), m);
    expr_ref real_fraction(arith.mk_real(rational(3, 2)), m), fp_half(fp_number(3, 2, half));
    fp_example("fp_to_fp_ieee", fp.mk_to_fp(single, ieee_one), fp_one);
    fp_example("fp_to_fp_real", fp.mk_to_fp(single, rne, real_fraction), fp_fraction);
    fp_example("fp_to_fp_precision", fp.mk_to_fp(half, rne, fp_fraction), fp_half);
    fp_example("fp_to_fp_signed_bv", fp.mk_to_fp(single, rne, byte254), fp_negative);
    fp_example("fp_to_fp_unsigned_bv", fp.mk_to_fp_unsigned(single, rne, byte254), fp_byte);
    fp_example("fp_to_fp_scaled_real", fp.mk_to_fp(single, rne, real_fraction, two), fp_six);
    fp_example("fp_to_fp_scaled_integer_first", fp.mk_to_fp(single, rne, two, real_fraction), fp_six);
    expr_ref fp_sign(bv.mk_numeral(rational(0), 1), m), fp_exp(bv.mk_numeral(rational(127), 8), m);
    expr_ref fp_sig(bv.mk_numeral(rational(0), 23), m);
    fp_example("fp_to_fp_three_bv", fp.mk_to_fp(single, fp_sign, fp_exp, fp_sig), fp_one);
    fp_example("fp_to_sbv_rounding", fp.mk_to_sbv(rne, fp_tie, 8), bv_two);
    fp_example("fp_to_ubv_rounding", fp.mk_to_ubv(rna, fp_tie, 8), byte3);
    expr_ref ieee_alias(m.mk_app(fp.get_family_id(), OP_FPA_TO_IEEE_BV_I, fp_one.get()), m);
    expr_ref real_alias(m.mk_app(fp.get_family_id(), OP_FPA_TO_REAL_I, fp_fraction.get()), m);
    fp_example("fp_to_ieee_bv_internal", ieee_alias, ieee_one);
    fp_example("fp_to_real_internal", real_alias, real_fraction);
    parameter byte_width(8);
    expr* signed_args[] = {rne, fp_negative};
    expr_ref signed_alias(m.mk_app(fp.get_family_id(), OP_FPA_TO_SBV_I, 1, &byte_width, 2, signed_args), m);
    expr* unsigned_args[] = {rne, fp_byte};
    expr_ref unsigned_alias(m.mk_app(fp.get_family_id(), OP_FPA_TO_UBV_I, 1, &byte_width, 2, unsigned_args), m);
    fp_example("fp_to_sbv_internal", signed_alias, byte254);
    fp_example("fp_to_ubv_internal", unsigned_alias, byte254);
    expr_ref lt(fp.mk_lt(fy, fx), m), le(fp.mk_le(fy, fx), m);
    fp_example("fp_gt_direction", fp.mk_gt(fx, fy), lt);
    fp_example("fp_ge_direction", fp.mk_ge(fx, fy), le);
    expr_ref same_infinity(m.mk_eq(fx, infinity), m), same_nan(m.mk_eq(fx, nan), m);
    expr_ref not_infinity(m.mk_not(same_infinity), m), not_nan(m.mk_not(same_nan), m);
    expr_ref less_infinity(m.mk_and(not_infinity, not_nan), m);
    fp_example("fp_strict_infinity", fp.mk_lt(fx, infinity), less_infinity);
    expr_ref real_conversion(fp.mk_to_fp(single, unknown, r), m);
    fp_example("fp_real_conversion_not_nan", fp.mk_is_nan(real_conversion), m.mk_false());
    expr_ref lifted_x(arith.mk_to_real(x), m), integer_conversion(fp.mk_to_fp(small, rne, lifted_x), m);
    expr_ref fifteen(arith.mk_int(15), m), minus_fifteen(arith.mk_int(-15), m);
    expr_ref upper(arith.mk_ge(x, fifteen), m), lower(arith.mk_le(x, minus_fifteen), m);
    expr_ref overflow(m.mk_or(upper, lower), m);
    fp_example("fp_integer_conversion_infinite", fp.mk_is_inf(integer_conversion), overflow);
    expr_ref equal_zero(m.mk_eq(x, zero), m), nonzero(m.mk_not(equal_zero), m);
    expr_ref no_overflow(m.mk_not(overflow), m), normal(m.mk_and(nonzero, no_overflow), m);
    fp_example("fp_integer_conversion_normal", fp.mk_is_normal(integer_conversion), normal);
    expr_ref nan_choice(m.mk_ite(condition, nan, fp_one), m);
    expr_ref infinity_choice(m.mk_ite(condition, infinity, nan), m);
    expr_ref normal_choice(m.mk_ite(condition, fp_one, infinity), m);
    fp_example("fp_nan_ite", fp.mk_is_nan(nan_choice), condition);
    fp_example("fp_infinity_ite", fp.mk_is_inf(infinity_choice), condition);
    fp_example("fp_normal_ite", fp.mk_is_normal(normal_choice), condition);
    expr_ref sum_zero(fp.mk_add(rne, pzero, fy), m);
    fp_example("fp_zero_fma_finite_factor", fp.mk_fma(rne, pzero, fp_one, fy), sum_zero);
    expr_ref is_nan(fp.mk_is_nan(fx), m), is_inf(fp.mk_is_inf(fx), m);
    expr_ref exceptional(m.mk_or(is_nan, is_inf), m), finite_fp(m.mk_not(exceptional), m);
    expr_ref finite_choice(m.mk_ite(finite_fp, fp_one, nan), m);
    fp_example("fp_zero_fma_literal_addend", fp.mk_fma(rne, nzero, fx, fp_one), finite_choice);
    expr_ref is_negative(fp.mk_is_negative(fx), m), product_zero(m.mk_ite(is_negative, nzero, pzero), m);
    expr_ref sum_product(fp.mk_add(rne, product_zero, fy), m), guarded_sum(m.mk_ite(finite_fp, sum_product, nan), m);
    fp_example("fp_zero_fma_symbolic_addend", fp.mk_fma(rne, pzero, fx, fy), guarded_sum);
    fp_example("fp_zero_fma_infinite_factor", fp.mk_fma(rne, pzero, infinity, fy), nan);
    expr_ref ordered_sum(fp.mk_add(unknown, fx, fy), m);
    fp_example("fp_add_ordering", fp.mk_add(unknown, fy, fx), ordered_sum);
    ENSURE(count == 48);
    std::cout << "Saved and checked " << count << " native arena proofs in " << directory.string() << "\n";
}
