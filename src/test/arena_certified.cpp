/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    arena_certified.cpp

Abstract:

    Certified kernels driven through the arena port of the certified rewrite
    builder (ARENA2_PLAN.md 19.5, N5.2): packets encoded from arena nodes, plans
    decoded through the arena builder, refusals and verified-rule checks, in both
    proof modes.

--*/
#include "ast/arena/arena_certified_rewrite_builder.h"
#include "ast/arena/arena_certified_basic_rewriter.h"
#include "ast/arena/arena_certified_array_rewriter.h"
#include "ast/arena/arena_certified_datatype_rewriter.h"
#include "ast/arena/arena_certified_ff_rewriter.h"
#include "ast/arena/arena_certified_pb_rewriter.h"
#include "ast/arena/arena_certified_fpa_rewriter.h"
#include "ast/arena/generated/Z3_Arena_FloatingPoint_Rewriter.h"
#include "ast/arena/generated/Z3_Arena_FloatingPoint_Arithmetic.h"
#include "ast/arena/generated/Z3_Arena_FiniteField_Rewriter.h"
#include "ast/arena/arena_certified_finite_set_rewriter.h"
#include "ast/arena/arena_certified_arith_rewriter.h"
#include "ast/arena/arena_certified_bv_rewriter.h"
#include "ast/arena/arena_certified_seq_rewriter.h"
#include "ast/seq_decl_plugin.h"
#include "ast/arena/arena_bv_rewriter.h"
#include "ast/bv_decl_plugin.h"
#include "ast/rewriter/expr_safe_replace.h"
#include "ast/rewriter/var_subst.h"
#include "ast/arena/arena_rewriter.h"
#include "ast/arena/generated/Z3_Arena_Protocol.h"
#include "ast/arith_decl_plugin.h"
#include "ast/array_decl_plugin.h"
#include "ast/datatype_decl_plugin.h"
#include "ast/finite_set_decl_plugin.h"
#include "ast/proofs/proof_checker.h"
#include "ast/rewriter/th_rewriter.h"
#include "smt/smt_solver.h"
#include "solver/solver.h"
#include "util/gparams.h"
#include "ast/ast_pp.h"
#include "ast/reg_decl_plugins.h"
#include "util/debug.h"
#include <utility>
#include <algorithm>
#include <array>
#include "ast/expr_substitution.h"
#include <iostream>

// Each generated kernel header repeats the Protocol structs, so one translation unit
// can include only one of them; declare the two kernels against Z3_Arena_Protocol.h.
extern "C" {
Z3_Arena_Protocol_plan Z3_Arena_Bool_Rewriter_reduce(Z3_Arena_Protocol_request p);
Z3_Arena_Protocol_plan Z3_Arena_Arith_Rewriter_reduce(Z3_Arena_Protocol_request p);
}

namespace {

using arena::rewrite_arena;
using arena::rewrite_arena_bridge;

using reducer = Z3_Arena_Protocol_plan (*)(Z3_Arena_Protocol_request);

// Imports source, runs the kernel on its packet and decodes the plan. Returns the
// result term, or nullptr when the kernel or the decoder declines.
expr* run(ast_manager& m, rewrite_arena& a, reducer kernel, expr* source) {
    rewrite_arena_bridge bridge(a);
    arena::rewrite_builder b(a);
    arena::certified_rewrite_builder certified(b);
    auto n = bridge.import_expr(source);
    arena::certified_options options{params_ref()};
    auto plan = kernel(certified.input(n, options));
    arena::node_id result;
    symbol rule;
    if (certified.apply(n, plan, result, rule) == BR_FAILED) return nullptr;
    return a.get_expr(result);
}

void accept(ast_manager& m, reducer kernel, expr* source, expr* expected) {
    expr_ref pin(source, m), want(expected, m);
    rewrite_arena a(m);
    auto* got = run(m, a, kernel, source);
    if (got != expected) {
        std::cerr << "certified kernel on " << mk_pp(source, m) << " gave "
                  << (got ? mk_pp(got, m) : mk_pp(m.mk_true(), m)) << (got ? "" : " (declined)")
                  << ", expected " << mk_pp(expected, m) << "\n";
    }
    ENSURE(got == expected);
}

void decline(ast_manager& m, reducer kernel, expr* source) {
    expr_ref pin(source, m);
    rewrite_arena a(m);
    ENSURE(run(m, a, kernel, source) == nullptr);
}

arena::verified_rule verified(ast_manager& m, expr* source, expr* target) {
    expr_ref s(source, m), t(target, m);
    rewrite_arena a(m);
    rewrite_arena_bridge bridge(a);
    arena::rewrite_builder b(a);
    arena::certified_rewrite_builder certified(b);
    auto sn = bridge.import_expr(s);
    auto tn = bridge.import_expr(t);
    return certified.check(sn, tn);
}

void run_mode(bool proofs) {
    ast_manager m(ast_config{proofs ? PGM_ENABLED : PGM_DISABLED});
    reg_decl_plugins(m);
    arith_util arith(m);
    expr_ref p(m.mk_const(symbol("cert_p"), m.mk_bool_sort()), m);
    expr_ref q(m.mk_const(symbol("cert_q"), m.mk_bool_sort()), m);
    expr_ref x(m.mk_const(symbol("cert_x"), arith.mk_int()), m);
    expr_ref t(m.mk_true(), m), f(m.mk_false(), m);

    accept(m, Z3_Arena_Bool_Rewriter_reduce, m.mk_not(t), f);
    accept(m, Z3_Arena_Bool_Rewriter_reduce, m.mk_not(f), t);
    accept(m, Z3_Arena_Bool_Rewriter_reduce, m.mk_not(m.mk_not(p)), p);
    accept(m, Z3_Arena_Bool_Rewriter_reduce, m.mk_and(p, p), p);
    accept(m, Z3_Arena_Bool_Rewriter_reduce, m.mk_or(p, f), p);
    accept(m, Z3_Arena_Bool_Rewriter_reduce, m.mk_and(p, f), f);
    accept(m, Z3_Arena_Arith_Rewriter_reduce, arith.mk_add(x, arith.mk_int(0)), x);

    // Refusals leave the term to the caller: an atom, a non-Boolean source and a
    // junction without a certified rule.
    decline(m, Z3_Arena_Bool_Rewriter_reduce, p);
    decline(m, Z3_Arena_Bool_Rewriter_reduce, x);
    decline(m, Z3_Arena_Bool_Rewriter_reduce, m.mk_and(p, q));

    ENSURE(verified(m, m.mk_not(m.mk_not(p)), p) == arena::verified_rule::not_not);
    ENSURE(verified(m, arith.mk_add(x, arith.mk_int(0)), x) == arena::verified_rule::add_zero);
    ENSURE(verified(m, m.mk_and(p, q), p) == arena::verified_rule::none);
}

// The certified basic adapter (N5.3), ported from arena_certified_expansion: direct plugin
// reductions with import/export, materialization and rollback checks, proof extraction and
// checking, refusals, option forwarding, and the public arena path with arena_certified on.
void basic_adapter() {
    struct reset_globals { ~reset_globals() { gparams::reset(); } } reset;
    gparams::set("rewriter.arena_certified", "true");
    unsigned applications = 0, rejected = 0;
    unsigned arithmetic_applications = 0, arithmetic_fallbacks = 0;
    unsigned array_applications = 0, array_fallbacks = 0;
    unsigned bv_applications = 0, bv_fallbacks = 0;
    unsigned seq_applications = 0, seq_fallbacks = 0;
    for (bool proofs : {false, true}) {
        ast_manager m(ast_config{proofs ? PGM_ENABLED : PGM_DISABLED});
        reg_decl_plugins(m);
        arena::rewrite_arena a(m);
        arena::rewrite_arena_bridge bridge(a);
        arena::rewrite_builder builder(a);
        arena::rewrite_arena::statistics statistics;
        a.set_statistics(&statistics);
        params_ref params;
        arena::certified_basic_rewriter basic(builder, params);
        arena::certified_arith_rewriter arithmetic(builder, params);
        arena::certified_array_rewriter array_plugin(builder, params);
        arena::certified_bv_rewriter bitvectors(builder, params);
        arena::certified_seq_rewriter sequences(builder, params);
        auto check = [&](arena::certified_rewriter_plugin& plugin, expr* source, expr* expected,
                         bool equality = false) {
            expr_ref before(source, m), after(expected, m);
            auto mark = a.mark();
            auto id = bridge.import_expr(before);
            arena::node_id target;
            if (expected) target = bridge.import_expr(after);
            auto nodes = a.num_nodes();
            auto imports = statistics.import_visits, exports = statistics.export_visits;
            auto materializations = statistics.materializations;
            auto asts = m.get_num_asts();
            arena::node_id result;
            auto [status, label] = equality
                ? plugin.reduce_eq(a.arg(id, 0), a.arg(id, 1), result)
                : plugin.reduce(id, result);
            ENSURE(statistics.import_visits == imports && statistics.export_visits == exports);
            ENSURE(statistics.materializations == materializations && m.get_num_asts() == asts);
            if (!expected) {
                if (status != BR_FAILED || a.num_nodes() != nodes)
                    std::cerr << "Unexpected certified reduction: " << mk_pp(before, m) << "\n";
                ENSURE(status == BR_FAILED && a.num_nodes() == nodes);
                ++rejected;
                arithmetic_fallbacks += &plugin == &arithmetic;
                array_fallbacks += &plugin == &array_plugin;
                bv_fallbacks += &plugin == &bitvectors;
                seq_fallbacks += &plugin == &sequences;
            }
            else {
                bool reduced = status != BR_FAILED && bridge.export_expr(result) == after;
                if (!reduced)
                    std::cerr << "Missing certified reduction: " << mk_pp(before, m)
                              << "\nExpected: " << mk_pp(after, m);
                ENSURE(reduced);
                ENSURE(label == to_app(before)->get_decl()->get_name());
                a.replace(id, result, label);
                ENSURE(a.find(id) == a.find(result) && a.check_invariant());
                if (proofs) {
                    proof_ref proof = a.extract_proof(id);
                    ENSURE(m.get_fact(proof) == m.mk_eq(before, after));
                    proof_checker checker(m);
                    expr_ref_vector conditions(m);
                    ENSURE(checker.check(proof, conditions));
                    th_rewriter simplify(m);
                    for (expr* condition : conditions) {
                        expr_ref simplified(condition, m);
                        simplify(simplified);
                        if (!m.is_true(simplified)) {
                            solver_ref solver = mk_smt_solver(m, params_ref(), symbol::null);
                            expr_ref negated(m.mk_not(simplified), m);
                            solver->assert_expr(negated);
                            scoped_rlimit limit(m.limit(), 1000000);
                            auto outcome = solver->check_sat(0, nullptr);
                            if (outcome != l_false)
                                std::cerr << "Undischarged certified proof condition: " << mk_pp(condition, m)
                                          << "\nSource: " << mk_pp(before, m) << "\n";
                            ENSURE(outcome == l_false);
                        }
                    }
                }
                ++applications;
                arithmetic_applications += &plugin == &arithmetic;
                array_applications += &plugin == &array_plugin;
                bv_applications += &plugin == &bitvectors;
                seq_applications += &plugin == &sequences;
            }
            a.rollback(mark);
            ENSURE(a.num_nodes() == 0 && a.num_proof_records() == 0 && a.check_invariant());
        };
        expr_ref p(m.mk_const(symbol("expansion_p"), m.mk_bool_sort()), m);
        expr_ref q(m.mk_const(symbol("expansion_q"), m.mk_bool_sort()), m);
        expr_ref t(m.mk_true(), m), f(m.mk_false(), m);
        check(basic, m.mk_not(t), f);
        check(basic, m.mk_not(f), t);
        check(basic, m.mk_and(p, p), p);
        check(basic, m.mk_or(p, p), p);
        for (bool swap : {false, true}) {
            auto binary = [&](decl_kind op, expr* x, expr* y) {
                expr* args[] = {swap ? y : x, swap ? x : y};
                return m.mk_app(m.get_basic_family_id(), op, 2, args);
            };
            check(basic, binary(OP_AND, p, t), p);
            check(basic, binary(OP_AND, p, f), f);
            check(basic, binary(OP_OR, p, f), p);
            check(basic, binary(OP_OR, p, t), t);
            check(basic, binary(OP_XOR, p, f), p);
        }
        check(basic, m.mk_xor(p, p), f);
        check(basic, m.mk_implies(p, p), t);
        check(basic, m.mk_implies(f, p), t);
        check(basic, m.mk_implies(p, t), t);
        check(basic, m.mk_implies(t, p), p);
        check(basic, m.mk_ite(t, p, q), p);
        check(basic, m.mk_ite(f, p, q), q);
        check(basic, m.mk_ite(p, q, q), q);
        check(basic, m.mk_and(p, q), nullptr);
        check(basic, m.mk_or(p, q), nullptr);
        expr_ref not_p(m.mk_not(p), m), not_q(m.mk_not(q), m);
        expr_ref pq(m.mk_and(p, q), m), p_or_q(m.mk_or(p, q), m);
        expr_ref implication(m.mk_or(not_p, q), m);
        check(basic, m.mk_xor(p, t), not_p);
        check(basic, m.mk_implies(p, q), implication);
        check(basic, m.mk_ite(p, t, q), p_or_q);
        expr* conjuncts[] = {p, t, q};
        check(basic, m.mk_and(conjuncts), pq);

        params_ref boolean_params;
        auto boolean_check = [&](expr* source, expr* expected, bool semantic = false) {
            expr_ref before(source, m), after(expected, m), actual(m);
            check(basic, before, after);
            params_ref public_params(boolean_params);
            public_params.set_bool("arena_certified", true);
            arena::arena_rewriter rw(m, public_params);
            proof_ref proof(m);
            rw(before, actual, proof);
            if (proofs) ENSURE(m.get_fact(proof) == m.mk_eq(before, actual));
            th_rewriter canonical(m);
            canonical(actual);
            canonical(after);
            // arena keeps its own basic rules (N3), so its public normal form may differ from
            // arena1's: the public result must be equivalent to the certified target.
            if (semantic || actual != after) {
                solver_ref solver = mk_smt_solver(m, params_ref(), symbol::null);
                expr_ref negated(m.mk_not(m.mk_eq(actual, after)), m);
                solver->assert_expr(negated);
                scoped_rlimit limit(m.limit(), 1000000);
                auto outcome = solver->check_sat(0, nullptr);
                if (outcome != l_false)
                    std::cerr << "Public result not equivalent: " << mk_pp(before, m)
                              << "\nActual: " << mk_pp(actual, m)
                              << "\nExpected: " << mk_pp(after, m);
                ENSURE(outcome == l_false);
            }
        };
        expr_ref r(m.mk_const(symbol("expansion_r"), m.mk_bool_sort()), m);
        expr* duplicates[] = {p, t, q, p};
        boolean_check(m.mk_and(duplicates), pq);
        expr* complement[] = {p, q, not_p};
        boolean_check(m.mk_and(complement), f);
        expr_ref qr(m.mk_and(q, r), m);
        expr* flattened[] = {p, q, r};
        boolean_check(m.mk_and(p, qr), m.mk_and(flattened));
        {
            params_ref nested_params;
            nested_params.set_bool("flat", false);
            arena::arena_rewriter options(m, nested_params);
            expr_ref nested(m.mk_and(p, qr), m), actual(m);
            options.set_flat_and_or(false);
            options(nested, actual);
            ENSURE(actual == nested);
            options.set_flat_and_or(true);
            options(nested, actual);
            expr_ref flat(m.mk_and(flattened), m);
            ENSURE(actual == flat);
        }
        boolean_check(m.mk_and(p, p_or_q), p);
        expr_ref not_pq(m.mk_not(pq), m);
        expr* whole_complement[] = {p, q, not_pq};
        boolean_check(m.mk_and(whole_complement), f);
        expr_ref iff(m.mk_eq(p, q), m), not_iff(m.mk_not(iff), m);
        boolean_check(m.mk_xor(p, q), not_iff);
        boolean_check(m.mk_ite(p, t, f), p);
        boolean_check(m.mk_ite(p, p, q), p_or_q);
        boolean_check(m.mk_eq(p, t), p);
        boolean_check(m.mk_eq(not_p, not_q), iff);
        expr_ref qr_ite(m.mk_ite(p, q, r), m), swapped_ite(m.mk_ite(p, r, q), m);
        boolean_check(m.mk_ite(not_p, q, r), swapped_ite);
        boolean_check(m.mk_ite(p, qr_ite, r), qr_ite);

        boolean_params.set_bool("sort_disjunctions", true);
        basic.updt_params(boolean_params);
        boolean_check(m.mk_or(q, p), p_or_q);
        boolean_params.set_bool("sort_disjunctions", false);
        boolean_params.set_bool("elim_and", true);
        basic.updt_params(boolean_params);
        expr_ref negative_or(m.mk_or(not_p, not_q), m), de_morgan(m.mk_not(negative_or), m);
        boolean_check(pq, de_morgan);
        expr_ref negated_junction(m.mk_and(not_p, not_q), m), not_or(m.mk_not(p_or_q), m);
        boolean_check(negated_junction, not_or);
        boolean_params.set_bool("elim_and", false);
        basic.updt_params(boolean_params);
        check(basic, pq, nullptr);
        boolean_params.set_bool("elim_ite", true);
        basic.updt_params(boolean_params);
        expr_ref not_p_and_r(m.mk_and(not_p, r), m);
        expr_ref expanded_ite(m.mk_or(pq, not_p_and_r), m);
        boolean_check(qr_ite, expanded_ite);
        expr_ref complemented_ite(m.mk_ite(p, not_q, q), m);
        expr_ref complemented_iff(m.mk_eq(p, not_q), m);
        boolean_check(complemented_ite, complemented_iff);
        basic.updt_params(params);

        expr_ref fourth(m.mk_const(symbol("expansion_fourth"), m.mk_bool_sort()), m);
        expr* too_many[] = {p, t, q, r, fourth};
        check(basic, m.mk_and(too_many), nullptr);
        expr_ref deep(p, m);
        for (unsigned i = 0; i < 13; ++i) deep = m.mk_not(deep);
        check(basic, m.mk_implies(deep, q), nullptr);

        arith_util arith(m);
        expr_ref integer_atom(m.mk_const(symbol("boolean_integer_refusal"), arith.mk_int()), m);
        expr_ref integer_y(m.mk_const(symbol("choice_y"), arith.mk_int()), m);
        expr_ref integer_z(m.mk_const(symbol("choice_z"), arith.mk_int()), m);
        boolean_check(m.mk_eq(integer_atom, integer_atom), t);
        boolean_check(m.mk_ite(t, integer_atom, integer_y), integer_atom);
        boolean_check(m.mk_ite(p, integer_atom, integer_atom), integer_atom);
        expr_ref swapped(m.mk_ite(p, integer_y, integer_atom), m);
        boolean_check(m.mk_ite(not_p, integer_atom, integer_y), swapped);
        expr_ref inner_same(m.mk_ite(p, integer_atom, integer_y), m);
        expr_ref same_target(m.mk_ite(p, integer_atom, integer_z), m);
        boolean_check(m.mk_ite(p, inner_same, integer_z), same_target);
        expr_ref inner_other(m.mk_ite(q, integer_atom, integer_y), m);
        expr_ref merged_target(m.mk_ite(p_or_q, integer_atom, integer_y), m);
        boolean_check(m.mk_ite(p, integer_atom, inner_other), merged_target);
        expr_ref int_one(arith.mk_int(1), m), int_two(arith.mk_int(2), m);
        boolean_check(m.mk_eq(int_one, int_two), f);
        expr* int_duplicates[] = {integer_atom, integer_y, integer_atom};
        boolean_check(m.mk_distinct(3, int_duplicates), f);
        expr* bool_distinct[] = {p, q, r};
        boolean_check(m.mk_distinct(3, bool_distinct), f);
        expr* int_pair[] = {integer_atom, integer_y};
        expr_ref int_equality(m.mk_eq(integer_atom, integer_y), m);
        boolean_check(m.mk_distinct(2, int_pair), m.mk_not(int_equality), true);
        {
            finite_set_util sets(m);
            sort_ref int_sets(sets.mk_finite_set_sort(arith.mk_int()), m);
            sort_ref bool_sets(sets.mk_finite_set_sort(m.mk_bool_sort()), m);
            sort_ref nested_sets(sets.mk_finite_set_sort(int_sets), m);
            for (sort* carrier : {int_sets.get(), bool_sets.get(), nested_sets.get()}) {
                expr_ref x(m.mk_const("basic_set_x", carrier), m);
                expr_ref y(m.mk_const("basic_set_y", carrier), m);
                expr_ref z(m.mk_const("basic_set_z", carrier), m);
                expr_ref w(m.mk_const("basic_set_w", carrier), m);
                expr_ref xy(m.mk_eq(x, y), m), yz(m.mk_eq(y, z), m);
                expr_ref equalities(m.mk_eq(xy, yz), m), different(m.mk_not(equalities), m);
                check(basic, m.mk_xor(xy, yz), different);
                expr* pair[] = {x, y};
                check(basic, m.mk_distinct(2, pair), m.mk_not(xy));
                check(basic, xy, nullptr);
                expr* over_budget[] = {x, y, z, w};
                check(basic, m.mk_distinct(4, over_budget), nullptr);
            }
        }
        {
            expr_ref not_q(m.mk_not(q), m), not_r(m.mk_not(r), m);
            expr_ref selected(m.mk_ite(q, integer_atom, integer_y), m);
            expr_ref opposite_condition(m.mk_and(p, not_q), m);
            expr_ref opposite(m.mk_ite(opposite_condition, integer_y, integer_atom), m);
            boolean_check(m.mk_ite(p, selected, integer_atom), opposite);
            expr_ref other(m.mk_ite(r, integer_atom, integer_y), m);
            expr_ref left_guard(m.mk_and(p, q), m), right_guard(m.mk_and(not_p, r), m);
            expr_ref guard(m.mk_or(left_guard, right_guard), m);
            expr_ref merged(m.mk_ite(guard, integer_atom, integer_y), m);
            boolean_check(m.mk_ite(p, selected, other), merged);
            expr_ref exchanged(m.mk_ite(r, integer_y, integer_atom), m);
            expr_ref exchanged_guard(m.mk_and(not_p, not_r), m);
            expr_ref combined(m.mk_or(left_guard, exchanged_guard), m);
            expr_ref exchanged_target(m.mk_ite(combined, integer_atom, integer_y), m);
            check(basic, m.mk_ite(p, selected, exchanged), exchanged_target);
            expr_ref iff(m.mk_eq(p, q), m), complemented(m.mk_eq(not_p, q), m);
            boolean_check(complemented, m.mk_not(iff));
            boolean_check(m.mk_eq(iff, complemented), f);
            expr_ref int_three(arith.mk_int(3), m), int_four(arith.mk_int(4), m);
            expr_ref one_two(m.mk_ite(p, int_one, int_two), m);
            boolean_check(m.mk_eq(one_two, int_one), p);
            expr_ref one_x(m.mk_ite(p, int_one, integer_atom), m);
            expr_ref x_two(m.mk_eq(integer_atom, int_two), m);
            expr_ref guarded_equality(m.mk_and(not_p, x_two), m);
            boolean_check(m.mk_eq(one_x, int_two), guarded_equality);
            expr_ref two_three(m.mk_ite(q, int_two, int_three), m);
            expr_ref tree(m.mk_ite(p, int_one, two_three), m);
            boolean_check(m.mk_eq(tree, int_four), f);
            expr_ref one_three(m.mk_ite(q, int_one, int_three), m);
            // Paired value leaves decide each branch: 1 = ite(q, 1, 3) is q and 2 = ite(q, 1, 3) is false.
            expr_ref paired_equality(m.mk_and(p, q), m);
            boolean_check(m.mk_eq(one_two, one_three), paired_equality);
            expr* literals[] = {int_one, int_two, int_three};
            boolean_check(m.mk_distinct(3, literals), t);
            params_ref blast;
            blast.set_bool("blast_distinct", true);
            basic.updt_params(blast);
            expr_ref xy(m.mk_eq(integer_atom, integer_y), m), xz(m.mk_eq(integer_atom, integer_z), m);
            expr_ref yz(m.mk_eq(integer_y, integer_z), m);
            expr_ref nxy(m.mk_not(xy), m), nxz(m.mk_not(xz), m), nyz(m.mk_not(yz), m);
            expr* differences[] = {nxy, nxz, nyz};
            expr* symbolic[] = {integer_atom, integer_y, integer_z};
            expr_ref pairwise(m.mk_and(differences), m);
            check(basic, m.mk_distinct(3, symbolic), pairwise);
            basic.updt_params(params);
            expr_ref unknown_ite(m.mk_ite(p, integer_atom, integer_y), m);
            expr_ref unknown_target(m.mk_ite(p, xz, yz), m);
            check(basic, m.mk_eq(unknown_ite, integer_z), unknown_target);
            expr_ref unrelated(m.mk_const(symbol("choice_unrelated"), arith.mk_int()), m);
            expr_ref unknown_other(m.mk_ite(q, integer_z, unrelated), m);
            check(basic, m.mk_eq(unknown_ite, unknown_other), nullptr);
            expr_ref nested_unknown(m.mk_ite(q, int_two, one_x), m);
            check(basic, m.mk_eq(nested_unknown, int_three), nullptr);
            params_ref disabled;
            disabled.set_bool("ite_extra_rules", false);
            basic.updt_params(disabled);
            check(basic, m.mk_eq(one_two, int_one), nullptr);
            check(basic, m.mk_ite(p, selected, integer_atom), nullptr);
            basic.updt_params(params);
            check(basic, m.mk_eq(one_two, int_one), p);
        }
        auto check_scalar = [&](sort* scalar) {
            expr_ref x(m.mk_const(symbol("choice_scalar_x"), scalar), m);
            expr_ref y(m.mk_const(symbol("choice_scalar_y"), scalar), m);
            expr_ref z(m.mk_const(symbol("choice_scalar_z"), scalar), m);
            boolean_check(m.mk_ite(t, x, y), x);
            boolean_check(m.mk_ite(p, x, x), x);
            expr_ref reversed(m.mk_ite(p, y, x), m);
            boolean_check(m.mk_ite(not_p, x, y), reversed);
            expr_ref same(m.mk_ite(p, x, y), m), repeated(m.mk_ite(p, x, z), m);
            boolean_check(m.mk_ite(p, same, z), repeated);
            expr_ref else_choice(m.mk_ite(p, y, z), m);
            boolean_check(m.mk_ite(p, x, else_choice), repeated);
            expr_ref selected(m.mk_ite(q, x, y), m);
            expr_ref merged_then(m.mk_ite(p_or_q, x, y), m);
            boolean_check(m.mk_ite(p, x, selected), merged_then);
            expr_ref merged_else(m.mk_ite(pq, x, y), m);
            boolean_check(m.mk_ite(p, selected, y), merged_else);
            expr_ref opposite_condition(m.mk_and(p, not_q), m);
            expr_ref opposite(m.mk_ite(opposite_condition, y, x), m);
            boolean_check(m.mk_ite(p, selected, x), opposite);
            expr_ref other(m.mk_ite(r, x, y), m);
            expr_ref left(m.mk_and(p, q), m), right(m.mk_and(not_p, r), m);
            expr_ref condition(m.mk_or(left, right), m);
            expr_ref merged(m.mk_ite(condition, x, y), m);
            boolean_check(m.mk_ite(p, selected, other), merged);
            expr_ref exchanged(m.mk_ite(r, y, x), m), not_r(m.mk_not(r), m);
            expr_ref negative_right(m.mk_and(not_p, not_r), m);
            expr_ref exchanged_condition(m.mk_or(left, negative_right), m);
            expr_ref exchanged_target(m.mk_ite(exchanged_condition, x, y), m);
            check(basic, m.mk_ite(p, selected, exchanged), exchanged_target);

            boolean_check(m.mk_eq(x, x), t);
            expr* repeated_pair[] = {x, x};
            expr* repeated_triple[] = {x, y, x};
            boolean_check(m.mk_distinct(2, repeated_pair), f);
            boolean_check(m.mk_distinct(3, repeated_triple), f);
            expr_ref xy(m.mk_eq(x, y), m), yx(m.mk_eq(y, x), m);
            expr_ref xz(m.mk_eq(x, z), m), yz(m.mk_eq(y, z), m);
            expr* pair[] = {x, y};
            boolean_check(m.mk_distinct(2, pair), m.mk_not(xy), true);
            boolean_check(m.mk_eq(same, x), m.mk_or(p, yx), true);
            boolean_check(m.mk_eq(same, y), m.mk_or(not_p, xy), true);
            expr_ref unresolved(m.mk_ite(p, xz, yz), m);
            boolean_check(m.mk_eq(same, z), unresolved, true);
            expr_ref same_then(m.mk_or(q, yx), m), same_else(m.mk_or(not_q, xy), m);
            expr_ref paired(m.mk_ite(p, same_then, same_else), m);
            boolean_check(m.mk_eq(same, selected), paired, true);
            expr_ref reversed_q(m.mk_ite(q, y, x), m);
            expr_ref exchanged_then(m.mk_or(not_q, yx), m), exchanged_else(m.mk_or(q, xy), m);
            expr_ref paired_exchanged(m.mk_ite(p, exchanged_then, exchanged_else), m);
            boolean_check(m.mk_eq(same, reversed_q), paired_exchanged, true);
            boolean_params.set_bool("sort_eq", true);
            basic.updt_params(boolean_params);
            boolean_check(yx, xy, true);
            boolean_params.set_bool("sort_eq", false);
            basic.updt_params(boolean_params);
            check(basic, yx, nullptr);
            expr* triple[] = {x, y, z};
            check(basic, m.mk_distinct(3, triple), nullptr);
            boolean_params.set_bool("blast_distinct", true);
            basic.updt_params(boolean_params);
            expr_ref nxy(m.mk_not(xy), m), nxz(m.mk_not(xz), m), nyz(m.mk_not(yz), m);
            expr* differences[] = {nxy, nxz, nyz};
            boolean_check(m.mk_distinct(3, triple), m.mk_and(differences), true);
            boolean_params.set_bool("blast_distinct", false);
            basic.updt_params(boolean_params);
            check(basic, m.mk_distinct(3, triple), nullptr);
            expr_ref guarded(m.mk_ite(pq, x, y), m);
            check(basic, m.mk_eq(guarded, z), nullptr);
            expr_ref nested(m.mk_ite(q, same, z), m);
            check(basic, m.mk_eq(nested, x), nullptr);
            expr* four_values[] = {x, y, z, x};
            check(basic, m.mk_distinct(4, four_values), nullptr);
            params_ref no_elim;
            no_elim.set_bool("elim_ite", false);
            basic.updt_params(no_elim);
            check(basic, m.mk_eq(same, z), nullptr);
            basic.updt_params(params);
            check(basic, m.mk_eq(same, z), unresolved);

            expr* four_conditions[] = {p, q, r, fourth};
            expr_ref conjunction(m.mk_and(four_conditions), m);
            expr_ref negative_condition(m.mk_not(conjunction), m);
            check(basic, m.mk_ite(negative_condition, x, y), nullptr);
            expr_ref w(m.mk_const(symbol("choice_scalar_w"), scalar), m);
            expr_ref v(m.mk_const(symbol("choice_scalar_v"), scalar), m);
            expr_ref tail(m.mk_ite(p, w, v), m), branch(m.mk_ite(r, z, tail), m);
            expr_ref tree(m.mk_ite(q, y, branch), m);
            check(basic, m.mk_ite(not_p, x, tree), nullptr);
            params_ref disabled;
            disabled.set_bool("ite_extra_rules", false);
            basic.updt_params(disabled);
            check(basic, m.mk_ite(p, selected, x), nullptr);
            check(basic, m.mk_eq(same, z), nullptr);
            basic.updt_params(params);
        };
        sort_ref scalar(m.mk_uninterpreted_sort(symbol("choice_scalar")), m);
        check_scalar(scalar);
        array_util scalar_arrays(m);
        sort_ref array_scalar(scalar_arrays.mk_array_sort(scalar, arith.mk_int()), m);
        check_scalar(array_scalar);
        datatype_util datatypes(m);
        func_decl_ref first(m), second(m), pair(m);
        sort_ref datatype_scalar = datatypes.mk_pair_datatype(
            arith.mk_int(), m.mk_bool_sort(), first, second, pair);
        check_scalar(datatype_scalar);
        expr_ref real_atom(m.mk_const(symbol("choice_real_refusal"), arith.mk_real()), m);
        check(basic, m.mk_eq(real_atom, real_atom), nullptr);
        check(basic, m.mk_eq(integer_atom, integer_y), nullptr);
        expr_ref large_one(arith.mk_numeral(rational("4294967296"), true), m);
        expr_ref large_two(arith.mk_numeral(rational("4294967297"), true), m);
        check(basic, m.mk_eq(large_one, large_two), nullptr);
        expr* four_atoms[] = {p, q, r, fourth};
        expr_ref conjunction(m.mk_and(four_atoms), m);
        expr_ref not_conjunction(m.mk_not(conjunction), m);
        check(basic, m.mk_ite(not_conjunction, integer_atom, integer_y), nullptr);
        // The certified array adapter (N5.8): the array block of arena_certified_expansion.
        array_util arrays(m);
        {
            sort_ref array_sort(arrays.mk_array_sort(arith.mk_int(), arith.mk_int(), arith.mk_int()), m);
            expr_ref base(m.mk_const(symbol("tuple_array"), array_sort), m);
            expr_ref other(m.mk_const(symbol("tuple_other"), array_sort), m);
            expr_ref x(m.mk_const(symbol("tuple_x"), arith.mk_int()), m);
            expr_ref y(m.mk_const(symbol("tuple_y"), arith.mk_int()), m);
            expr_ref z(m.mk_const(symbol("tuple_z"), arith.mk_int()), m);
            expr_ref zero(arith.mk_int(0), m), one(arith.mk_int(1), m), two(arith.mk_int(2), m);
            auto select = [&](expr* array, expr* first, expr* second) {
                expr* args[] = {array, first, second};
                return expr_ref(arrays.mk_select(3, args), m);
            };
            auto store = [&](expr* array, expr* first, expr* second, expr* value) {
                expr* args[] = {array, first, second, value};
                return expr_ref(arrays.mk_store(4, args), m);
            };
            expr_ref saved = store(base, zero, one, x);
            check(array_plugin, select(saved, zero, one), x);
            expr_ref missed = select(base, zero, two);
            check(array_plugin, select(saved, zero, two), missed);
            expr_ref symbolic = store(base, x, y, z), fallback = select(base, zero, one);
            expr_ref first(m.mk_eq(x, zero), m), second(m.mk_eq(y, one), m);
            expr_ref guard(m.mk_and(first, second), m), expected(m.mk_ite(guard, z, fallback), m);
            params_ref blast;
            blast.set_bool("blast_select_store", true);
            array_plugin.updt_params(blast);
            check(array_plugin, select(symbolic, zero, one), expected);
            blast.set_bool("arena_private_store", true);
            array_plugin.updt_params(blast);
            check(array_plugin, select(symbolic, zero, one), nullptr);
            array_plugin.updt_params(params);
            expr_ref changed = store(base, zero, one, y);
            check(array_plugin, store(saved, zero, one, y), changed);
            expr_ref read_back = select(base, x, y);
            check(array_plugin, store(base, x, y, read_back), base);
            expr_ref not_back = select(base, x, z);
            check(array_plugin, store(base, x, y, not_back), nullptr);
            expr_ref constant(arrays.mk_const_array(array_sort, x), m);
            func_decl_ref function(m.mk_func_decl(symbol("tuple_map"), arith.mk_int(), arith.mk_int()), m);
            parameter mapping(function.get());
            expr* map_arg[] = {base};
            expr_ref mapped(m.mk_app(arrays.get_family_id(), OP_ARRAY_MAP, 1, &mapping, 1, map_arg), m);
            expr_ref application(m.mk_app(function, read_back.get()), m);
            check(array_plugin, select(mapped, x, y), application);
            map_arg[0] = constant;
            mapped = m.mk_app(arrays.get_family_id(), OP_ARRAY_MAP, 1, &mapping, 1, map_arg);
            expr_ref value(m.mk_app(function, x.get()), m);
            expr_ref mapped_constant(arrays.mk_const_array(array_sort, value), m);
            check(array_plugin, mapped, mapped_constant);
            expr_ref choice(m.mk_ite(p, base, other), m);
            expr_ref yes = select(base, x, y), no = select(other, x, y);
            expr_ref selected(m.mk_ite(p, yes, no), m);
            params_ref expand;
            expand.set_bool("expand_select_ite", true);
            array_plugin.updt_params(expand);
            check(array_plugin, select(choice, x, y), selected);
            expand.set_bool("expand_select_ite", false);
            array_plugin.updt_params(expand);
            check(array_plugin, select(choice, x, y), nullptr);
            params_ref ordered;
            ordered.set_bool("sort_store", true);
            array_plugin.updt_params(ordered);
            expr_ref ordered_base = store(base, zero, one, y);
            expr_ref ordered_expected = store(ordered_base, zero, two, x);
            expr_ref ordered_saved = store(base, zero, two, x);
            check(array_plugin, store(ordered_saved, zero, one, y), ordered_expected);
            array_plugin.updt_params(params);
            check(array_plugin, store(ordered_saved, zero, one, y), nullptr);
            expr_ref middle = store(saved, zero, two, y);
            expr_ref shadow_base = store(base, zero, two, y);
            expr_ref shadow_expected = store(shadow_base, zero, one, z);
            check(array_plugin, store(middle, zero, one, z), shadow_expected);
            sort_ref real_array(arrays.mk_array_sort(arith.mk_int(), arith.mk_real(), arith.mk_int()), m);
            expr_ref real_base(m.mk_const(symbol("tuple_real"), real_array), m);
            expr_ref real_index(m.mk_const(symbol("tuple_real_index"), arith.mk_real()), m);
            expr* unsupported_args[] = {real_base, zero, real_index, x};
            expr_ref unsupported_store(arrays.mk_store(4, unsupported_args), m);
            check(array_plugin, select(unsupported_store, zero, real_index), x);
            sort* domains[] = {arith.mk_int(), arith.mk_int(), arith.mk_int()};
            sort_ref three(arrays.mk_array_sort(3, domains, arith.mk_int()), m);
            expr_ref three_base(m.mk_const(symbol("tuple_three"), three), m);
            expr* store3[] = {three_base, zero, one, two, x};
            expr_ref saved3(arrays.mk_store(5, store3), m);
            expr* select3[] = {saved3, zero, one, two};
            check(array_plugin, arrays.mk_select(4, select3), nullptr);
        }
        {
            sort_ref index_sort(m.mk_uninterpreted_sort(symbol("opaque_array_index")), m);
            sort_ref array_sort(arrays.mk_array_sort(arith.mk_int(), index_sort, arith.mk_int()), m);
            expr_ref base(m.mk_const(symbol("opaque_array"), array_sort), m);
            expr_ref other(m.mk_const(symbol("opaque_other"), array_sort), m);
            expr_ref u(m.mk_const(symbol("opaque_u"), index_sort), m);
            expr_ref v(m.mk_const(symbol("opaque_v"), index_sort), m);
            expr_ref x(m.mk_const(symbol("opaque_x"), arith.mk_int()), m);
            expr_ref y(m.mk_const(symbol("opaque_y"), arith.mk_int()), m);
            expr_ref z(m.mk_const(symbol("opaque_z"), arith.mk_int()), m);
            expr_ref one(arith.mk_int(1), m), two(arith.mk_int(2), m);
            auto select = [&](expr* array, expr* first, expr* second) {
                expr* args[] = {array, first, second};
                return expr_ref(arrays.mk_select(3, args), m);
            };
            auto store = [&](expr* array, expr* first, expr* second, expr* value) {
                expr* args[] = {array, first, second, value};
                return expr_ref(arrays.mk_store(4, args), m);
            };
            expr_ref saved = store(base, one, u, x);
            check(array_plugin, select(saved, one, u), x);
            expr_ref missed = select(base, two, v);
            check(array_plugin, select(saved, two, v), missed);
            expr_ref symbolic = store(base, x, u, z);
            expr_ref fallback = select(base, y, v);
            expr_ref first(m.mk_eq(x, y), m), second(m.mk_eq(u, v), m);
            expr_ref guard(m.mk_and(first, second), m), expected(m.mk_ite(guard, z, fallback), m);
            params_ref blast;
            blast.set_bool("blast_select_store", true);
            array_plugin.updt_params(blast);
            check(array_plugin, select(symbolic, y, v), expected);
            blast.set_bool("arena_private_store", true);
            array_plugin.updt_params(blast);
            check(array_plugin, select(symbolic, y, v), nullptr);
            array_plugin.updt_params(params);
            expr_ref changed = store(base, one, u, y);
            check(array_plugin, store(saved, one, u, y), changed);
            expr_ref back = select(base, x, u);
            check(array_plugin, store(base, x, u, back), base);
            expr_ref wrong_back = select(base, x, v);
            check(array_plugin, store(base, x, u, wrong_back), nullptr);
            func_decl_ref function(m.mk_func_decl(symbol("opaque_map"), arith.mk_int(), arith.mk_int()), m);
            parameter mapping(function.get());
            expr* map_arg[] = {base};
            expr_ref mapped(m.mk_app(arrays.get_family_id(), OP_ARRAY_MAP, 1, &mapping, 1, map_arg), m);
            expr_ref application(m.mk_app(function, back.get()), m);
            check(array_plugin, select(mapped, x, u), application);
            expr_ref constant(arrays.mk_const_array(array_sort, x), m);
            map_arg[0] = constant;
            mapped = m.mk_app(arrays.get_family_id(), OP_ARRAY_MAP, 1, &mapping, 1, map_arg);
            expr_ref value(m.mk_app(function, x.get()), m);
            expr_ref mapped_constant(arrays.mk_const_array(array_sort, value), m);
            check(array_plugin, mapped, mapped_constant);
            expr_ref choice(m.mk_ite(p, base, other), m);
            expr_ref yes = select(base, x, u), no = select(other, x, u);
            expr_ref selected(m.mk_ite(p, yes, no), m);
            params_ref expand;
            expand.set_bool("expand_select_ite", true);
            array_plugin.updt_params(expand);
            check(array_plugin, select(choice, x, u), selected);
            expand.set_bool("expand_select_ite", false);
            array_plugin.updt_params(expand);
            check(array_plugin, select(choice, x, u), nullptr);
            params_ref ordered;
            ordered.set_bool("sort_store", true);
            array_plugin.updt_params(ordered);
            expr_ref ordered_base = store(base, one, u, y);
            expr_ref ordered_expected = store(ordered_base, two, u, x);
            expr_ref ordered_saved = store(base, two, u, x);
            check(array_plugin, store(ordered_saved, one, u, y), ordered_expected);
            array_plugin.updt_params(params);
            expr_ref middle = store(saved, two, v, y);
            expr_ref shadow_base = store(base, two, v, y);
            expr_ref shadow_expected = store(shadow_base, one, u, z);
            check(array_plugin, store(middle, one, u, z), shadow_expected);
        }
        // The certified arithmetic adapter (N5.4), ported from arena_certified_expansion.
        for (bool integer : {true, false}) {
            auto* s = integer ? arith.mk_int() : arith.mk_real();
            expr_ref x(m.mk_const(symbol("expansion_x"), s), m);
            expr_ref zero(arith.mk_numeral(rational(0), integer), m);
            expr_ref one(arith.mk_numeral(rational(1), integer), m);
            expr_ref two(arith.mk_numeral(rational(2), integer), m);
            expr_ref negative(arith.mk_uminus(x), m);
            expr_ref minus_two(arith.mk_numeral(rational(-2), integer), m);
            expr_ref four(arith.mk_numeral(rational(4), integer), m);
            check(arithmetic, arith.mk_add(x, zero), x);
            check(arithmetic, arith.mk_add(zero, x), x);
            check(arithmetic, arith.mk_mul(x, one), x);
            check(arithmetic, arith.mk_mul(one, x), x);
            check(arithmetic, arith.mk_mul(x, zero), zero);
            check(arithmetic, arith.mk_mul(zero, x), zero);
            check(arithmetic, arith.mk_sub(x, zero), x);
            check(arithmetic, arith.mk_uminus(negative), x);
            check(arithmetic, arith.mk_uminus(zero), zero);
            check(arithmetic, arith.mk_sub(x, x), zero);
            check(arithmetic, arith.mk_add(x, negative), zero);
            check(arithmetic, arith.mk_add(negative, x), zero);
            check(arithmetic, arith.mk_add(two, two), four);
            check(arithmetic, arith.mk_sub(two, four), minus_two);
            check(arithmetic, arith.mk_mul(two, two), four);
            check(arithmetic, arith.mk_uminus(two), minus_two);
            check(arithmetic, arith.mk_power(one, x), integer ? one.get() : nullptr);
            check(arithmetic, arith.mk_power(x, zero), integer ? one.get() : nullptr);
            check(arithmetic, arith.mk_power(x, one), integer ? x.get() : nullptr);
            check(arithmetic, arith.mk_power(one, minus_two), integer ? one.get() : nullptr);
            check(arithmetic, arith.mk_power(zero, zero), integer ? one.get() : nullptr);
            check(arithmetic, arith.mk_power(x, two), nullptr);
            check(arithmetic, arith.mk_power(two, two), nullptr);
            check(arithmetic, arith.mk_power(x, minus_two), nullptr);
            expr_ref large(arith.mk_numeral(rational(2147483647), integer), m);
            expr_ref minimum(arith.mk_numeral(rational(-2147483647) - rational(1), integer), m);
            check(arithmetic, arith.mk_add(large, one), nullptr);
            check(arithmetic, arith.mk_mul(large, two), nullptr);
            check(arithmetic, arith.mk_sub(minimum, one), nullptr);
            check(arithmetic, arith.mk_uminus(minimum), nullptr);
            expr_ref y(m.mk_const(symbol("expansion_y"), s), m);
            expr_ref sum(arith.mk_add(x, y), m);
            expr_ref tx(arith.mk_mul(two, x), m), ty(arith.mk_mul(two, y), m);
            expr_ref distributed(arith.mk_add(tx, ty), m);
            check(arithmetic, arith.mk_mul(two, sum), distributed);
            expr_ref xx(arith.mk_mul(x, x), m);
            expr_ref xy(arith.mk_mul(x, y), m);
            expr_ref symbolic_distribution(arith.mk_add(xx, xy), m);
            check(arithmetic, arith.mk_mul(x, sum), nullptr);
            params_ref som;
            som.set_bool("som", true);
            arithmetic.updt_params(som);
            check(arithmetic, arith.mk_mul(x, sum), symbolic_distribution);
            expr_ref sx(arith.mk_mul(sum, x), m);
            expr_ref sy(arith.mk_mul(sum, y), m);
            expr_ref sum_distribution(arith.mk_add(sx, sy), m);
            som.set_uint("som_blowup", 1);
            arithmetic.updt_params(som);
            check(arithmetic, arith.mk_mul(x, sum), symbolic_distribution);
            check(arithmetic, arith.mk_mul(sum, sum), nullptr);
            som.set_uint("som_blowup", 2);
            arithmetic.updt_params(som);
            check(arithmetic, arith.mk_mul(sum, sum), sum_distribution);
            som.set_uint("som_blowup", 0);
            arithmetic.updt_params(som);
            check(arithmetic, arith.mk_mul(x, sum), nullptr);
            check(arithmetic, arith.mk_mul(two, sum), distributed);
            arithmetic.updt_params(params);
            check(arithmetic, arith.mk_mul(x, sum), nullptr);
            check(arithmetic, arith.mk_mul(x, two), nullptr);
            check(arithmetic, arith.mk_sub(zero, x), nullptr);
            check(arithmetic, arith.mk_uminus(x), nullptr);
            expr* factors[] = {x, one, two};
            check(arithmetic, arith.mk_mul(3, factors), nullptr);
        }
        // The certified bit-vector adapter (N5.5), ported from arena_certified_expansion.
        bv_util bv(m);
        for (unsigned w : {1u, 4u, 65u, 256u}) {
            expr_ref x(m.mk_const(symbol("expansion_bv_x"), bv.mk_sort(w)), m);
            expr_ref y(m.mk_const(symbol("expansion_bv_y"), bv.mk_sort(w)), m);
            for (auto op : {OP_BADD, OP_BMUL, OP_BAND, OP_BOR, OP_BXOR}) {
                expr* args[] = {x};
                expr_ref source(m.mk_app(bv.get_family_id(), op, 1, args), m);
                ENSURE(to_app(source)->get_num_args() == 1);
                check(bitvectors, source, x);
            }
            expr* unary_args[] = {x};
            expr_ref unary_xnor(m.mk_app(bv.get_family_id(), OP_BXNOR, 1, unary_args), m);
            expr_ref complemented(bv.mk_bv_not(x), m);
            ENSURE(to_app(unary_xnor)->get_num_args() == 1);
            check(bitvectors, unary_xnor, complemented);
            check(bitvectors, bv.mk_bv_ashr(x, y), nullptr);
            expr_ref zero(bv.mk_numeral(rational(0), w), m);
            check(bitvectors, bv.mk_bv_ashr(x, zero), x);
            expr_ref all(bv.mk_numeral(rational(-1), w), m);
            expr_ref negative(bv.mk_bv_neg(x), m);
            for (bool swap : {false, true}) {
                expr* args[] = {swap ? all.get() : x.get(), swap ? x.get() : all.get()};
                expr_ref source(m.mk_app(bv.get_family_id(), OP_BMUL, 2, args), m);
                check(bitvectors, source, w == 1 ? x.get() : negative.get());
            }
            expr* factors[] = {all, x, y};
            expr_ref product(m.mk_app(bv.get_family_id(), OP_BMUL, 3, factors), m);
            check(bitvectors, product, nullptr);
            if (w == 1) continue;
            expr_ref sign(bv.mk_extract(w - 1, w - 1, x), m);
            for (unsigned amount : {1u, w - 1}) {
                parameter count(amount);
                expr* args[] = {sign};
                expr_ref fill(amount == 1 ? sign.get() : m.mk_app(bv.get_family_id(), OP_REPEAT, 1, &count, 1, args), m);
                expr_ref upper(bv.mk_extract(w - 1, amount, x), m);
                expr_ref expected(bv.mk_concat(fill, upper), m);
                expr_ref shift(bv.mk_numeral(rational(amount), w), m);
                check(bitvectors, bv.mk_bv_ashr(x, shift), expected);
            }
        }
        // The certified seq adapter (N5.6), ported from arena_certified_expansion.
        seq_util seq(m);
        for (sort* s : {seq.str.mk_string_sort(), seq.str.mk_seq(arith.mk_int())}) {
            expr_ref x(m.mk_const(symbol("certified_seq_x"), s), m);
            expr_ref y(m.mk_const(symbol("certified_seq_y"), s), m);
            expr_ref empty(seq.str.mk_empty(s), m);
            expr_ref zero(arith.mk_int(0), m), one(arith.mk_int(1), m);
            if (s == seq.str.mk_string_sort()) {
                expr_ref literal_empty(seq.str.mk_string(""), m);
                check(sequences, seq.str.mk_lex_lt(x, x), f);
                check(sequences, seq.str.mk_lex_le(x, x), t);
                check(sequences, seq.str.mk_lex_lt(x, empty), f);
                check(sequences, seq.str.mk_lex_lt(x, literal_empty), f);
                check(sequences, seq.str.mk_lex_lt(empty, empty), f);
                check(sequences, seq.str.mk_lex_le(empty, empty), t);
                check(sequences, seq.str.mk_lex_lt(x, y), nullptr);
                check(sequences, seq.str.mk_lex_le(x, y), nullptr);
                check(sequences, seq.str.mk_lex_lt(empty, x), nullptr);
                check(sequences, seq.str.mk_lex_le(x, empty), nullptr);
                sort* domain[] = {s, s};
                func_decl_ref namesake(m.mk_func_decl(symbol("str.<"), 2, domain, m.mk_bool_sort()), m);
                check(sequences, m.mk_app(namesake.get(), x.get(), x.get()), nullptr);
            }
            expr* unary[] = {x};
            check(sequences, m.mk_app(seq.get_family_id(), OP_SEQ_CONCAT, 1, unary), x);
            check(sequences, seq.str.mk_concat(empty, x), x);
            check(sequences, seq.str.mk_concat(x, empty), x);
            check(sequences, seq.str.mk_length(empty), zero);
            check(sequences, seq.str.mk_concat(x, y), nullptr);
            check(sequences, seq.str.mk_length(x), nullptr);
            expr_ref element(m.mk_const(symbol("certified_seq_element"),
                                        to_sort(s->get_parameter(0).get_ast())), m);
            expr_ref unit(seq.str.mk_unit(element), m);
            check(sequences, seq.str.mk_length(unit), one);
            sort* element_sort = element->get_sort();
            expr_ref mapping(m.mk_const(symbol("certified_map"),
                                       arrays.mk_array_sort(element_sort, m.mk_bool_sort())), m);
            expr_ref indexed(m.mk_const(symbol("certified_mapi"),
                                       arrays.mk_array_sort(arith.mk_int(), element_sort, m.mk_bool_sort())), m);
            expr_ref mapped(seq.str.mk_map(mapping, x), m);
            expr_ref original_length(seq.str.mk_length(x), m);
            check(sequences, seq.str.mk_length(mapped), original_length);
            expr_ref start(m.mk_const(symbol("certified_map_start"), arith.mk_int()), m);
            expr_ref mapped_indexed(seq.str.mk_mapi(indexed, start, x), m);
            check(sequences, seq.str.mk_length(mapped_indexed), original_length);
            expr_ref huge_start(arith.mk_numeral(rational("-100000000000000000000"), true), m);
            expr_ref mapped_negative(seq.str.mk_mapi(indexed, huge_start, x), m);
            check(sequences, seq.str.mk_length(mapped_negative), original_length);
            sort* map_domain[] = {mapping->get_sort(), s};
            func_decl_ref map_namesake(m.mk_func_decl(symbol("seq.map"), 2, map_domain,
                                                     mapped->get_sort()), m);
            expr_ref opaque_map(m.mk_app(map_namesake, mapping.get(), x.get()), m);
            check(sequences, seq.str.mk_length(opaque_map), nullptr);
            check(sequences, m.mk_eq(empty, unit), f);
            check(sequences, m.mk_eq(unit, empty), f);
            check(sequences, m.mk_eq(empty, x), nullptr);
            check(sequences, m.mk_eq(unit, x), nullptr);
            expr_ref negative(arith.mk_int(-1), m), three(arith.mk_int(3), m);
            expr_ref length(seq.str.mk_length(x), m), other_length(seq.str.mk_length(y), m);
            expr_ref huge(arith.mk_numeral(rational("2147483648"), true), m);
            expr_ref two(arith.mk_int(2), m);
            for (int offset : {-2147483647 - 1, -1, 0, 3, 2147483647}) {
                expr_ref n(arith.mk_int(offset), m);
                check(sequences, seq.str.mk_index(x, x, n), offset == 0 ? zero.get() : negative.get());
                if (offset < 0) check(sequences, seq.str.mk_index(x, y, n), negative);
            }
            check(sequences, seq.str.mk_index(x, empty, zero), zero);
            check(sequences, seq.str.mk_last_index(x, x), zero);
            check(sequences, seq.str.mk_index(x, y, zero), nullptr);
            check(sequences, seq.str.mk_index(x, empty, one), nullptr);
            check(sequences, seq.str.mk_index(x, y, huge), nullptr);
            check(sequences, seq.str.mk_index(x, x, huge), nullptr);
            expr_ref huge_negative(arith.mk_numeral(rational("-2147483649"), true), m);
            check(sequences, seq.str.mk_index(x, y, huge_negative), nullptr);
            check(sequences, seq.str.mk_last_index(x, y), nullptr);
            check(sequences, seq.str.mk_last_index(x, empty), nullptr);
            for (expr* left : {empty.get(), unit.get()})
                for (expr* right : {empty.get(), unit.get()}) {
                    expr_ref joined(seq.str.mk_concat(left, right), m);
                    expr* expected = left == empty.get() ?
                        (right == empty.get() ? zero.get() : one.get()) :
                        (right == empty.get() ? one.get() : two.get());
                    check(sequences, seq.str.mk_length(joined), expected);
                }
            for (int exponent : {-2147483647 - 1, -1, 0, 3, 2147483647}) {
                expr_ref n(arith.mk_int(exponent), m);
                expr_ref repeated_unit(seq.str.mk_power(unit, n), m);
                expr_ref repeated_empty(seq.str.mk_power(empty, n), m);
                check(sequences, seq.str.mk_length(repeated_unit), exponent > 0 ? n.get() : zero.get());
                check(sequences, seq.str.mk_length(repeated_empty), zero);
            }
            expr_ref oversized_power(seq.str.mk_power(unit, huge), m);
            expr_ref unknown_power(seq.str.mk_power(x, three), m);
            expr_ref mixed_concat(seq.str.mk_concat(unit, x), m);
            check(sequences, seq.str.mk_length(oversized_power), nullptr);
            check(sequences, seq.str.mk_length(unknown_power), nullptr);
            check(sequences, seq.str.mk_length(mixed_concat), nullptr);
            auto extract = [&](expr* source, expr* offset, expr* count) {
                expr* args[] = {source, offset, count};
                return expr_ref(m.mk_app(seq.get_family_id(), OP_SEQ_EXTRACT, 3, args), m);
            };
            for (int count : {0, 5, 2147483647}) {
                expr_ref n(arith.mk_int(count), m);
                expr_ref prefix(extract(x, zero, n), m);
                expr_ref condition(arith.mk_le(length, n), m);
                expr_ref expected(m.mk_ite(condition, length, n), m);
                check(sequences, seq.str.mk_length(prefix), expected);
            }
            for (expr* count : {negative.get(), huge.get(), huge_negative.get(), length.get()}) {
                expr_ref prefix(extract(x, zero, count), m);
                check(sequences, seq.str.mk_length(prefix), nullptr);
            }
            expr_ref nonzero_prefix(extract(x, one, three), m);
            check(sequences, seq.str.mk_length(nonzero_prefix), nullptr);
            check(sequences, extract(empty, zero, length), empty);
            check(sequences, extract(x, negative, length), empty);
            check(sequences, extract(x, length, zero), empty);
            check(sequences, extract(x, length, negative), empty);
            expr_ref parsed_negative(arith.mk_uminus(one), m);
            check(sequences, extract(x, length, parsed_negative), empty);
            check(sequences, extract(x, zero, length), x);
            check(sequences, extract(unit, zero, three), unit);
            check(sequences, extract(unit, one, length), empty);
            check(sequences, seq.str.mk_at(empty, length), empty);
            check(sequences, seq.str.mk_at(x, negative), empty);
            check(sequences, seq.str.mk_at(unit, zero), unit);
            check(sequences, seq.str.mk_at(unit, one), empty);
            check(sequences, seq.str.mk_nth(unit, zero), element);
            check(sequences, seq.str.mk_nth_i(unit, zero), element);
            check(sequences, seq.str.mk_nth(unit, one), nullptr);
            check(sequences, seq.str.mk_nth_i(unit, one), nullptr);
            check(sequences, seq.str.mk_nth_u(unit, zero), nullptr);
            expr_ref second_element(m.mk_const(symbol("certified_prefix_second"),
                                               to_sort(s->get_parameter(0).get_ast())), m);
            expr_ref second_unit(seq.str.mk_unit(second_element), m);
            expr_ref unit_pair(seq.str.mk_concat(unit, second_unit), m);
            expr* prefix_args[] = {unit, second_unit, x};
            expr_ref unit_prefix(m.mk_app(seq.get_family_id(), OP_SEQ_CONCAT, 3, prefix_args), m);
            for (expr* prefix : {unit_pair.get(), unit_prefix.get()}) {
                check(sequences, seq.str.mk_nth(prefix, one), second_element);
                check(sequences, seq.str.mk_nth_i(prefix, one), second_element);
                check(sequences, seq.str.mk_nth_u(prefix, one), nullptr);
                check(sequences, seq.str.mk_nth(prefix, zero), nullptr);
                check(sequences, seq.str.mk_nth_i(prefix, two), nullptr);
            }
            expr_ref unknown_head(seq.str.mk_concat(x, second_unit), m);
            expr_ref unknown_second(seq.str.mk_concat(unit, x), m);
            expr_ref conditional_unit(m.mk_ite(p, unit, second_unit), m);
            expr_ref conditional_prefix(seq.str.mk_concat(conditional_unit, unit), m);
            expr* wide_args[] = {unit, second_unit, unit, x};
            expr_ref wide_prefix(m.mk_app(seq.get_family_id(), OP_SEQ_CONCAT, 4, wide_args), m);
            check(sequences, seq.str.mk_nth_i(unknown_head, one), nullptr);
            check(sequences, seq.str.mk_nth_i(unknown_second, one), nullptr);
            check(sequences, seq.str.mk_nth_i(conditional_prefix, one), nullptr);
            check(sequences, seq.str.mk_nth_i(wide_prefix, one), second_element);
            check(sequences, seq.str.mk_nth_i(unit_pair, huge), nullptr);
            check(sequences, seq.str.mk_at(unit, huge), nullptr);
            check(sequences, extract(x, zero, other_length), nullptr);
            check(sequences, extract(x, one, length), nullptr);
            expr_ref scaled_length(arith.mk_mul(three, length), m);
            expr_ref commuted_length(arith.mk_mul(length, three), m);
            expr_ref other_scaled_length(arith.mk_mul(three, other_length), m);
            expr_ref zero_length(arith.mk_mul(zero, length), m);
            expr_ref huge_length(arith.mk_mul(huge, length), m);
            check(sequences, extract(x, length, three), empty);
            check(sequences, extract(x, scaled_length, three), empty);
            check(sequences, extract(x, commuted_length, three), empty);
            check(sequences, seq.str.mk_at(x, length), empty);
            check(sequences, seq.str.mk_at(x, scaled_length), empty);
            check(sequences, extract(x, other_scaled_length, three), nullptr);
            check(sequences, extract(x, zero_length, three), nullptr);
            check(sequences, extract(x, huge_length, three), nullptr);
            expr_ref empty_equality(m.mk_eq(x, empty), m);
            check(sequences, seq.str.mk_contains(x, empty), t);
            check(sequences, seq.str.mk_contains(x, x), t);
            expr_ref offset(m.mk_const(symbol("certified_extract_offset"), arith.mk_int()), m);
            expr_ref count(m.mk_const(symbol("certified_extract_count"), arith.mk_int()), m);
            expr_ref own_slice(extract(x, offset, count), m);
            expr_ref other_slice(extract(y, offset, count), m);
            check(sequences, extract(own_slice, zero, count), own_slice);
            check(sequences, extract(own_slice, zero, length), own_slice);
            expr_ref negative_slice(extract(x, offset, negative), m);
            check(sequences, extract(negative_slice, zero, negative), negative_slice);
            check(sequences, extract(own_slice, zero, other_length), nullptr);
            check(sequences, extract(own_slice, one, count), nullptr);
            check(sequences, extract(own_slice, zero, offset), nullptr);
            check(sequences, seq.str.mk_contains(x, own_slice), t);
            check(sequences, seq.str.mk_contains(x, extract(x, negative, count)), t);
            check(sequences, seq.str.mk_contains(x, other_slice), nullptr);
            expr_ref z(m.mk_const(symbol("certified_seq_z"), s), m);
            auto replace_all = [&](expr* source, expr* needle, expr* replacement) {
                expr* args[] = {source, needle, replacement};
                return expr_ref(m.mk_app(seq.get_family_id(), OP_SEQ_REPLACE_ALL, 3, args), m);
            };
            check(sequences, replace_all(x, empty, y), x);
            check(sequences, replace_all(x, y, y), x);
            check(sequences, replace_all(empty, x, empty), empty);
            check(sequences, replace_all(empty, x, y), nullptr);
            check(sequences, replace_all(x, y, z), nullptr);
            expr_ref common_left(seq.str.mk_concat(x, y), m);
            expr_ref common_right(seq.str.mk_concat(x, z), m);
            expr_ref cancelled(m.mk_eq(y, z), m);
            expr_ref prefix_equality(m.mk_eq(common_left, common_right), m);
            check(sequences, prefix_equality, cancelled);
            check(sequences, prefix_equality, cancelled, true);
            expr_ref suffix_left(seq.str.mk_concat(y, x), m);
            expr_ref suffix_right(seq.str.mk_concat(z, x), m);
            expr_ref suffix_equality(m.mk_eq(suffix_left, suffix_right), m);
            check(sequences, suffix_equality, cancelled);
            check(sequences, suffix_equality, cancelled, true);
            expr_ref tail(seq.str.mk_concat(y, z), m);
            expr_ref front_source(seq.str.mk_concat(x, tail), m);
            expr_ref front_needle(seq.str.mk_concat(x, y), m);
            expr_ref wrong_needle(seq.str.mk_concat(x, z), m);
            expr_ref wrong_front(seq.str.mk_concat(z, y), m);
            check(sequences, seq.str.mk_contains(front_source, front_needle), t);
            check(sequences, seq.str.mk_contains(front_source, wrong_needle), nullptr);
            check(sequences, seq.str.mk_contains(front_source, wrong_front), nullptr);
            check(sequences, seq.str.mk_contains(front_needle, front_source), nullptr);
            check(sequences, seq.str.mk_contains(empty, x), empty_equality);
            check(sequences, seq.str.mk_prefix(empty, x), t);
            check(sequences, seq.str.mk_prefix(x, x), t);
            check(sequences, seq.str.mk_prefix(x, empty), empty_equality);
            check(sequences, seq.str.mk_suffix(empty, x), t);
            check(sequences, seq.str.mk_suffix(x, x), t);
            check(sequences, seq.str.mk_suffix(x, empty), empty_equality);
            check(sequences, seq.str.mk_contains(x, y), nullptr);
            check(sequences, seq.str.mk_prefix(x, y), nullptr);
            check(sequences, seq.str.mk_suffix(x, y), nullptr);
            if (seq.is_string(s)) {
                expr_ref literal(seq.str.mk_string(""), m);
                check(sequences, seq.str.mk_concat(literal, x), x);
                check(sequences, seq.str.mk_concat(x, literal), x);
                check(sequences, seq.str.mk_length(literal), zero);
                check(sequences, seq.str.mk_itos(negative), literal);
                expr_ref negated_positive(arith.mk_uminus(three), m);
                check(sequences, seq.str.mk_itos(negated_positive), literal);
                check(sequences, seq.str.mk_stoi(literal), negative);
                check(sequences, seq.str.mk_stoi(empty), negative);
                check(sequences, seq.str.mk_itos(zero), nullptr);
                check(sequences, seq.str.mk_itos(three), nullptr);
                check(sequences, seq.str.mk_itos(huge_negative), nullptr);
                check(sequences, seq.str.mk_itos(offset), nullptr);
                check(sequences, seq.str.mk_stoi(x), nullptr);
                expr_ref digits(seq.str.mk_string("0123"), m);
                check(sequences, seq.str.mk_stoi(digits), nullptr);
                sort* print_domain[] = {offset->get_sort()};
                func_decl_ref print_namesake(m.mk_func_decl(symbol("str.from_int"), 1, print_domain, s), m);
                expr_ref opaque_print(m.mk_app(print_namesake, negative.get()), m);
                check(sequences, opaque_print, nullptr);
                sort* parse_domain[] = {s};
                func_decl_ref parse_namesake(m.mk_func_decl(symbol("str.to_int"), 1, parse_domain,
                                                            offset->get_sort()), m);
                expr_ref opaque_parse(m.mk_app(parse_namesake, literal.get()), m);
                check(sequences, opaque_parse, nullptr);
            }
            auto* re_sort = seq.re.mk_re(s);
            expr_ref r(m.mk_const(symbol("certified_re_r"), re_sort), m);
            expr_ref q(m.mk_const(symbol("certified_re_q"), re_sort), m);
            expr_ref none(seq.re.mk_empty(re_sort), m), all(seq.re.mk_full_seq(re_sort), m);
            expr_ref reversed(seq.re.mk_reverse(r), m);
            check(sequences, seq.re.mk_reverse(reversed), r);
            check(sequences, seq.re.mk_reverse(none), none);
            check(sequences, seq.re.mk_reverse(all), all);
            check(sequences, reversed, nullptr);
            sort* reverse_domain[] = {re_sort};
            func_decl_ref reverse_namesake(m.mk_func_decl(symbol("re.reverse"), 1,
                                                          reverse_domain, re_sort), m);
            expr_ref opaque_reverse(m.mk_app(reverse_namesake, r.get()), m);
            check(sequences, m.mk_app(reverse_namesake, reversed.get()), nullptr);
            check(sequences, seq.re.mk_reverse(opaque_reverse), nullptr);
            expr_ref epsilon(seq.re.mk_to_re(empty), m);
            check(sequences, seq.re.mk_loop(r, 4u, 2u), none);
            check(sequences, seq.re.mk_loop(r, 0u, 0u), epsilon);
            check(sequences, seq.re.mk_loop(r, 1u, 1u), r);
            check(sequences, seq.re.mk_loop(none, 0u, 4u), epsilon);
            check(sequences, seq.re.mk_loop(none, 2u, 4u), none);
            check(sequences, seq.re.mk_loop(r, 2u, 4u), nullptr);
            check(sequences, seq.re.mk_loop(r, 0u), nullptr);
            check(sequences, seq.re.mk_power(r, 3), nullptr);
            func_decl_ref loop_namesake(m.mk_func_decl(symbol("re.loop"), 1,
                                                       reverse_domain, re_sort), m);
            check(sequences, m.mk_app(loop_namesake, r.get()), nullptr);
            expr_ref allchar(seq.re.mk_full_char(re_sort), m);
            expr_ref plus_allchar(seq.re.mk_plus(allchar), m);
            check(sequences, seq.re.mk_star(allchar), all);
            check(sequences, seq.re.mk_plus(plus_allchar), plus_allchar);
            check(sequences, seq.re.mk_star(r), nullptr);
            check(sequences, plus_allchar, nullptr);
            expr_ref opaque_allchar(m.mk_const(symbol("re.allchar"), re_sort), m);
            check(sequences, seq.re.mk_star(opaque_allchar), nullptr);
            func_decl_ref plus_namesake(m.mk_func_decl(symbol("re.+"), 1, reverse_domain, re_sort), m);
            expr_ref opaque_plus(m.mk_app(plus_namesake, r.get()), m);
            check(sequences, seq.re.mk_plus(opaque_plus), nullptr);
            expr_ref singleton(seq.re.mk_to_re(y), m);
            expr_ref subject_singleton(seq.re.mk_to_re(x), m);
            expr_ref singleton_concat(seq.re.mk_concat(subject_singleton, singleton), m);
            expr_ref joined_word(seq.str.mk_concat(x, y), m);
            expr_ref joined_singleton(seq.re.mk_to_re(joined_word), m);
            check(sequences, singleton_concat, joined_singleton);
            check(sequences, seq.re.mk_concat(subject_singleton, r), nullptr);
            check(sequences, seq.re.mk_concat(r, singleton), nullptr);
            expr_ref unit_singleton(seq.re.mk_to_re(unit), m);
            expr_ref reverse_unit(seq.re.mk_reverse(unit_singleton), m);
            check(sequences, reverse_unit, unit_singleton);
            check(sequences, seq.re.mk_reverse(subject_singleton), nullptr);
            for (auto const& pair : {std::make_pair(singleton_concat, joined_singleton),
                                     std::make_pair(reverse_unit, unit_singleton)}) {
                arena::arena_rewriter public_rewriter(m, params);
                expr_ref actual(m);
                proof_ref proof(m);
                public_rewriter(pair.first, actual, proof);
                ENSURE(actual == pair.second);
                if (proofs) ENSURE(m.get_fact(proof) == m.mk_eq(pair.first, actual));
            }
            for (bool swap : {false, true}) {
                expr_ref accepting(seq.re.mk_union(swap ? r.get() : subject_singleton.get(),
                                                   swap ? subject_singleton.get() : r.get()), m);
                check(sequences, seq.re.mk_in_re(x, accepting), t);
                check(sequences, seq.re.mk_in_re(y, accepting), nullptr);
            }
            sort* singleton_domain[] = {s};
            func_decl_ref singleton_namesake(m.mk_func_decl(
                symbol(seq.is_string(s) ? "str.to_re" : "seq.to.re"),
                1, singleton_domain, re_sort), m);
            expr* singleton_args[] = {x.get()};
            expr_ref opaque_singleton(m.mk_app(singleton_namesake.get(), 1u, singleton_args), m);
            check(sequences, seq.re.mk_concat(opaque_singleton, singleton), nullptr);
            check(sequences, seq.re.mk_reverse(opaque_singleton), nullptr);
            expr_ref opaque_accepting(seq.re.mk_union(r, opaque_singleton), m);
            check(sequences, seq.re.mk_in_re(x, opaque_accepting), nullptr);
            expr_ref member_equality(m.mk_eq(x, y), m);
            check(sequences, seq.re.mk_in_re(x, none), f);
            check(sequences, seq.re.mk_in_re(x, all), t);
            check(sequences, seq.re.mk_in_re(x, singleton), member_equality);
            check(sequences, seq.re.mk_in_re(x, r), nullptr);
            expr_ref star(seq.re.mk_star(r), m);
            expr_ref optional(seq.re.mk_opt(r), m);
            expr_ref bounded_zero(seq.re.mk_loop(r, 0, 4), m);
            expr_ref unbounded_zero(seq.re.mk_loop(r, 0u), m);
            expr_ref exact_zero(seq.re.mk_loop(r, 0u, 0u), m);
            for (auto const& witness : {star, singleton, bounded_zero, unbounded_zero, exact_zero}) {
                expr_ref forward(m.mk_eq(witness, none), m);
                expr_ref backward(m.mk_eq(none, witness), m);
                check(sequences, forward, f);
                check(sequences, backward, f);
                check(sequences, forward, f, true);
                check(sequences, backward, f, true);
                arena::arena_rewriter public_rewriter(m, params);
                for (auto const& equality : {forward, backward}) {
                    expr_ref actual(m);
                    proof_ref proof(m);
                    public_rewriter(equality, actual, proof);
                    ENSURE(m.is_false(actual));
                    if (proofs) ENSURE(m.get_fact(proof) == m.mk_eq(equality, actual));
                }
            }
            check(sequences, m.mk_eq(r, none), nullptr);
            check(sequences, m.mk_eq(r, none), nullptr, true);
            expr_ref positive_loop(seq.re.mk_loop(r, 1, 4), m);
            check(sequences, m.mk_eq(positive_loop, none), nullptr);
            check(sequences, m.mk_eq(positive_loop, none), nullptr, true);
            expr_ref large_zero(seq.re.mk_loop(r, 0, 0x7fffffffu), m);
            check(sequences, m.mk_eq(large_zero, none), f, true);
            expr_ref unsigned_zero(seq.re.mk_loop(r, 0, 0xffffffffu), m);
            check(sequences, m.mk_eq(unsigned_zero, none), nullptr, true);
            expr_ref opaque_loop(m.mk_app(loop_namesake, r.get()), m);
            check(sequences, m.mk_eq(opaque_loop, none), nullptr, true);
            check(sequences, m.mk_eq(opaque_singleton, none), nullptr);
            func_decl_ref star_namesake(m.mk_func_decl(symbol("re.*"), 1, reverse_domain, re_sort), m);
            expr_ref opaque_star(m.mk_app(star_namesake, r.get()), m);
            check(sequences, m.mk_eq(opaque_star, none), nullptr);
            check(sequences, seq.re.mk_in_re(empty, star), t);
            check(sequences, seq.re.mk_in_re(empty, optional), t);
            check(sequences, seq.re.mk_in_re(x, star), nullptr);
            check(sequences, seq.re.mk_in_re(x, optional), nullptr);
            expr_ref positive(seq.re.mk_plus(r), m);
            check(sequences, m.mk_eq(positive, none), nullptr);
            check(sequences, seq.re.mk_in_re(empty, positive), nullptr);
            sort* member_domain[] = {s, re_sort};
            func_decl_ref member_namesake(m.mk_func_decl(symbol("str.in_re"), 2,
                                                         member_domain, m.mk_bool_sort()), m);
            expr* member_args[] = {empty.get(), star.get()};
            check(sequences, m.mk_app(member_namesake.get(), 2u, member_args), nullptr);
            for (bool swap : {false, true}) {
                check(sequences, seq.re.mk_concat(swap ? r.get() : none.get(),
                                                 swap ? none.get() : r.get()), none);
                check(sequences, seq.re.mk_concat(swap ? r.get() : epsilon.get(),
                                                 swap ? epsilon.get() : r.get()), r);
            }
            check(sequences, seq.re.mk_star(star), star);
            check(sequences, seq.re.mk_star(all), all);
            check(sequences, seq.re.mk_star(none), epsilon);
            check(sequences, seq.re.mk_star(epsilon), epsilon);
            check(sequences, seq.re.mk_plus(none), none);
            check(sequences, seq.re.mk_plus(epsilon), epsilon);
            check(sequences, seq.re.mk_plus(star), star);
            check(sequences, seq.re.mk_plus(all), all);
            check(sequences, seq.re.mk_opt(none), epsilon);
            check(sequences, seq.re.mk_opt(epsilon), epsilon);
            check(sequences, seq.re.mk_opt(star), star);
            check(sequences, seq.re.mk_opt(all), all);
            check(sequences, star, nullptr);
            check(sequences, seq.re.mk_plus(r), nullptr);
            check(sequences, seq.re.mk_opt(r), nullptr);
            expr_ref complement(seq.re.mk_complement(r), m);
            check(sequences, seq.re.mk_complement(complement), r);
            check(sequences, seq.re.mk_complement(none), all);
            check(sequences, seq.re.mk_complement(all), none);
            for (bool swap : {false, true}) {
                expr* args[] = {swap ? r.get() : none.get(), swap ? none.get() : r.get()};
                check(sequences, m.mk_app(seq.get_family_id(), OP_RE_UNION, 2, args), r);
                check(sequences, m.mk_app(seq.get_family_id(), OP_RE_INTERSECT, 2, args), none);
                expr* full_args[] = {swap ? r.get() : all.get(), swap ? all.get() : r.get()};
                check(sequences, m.mk_app(seq.get_family_id(), OP_RE_UNION, 2, full_args), all);
                check(sequences, m.mk_app(seq.get_family_id(), OP_RE_INTERSECT, 2, full_args), r);
            }
            for (auto op : {OP_RE_UNION, OP_RE_INTERSECT}) {
                expr* args[] = {r, r};
                check(sequences, m.mk_app(seq.get_family_id(), op, 2, args), r);
                expr* distinct[] = {r, q};
                check(sequences, m.mk_app(seq.get_family_id(), op, 2, distinct), nullptr);
                expr* nary[] = {r, none, q};
                check(sequences, m.mk_app(seq.get_family_id(), op, 3, nary), nullptr);
            }
            check(sequences, seq.re.mk_diff(r, r), none);
            check(sequences, seq.re.mk_diff(none, r), none);
            check(sequences, seq.re.mk_diff(r, all), none);
            check(sequences, seq.re.mk_diff(r, none), r);
            expr_ref complement_q(seq.re.mk_complement(q), m);
            auto binary_re = [&](decl_kind op, expr* left, expr* right) {
                expr* args[] = {left, right};
                return expr_ref(m.mk_app(seq.get_family_id(), op, 2, args), m);
            };
            expr_ref difference(binary_re(OP_RE_INTERSECT, r, complement_q), m);
            check(sequences, seq.re.mk_diff(r, q), difference);
            for (bool swap : {false, true}) {
                check(sequences, binary_re(OP_RE_UNION, swap ? complement.get() : r.get(),
                                           swap ? r.get() : complement.get()), all);
                check(sequences, binary_re(OP_RE_INTERSECT, swap ? complement.get() : r.get(),
                                           swap ? r.get() : complement.get()), none);
                check(sequences, binary_re(OP_RE_XOR, swap ? none.get() : r.get(),
                                           swap ? r.get() : none.get()), r);
                check(sequences, binary_re(OP_RE_XOR, swap ? all.get() : r.get(),
                                           swap ? r.get() : all.get()), complement);
            }
            expr_ref united(binary_re(OP_RE_UNION, r, q), m);
            expr_ref intersected(binary_re(OP_RE_INTERSECT, r, q), m);
            expr_ref demorgan_union(binary_re(OP_RE_INTERSECT, complement, complement_q), m);
            expr_ref demorgan_intersection(binary_re(OP_RE_UNION, complement, complement_q), m);
            check(sequences, seq.re.mk_complement(united), demorgan_union);
            check(sequences, seq.re.mk_complement(intersected), demorgan_intersection);
            check(sequences, binary_re(OP_RE_XOR, r, r), none);
            expr_ref symmetric_difference(binary_re(OP_RE_XOR, r, q), m);
            check(sequences, binary_re(OP_RE_XOR, complement, complement_q), symmetric_difference);
            // The kernel orders xor operands by node id. arena node ids are AST ids, which are
            // recycled, so the canonical orientation follows the ids rather than creation order.
            expr* low = r->get_id() < united->get_id() ? r.get() : united.get();
            expr* high = low == r.get() ? united.get() : r.get();
            expr_ref ordered_xor(binary_re(OP_RE_XOR, low, high), m);
            check(sequences, binary_re(OP_RE_XOR, high, low), ordered_xor);
            check(sequences, ordered_xor, nullptr);
            check(sequences, seq.re.mk_complement(r), nullptr);
            check(sequences, seq.re.mk_concat(r, q), nullptr);
        }
        sort_ref opaque(m.mk_uninterpreted_sort(symbol("certified_seq_element_sort")), m);
        expr_ref opaque_element(m.mk_const(symbol("certified_opaque_element"), opaque), m);
        expr_ref opaque_unit(seq.str.mk_unit(opaque_element), m);
        expr_ref access_zero(arith.mk_int(0), m), access_one(arith.mk_int(1), m);
        check(sequences, seq.str.mk_nth(opaque_unit, access_zero), opaque_element);
        check(sequences, seq.str.mk_nth_i(opaque_unit, access_zero), opaque_element);
        check(sequences, seq.str.mk_nth(opaque_unit, access_one), nullptr);
        check(sequences, m.mk_not(p), nullptr);
    }
    std::cout << "arena certified basic applications: "
              << applications - arithmetic_applications - bv_applications - seq_applications - array_applications
              << ", fallbacks: " << rejected - arithmetic_fallbacks - bv_fallbacks - seq_fallbacks - array_fallbacks << "\n";
    std::cout << "arena certified array (expansion) applications: " << array_applications
              << ", fallbacks: " << array_fallbacks << "\n";
    std::cout << "arena certified arithmetic applications: " << arithmetic_applications
              << ", fallbacks: " << arithmetic_fallbacks << "\n";
    std::cout << "arena certified bv applications: " << bv_applications
              << ", fallbacks: " << bv_fallbacks << "\n";
    ENSURE(bv_applications > 0 && bv_fallbacks > 0);
    std::cout << "arena certified seq applications: " << seq_applications
              << ", fallbacks: " << seq_fallbacks << "\n";
    ENSURE(seq_applications > 0 && seq_fallbacks > 0);
    ENSURE(applications > arithmetic_applications + bv_applications + seq_applications &&
           rejected > arithmetic_fallbacks + bv_fallbacks + seq_fallbacks);
    ENSURE(arithmetic_applications > 0 && arithmetic_fallbacks > 0);
}

void valid(ast_manager& m, expr* formula, ptr_vector<expr> const* finite = nullptr) {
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

// Every certified BV rule group (N5.5), ported from arena_rewriter's certified_bv_groups:
// applications are checked for equivalence (exhaustively over boundary values for wide
// sorts), proofs are extracted and checked, and option-gated groups fall back when disabled.
void bv_groups() {
    ast_manager m(ast_config{PGM_ENABLED});
    reg_decl_plugins(m);
    arena::rewrite_arena a(m);
    arena::rewrite_arena_bridge bridge(a);
    arena::rewrite_builder b(a);
    params_ref params;
    params.set_bool("split_concat_eq", true);
    params.set_bool("bv_extract_prop", true);
    params.set_bool("bv_not_simpl", true);
    arena::certified_bv_rewriter certified(b, params);
    auto bv = [&](decl_kind op, vector<arena::node_id> const& args) { return b.mk_bv(op, args); };
    auto param = [&](decl_kind op, unsigned count, arena::node_id n) {
        parameter p(count);
        return b.mk_bv(op, {n}, 1, &p);
    };
    auto extract = [&](unsigned high, unsigned low, arena::node_id n) {
        parameter ps[] = {parameter(high), parameter(low)};
        return b.mk_bv(OP_EXTRACT, {n}, 2, ps);
    };
    unsigned successful = 0;
    unsigned missing = 0;
    unsigned fallback_controls = 0;
    ptr_vector<expr> const* finite = nullptr;
    ptr_vector<expr> const* boundaries = nullptr;
    auto validate = [&](expr* fact) {
        if (!boundaries) { valid(m, fact, finite); return; }
        unsigned w = b.bv.get_bv_size((*boundaries)[0]);
        rational values[] = {rational(0), rational(1), rational::power_of_two(w - 1) - rational(1),
                             rational::power_of_two(w - 1), rational::power_of_two(w) - rational(1)};
        for (auto x : values) for (auto y : values) {
            expr_safe_replace substitute(m);
            expr_ref vx(b.bv.mk_numeral(x, w), m), vy(b.bv.mk_numeral(y, w), m);
            substitute.insert((*boundaries)[0], vx);
            substitute.insert((*boundaries)[1], vy);
            expr_ref concrete(m);
            substitute(fact, concrete);
            valid(m, concrete);
        }
    };
    auto run = [&](arena::node_id source, bool succeeds = true, bool equality = false,
                   arena::node_id expected = {}) {
        auto mark = a.mark();
        expr_ref before = bridge.export_expr(source);
        arena::node_id result;
        auto nodes = a.num_nodes();
        auto [status, label] = equality ? certified.reduce_eq(a.arg(source, 0), a.arg(source, 1), result)
                                        : certified.reduce(source, result);
        if (!succeeds) {
            ENSURE(status == BR_FAILED && a.num_nodes() == nodes);
            ++fallback_controls;
        }
        else if (status == BR_FAILED) {
            std::cerr << "Uncertified BV application " << successful + missing + 1 << ": " << mk_pp(before, m) << "\n";
            ENSURE(a.num_nodes() == nodes);
            ++missing;
        }
        else {
            ENSURE(status != BR_FAILED);
            ENSURE(label == a.get_decl(source)->get_name());
            expr_ref after = bridge.export_expr(result);
            if (expected != arena::node_id{}) ENSURE(after == bridge.export_expr(expected));
            expr_ref fact(m.mk_eq(before, after), m);
            validate(fact);
            a.replace(source, result, label);
            proof_ref proof = a.extract_proof(source);
            proof_checker checker(m);
            expr_ref_vector conditions(m);
            ENSURE(checker.check(proof, conditions));
            for (expr* condition : conditions) validate(condition);
            ENSURE(a.check_invariant());
            ++successful;
        }
        a.rollback(mark);
        ENSURE(bridge.export_expr(source) == before);
    };
    for (unsigned w : {1u, 4u, 65u, 256u}) {
        expr_ref ex(m.mk_const(symbol("certified_x"), b.bv.mk_sort(w)), m);
        expr_ref ey(m.mk_const(symbol("certified_y"), b.bv.mk_sort(w)), m);
        ptr_vector<expr> variables;
        variables.push_back(ex);
        variables.push_back(ey);
        auto x = bridge.import_expr(ex), y = bridge.import_expr(ey);
        auto zero = b.bv_number(rational(0), w), one = b.bv_number(rational(1), w);
        auto all = b.bv_number(rational(-1), w);
        auto nx = bv(OP_BNOT, {x}), neg = bv(OP_BNEG, {x});
        run(bv(OP_BNOT, {nx}));
        run(bv(OP_BNEG, {neg}));
        run(param(OP_ZERO_EXT, 0, x));
        run(param(OP_SIGN_EXT, 0, x));
        for (auto op : {OP_BADD, OP_BMUL, OP_BAND, OP_BOR, OP_BXOR, OP_BXNOR}) {
            expr* args[] = {ex};
            expr_ref unary(m.mk_app(b.bv.get_family_id(), op, 1, args), m);
            run(bridge.import_expr(unary));
        }
        run(bv(OP_BADD, {x, zero}));
        run(bv(OP_BADD, {zero, x}));
        run(bv(OP_BMUL, {x, one}));
        run(bv(OP_BMUL, {one, x}));
        run(bv(OP_BMUL, {x, zero}));
        run(bv(OP_BMUL, {x, all}));
        run(bv(OP_BMUL, {all, x}));
        run(bv(OP_BSUB, {x, x}));
        run(bv(OP_BSUB, {x, y}));
        for (auto op : {OP_BAND, OP_BOR, OP_BXOR}) {
            run(bv(op, {x, x}));
            run(bv(op, {x, nx}));
        }
        for (auto op : {OP_BNAND, OP_BNOR, OP_BXNOR}) run(bv(op, {x, y}));
        run(bv(OP_BAND, {x, all}));
        run(bv(OP_BOR, {x, zero}));
        run(bv(OP_BXOR, {x, all}));
        run(bv(OP_BNOT, {zero}));
        run(bv(OP_BNOT, {all}));
        for (auto op : {OP_BSHL, OP_BLSHR, OP_BASHR}) {
            run(bv(op, {x, zero}));
            run(bv(op, {zero, y}));
        }
        run(param(OP_ROTATE_LEFT, w, x));
        run(param(OP_ROTATE_RIGHT, 2 * w, x));
        run(bv(OP_EXT_ROTATE_LEFT, {x, b.bv_number(rational(w), w)}));
        run(bv(OP_EXT_ROTATE_RIGHT, {x, b.bv_number(rational(2 * w), w)}));
        run(param(OP_REPEAT, 1, x));
        run(param(OP_REPEAT, 3, x));
        for (auto op : {OP_ULT, OP_ULEQ, OP_UGT, OP_UGEQ, OP_SLT, OP_SLEQ, OP_SGT, OP_SGEQ}) run(bv(op, {x, x}));
        run(bv(OP_ULT, {x, y}));
        run(bv(OP_SGT, {x, y}));
        run(bv(OP_ULEQ, {zero, x}));
        run(bv(OP_ULT, {x, zero}));
        run(bv(OP_ULEQ, {x, zero}));
        if (w <= 4) finite = &variables;
        else boundaries = &variables;
        for (auto op : {OP_BUDIV, OP_BUREM, OP_BSDIV, OP_BSREM, OP_BSMOD}) {
            run(bv(op, {x, one}));
            run(bv(op, {x, zero}));
            run(bv(op, {x, y}));
        }
        for (auto op : {OP_BUREM, OP_BSREM, OP_BSMOD, OP_BUREM_I, OP_BSREM_I, OP_BSMOD_I})
            run(bv(op, {zero, y}), true, false, zero);
        run(bv(OP_BSDIV, {x, all}));
        run(bv(OP_BSREM, {x, all}));
        run(bv(OP_BSMOD, {x, all}));
        run(bv(OP_BNEG_OVFL, {x}));
        for (auto op : {OP_BSDIV_OVFL, OP_BUADD_OVFL, OP_BUSUB_OVFL, OP_BSADD_OVFL, OP_BSSUB_OVFL}) run(bv(op, {x, y}));
        for (auto op : {OP_BUMUL_NO_OVFL, OP_BUMUL_OVFL, OP_BSMUL_NO_OVFL, OP_BSMUL_NO_UDFL, OP_BSMUL_OVFL}) run(bv(op, {x, y}));
        finite = boundaries = nullptr;
        auto sum = bv(OP_BADD, {x, y});
        run(bv(OP_BADD, {sum, x}));
        run(bv(OP_BNEG, {sum}));
        auto product = bv(OP_BMUL, {x, y});
        run(bv(OP_BMUL, {product, x}));
        auto conjunction = bv(OP_BAND, {x, y});
        run(bv(OP_BAND, {conjunction, x}));
        auto joined = bv(OP_CONCAT, {x, y});
        run(bv(OP_CONCAT, {joined, x}));
        run(bv(OP_BNOT, {joined}));
        run(param(OP_ZERO_EXT, 3, x));
        run(param(OP_SIGN_EXT, 3, x));
        auto extended = param(OP_ZERO_EXT, 2, x);
        run(param(OP_ZERO_EXT, 3, extended));
        run(param(OP_SIGN_EXT, 3, extended));
        run(extract(w - 1, 0, extended));
        run(extract(w + 1, 0, extended));
        run(extract(w + 1, w, extended));
        auto sign_extended = param(OP_SIGN_EXT, 2, x);
        run(param(OP_SIGN_EXT, 3, sign_extended));
        run(extract(w + 1, 0, sign_extended));
        run(extract(w + 1, w, sign_extended));
        run(extract(w - 1, 0, joined));
        run(extract(2 * w - 1, w, joined));
        auto high = extract(2 * w - 1, w, joined), low = extract(w - 1, 0, joined);
        run(bv(OP_CONCAT, {high, low}));
        auto nested = extract(w - 1, 0, joined);
        run(extract(w - 1, 0, nested));
        auto unsigned_int = bv(OP_UBV2INT, {x}), signed_int = bv(OP_SBV2INT, {x});
        if (w <= 4) finite = &variables;
        else boundaries = &variables;
        run(param(OP_INT2BV, w, unsigned_int));
        run(param(OP_INT2BV, w + 2, unsigned_int));
        run(param(OP_INT2BV, w, signed_int));
        run(param(OP_INT2BV, w + 2, signed_int));
        run(bv(OP_SBV2INT, {x}));
        run(bv(OP_UBV2INT, {joined}));
        auto integer_sum = b.mk_arith(OP_ADD, {unsigned_int, signed_int});
        auto integer_product = b.mk_arith(OP_MUL, {unsigned_int, signed_int});
        auto integer_difference = b.mk_arith(OP_SUB, {unsigned_int, signed_int});
        auto integer_negative = b.mk_arith(OP_UMINUS, {unsigned_int});
        run(param(OP_INT2BV, w, integer_sum));
        run(param(OP_INT2BV, w, integer_product));
        run(param(OP_INT2BV, w, integer_difference));
        run(param(OP_INT2BV, w, integer_negative));
        auto large_integer = b.number(rational::power_of_two(100) + rational(1), b.arith.mk_int());
        auto large_sum = b.mk_arith(OP_ADD, {large_integer, unsigned_int});
        run(param(OP_INT2BV, w, large_sum));
        finite = boundaries = nullptr;
        run(bv(OP_BCOMP, {x, y}));
        run(bv(OP_BREDOR, {x}));
        run(bv(OP_BREDAND, {x}));
        run(b.mk_basic(OP_EQ, {neg, bv(OP_BNEG, {y})}), true, true);
        run(b.mk_basic(OP_EQ, {joined, bv(OP_CONCAT, {y, x})}), true, true);
        run(param(OP_BIT2BOOL, 0, nx));
        run(param(OP_BIT2BOOL, 0, low));
        run(param(OP_BIT2BOOL, 0, joined));
        run(param(OP_BIT2BOOL, 0, conjunction));
        if (w == 1) run(b.mk_basic(OP_EQ, {x, one}), true, true);
        if (w > 1) {
            auto amount = b.bv_number(rational(1), w);
            run(bv(OP_BSHL, {x, amount}));
            run(bv(OP_BLSHR, {x, amount}));
            auto large = b.bv_number(rational(w), w);
            run(bv(OP_BSHL, {x, large}));
            run(bv(OP_BLSHR, {x, large}));
            run(bv(OP_BASHR, {x, large}));
            run(param(OP_ROTATE_LEFT, 1, x));
            run(param(OP_ROTATE_RIGHT, 1, x));
            run(bv(OP_EXT_ROTATE_LEFT, {x, amount}));
            run(bv(OP_EXT_ROTATE_RIGHT, {x, amount}));
            auto two = b.bv_number(rational(2), w);
            run(bv(OP_BUDIV, {x, two}));
            run(bv(OP_BUREM, {x, two}));
            run(extract(w, w - 1, joined));
            run(extract(w - 2, 0, nested));
            run(extract(w - 2, 0, conjunction));
            if (w <= 4) finite = &variables;
            else boundaries = &variables;
            for (auto operand : {sum, product, neg}) run(extract(w - 2, 0, operand));
            run(param(OP_INT2BV, w - 1, unsigned_int));
            finite = boundaries = nullptr;
            run(bv(OP_BASHR, {x, amount}));
            run(bv(OP_BASHR, {x, b.bv_number(rational(w - 1), w)}));
            run(bv(OP_BASHR, {x, y}), false);
            // Arena keeps (bvashr x k) like legacy unless its sign bit is known; this check
            // exercises the opt-in expansion into a concatenation.
            params_ref expand(params);
            expand.set_bool("arena_bv_ashr_expand", true);
            arena::bv_rewriter native(b, expand);
            for (unsigned shift : {1u, w - 1}) {
                auto source = bv(OP_BASHR, {x, b.bv_number(rational(shift), w)});
                arena::node_id result;
                ENSURE(native.reduce(source, result).first != BR_FAILED);
                ENSURE(b.is_bv(result, OP_CONCAT) && a.num_args(result) == 2);
                expr_ref before = bridge.export_expr(source), after = bridge.export_expr(result);
                expr_ref fact(m.mk_eq(before, after), m);
                validate(fact);
            }
        }
        run(bv(OP_BADD, {x, y}), false);
        run(bv(OP_ULEQ, {x, y}), false);
    }
    expr_ref ep(m.mk_const(symbol("certified_p"), m.mk_bool_sort()), m);
    expr_ref eq(m.mk_const(symbol("certified_q"), m.mk_bool_sort()), m);
    expr_ref er(m.mk_const(symbol("certified_r"), m.mk_bool_sort()), m);
    auto p = bridge.import_expr(ep), q = bridge.import_expr(eq), r = bridge.import_expr(er);
    auto encoded = bv(OP_MKBV, {p, q, r});
    run(encoded);
    run(param(OP_BIT2BOOL, 1, encoded));
    auto encoded_many = bv(OP_MKBV, {p, q, r, p});
    run(encoded_many);
    run(param(OP_BIT2BOOL, 3, encoded_many));
    run(bv(OP_CARRY, {p, q, r}));
    run(bv(OP_XOR3, {p, q, r}));
    expr_ref ex(m.mk_const(symbol("certified_control_x"), b.bv.mk_sort(4)), m);
    expr_ref ey(m.mk_const(symbol("certified_control_y"), b.bv.mk_sort(4)), m);
    auto x = bridge.import_expr(ex), y = bridge.import_expr(ey);
    auto choice = b.mk_basic(OP_ITE, {p, x, y});
    run(extract(2, 0, choice));
    run(param(OP_BIT2BOOL, 1, choice));
    auto conjunction = bv(OP_BAND, {x, y});
    auto nested = bv(OP_BAND, {conjunction, x});
    auto joined = bv(OP_CONCAT, {x, y});
    auto bit = extract(0, 0, y);
    auto mixed = bv(OP_CONCAT, {x, bit});
    auto mixed_many = bv(OP_CONCAT, {mixed, y, bit, x});
    run(mixed_many);
    run(param(OP_BIT2BOOL, 7, mixed_many));
    run(param(OP_BIT2BOOL, 0, bv(OP_BXOR, {x, y, x, y})));
    run(param(OP_REPEAT, 5, x));
    params_ref disabled;
    disabled.set_bool("flat", false);
    disabled.set_bool("elim_sign_ext", false);
    disabled.set_bool("bit2bool", false);
    certified.updt_params(disabled);
    run(nested, false);
    run(extract(2, 0, conjunction), false);
    run(param(OP_SIGN_EXT, 2, x), false);
    run(bv(OP_BNOT, {joined}), false);
    run(b.mk_basic(OP_EQ, {joined, bv(OP_CONCAT, {y, x})}), false, true);
    auto single = extract(0, 0, x), one = b.bv_number(rational(1), 1);
    run(b.mk_basic(OP_EQ, {single, one}), false, true);
    certified.updt_params(params);
    run(nested);
    run(extract(2, 0, conjunction));
    run(param(OP_SIGN_EXT, 2, x));
    run(bv(OP_BNOT, {joined}));
    run(b.mk_basic(OP_EQ, {single, one}), true, true);
    params_ref div0;
    div0.set_bool("hi_div0", false);
    certified.updt_params(div0);
    for (auto op : {OP_BUDIV, OP_BUREM, OP_BSDIV, OP_BSREM, OP_BSMOD}) {
        for (auto rhs : {y, b.bv_number(rational(0), 4)}) {
            auto source = bv(op, {x, rhs});
            auto mark = a.mark();
            arena::node_id result;
            ENSURE(certified.reduce(source, result).first != BR_FAILED);
            expr_ref before = bridge.export_expr(source), after = bridge.export_expr(result);
            expr_ref fact(m.mk_eq(before, after), m);
            th_rewriter reference(m, div0);
            reference(fact);
            ENSURE(m.is_true(fact));
            a.rollback(mark);
        }
    }
    std::cout << "certified BV applications checked: " << successful << "\n";
    std::cout << "BV native-fallback controls checked: " << fallback_controls << "\n";
    if (missing) std::cerr << "Missing certified BV applications: " << missing << "\n";
    ENSURE(missing == 0);
}

// Option forwarding for sign extension (N5.5), ported from arena_rewriter: the certified
// adapter follows elim_sign_ext like arena's own bv rewriter. As in arena1, the global default is
// switched off first so the parameter set by the test is the only enabling source.
void bv_sign_ext_options() {
    struct reset_globals { ~reset_globals() { gparams::reset(); } } reset;
    gparams::set("rewriter.elim_sign_ext", "false");
    ast_manager m;
    reg_decl_plugins(m);
    arena::rewrite_arena a(m);
    arena::rewrite_builder b(a);
    params_ref local;
    auto x = b.mk_var(0, b.bv.mk_sort(4));
    parameter count(1);
    auto source = b.mk_bv(OP_SIGN_EXT, {x}, 1, &count);
    arena::bv_rewriter native(b);
    arena::certified_bv_rewriter certified(b, params_ref());
    arena::node_id result;
    ENSURE(certified.reduce(source, result).first == BR_FAILED);
    local.set_bool("elim_sign_ext", true);
    native.updt_params(local);
    certified.updt_params(local);
    ENSURE(native.reduce(source, result).first != BR_FAILED && b.is_bv(result, OP_CONCAT));
    ENSURE(certified.reduce(source, result).first != BR_FAILED && b.is_bv(result, OP_CONCAT));
    certified.updt_params(params_ref());
    ENSURE(certified.reduce(source, result).first == BR_FAILED);
}

// The certified complex-number rules of the arithmetic adapter (N5.4), ported from
// arena_certified_complex. The public arena result is compared with th_rewriter after
// canonicalization, as in the arena1 test.
void complex_adapter() {
    struct reset_globals { ~reset_globals() { gparams::reset(); } } reset;
    gparams::set("rewriter.arena_certified", "true");
    unsigned applications = 0, fallbacks = 0;
    for (bool proofs : {false, true}) {
        ast_manager m(ast_config{proofs ? PGM_ENABLED : PGM_DISABLED});
        reg_decl_plugins(m);
        arith_util u(m);
        expr_ref x(m.mk_const("cx-x", u.mk_real()), m);
        expr_ref y(m.mk_const("cx-y", u.mk_real()), m);
        expr_ref z(m.mk_const("cx-z", u.mk_real()), m);
        expr_ref w(m.mk_const("cx-w", u.mk_real()), m);
        expr_ref a(u.mk_complex(x, y), m), b(u.mk_complex(z, w), m);
        expr_ref c(m.mk_const("cx-c", u.mk_complex()), m);
        expr_ref d(m.mk_const("cx-d", u.mk_complex()), m);
        expr_ref zero(u.mk_numeral(rational(0), false), m);
        expr_ref complex_zero(u.mk_complex(zero, zero), m);
        arena::rewrite_arena arena(m);
        arena::rewrite_arena_bridge bridge(arena);
        arena::rewrite_builder builder(arena);
        params_ref params;
        arena::certified_arith_rewriter producer(builder, params);
        auto check = [&](expr* source, bool supported = true) {
            expr_ref before(source, m);
            auto mark = arena.mark();
            auto root = bridge.import_expr(before);
            auto nodes = arena.num_nodes();
            arena::node_id result;
            auto [status, rule] = m.is_eq(before) ?
                producer.reduce_eq(arena.arg(root, 0), arena.arg(root, 1), result) :
                producer.reduce(root, result);
            if (!supported) {
                ENSURE(status == BR_FAILED && arena.num_nodes() == nodes);
                ++fallbacks;
            }
            else {
                ENSURE(status != BR_FAILED);
                expr_ref after = bridge.export_expr(result);
                ENSURE(before != after);
                th_rewriter reference(m);
                expr_ref left(before, m), right(after, m);
                reference(left);
                reference(right);
                ENSURE(left == right);
                arena.replace(root, result, rule);
                ENSURE(arena.check_invariant());
                if (proofs) {
                    proof_ref proof = arena.extract_proof(root);
                    ENSURE(m.get_fact(proof) == m.mk_eq(before, after));
                    proof_checker checker(m);
                    expr_ref_vector conditions(m);
                    ENSURE(checker.check(proof, conditions));
                }
                arena::arena_rewriter rewriter(m, params);
                expr_ref normalized(m);
                proof_ref proof(m);
                rewriter(before, normalized, proof);
                ENSURE(normalized != before);
                if (proofs) ENSURE(m.get_fact(proof) == m.mk_eq(before, normalized));
                expr_ref expected(m);
                rewriter(left, expected);
                reference(expected);
                reference(normalized);
                ENSURE(normalized == expected);
                ++applications;
            }
            arena.rollback(mark);
            ENSURE(arena.num_nodes() == 0 && arena.num_proof_records() == 0 && arena.check_invariant());
        };
        check(u.mk_add(a, b));
        check(u.mk_sub(a, b));
        check(u.mk_mul(a, b));
        check(u.mk_div(a, b));
        check(u.mk_uminus(a));
        check(u.mk_real_part(a));
        check(u.mk_imag_part(a));
        check(m.mk_eq(a, b));
        check(u.mk_add(c, d));
        check(u.mk_mul(c, x));
        check(u.mk_add(x, a));
        check(u.mk_div(a, complex_zero));
        check(u.mk_real_part(c), false);
        expr* three[] = {a, b, c};
        check(u.mk_add(3, three), false);
        sort* domain[] = {u.mk_complex()};
        func_decl_ref fake(m.mk_func_decl(symbol("complex.real"), 1, domain, u.mk_real()), m);
        expr_ref application(m.mk_app(fake, a.get()), m);
        check(application, false);
    }
    std::cout << "arena certified complex applications: " << applications
              << ", unsupported fallbacks: " << fallbacks << "\n";
    ENSURE(applications == 24 && fallbacks == 6);
}

// The certified finite-set adapter (N5.7), ported from arena_certified_finite_set.
void finite_set_adapter() {
    struct reset_globals { ~reset_globals() { gparams::reset(); } } reset;
    gparams::set("rewriter.arena_certified", "true");
    unsigned applications = 0, fallbacks = 0, public_applications = 0;
    for (bool proofs : {false, true}) {
        ast_manager m(ast_config{proofs ? PGM_ENABLED : PGM_DISABLED});
        reg_decl_plugins(m);
        arith_util arith(m);
        finite_set_util fs(m);
        sort_ref opaque(m.mk_uninterpreted_sort(symbol("finite_set_carrier")), m);
        sort* carriers[] = {arith.mk_int(), m.mk_bool_sort(), opaque.get()};
        for (sort* carrier : carriers) {
            arena::rewrite_arena a(m);
            arena::rewrite_arena_bridge bridge(a);
            arena::rewrite_builder builder(a);
            params_ref params;
            arena::certified_finite_set_rewriter producer(builder, params);
            arena::arena_rewriter public_rewriter(m, params);
            sort_ref set_sort(fs.mk_finite_set_sort(carrier), m);
            expr_ref s(m.mk_const(symbol("certified_set_s"), set_sort), m);
            expr_ref t(m.mk_const(symbol("certified_set_t"), set_sort), m);
            expr_ref x(m.mk_const(symbol("certified_set_x"), carrier), m);
            expr_ref y(m.mk_const(symbol("certified_set_y"), carrier), m);
            expr_ref empty(fs.mk_empty(set_sort), m);
            expr_ref truth(m.mk_true(), m), falsity(m.mk_false(), m);
            expr_ref singleton(fs.mk_singleton(y), m);
            expr_ref intersection(fs.mk_intersect(s, t), m);
            expr_ref united(fs.mk_union(s, t), m);
            expr_ref reverse_intersection(fs.mk_intersect(t, s), m);
            expr_ref reverse_union(fs.mk_union(t, s), m);
            expr_ref difference(fs.mk_difference(s, t), m);
            expr_ref left_member(fs.mk_in(x, s), m);
            expr_ref right_member(fs.mk_in(x, t), m);
            auto check = [&](expr* source, expr* expected) {
                expr_ref before(source, m), after(expected, m);
                auto mark = a.mark();
                auto id = bridge.import_expr(before);
                if (expected) bridge.import_expr(after);
                auto nodes = a.num_nodes();
                auto asts = m.get_num_asts();
                arena::node_id result;
                auto [status, rule] = m.is_eq(before) ?
                    producer.reduce_eq(a.arg(id, 0), a.arg(id, 1), result) :
                    producer.reduce(id, result);
                ENSURE(m.get_num_asts() == asts);
                if (!expected) {
                    ENSURE(status == BR_FAILED && a.num_nodes() == nodes);
                    ++fallbacks;
                }
                else {
                    ENSURE(status != BR_FAILED && bridge.export_expr(result) == after);
                    ENSURE(rule == to_app(before)->get_decl()->get_name());
                    a.replace(id, result, rule);
                    ENSURE(a.check_invariant());
                    if (proofs) {
                        proof_ref proof = a.extract_proof(id);
                        ENSURE(m.get_fact(proof) == m.mk_eq(before, after));
                        proof_checker checker(m);
                        expr_ref_vector conditions(m);
                        ENSURE(checker.check(proof, conditions));
                    }
                    ++applications;
                }
                a.rollback(mark);
                ENSURE(a.num_nodes() == 0 && a.num_proof_records() == 0 && a.check_invariant());
                if (expected) {
                    expr_ref normalized(m);
                    proof_ref proof(m);
                    public_rewriter(before, normalized, proof);
                    expr_ref canonical(m);
                    proof_ref canonical_proof(m);
                    public_rewriter(after, canonical, canonical_proof);
                    if (normalized != canonical)
                        std::cerr << "Public finite-set mismatch: " << mk_pp(before, m)
                                  << "\nExpected: " << mk_pp(canonical, m)
                                  << "\nActual: " << mk_pp(normalized, m) << "\n";
                    ENSURE(normalized == canonical);
                    if (proofs) ENSURE(m.get_fact(proof) == m.mk_eq(before, normalized));
                    ++public_applications;
                }
            };
            check(fs.mk_union(s, s), s);
            check(fs.mk_intersect(s, s), s);
            for (bool swap : {false, true}) {
                expr* left = swap ? empty.get() : s.get();
                expr* right = swap ? s.get() : empty.get();
                check(fs.mk_union(left, right), s);
                check(fs.mk_intersect(left, right), empty);
                check(fs.mk_union(swap ? intersection.get() : s.get(),
                                  swap ? s.get() : intersection.get()), s);
                check(fs.mk_intersect(swap ? united.get() : s.get(),
                                      swap ? s.get() : united.get()), s);
            }
            check(fs.mk_difference(s, s), empty);
            check(fs.mk_union(s, reverse_intersection), s);
            check(fs.mk_intersect(s, reverse_union), s);
            check(fs.mk_difference(s, empty), s);
            check(fs.mk_difference(empty, s), empty);
            check(fs.mk_subset(s, s), truth);
            check(fs.mk_subset(empty, s), truth);
            expr_ref empty_equality(m.mk_eq(s, empty), m);
            expr_ref subset_equality(m.mk_eq(intersection, s), m);
            check(fs.mk_subset(s, empty), empty_equality);
            check(fs.mk_subset(s, t), subset_equality);
            check(fs.mk_in(x, empty), falsity);
            expr_ref element_equality(m.mk_eq(x, y), m);
            check(fs.mk_in(x, singleton), element_equality);
            expr_ref disjoined(m.mk_or(left_member, right_member), m);
            expr_ref conjoined(m.mk_and(left_member, right_member), m);
            expr_ref negated(m.mk_not(right_member), m);
            expr_ref difference_member(m.mk_and(left_member, negated), m);
            check(fs.mk_in(x, united), disjoined);
            check(fs.mk_in(x, intersection), conjoined);
            check(fs.mk_in(x, difference), difference_member);
            check(fs.mk_union(s, t), nullptr);
            check(fs.mk_intersect(s, t), nullptr);
            check(fs.mk_difference(s, t), nullptr);
            check(fs.mk_in(x, s), nullptr);
            check(fs.mk_size(s), nullptr);
            func_decl_ref lookalike(m.mk_func_decl(symbol("set.union"), set_sort, set_sort, set_sort), m);
            check(m.mk_app(lookalike.get(), s.get(), s.get()), nullptr);
            if (!arith.is_int(carrier)) {
                expr_ref unsupported(fs.mk_size(empty), m);
                check(unsupported, nullptr);
                continue;
            }
            array_util arrays(m);
            sort_ref function_sort(arrays.mk_array_sort(carrier, carrier), m);
            sort_ref predicate_sort(arrays.mk_array_sort(carrier, m.mk_bool_sort()), m);
            expr_ref function(m.mk_const(symbol("certified_set_function"), function_sort), m);
            expr_ref predicate(m.mk_const(symbol("certified_set_predicate"), predicate_sort), m);
            expr_ref u(m.mk_const(symbol("certified_set_u"), carrier), m);
            expr_ref w(m.mk_const(symbol("certified_set_w"), carrier), m);
            expr_ref z(m.mk_const(symbol("certified_set_z"), carrier), m);
            expr_ref range(fs.mk_range(x, y), m), other_range(fs.mk_range(u, w), m);
            expr_ref lower_test(arith.mk_le(x, u), m), upper_test(arith.mk_le(y, w), m);
            expr_ref lower(m.mk_ite(lower_test, u, x), m), upper(m.mk_ite(upper_test, y, w), m);
            expr_ref source(fs.mk_intersect(range, other_range), m);
            expr_ref expected(fs.mk_range(lower, upper), m);
            check(source, expected);
            expr_ref lower_member(arith.mk_le(x, z), m), upper_member(arith.mk_le(z, y), m);
            source = fs.mk_in(z, range);
            expected = m.mk_and(lower_member, upper_member);
            check(source, expected);
            expr_ref zero(arith.mk_int(0), m), one(arith.mk_int(1), m);
            source = fs.mk_size(empty);
            check(source, zero);
            source = fs.mk_size(singleton);
            check(source, one);
            expr_ref condition(arith.mk_le(x, y), m);
            expr_ref distance(arith.mk_sub(y, x), m);
            expr_ref count(arith.mk_add(distance, one), m);
            source = fs.mk_size(range);
            expected = m.mk_ite(condition, count, zero);
            check(source, expected);
            for (auto bounds : {std::pair{-3, -1}, std::pair{2, 1}, std::pair{4, 4}}) {
                expr_ref low(arith.mk_int(bounds.first), m), high(arith.mk_int(bounds.second), m);
                expr_ref interval(fs.mk_range(low, high), m);
                expr_ref nonempty(arith.mk_le(low, high), m);
                expr_ref span(arith.mk_sub(high, low), m);
                expr_ref length(arith.mk_add(span, one), m);
                source = fs.mk_size(interval);
                expected = m.mk_ite(nonempty, length, zero);
                check(source, expected);
            }
            source = fs.mk_map(function, empty);
            check(source, empty);
            expr_ref mapped_element(arrays.mk_select(function, y), m);
            source = fs.mk_map(function, singleton);
            expected = fs.mk_singleton(mapped_element);
            check(source, expected);
            expr_ref mapped_s(fs.mk_map(function, s), m), mapped_t(fs.mk_map(function, t), m);
            source = fs.mk_map(function, united);
            expected = fs.mk_union(mapped_s, mapped_t);
            check(source, expected);
            source = fs.mk_filter(predicate, empty);
            check(source, empty);
            expr_ref selected(arrays.mk_select(predicate, y), m);
            source = fs.mk_filter(predicate, singleton);
            expected = m.mk_ite(selected, singleton, empty);
            check(source, expected);
            expr_ref filtered_s(fs.mk_filter(predicate, s), m), filtered_t(fs.mk_filter(predicate, t), m);
            source = fs.mk_filter(predicate, united);
            expected = fs.mk_union(filtered_s, filtered_t);
            check(source, expected);
            source = fs.mk_filter(predicate, intersection);
            expected = fs.mk_intersect(filtered_s, filtered_t);
            check(source, expected);
            source = fs.mk_filter(predicate, difference);
            expected = fs.mk_difference(filtered_s, filtered_t);
            check(source, expected);
            expr_ref singleton_x(fs.mk_singleton(x), m);
            source = m.mk_eq(singleton_x, singleton);
            check(source, element_equality);
            source = fs.mk_map(function, intersection);
            check(source, nullptr);
            source = fs.mk_map(function, difference);
            check(source, nullptr);
            source = fs.mk_filter(predicate, s);
            check(source, nullptr);
            source = fs.mk_map(function, s);
            check(source, nullptr);
            expr_ref unsupported_function(m.mk_const(symbol("certified_set_bool_map"), predicate_sort), m);
            source = fs.mk_map(unsupported_function, singleton);
            check(source, nullptr);
            source = m.mk_eq(singleton_x, empty);
            check(source, falsity);
            source = m.mk_eq(empty, singleton_x);
            check(source, falsity);
            expr_ref two(arith.mk_int(2), m), three(arith.mk_int(3), m);
            expr_ref single_one(fs.mk_singleton(one), m), single_two(fs.mk_singleton(two), m);
            expr_ref single_three(fs.mk_singleton(three), m);
            expr_ref ground_union(fs.mk_union(single_one, single_two), m);
            expr_ref reversed_ground(fs.mk_union(single_two, single_one), m);
            source = m.mk_eq(ground_union, reversed_ground);
            check(source, truth);
            source = m.mk_eq(ground_union, single_one);
            check(source, falsity);
            expr_ref other_ground(fs.mk_union(single_two, single_three), m);
            expr_ref ground_intersection(fs.mk_intersect(ground_union, other_ground), m);
            source = m.mk_eq(ground_intersection, single_two);
            check(source, truth);
            expr_ref ground_difference(fs.mk_difference(ground_union, single_two), m);
            source = m.mk_eq(ground_difference, single_one);
            check(source, truth);
            auto lambda = [&](sort* domain, expr* body) {
                sort* sorts[] = {domain};
                symbol names[] = {symbol("i")};
                return m.mk_lambda(1, sorts, names, body);
            };
            expr_ref bound(m.mk_var(0, carrier), m), outer_bound(m.mk_var(1, carrier), m);
            expr_ref guard(m.mk_const(symbol("finite_set_guard"), m.mk_bool_sort()), m);
            expr_ref greater(arith.mk_gt(bound, x), m);
            expr_ref greater_function(lambda(carrier, greater), m);
            expr_ref filtered_empty(fs.mk_filter(greater_function, empty), m);
            source = m.mk_eq(filtered_empty, empty);
            check(source, truth);
            source = m.mk_eq(empty, filtered_empty);
            check(source, truth);
            expr_ref constant_function(lambda(carrier, guard), m);
            expr_ref constant_filter(fs.mk_filter(constant_function, s), m);
            expr_ref absent(m.mk_eq(s, empty), m);
            source = m.mk_eq(constant_filter, s);
            expected = m.mk_or(guard, absent);
            check(source, expected);
            expr_ref constant_array(arrays.mk_const_array(predicate_sort, guard), m);
            expr_ref constant_array_filter(fs.mk_filter(constant_array, s), m);
            source = m.mk_eq(constant_array_filter, s);
            check(source, expected);
            expr_ref lower_bound(arith.mk_ge(bound, x), m), upper_bound(arith.mk_le(bound, x), m);
            expr_ref point_body(m.mk_and(lower_bound, upper_bound), m);
            expr_ref point_function(lambda(carrier, point_body), m);
            expr_ref point_filter(fs.mk_filter(point_function, s), m);
            expr_ref point_member(fs.mk_in(x, s), m);
            source = m.mk_eq(point_filter, empty);
            expected = m.mk_not(point_member);
            check(source, expected);
            expr_ref reversed_point(m.mk_and(upper_bound, lower_bound), m);
            expr_ref reversed_point_function(lambda(carrier, reversed_point), m);
            expr_ref reversed_point_filter(fs.mk_filter(reversed_point_function, s), m);
            source = m.mk_eq(empty, reversed_point_filter);
            check(source, expected);
            expr_ref different_upper(arith.mk_le(bound, y), m);
            expr_ref interval_body(m.mk_and(lower_bound, different_upper), m);
            expr_ref interval_function(lambda(carrier, interval_body), m);
            expr_ref interval_filter(fs.mk_filter(interval_function, s), m);
            source = m.mk_eq(interval_filter, empty);
            check(source, nullptr);
            expr_ref below(arith.mk_le(bound, outer_bound), m);
            expr_ref below_function(lambda(carrier, below), m);
            expr_ref below_set(fs.mk_filter(below_function, s), m);
            expr_ref bounds_all(m.mk_eq(below_set, s), m);
            expr_ref maximum_function(lambda(carrier, bounds_all), m);
            expr_ref maxima(fs.mk_filter(maximum_function, s), m);
            source = m.mk_eq(maxima, empty);
            check(source, absent);
            expr_ref tail_filter(fs.mk_filter(greater_function, s), m);
            expr_ref tail_equal(m.mk_eq(tail_filter, s), m);
            for (bool implication : {false, true}) {
                expr_ref body(implication ? m.mk_implies(guard, greater) : m.mk_or(guard, greater), m);
                expr_ref guarded_function(lambda(carrier, body), m);
                expr_ref guarded_filter(fs.mk_filter(guarded_function, s), m);
                source = m.mk_eq(guarded_filter, s);
                expr_ref gate(implication ? m.mk_not(guard) : guard.get(), m);
                expected = m.mk_or(gate, tail_equal);
                check(source, expected);
            }
            datatype_util datatypes(m);
            svector<std::pair<symbol, sort*>> fields;
            fields.push_back({symbol("finite_set_unbox"), carrier});
            func_decl_ref box(m);
            func_decl_ref_vector accessors(m);
            sort_ref boxed(datatypes.mk_tuple_datatype(
                fields, symbol("FiniteSetStamp"), symbol("is_FiniteSetStamp"), box, accessors), m);
            sort_ref boxed_set_sort(fs.mk_finite_set_sort(boxed), m);
            expr_ref boxed_set(m.mk_const(symbol("finite_set_stamps"), boxed_set_sort), m);
            expr_ref boxed_empty(fs.mk_empty(boxed_set_sort), m);
            expr_ref boxed_bound(m.mk_var(0, boxed), m);
            expr_ref unboxed(m.mk_app(accessors.get(0), boxed_bound.get()), m);
            expr_ref boxed_lower(arith.mk_ge(unboxed, x), m), boxed_upper(arith.mk_le(unboxed, x), m);
            expr_ref boxed_point(m.mk_and(boxed_lower, boxed_upper), m);
            expr_ref boxed_function(lambda(boxed, boxed_point), m);
            expr_ref boxed_filter(fs.mk_filter(boxed_function, boxed_set), m);
            expr_ref boxed_x(m.mk_app(box.get(), x.get()), m);
            expr_ref boxed_member(fs.mk_in(boxed_x, boxed_set), m);
            source = m.mk_eq(boxed_filter, boxed_empty);
            expected = m.mk_not(boxed_member);
            check(source, expected);
            expr_ref free_lower(arith.mk_ge(bound, outer_bound), m);
            expr_ref free_upper(arith.mk_le(bound, outer_bound), m);
            expr_ref free_point(m.mk_and(free_lower, free_upper), m);
            expr_ref free_function(lambda(carrier, free_point), m);
            expr_ref free_filter(fs.mk_filter(free_function, s), m);
            source = m.mk_eq(free_filter, empty);
            check(source, nullptr);
            expr_ref four(arith.mk_int(4), m), single_four(fs.mk_singleton(four), m);
            expr_ref three_values(fs.mk_union(ground_union, single_three), m);
            expr_ref four_values(fs.mk_union(three_values, single_four), m);
            source = m.mk_eq(four_values, empty);
            check(source, nullptr);
            expr_ref large(arith.mk_numeral(rational("2147483648"), true), m);
            expr_ref large_singleton(fs.mk_singleton(large), m);
            source = m.mk_eq(large_singleton, empty);
            check(source, nullptr);
            expr_ref node_limit(empty, m);
            for (unsigned i = 0; i < 31; ++i) node_limit = fs.mk_union(node_limit, empty);
            source = m.mk_eq(node_limit, empty);
            check(source, truth);
            node_limit = fs.mk_union(node_limit, empty);
            source = m.mk_eq(node_limit, empty);
            check(source, nullptr);
            expr_ref occurrence_limit(empty, m);
            for (unsigned i = 0; i < 6; ++i) occurrence_limit = fs.mk_union(occurrence_limit, occurrence_limit);
            source = m.mk_eq(occurrence_limit, empty);
            check(source, truth);
            occurrence_limit = fs.mk_union(occurrence_limit, occurrence_limit);
            source = m.mk_eq(occurrence_limit, empty);
            check(source, nullptr);
            expr_ref deep(empty, m);
            for (unsigned i = 0; i < 34; ++i) deep = fs.mk_union(deep, empty);
            source = m.mk_eq(deep, empty);
            check(source, nullptr);
        }
    }
    ENSURE(applications >= 140 && applications == public_applications && fallbacks >= 36);
    std::cout << "arena certified finite-set applications: " << applications
              << "; public applications: " << public_applications
              << "; unsupported fallbacks: " << fallbacks << "\n";
}

// The certified array adapter (N5.8), ported from arena_certified_array.
void array_adapter() {
    struct reset_globals { ~reset_globals() { gparams::reset(); } } reset;
    gparams::set("rewriter.arena_certified", "true");
    unsigned applications = 0, fallbacks = 0;
    for (bool proofs : {false, true}) {
        ast_manager m(ast_config{proofs ? PGM_ENABLED : PGM_DISABLED});
        reg_decl_plugins(m);
        arith_util arith(m);
        array_util arrays(m);
        sort_ref opaque(m.mk_uninterpreted_sort(symbol("array_value")), m);
        for (sort* domain : {arith.mk_int(), m.mk_bool_sort()}) {
            arena::rewrite_arena a(m);
            arena::rewrite_arena_bridge bridge(a);
            arena::rewrite_builder builder(a);
            params_ref params;
            params.set_bool("expand_select_ite", true);
            params.set_bool("expand_select_store", true);
            arena::certified_array_rewriter producer(builder, params);
            auto store = [&](expr* array, expr* index, expr* value) {
                expr* args[] = {array, index, value};
                return arrays.mk_store(3, args);
            };
            sort_ref array_sort(arrays.mk_array_sort(domain, opaque), m);
            expr_ref base(m.mk_const(symbol("array_a"), array_sort), m);
            expr_ref index(m.mk_const(symbol("array_i"), domain), m);
            expr_ref other(m.mk_const(symbol("array_j"), domain), m);
            expr_ref x(m.mk_const(symbol("array_x"), opaque), m);
            expr_ref y(m.mk_const(symbol("array_y"), opaque), m);
            expr_ref constant(arrays.mk_const_array(array_sort, x), m);
            expr_ref stored(store(base, index, x), m);
            auto check = [&](expr* source, expr* expected, params_ref const* options = nullptr) {
                expr_ref before(source, m), after(expected, m);
                auto mark = a.mark();
                auto root = bridge.import_expr(before);
                if (expected) bridge.import_expr(after);
                auto nodes = a.num_nodes();
                auto asts = m.get_num_asts();
                arena::node_id result;
                arena::certified_array_rewriter configured(builder, options ? *options : params);
                auto& active = options ? configured : producer;
                auto [status, rule] = m.is_eq(before) ?
                    active.reduce_eq(a.arg(root, 0), a.arg(root, 1), result) :
                    active.reduce(root, result);
                ENSURE(m.get_num_asts() == asts);
                if (!expected) {
                    ENSURE(status == BR_FAILED && a.num_nodes() == nodes);
                    ++fallbacks;
                }
                else {
                    if (status == BR_FAILED || bridge.export_expr(result) != after)
                        std::cerr << "Certified array mismatch: " << mk_pp(before, m)
                                  << "\nExpected: " << mk_pp(after, m) << "\n";
                    ENSURE(status != BR_FAILED && bridge.export_expr(result) == after);
                    a.replace(root, result, rule);
                    ENSURE(a.check_invariant());
                    if (proofs) {
                        proof_ref proof = a.extract_proof(root);
                        ENSURE(m.get_fact(proof) == m.mk_eq(before, after));
                        proof_checker checker(m);
                        expr_ref_vector conditions(m);
                        ENSURE(checker.check(proof, conditions));
                    }
                    ++applications;
                }
                a.rollback(mark);
                ENSURE(a.num_nodes() == 0 && a.num_proof_records() == 0 && a.check_invariant());
                if (expected) {
                    arena::arena_rewriter public_rewriter(m, options ? *options : params);
                    expr_ref normalized(m), canonical(m);
                    proof_ref proof(m), canonical_proof(m);
                    public_rewriter(before, normalized, proof);
                    public_rewriter(after, canonical, canonical_proof);
                    ENSURE(normalized == canonical);
                    if (proofs) ENSURE(m.get_fact(proof) == m.mk_eq(before, normalized));
                }
            };
            check(arrays.mk_select(stored, index), x);
            expr_ref zero(domain == arith.mk_int() ? arith.mk_numeral(rational(0), true) : m.mk_false(), m);
            expr_ref one(domain == arith.mk_int() ? arith.mk_numeral(rational(1), true) : m.mk_true(), m);
            expr_ref first(store(base, zero, x), m);
            expr_ref skipped(arrays.mk_select(base, one), m);
            check(arrays.mk_select(first, one), skipped);
            expr_ref second(store(first, zero, y), m);
            check(arrays.mk_select(second, one), arrays.mk_select(first, one));
            if (domain == arith.mk_int()) {
                expr_ref two(arith.mk_numeral(rational(2), true), m);
                expr_ref chain(store(first, one, y), m);
                expr_ref chain_tail(arrays.mk_select(first, two), m);
                check(arrays.mk_select(chain, two), chain_tail);
            }
            expr_ref selected(arrays.mk_select(base, other), m);
            expr_ref condition(m.mk_eq(index, other), m);
            expr_ref guarded(m.mk_ite(condition, x, selected), m);
            check(arrays.mk_select(stored, other), guarded);
            params_ref disabled(params);
            disabled.set_bool("arena_private_store", true);
            check(arrays.mk_select(stored, other), nullptr, &disabled);
            disabled.set_bool("arena_private_store", false);
            disabled.set_bool("expand_select_store", false);
            check(arrays.mk_select(stored, other), nullptr, &disabled);
            disabled.set_bool("blast_select_store", true);
            check(arrays.mk_select(stored, other), guarded, &disabled);
            check(arrays.mk_select(constant, index), x);
            expr_ref choice(m.mk_const(symbol("array_condition"), m.mk_bool_sort()), m);
            expr_ref second_array(m.mk_const(symbol("array_b"), array_sort), m);
            expr_ref branch(m.mk_ite(choice, base, second_array), m);
            expr_ref left(arrays.mk_select(base, index), m);
            expr_ref right(arrays.mk_select(second_array, index), m);
            expr_ref distributed(m.mk_ite(choice, left, right), m);
            check(arrays.mk_select(branch, index), distributed);
            params_ref ite_disabled(params);
            ite_disabled.set_bool("expand_select_ite", false);
            check(arrays.mk_select(branch, index), nullptr, &ite_disabled);
            check(store(stored, index, y), store(base, index, y));
            check(store(constant, index, x), constant);
            check(store(base, index, left), base);
            func_decl_ref function(m.mk_func_decl(symbol("array_map"), opaque, m.mk_bool_sort()), m);
            expr* args[] = {constant};
            expr_ref mapped(arrays.mk_map(function, 1, args), m);
            expr_ref applied(m.mk_app(function, x.get()), m);
            expr_ref mapped_constant(arrays.mk_const_array(mapped->get_sort(), applied), m);
            check(mapped, mapped_constant);
            expr* bases[] = {base};
            expr_ref mapped_base(arrays.mk_map(function, 1, bases), m);
            expr_ref selected_map(arrays.mk_select(mapped_base, index), m);
            expr_ref mapped_read(m.mk_app(function, left.get()), m);
            check(selected_map, mapped_read);
            func_decl_ref index_function(m.mk_func_decl(symbol("array_function"), domain, opaque), m);
            expr_ref as_array(arrays.mk_as_array(index_function), m);
            expr_ref applied_index(m.mk_app(index_function, index.get()), m);
            check(arrays.mk_select(as_array, index), applied_index);
            params_ref sorted(params);
            sorted.set_bool("sort_store", true);
            auto order_mark = a.mark();
            auto zero_id = bridge.import_expr(zero);
            auto one_id = bridge.import_expr(one);
            bool zero_first = builder.compare(zero_id, one_id) < 0;
            a.rollback(order_mark);
            expr* low = zero_first ? zero.get() : one.get();
            expr* high = zero_first ? one.get() : zero.get();
            expr_ref reverse(store(store(base, high, y), low, x), m);
            expr_ref in_order(store(store(base, low, x), high, y), m);
            check(reverse, in_order, &sorted);
            params_ref unsorted(params);
            unsorted.set_bool("sort_store", false);
            check(reverse, nullptr, &unsorted);
            expr_ref chain(store(first, one, y), m);
            expr_ref overwrite(store(chain, zero, y), m);
            expr_ref without_first(store(store(base, one, y), zero, y), m);
            check(overwrite, without_first, &unsorted);
            expr_ref other_constant(arrays.mk_const_array(array_sort, y), m);
            expr_ref eq_values(m.mk_eq(x, y), m);
            check(m.mk_eq(constant, other_constant), eq_values);
            check(m.mk_eq(other_constant, constant), m.mk_eq(y, x));
            expr_ref eq_read(m.mk_eq(left, x), m);
            check(m.mk_eq(stored, base), eq_read);
            check(m.mk_eq(base, stored), eq_read);
            sort_ref set_sort(arrays.mk_array_sort(domain, m.mk_bool_sort()), m);
            expr_ref set(m.mk_const(symbol("array_set"), set_sort), m);
            expr* sets[] = {set};
            check(m.mk_app(arrays.get_family_id(), OP_SET_UNION, 1, sets), set);
            check(m.mk_app(arrays.get_family_id(), OP_SET_INTERSECT, 1, sets), set);
            expr_ref set_b(m.mk_const(symbol("array_set_b"), set_sort), m);
            auto map_bool = [&](decl_kind op, std::initializer_list<expr*> operands) {
                ptr_buffer<sort, 3> signature;
                signature.resize(static_cast<unsigned>(operands.size()), m.mk_bool_sort());
                func_decl_ref f(m.mk_func_decl(m.get_basic_family_id(), op, 0, nullptr,
                                               signature.size(), signature.data()), m);
                return expr_ref(arrays.mk_map(f, static_cast<unsigned>(operands.size()), operands.begin()), m);
            };
            expr_ref not_a(map_bool(OP_NOT, {set})), not_b(map_bool(OP_NOT, {set_b}));
            expr_ref both(map_bool(OP_AND, {set, set_b}));
            expr_ref both_reversed(map_bool(OP_AND, {set_b, set}));
            expr_ref neither(map_bool(OP_NOT, {both}));
            expr_ref neither_reversed(map_bool(OP_NOT, {both_reversed}));
            expr_ref residual(map_bool(OP_AND, {set, not_b}));
            expr_ref empty(arrays.mk_const_array(set_sort, m.mk_false()), m);
            check(map_bool(OP_NOT, {not_a}), set);
            check(map_bool(OP_AND, {set, both}), both);
            check(map_bool(OP_AND, {set, both_reversed}), both_reversed);
            check(map_bool(OP_AND, {set, not_a}), empty);
            check(map_bool(OP_AND, {set, neither}), residual);
            check(map_bool(OP_AND, {set, neither_reversed}), residual);
            expr* two_sets[] = {set, set_b};
            expr_ref joined(map_bool(OP_OR, {set, set_b}));
            check(m.mk_app(arrays.get_family_id(), OP_SET_UNION, 2, two_sets), joined);
            check(m.mk_app(arrays.get_family_id(), OP_SET_DIFFERENCE, 2, two_sets), residual);
            expr_ref subset_target(m.mk_eq(both, set), m);
            check(m.mk_app(arrays.get_family_id(), OP_SET_SUBSET, 2, two_sets), subset_target);
            check(map_bool(OP_AND, {set, not_b}), nullptr);
            check(map_bool(OP_OR, {set, set_b}), nullptr);
            func_decl_ref fake_not(m.mk_func_decl(symbol("not"), m.mk_bool_sort(), m.mk_bool_sort()), m);
            expr* fake_args[] = {set};
            expr_ref not_named_not(arrays.mk_map(fake_not, 1, fake_args), m);
            check(map_bool(OP_NOT, {not_named_not}), nullptr);
            if (domain == arith.mk_int()) {
                auto check_or = [&](sort* signature) {
                    expr_ref oa(m.mk_const("or_a", signature), m);
                    expr_ref ob(m.mk_const("or_b", signature), m);
                    expr_ref onot_a(map_bool(OP_NOT, {oa}));
                    expr_ref onot_b(map_bool(OP_NOT, {ob}));
                    expr_ref either(map_bool(OP_OR, {oa, ob}));
                    expr_ref reversed(map_bool(OP_OR, {ob, oa}));
                    expr_ref full(arrays.mk_const_array(signature, m.mk_true()), m);
                    expr_ref conjunction(map_bool(OP_AND, {oa, ob}));
                    expr_ref reverse_conjunction(map_bool(OP_AND, {ob, oa}));
                    expr_ref not_conjunction(map_bool(OP_NOT, {conjunction}));
                    expr_ref not_reverse_conjunction(map_bool(OP_NOT, {reverse_conjunction}));
                    expr_ref remaining(map_bool(OP_AND, {oa, onot_b}));
                    check(map_bool(OP_AND, {not_conjunction, oa}), remaining);
                    check(map_bool(OP_AND, {not_reverse_conjunction, oa}), remaining);
                    check(map_bool(OP_AND, {not_conjunction, onot_a}), nullptr);
                    check(map_bool(OP_OR, {oa, either}), either);
                    check(map_bool(OP_OR, {oa, reversed}), reversed);
                    check(map_bool(OP_OR, {oa, onot_a}), full);
                    check(map_bool(OP_OR, {oa, onot_b}), nullptr);
                    sort* domains[] = {m.mk_bool_sort(), m.mk_bool_sort()};
                    func_decl_ref fake_or(m.mk_func_decl(symbol("or"), 2, domains, m.mk_bool_sort()), m);
                    expr* operands[] = {oa, ob};
                    expr_ref named_or(arrays.mk_map(fake_or, 2, operands), m);
                    check(map_bool(OP_OR, {oa, named_or}), nullptr);
                    expr* conjunction_operand[] = {conjunction};
                    expr_ref fake_negation(arrays.mk_map(fake_not, 1, conjunction_operand), m);
                    check(map_bool(OP_AND, {fake_negation, oa}), nullptr);
                    for (auto op : {OP_AND, OP_OR}) {
                        check(map_bool(op, {oa, oa}), oa);
                        expr_ref nested(op == OP_AND ? conjunction : either);
                        expr_ref nested_reversed(op == OP_AND ? reverse_conjunction : reversed);
                        check(map_bool(op, {nested, oa}), nested);
                        check(map_bool(op, {nested_reversed, oa}), nested_reversed);
                        expr_ref crossed(op == OP_AND ? either : conjunction);
                        check(map_bool(op, {crossed, oa}), nullptr);
                        func_decl_ref named(m.mk_func_decl(symbol(op == OP_AND ? "and" : "or"),
                                                           2, domains, m.mk_bool_sort()), m);
                        expr* duplicates[] = {oa, oa};
                        expr_ref forged(arrays.mk_map(named, 2, duplicates), m);
                        check(forged, nullptr);
                        expr_ref forged_nested(arrays.mk_map(named, 2, operands), m);
                        check(map_bool(op, {forged_nested, oa}), nullptr);
                        expr* nested_operands[] = {nested, oa};
                        expr_ref forged_outer(arrays.mk_map(named, 2, nested_operands), m);
                        check(forged_outer, nullptr);
                        if (op == OP_AND) {
                            expr_ref negated_forged(map_bool(OP_NOT, {forged}));
                            check(map_bool(OP_AND, {negated_forged, oa}), nullptr);
                        }
                    }
                };
                for (sort* left : {m.mk_bool_sort(), arith.mk_int(), opaque.get()}) {
                    sort_ref signature(arrays.mk_array_sort(left, m.mk_bool_sort()), m);
                    check_or(signature);
                    for (sort* right : {m.mk_bool_sort(), arith.mk_int(), opaque.get()}) {
                        sort_ref pair(arrays.mk_array_sort(left, right, m.mk_bool_sort()), m);
                        check_or(pair);
                    }
                }
                sort_ref carrier_set_sort(arrays.mk_array_sort(opaque, m.mk_bool_sort()), m);
                expr_ref carrier_a(m.mk_const("carrier_a", carrier_set_sort), m);
                expr_ref carrier_b(m.mk_const("carrier_b", carrier_set_sort), m);
                expr_ref carrier_not_a(map_bool(OP_NOT, {carrier_a}));
                expr_ref carrier_not_b(map_bool(OP_NOT, {carrier_b}));
                expr_ref carrier_both(map_bool(OP_AND, {carrier_a, carrier_b}));
                expr_ref carrier_reversed(map_bool(OP_AND, {carrier_b, carrier_a}));
                expr_ref carrier_neither(map_bool(OP_NOT, {carrier_both}));
                expr_ref carrier_neither_reversed(map_bool(OP_NOT, {carrier_reversed}));
                expr_ref carrier_residual(map_bool(OP_AND, {carrier_a, carrier_not_b}));
                expr_ref carrier_empty(arrays.mk_const_array(carrier_set_sort, m.mk_false()), m);
                check(map_bool(OP_NOT, {carrier_not_a}), carrier_a);
                check(map_bool(OP_AND, {carrier_a, carrier_both}), carrier_both);
                check(map_bool(OP_AND, {carrier_a, carrier_reversed}), carrier_reversed);
                check(map_bool(OP_AND, {carrier_a, carrier_not_a}), carrier_empty);
                check(map_bool(OP_AND, {carrier_a, carrier_neither}), carrier_residual);
                check(map_bool(OP_AND, {carrier_a, carrier_neither_reversed}), carrier_residual);
                expr* carrier_sets[] = {carrier_a, carrier_b};
                expr_ref carrier_joined(map_bool(OP_OR, {carrier_a, carrier_b}));
                check(m.mk_app(arrays.get_family_id(), OP_SET_UNION, 2, carrier_sets), carrier_joined);
                check(m.mk_app(arrays.get_family_id(), OP_SET_DIFFERENCE, 2, carrier_sets), carrier_residual);
                expr_ref carrier_subset(m.mk_eq(carrier_both, carrier_a), m);
                check(m.mk_app(arrays.get_family_id(), OP_SET_SUBSET, 2, carrier_sets), carrier_subset);
                func_decl_ref carrier_function(m.mk_func_decl(symbol("carrier_function"), opaque, opaque), m);
                expr_ref carrier_as_array(arrays.mk_as_array(carrier_function), m);
                expr_ref carrier_applied(m.mk_app(carrier_function, x.get()), m);
                check(arrays.mk_select(carrier_as_array, x), carrier_applied);
                check(map_bool(OP_AND, {carrier_a, carrier_not_b}), nullptr);
                check(map_bool(OP_OR, {carrier_a, carrier_b}), nullptr);
                expr* carrier_args[] = {carrier_a};
                expr_ref carrier_fake_not(arrays.mk_map(fake_not, 1, carrier_args), m);
                check(map_bool(OP_NOT, {carrier_fake_not}), nullptr);
                sort_ref carrier_multi(arrays.mk_array_sort(opaque, opaque, m.mk_bool_sort()), m);
                expr_ref carrier_multi_a(m.mk_const("carrier_multi", carrier_multi), m);
                expr_ref carrier_multi_not(map_bool(OP_NOT, {carrier_multi_a}));
                check(map_bool(OP_NOT, {carrier_multi_not}), carrier_multi_a);
                sort_ref boolean_pair(arrays.mk_array_sort(opaque, m.mk_bool_sort(), m.mk_bool_sort()), m);
                sort_ref mixed_pair(arrays.mk_array_sort(arith.mk_int(), opaque, m.mk_bool_sort()), m);
                for (auto* paired_sort : {carrier_multi.get(), boolean_pair.get(), mixed_pair.get()}) {
                    sort_ref paired(paired_sort, m);
                    expr_ref pa(m.mk_const("paired_a", paired), m);
                    expr_ref pb(m.mk_const("paired_b", paired), m);
                    expr_ref pnot_a(map_bool(OP_NOT, {pa}));
                    expr_ref pnot_b(map_bool(OP_NOT, {pb}));
                    expr_ref pboth(map_bool(OP_AND, {pa, pb}));
                    expr_ref preversed(map_bool(OP_AND, {pb, pa}));
                    expr_ref pneither(map_bool(OP_NOT, {pboth}));
                    expr_ref pneither_reversed(map_bool(OP_NOT, {preversed}));
                    expr_ref presidual(map_bool(OP_AND, {pa, pnot_b}));
                    expr_ref pempty(arrays.mk_const_array(paired, m.mk_false()), m);
                    check(map_bool(OP_NOT, {pnot_a}), pa);
                    check(map_bool(OP_AND, {pa, pboth}), pboth);
                    check(map_bool(OP_AND, {pa, preversed}), preversed);
                    check(map_bool(OP_AND, {pa, pnot_a}), pempty);
                    check(map_bool(OP_AND, {pa, pneither}), presidual);
                    check(map_bool(OP_AND, {pa, pneither_reversed}), presidual);
                    expr* operands[] = {pa, pb};
                    expr_ref pjoined(map_bool(OP_OR, {pa, pb}));
                    check(m.mk_app(arrays.get_family_id(), OP_SET_UNION, 2, operands), pjoined);
                    check(m.mk_app(arrays.get_family_id(), OP_SET_DIFFERENCE, 2, operands), presidual);
                    expr_ref psubset(m.mk_eq(pboth, pa), m);
                    check(m.mk_app(arrays.get_family_id(), OP_SET_SUBSET, 2, operands), psubset);
                    check(map_bool(OP_AND, {pa, pnot_b}), nullptr);
                    check(map_bool(OP_OR, {pa, pb}), nullptr);
                    expr* fake_operands[] = {pa};
                    expr_ref pfake(arrays.mk_map(fake_not, 1, fake_operands), m);
                    check(map_bool(OP_NOT, {pfake}), nullptr);
                }
                sort* three_domains[] = {opaque, opaque, opaque};
                sort_ref triple(arrays.mk_array_sort(3, three_domains, m.mk_bool_sort()), m);
                expr_ref triple_a(m.mk_const("triple_a", triple), m);
                expr_ref triple_not(map_bool(OP_NOT, {triple_a}));
                check(map_bool(OP_NOT, {triple_not}), nullptr);
            }
            check(arrays.mk_select(base, index), nullptr);
            check(store(base, index, x), nullptr);
            check(m.mk_eq(base, second_array), nullptr);
            func_decl_ref fake(m.mk_func_decl(symbol("select"), array_sort, domain, opaque), m);
            check(m.mk_app(fake.get(), base.get(), index.get()), nullptr);

            sort_ref multi(arrays.mk_array_sort(opaque, domain, opaque), m);
            expr_ref multi_base(m.mk_const(symbol("array_multi"), multi), m);
            expr_ref multi_const(arrays.mk_const_array(multi, x), m);
            expr* store_args[] = {multi_const, x, index, x};
            expr_ref multi_store(arrays.mk_store(4, store_args), m);
            check(arrays.mk_select(multi_const, x, index), x);
            check(multi_store, multi_const);
            expr_ref multi_other(arrays.mk_const_array(multi, y), m);
            check(m.mk_eq(multi_const, multi_other), eq_values);
            expr* multi_store_args[] = {multi_base, x, index, y};
            expr_ref multi_stored(arrays.mk_store(4, multi_store_args), m);
            check(arrays.mk_select(multi_stored, x, index), y);
            sort_ref opaque_domain(arrays.mk_array_sort(opaque, opaque), m);
            expr_ref opaque_base(m.mk_const(symbol("array_opaque_index"), opaque_domain), m);
            expr_ref opaque_store(store(opaque_base, x, y), m);
            check(arrays.mk_select(opaque_store, x), y);
            expr_ref opaque_selected(arrays.mk_select(opaque_base, y), m);
            expr_ref opaque_condition(m.mk_eq(x, y), m);
            expr_ref opaque_guarded(m.mk_ite(opaque_condition, y, opaque_selected), m);
            expr_ref opaque_read(arrays.mk_select(opaque_store, y), m);
            check(opaque_read, opaque_guarded);
            params_ref opaque_disabled(params);
            opaque_disabled.set_bool("arena_private_store", true);
            check(opaque_read, nullptr, &opaque_disabled);
            opaque_disabled.set_bool("arena_private_store", false);
            opaque_disabled.set_bool("expand_select_store", false);
            check(opaque_read, nullptr, &opaque_disabled);
            if (domain == arith.mk_int()) {
                for (sort* first_sort : {m.mk_bool_sort(), arith.mk_int(), opaque.get()})
                    for (sort* second_sort : {m.mk_bool_sort(), arith.mk_int(), opaque.get()})
                        for (sort* result_sort : {m.mk_bool_sort(), opaque.get()}) {
                            sort* domains[] = {first_sort, second_sort};
                            func_decl_ref function(m.mk_func_decl(symbol("binary_array_function"), 2, domains, result_sort), m);
                            expr_ref function_array(arrays.mk_as_array(function), m);
                            expr_ref first(m.mk_const("binary_array_first", first_sort), m);
                            expr_ref second(m.mk_const("binary_array_second", second_sort), m);
                            expr* indices[] = {first, second};
                            expr_ref applied(m.mk_app(function.get(), 2, indices), m);
                            check(arrays.mk_select(function_array, first, second), applied);
                            expr_ref other_array(m.mk_const("binary_array_opaque", function_array->get_sort()), m);
                            check(arrays.mk_select(other_array, first, second), nullptr);
                        }
                sort_ref map_value(m.mk_uninterpreted_sort(symbol("map_value")), m);
                sort_ref map_result(m.mk_uninterpreted_sort(symbol("map_result")), m);
                auto check_map_read = [&](std::initializer_list<sort*> indices, sort* result_sort,
                                          bool third_operand = false) {
                    unsigned dimensions = static_cast<unsigned>(indices.size());
                    sort_ref left_sort(arrays.mk_array_sort(dimensions, indices.begin(), arith.mk_int()), m);
                    sort_ref right_sort(arrays.mk_array_sort(dimensions, indices.begin(), map_value), m);
                    expr_ref left(m.mk_const("binary_map_left", left_sort), m);
                    expr_ref right(m.mk_const("binary_map_right", right_sort), m);
                    sort* signature[] = {arith.mk_int(), map_value, arith.mk_int()};
                    unsigned arity = third_operand ? 3 : 2;
                    func_decl_ref function(m.mk_func_decl(symbol("binary_map_function"), arity, signature, result_sort), m);
                    expr* operands[] = {left, right, left};
                    expr_ref mapped(arrays.mk_map(function, arity, operands), m);
                    expr_ref_vector selected(m);
                    selected.push_back(mapped);
                    for (sort* index_sort : indices)
                        selected.push_back(m.mk_fresh_const("binary_map_index", index_sort));
                    expr_ref source(arrays.mk_select(selected.size(), selected.data()), m);
                    if (third_operand || dimensions == 3) {
                        check(source, nullptr);
                        return;
                    }
                    expr_ref_vector arguments(m);
                    for (unsigned i = 0; i < arity; ++i) {
                        selected[0] = operands[i];
                        expr_ref read(arrays.mk_select(selected.size(), selected.data()), m);
                        arguments.push_back(read);
                    }
                    expr_ref expected(m.mk_app(function.get(), arguments.size(), arguments.data()), m);
                    check(source, expected);
                };
                for (sort* first_sort : {m.mk_bool_sort(), arith.mk_int(), opaque.get()})
                    for (sort* second_sort : {m.mk_bool_sort(), arith.mk_int(), opaque.get()})
                        for (sort* result_sort : {m.mk_bool_sort(), map_result.get()})
                            check_map_read({first_sort, second_sort}, result_sort);
                for (sort* result_sort : {m.mk_bool_sort(), map_result.get()}) {
                    check_map_read({m.mk_bool_sort(), m.mk_bool_sort()}, result_sort, true);
                    check_map_read({arith.mk_int(), opaque.get(), m.mk_bool_sort()}, result_sort);
                }
                auto check_constant_map = [&](std::initializer_list<sort*> indices, sort* result_sort,
                                              bool third_operand = false, bool opaque_second = false) {
                    unsigned dimensions = static_cast<unsigned>(indices.size());
                    sort_ref left_sort(arrays.mk_array_sort(dimensions, indices.begin(), arith.mk_int()), m);
                    sort_ref right_sort(arrays.mk_array_sort(dimensions, indices.begin(), map_value), m);
                    expr_ref left_value(m.mk_fresh_const("constant_map_left", arith.mk_int()), m);
                    expr_ref right_value(m.mk_fresh_const("constant_map_right", map_value), m);
                    expr_ref left(arrays.mk_const_array(left_sort, left_value), m);
                    expr_ref right(opaque_second ? m.mk_fresh_const("constant_map_array", right_sort) :
                                                  arrays.mk_const_array(right_sort, right_value), m);
                    sort* signature[] = {arith.mk_int(), map_value, arith.mk_int()};
                    unsigned arity = third_operand ? 3 : 2;
                    func_decl_ref function(m.mk_func_decl(symbol("constant_map_function"), arity, signature, result_sort), m);
                    expr* operands[] = {left, right, left};
                    expr_ref source(arrays.mk_map(function, arity, operands), m);
                    if (third_operand || opaque_second || dimensions == 3) {
                        check(source, nullptr);
                        return;
                    }
                    expr* values[] = {left_value, right_value};
                    expr_ref applied(m.mk_app(function.get(), 2, values), m);
                    expr_ref expected(arrays.mk_const_array(source->get_sort(), applied), m);
                    check(source, expected);
                };
                for (sort* first_sort : {m.mk_bool_sort(), arith.mk_int(), opaque.get()})
                    for (sort* second_sort : {m.mk_bool_sort(), arith.mk_int(), opaque.get()})
                        for (sort* result_sort : {m.mk_bool_sort(), map_result.get()})
                            check_constant_map({first_sort, second_sort}, result_sort);
                for (sort* result_sort : {m.mk_bool_sort(), map_result.get()}) {
                    check_constant_map({m.mk_bool_sort(), opaque.get()}, result_sort, true);
                    check_constant_map({arith.mk_int(), opaque.get(), m.mk_bool_sort()}, result_sort);
                    check_constant_map({m.mk_bool_sort(), opaque.get()}, result_sort, false, true);
                }
                for (sort* result_sort : {m.mk_bool_sort(), opaque.get()}) {
                    sort* domains[] = {arith.mk_int(), opaque, m.mk_bool_sort()};
                    func_decl_ref function(m.mk_func_decl(symbol("triple_array_function"), 3, domains, result_sort), m);
                    expr_ref function_array(arrays.mk_as_array(function), m);
                    expr_ref first(arith.mk_numeral(rational(0), true), m);
                    expr_ref third(m.mk_true(), m);
                    expr* args[] = {function_array, first, x, third};
                    expr_ref selected(arrays.mk_select(4, args), m);
                    check(selected, nullptr);
                }
                auto store_equality = [&](sort* first_sort, sort* second_sort) {
                    sort_ref type(second_sort ? arrays.mk_array_sort(first_sort, second_sort, opaque) :
                                                arrays.mk_array_sort(first_sort, opaque), m);
                    expr_ref array(m.mk_const("store_eq_array", type), m);
                    expr_ref other_array(m.mk_const("store_eq_other", type), m);
                    expr_ref first_index(m.mk_const("store_eq_first", first_sort), m);
                    expr_ref second_index(m);
                    expr_ref_vector args(m);
                    args.push_back(array);
                    args.push_back(first_index);
                    if (second_sort) {
                        second_index = m.mk_const("store_eq_second", second_sort);
                        args.push_back(second_index);
                    }
                    args.push_back(y);
                    expr_ref written(arrays.mk_store(args.size(), args.data()), m);
                    expr_ref read(second_sort ? arrays.mk_select(array, first_index, second_index) :
                                                arrays.mk_select(array, first_index), m);
                    expr_ref expected(m.mk_eq(read, y), m);
                    check(m.mk_eq(written, array), expected);
                    check(m.mk_eq(array, written), expected);
                    check(m.mk_eq(written, other_array), nullptr);
                };
                store_equality(opaque, nullptr);
                for (sort* first_sort : {m.mk_bool_sort(), arith.mk_int(), opaque.get()})
                    for (sort* second_sort : {m.mk_bool_sort(), arith.mk_int(), opaque.get()})
                        store_equality(first_sort, second_sort);
                sort* domains[] = {opaque, opaque, opaque};
                sort_ref triple(arrays.mk_array_sort(3, domains, opaque), m);
                expr_ref array(m.mk_const("store_eq_triple", triple), m);
                expr* args[] = {array, x, x, x, y};
                expr_ref written(arrays.mk_store(5, args), m);
                check(m.mk_eq(written, array), nullptr);
            }
        }
    }
    ENSURE(applications >= 130 && fallbacks >= 52);
    std::cout << "arena certified array applications/public checks: " << applications
              << "; unsupported fallbacks: " << fallbacks << "\n";
}

}

void datatype_adapter() {
    struct reset_globals { ~reset_globals() { gparams::reset(); } } reset;
    gparams::set("rewriter.arena_certified", "true");
    unsigned applications = 0, fallbacks = 0, native_applications = 0;
    for (bool proofs : {false, true}) {
        ast_manager m(ast_config{proofs ? PGM_ENABLED : PGM_DISABLED});
        reg_decl_plugins(m);
        arith_util arith(m);
        datatype_util u(m);
        func_decl_ref cons(m), is_cons(m), hd(m), tl(m), nil(m), is_nil(m);
        sort_ref list = u.mk_list_datatype(arith.mk_int(), symbol("certified_list"),
                                         cons, is_cons, hd, tl, nil, is_nil);
        func_decl_ref first(m), second(m), pair(m);
        sort_ref product = u.mk_pair_datatype(arith.mk_int(), m.mk_bool_sort(), first, second, pair);
        auto app = [&](func_decl* f, std::initializer_list<expr*> args) {
            return m.mk_app(f, static_cast<unsigned>(args.size()), args.begin());
        };
        auto update = [&](func_decl* accessor, expr* value, expr* replacement) {
            parameter field(accessor);
            expr* args[] = {value, replacement};
            return m.mk_app(u.get_family_id(), OP_DT_UPDATE_FIELD, 1, &field, 2, args);
        };
        expr_ref x(m.mk_const(symbol("datatype_x"), arith.mk_int()), m);
        expr_ref y(m.mk_const(symbol("datatype_y"), arith.mk_int()), m);
        expr_ref empty(app(nil, {}), m);
        expr_ref cell(app(cons, {x, empty}), m), other_cell(app(cons, {y, empty}), m);
        expr_ref symbolic(m.mk_const(symbol("datatype_symbolic"), list), m);
        expr_ref record(m.mk_const(symbol("datatype_record"), product), m);
        expr_ref truth(m.mk_true(), m), falsity(m.mk_false(), m);
        expr_ref tuple(app(pair, {x, truth}), m);
        expr_ref other_tuple(app(pair, {y, falsity}), m);
        func_decl_ref symbolic_cons(u.get_constructor_recognizer(cons), m);
        func_decl_ref canonical_cons(u.get_constructor_is(cons), m);
        func_decl_ref canonical_nil(u.get_constructor_is(nil), m);
        func_decl_ref symbolic_pair(u.get_constructor_recognizer(pair), m);
        func_decl_ref canonical_pair(u.get_constructor_is(pair), m);
        arena::rewrite_arena a(m);
        arena::rewrite_arena_bridge bridge(a);
        arena::rewrite_builder builder(a);
        params_ref params;
        arena::certified_datatype_rewriter producer(builder, params);
        auto check = [&](expr* source, expr* expected, bool native_only = false) {
            expr_ref before(source, m), after(expected, m);
            // arena routes datatypes to the legacy datatype_rewriter (N4): the former
            // native canonicalization is checked through the public rewriter only.
            if (native_only) {
                arena::arena_rewriter public_rewriter(m, params);
                expr_ref normalized(m), canonical(m);
                proof_ref proof(m), canonical_proof(m);
                public_rewriter(before, normalized, proof);
                public_rewriter(after, canonical, canonical_proof);
                ENSURE(normalized == canonical);
                ++native_applications;
                return;
            }
            auto mark = a.mark();
            auto root = bridge.import_expr(before);
            if (expected) bridge.import_expr(after);
            auto nodes = a.num_nodes();
            auto asts = m.get_num_asts();
            arena::node_id result;
            symbol rule;
            br_status status;
            std::tie(status, rule) = m.is_eq(before) ?
                producer.reduce_eq(a.arg(root, 0), a.arg(root, 1), result) :
                producer.reduce(root, result);
            ENSURE(m.get_num_asts() == asts);
            if (!expected) {
                ENSURE(status == BR_FAILED && a.num_nodes() == nodes);
                ++fallbacks;
            }
            else {
                if (status == BR_FAILED || bridge.export_expr(result) != after)
                    std::cerr << "Certified datatype mismatch: " << mk_pp(before, m)
                              << "\nExpected: " << mk_pp(after, m) << "\n";
                ENSURE(status != BR_FAILED && bridge.export_expr(result) == after);
                a.replace(root, result, rule);
                ENSURE(a.check_invariant());
                if (proofs) {
                    proof_ref proof = a.extract_proof(root);
                    ENSURE(m.get_fact(proof) == m.mk_eq(before, after));
                    proof_checker checker(m);
                    expr_ref_vector conditions(m);
                    ENSURE(checker.check(proof, conditions));
                }
                ++applications;
            }
            a.rollback(mark);
            ENSURE(a.num_nodes() == 0 && a.num_proof_records() == 0 && a.check_invariant());
            if (expected) {
                arena::arena_rewriter public_rewriter(m, params);
                expr_ref normalized(m), canonical(m);
                proof_ref proof(m), canonical_proof(m);
                public_rewriter(before, normalized, proof);
                public_rewriter(after, canonical, canonical_proof);
                ENSURE(normalized == canonical);
                if (proofs) ENSURE(m.get_fact(proof) == m.mk_eq(before, normalized));
            }
        };
        expr_ref canonical(app(canonical_cons, {symbolic}), m);
        check(app(symbolic_cons, {symbolic}), canonical);
        check(app(symbolic_cons, {symbolic}), canonical, true);
        expr_ref canonical_single(app(canonical_pair, {record}), m);
        check(app(symbolic_pair, {record}), canonical_single);
        check(canonical_single, truth);
        check(app(canonical_cons, {cell}), truth);
        check(app(canonical_cons, {empty}), falsity);
        check(app(canonical_nil, {cell}), falsity);
        expr_ref changed(update(hd, symbolic, y), m);
        check(app(canonical_cons, {changed}), canonical);
        expr_ref changed_nil_test(app(canonical_nil, {symbolic}), m);
        check(app(canonical_nil, {changed}), changed_nil_test);
        check(app(hd, {cell}), x);
        check(app(tl, {cell}), empty);
        check(app(first, {tuple}), x);
        check(app(second, {tuple}), truth);
        expr_ref changed_record(update(first, record, y), m);
        check(app(first, {changed_record}), y);
        check(app(second, {changed_record}), app(second, {record}));
        expr_ref changed_boolean(update(second, record, falsity), m);
        check(app(second, {changed_boolean}), falsity);
        check(app(first, {changed_boolean}), app(first, {record}));
        check(update(hd, cell, y), other_cell);
        check(update(first, tuple, y), app(pair, {y, truth}));
        check(update(second, tuple, falsity), app(pair, {x, falsity}));
        check(update(hd, empty, y), empty);
        check(m.mk_eq(empty, cell), falsity);
        check(m.mk_eq(cell, empty), falsity);
        check(m.mk_eq(empty, empty), truth);
        expr_ref eq_scalar(m.mk_eq(x, y), m), eq_tail(m.mk_eq(empty, empty), m);
        expr_ref eq_cells(m.mk_and(eq_scalar, eq_tail), m);
        check(m.mk_eq(cell, other_cell), eq_cells);
        expr_ref eq_boolean(m.mk_eq(truth, falsity), m);
        expr_ref eq_tuples(m.mk_and(eq_scalar, eq_boolean), m);
        check(m.mk_eq(tuple, other_tuple), eq_tuples);
        svector<std::pair<symbol, sort*>> fields;
        fields.push_back({symbol("integer"), arith.mk_int()});
        fields.push_back({symbol("boolean"), m.mk_bool_sort()});
        fields.push_back({symbol("recursive"), list});
        func_decl_ref triple(m);
        func_decl_ref_vector accessors(m);
        sort_ref triple_sort = u.mk_tuple_datatype(fields, symbol("certified_triple"),
                                                  symbol("is_triple"), triple, accessors);
        expr_ref three(app(triple, {x, truth, empty}), m);
        expr_ref three_changed(app(triple, {x, truth, cell}), m);
        expr_ref three_other(app(triple, {y, falsity, cell}), m);
        auto const& declarations = accessors;
        check(app(declarations[2], {three}), empty);
        check(update(declarations[2], three, cell), three_changed);
        expr_ref eq_last(m.mk_eq(empty, cell), m);
        expr_ref three_equalities(m.mk_and(eq_scalar, eq_boolean, eq_last), m);
        check(m.mk_eq(three, three_other), three_equalities);
        check(app(hd, {empty}), nullptr);
        check(app(tl, {empty}), nullptr);
        check(app(hd, {symbolic}), nullptr);
        check(app(canonical_cons, {symbolic}), nullptr);
        check(app(hd, {changed}), nullptr);
        check(update(hd, symbolic, y), nullptr);
        check(m.mk_eq(symbolic, cell), nullptr);
        func_decl_ref fake(m.mk_func_decl(symbol("cons"), arith.mk_int(), list, list), m);
        expr_ref fake_cell(app(fake, {x, empty}), m);
        check(app(hd, {fake_cell}), nullptr);
        check(m.mk_eq(fake_cell, cell), nullptr);
    }
    ENSURE(applications >= 50 && fallbacks >= 18 && native_applications == 2);
    std::cout << "Certified datatype direct/public checks: " << applications
              << "; unsupported fallbacks: " << fallbacks
              << "; public canonicalizations: " << native_applications << "\n";
}

void ff_adapter() {
    unsigned applications = 0, fallbacks = 0;
    for (bool proofs : {false, true}) {
        ast_manager m(ast_config{proofs ? PGM_ENABLED : PGM_DISABLED});
        reg_decl_plugins(m);
        ff_util u(m);
        for (unsigned prime : {2u, 3u, 5u, 7u}) {
            sort_ref s(u.mk_sort(rational(prime)), m);
            expr_ref_vector pins(m);
            auto number = [&](unsigned n) -> expr* {
                pins.push_back(u.mk_numeral(rational(n % prime), s));
                return pins.back();
            };
            auto app = [&](decl_kind op, std::initializer_list<expr*> args) -> expr* {
                pins.push_back(m.mk_app(u.get_fid(), op, 0, nullptr,
                                       static_cast<unsigned>(args.size()), args.begin(), s));
                return pins.back();
            };
            expr_ref x(m.mk_const(symbol("ff_x"), s), m);
            expr_ref y(m.mk_const(symbol("ff_y"), s), m);
            expr_ref z(m.mk_const(symbol("ff_z"), s), m);
            std::array<expr_ref, 3> ordered{x, y, z};
            std::sort(ordered.begin(), ordered.end(), [](expr_ref const& a, expr_ref const& b) {
                return to_app(a.get())->get_decl()->get_id() < to_app(b.get())->get_decl()->get_id();
            });
            x = ordered[0]; y = ordered[1]; z = ordered[2];
            expr_ref zero(number(0), m), one(number(1), m), two(number(2), m), three(number(3), m);
            auto product = [&](unsigned c, expr* v) -> expr* {
                c %= prime;
                if (!c) return zero;
                if (c == 1) return v;
                auto scalar = number(c);
                return app(OP_FF_MUL, {scalar, v});
            };
            arena::rewrite_arena a(m);
            arena::rewrite_arena_bridge bridge(a);
            arena::rewrite_builder builder(a);
            params_ref params;
            arena::certified_ff_rewriter producer(builder, params);
            auto check = [&](expr* source, expr* expected) {
                expr_ref before(source, m), after(expected, m);
                auto mark = a.mark();
                bridge.import_expr(x); bridge.import_expr(y); bridge.import_expr(z);
                auto root = bridge.import_expr(before);
                if (expected) bridge.import_expr(after);
                auto nodes = a.num_nodes();
                auto asts = m.get_num_asts();
                arena::node_id result;
                auto [status, rule] = m.is_eq(before) ?
                    producer.reduce_eq(a.arg(root, 0), a.arg(root, 1), result) :
                    producer.reduce(root, result);
                // The candidate producer is the legacy ff_rewriter (N6.i), which exports arguments
                // and imports its result; arena1's native producer created no ASTs.
                (void)asts;
                if (!expected) {
                    if (status != BR_FAILED || a.num_nodes() != nodes)
                        std::cerr << "Unexpected finite-field reduction: " << mk_pp(before, m)
                                  << "; status " << status << "; nodes " << nodes << " -> "
                                  << a.num_nodes() << "\n";
                    ENSURE(status == BR_FAILED && a.num_nodes() == nodes);
                    ++fallbacks;
                }
                else {
                    if (status != BR_FAILED && bridge.export_expr(result) != after) {
                        // The legacy producer (N6.i) keeps summands in argument order where arena sorted
                        // them: a different step result must normalize to the expected one publicly.
                        arena::arena_rewriter public_rewriter(m, params);
                        expr_ref got(bridge.export_expr(result), m), got_normal(m), want_normal(m);
                        public_rewriter(got, got_normal);
                        public_rewriter(after, want_normal);
                        if (got_normal == want_normal) after = got;
                    }
                    if (status == BR_FAILED || bridge.export_expr(result) != after)
                        std::cerr << "Finite-field mismatch mod " << prime << ": " << mk_pp(before, m)
                                  << "\nExpected " << mk_pp(after, m) << "; status " << status
                                  << (status == BR_FAILED ? "" : "; actual ") << (status == BR_FAILED ? expr_ref(m) : bridge.export_expr(result)) << "\n";
                    ENSURE(status != BR_FAILED && bridge.export_expr(result) == after);
                    a.replace(root, result, rule);
                    ENSURE(a.check_invariant());
                    if (proofs) {
                        proof_ref proof = a.extract_proof(root);
                        ENSURE(m.get_fact(proof) == m.mk_eq(before, after));
                        proof_checker checker(m);
                        expr_ref_vector conditions(m);
                        ENSURE(checker.check(proof, conditions));
                    }
                    ++applications;
                }
                a.rollback(mark);
                ENSURE(a.num_nodes() == 0 && a.num_proof_records() == 0 && a.check_invariant());
                if (expected) {
                    arena::arena_rewriter rewriter(m, params);
                    expr_ref normalized(m), canonical(m);
                    proof_ref proof(m), canonical_proof(m);
                    rewriter(before, normalized, proof);
                    rewriter(after, canonical, canonical_proof);
                    if (normalized != canonical)
                        std::cerr << "Finite-field public mismatch: " << mk_pp(before, m)
                                  << "\nActual " << mk_pp(normalized, m)
                                  << "\nExpected " << mk_pp(canonical, m) << "\n";
                    ENSURE(normalized == canonical);
                    if (proofs) ENSURE(m.get_fact(proof) == m.mk_eq(before, normalized));
                }
            };
            check(app(OP_FF_ADD, {two, three}), number(5));
            auto yz = app(OP_FF_ADD, {y, z});
            check(app(OP_FF_ADD, {x, yz}), app(OP_FF_ADD, {x, y, z}));
            check(app(OP_FF_ADD, {x, zero}), x);
            check(app(OP_FF_MUL, {x, zero}), zero);
            auto negative = app(OP_FF_NEG, {x});
            // The legacy producer (N6.i) takes one step over the unnormalized inner negation: mod 2
            // negation is the identity, so the step stops at it; the public path reaches x.
            check(app(OP_FF_NEG, {negative}), prime == 2 ? static_cast<expr*>(negative) : static_cast<expr*>(x));
            check(negative, product(prime - 1, x));
            check(app(OP_FF_MUL, {y, x}), app(OP_FF_MUL, {x, y}));
            auto twice = app(OP_FF_MUL, {two, x});
            auto thrice = app(OP_FF_MUL, {three, x});
            check(app(OP_FF_ADD, {twice, thrice}), product(5, x));
            auto xy = app(OP_FF_ADD, {x, y});
            auto scaled = app(OP_FF_MUL, {two, xy});
            auto sx = product(2, x);
            auto sy = product(2, y);
            auto distributed = prime == 2 ? static_cast<expr*>(z) : app(OP_FF_ADD, {sx, sy, z});
            check(app(OP_FF_ADD, {scaled, z}), distributed);
            check(app(OP_FF_BITSUM, {one, two}), number(5));
            check(m.mk_eq(one, two), m.mk_false());
            check(m.mk_eq(xy, xy), m.mk_true());
            auto coefficient = number(prime - 1);
            auto cx = app(OP_FF_MUL, {coefficient, x});
            auto affine = app(OP_FF_ADD, {cx, one});
            check(m.mk_eq(affine, zero), m.mk_eq(x, one));
            check(m.mk_eq(xy, z), m.mk_eq(z, xy));

            expr_ref w(m.mk_const(symbol("ff_w"), s), m);
            check(app(OP_FF_ADD, {x, y, z, w}), nullptr);
            check(app(OP_FF_BITSUM, {x, one}), nullptr);
            check(app(OP_FF_ADD, {x, y}), nullptr);
            auto xy_product = app(OP_FF_MUL, {x, y});
            auto xz_product = app(OP_FF_MUL, {x, z});
            check(m.mk_eq(xy_product, xz_product), nullptr);
            check(m.mk_eq(x, xy_product), nullptr);
            expr* deep = x;
            for (unsigned i = 0; i < 10; ++i) deep = app(OP_FF_NEG, {deep});
            check(deep, nullptr);
            sort_ref large(u.mk_sort(rational(11)), m);
            expr_ref outside(m.mk_const(symbol("ff_outside"), large), m);
            auto* foreign_zero = u.mk_numeral(rational(0), large);
            expr_ref held_zero(foreign_zero, m);
            expr* args[] = {outside, foreign_zero};
            expr_ref unsupported(u.mk_add(2, args), m);
            check(unsupported, nullptr);
        }
    }
    Z3_Arena_FiniteField_Rewriter_packet p{};
    Z3_Arena_FiniteField_Rewriter_node* slots[] = {
        &p.n0, &p.n1, &p.n2, &p.n3, &p.n4, &p.n5, &p.n6, &p.n7,
        &p.n8, &p.n9, &p.n10, &p.n11, &p.n12, &p.n13, &p.n14, &p.n15};
    for (auto* slot : slots) slot->op = 1;
    p.modulus = 7; p.source = 0; p.target = 1;
    p.n0 = {2, 0, 0, 0, 0};
    p.n1 = p.n0;
    ENSURE(Z3_Arena_FiniteField_Rewriter_check(p));
    p.n1.value = 1;
    ENSURE(!Z3_Arena_FiniteField_Rewriter_check(p));
    p.n1 = {1, 0, 0, 0, 0};
    ENSURE(!Z3_Arena_FiniteField_Rewriter_check(p));
    p.n1 = p.n0; p.modulus = 4;
    ENSURE(!Z3_Arena_FiniteField_Rewriter_check(p));
    p.modulus = 7; p.target = 16;
    ENSURE(!Z3_Arena_FiniteField_Rewriter_check(p));
    p.target = 1; p.n1 = {3, 1, 0, 0, 1};
    ENSURE(!Z3_Arena_FiniteField_Rewriter_check(p));
    p.n1 = {5, 0, 0, 0, 9};
    ENSURE(!Z3_Arena_FiniteField_Rewriter_check(p));
    p.n1 = {6, 0, 0, 0, 0};
    ENSURE(!Z3_Arena_FiniteField_Rewriter_check(p));
    p.n1 = {2, 0, 0, 3, 0};
    ENSURE(!Z3_Arena_FiniteField_Rewriter_check(p));
    ENSURE(applications == 112 && fallbacks == 56);
    std::cout << "Finite-field fourteen-schema direct/public checks: " << applications
              << "; unsupported fallbacks: " << fallbacks << "; packet controls: 9\n";
}

void pb_adapter() {
    unsigned applications = 0, fallbacks = 0;
    for (bool proofs : {false, true}) {
        ast_manager m(ast_config{proofs ? PGM_ENABLED : PGM_DISABLED});
        reg_decl_plugins(m);
        pb_util u(m);
        expr_ref p(m.mk_const("pb_p", m.mk_bool_sort()), m);
        expr_ref q(m.mk_const("pb_q", m.mk_bool_sort()), m);
        expr_ref r(m.mk_const("pb_r", m.mk_bool_sort()), m);
        expr_ref w(m.mk_const("pb_w", m.mk_bool_sort()), m);
        expr_ref yes(m.mk_true(), m), no(m.mk_false(), m), not_p(m.mk_not(p), m);
        expr_ref_vector pins(m);
        auto make = [&](decl_kind kind, std::initializer_list<rational> coefficients,
                        std::initializer_list<expr*> args, rational const& bound) -> expr* {
            ENSURE(coefficients.size() == args.size());
            vector<parameter> ps;
            ps.push_back(parameter(bound));
            for (auto const& c : coefficients) ps.push_back(parameter(c));
            pins.push_back(m.mk_app(u.get_family_id(), kind, ps.size(), ps.data(),
                                    static_cast<unsigned>(args.size()), args.begin()));
            return pins.back();
        };
        auto equivalent = [&](expr* before, expr* after) {
            expr_ref equality(m.mk_eq(before, after), m);
            for (unsigned assignment = 0; assignment < 8; ++assignment) {
                expr_safe_replace replace(m);
                replace.insert(p, assignment & 1 ? yes : no);
                replace.insert(q, assignment & 2 ? yes : no);
                replace.insert(r, assignment & 4 ? yes : no);
                expr_ref instance(equality, m);
                replace(instance);
                th_rewriter reference(m);
                reference(instance);
                ENSURE(m.is_true(instance));
            }
        };
        arena::rewrite_arena a(m);
        arena::rewrite_arena_bridge bridge(a);
        arena::rewrite_builder builder(a);
        params_ref params;
        arena::certified_pb_rewriter producer(builder, params);
        auto check = [&](expr* source, bool supported = true, expr* expected = nullptr) {
            expr_ref before(source, m);
            auto mark = a.mark();
            auto root = bridge.import_expr(before);
            auto nodes = a.num_nodes();
            arena::node_id result;
            auto [status, rule] = producer.reduce(root, result);
            if (!supported) {
                ENSURE(status == BR_FAILED && a.num_nodes() == nodes);
                ++fallbacks;
            }
            else {
                ENSURE(status != BR_FAILED);
                expr_ref after = bridge.export_expr(result);
                ENSURE(before != after);
                equivalent(before, after);
                a.replace(root, result, rule);
                ENSURE(a.check_invariant());
                if (proofs) {
                    proof_ref proof = a.extract_proof(root);
                    ENSURE(m.get_fact(proof) == m.mk_eq(before, after));
                    proof_checker checker(m);
                    expr_ref_vector conditions(m);
                    ENSURE(checker.check(proof, conditions));
                }
                arena::arena_rewriter rewriter(m, params);
                expr_ref normalized(m), canonical(m);
                proof_ref proof(m), canonical_proof(m);
                rewriter(before, normalized, proof);
                rewriter(after, canonical, canonical_proof);
                ENSURE(normalized == canonical);
                if (expected) {
                    expr_ref wanted(m);
                    proof_ref expected_proof(m);
                    rewriter(expected, wanted, expected_proof);
                    // Since N8.7 an unchanged disjunction keeps its operand order
                    // (arena_sort_changed_only), so compare in the fully sorted form.
                    params_ref sort_all(params);
                    sort_all.set_bool("arena_sort_changed_only", false);
                    arena::arena_rewriter sorter(m, sort_all);
                    expr_ref sorted_normalized(m), sorted_wanted(m);
                    sorter(normalized, sorted_normalized);
                    sorter(wanted, sorted_wanted);
                    ENSURE(sorted_normalized == sorted_wanted);
                }
                equivalent(before, normalized);
                if (proofs) ENSURE(m.get_fact(proof) == m.mk_eq(before, normalized));
                ++applications;
            }
            a.rollback(mark);
            ENSURE(a.num_nodes() == 0 && a.num_proof_records() == 0 && a.check_invariant());
        };
        check(make(OP_PB_GE, {rational(3), rational(2)}, {yes, p}, rational(4)));
        check(make(OP_PB_GE, {rational(0), rational(2), rational(1)}, {p, q, no}, rational(1)));
        check(make(OP_PB_GE, {rational(2), rational(3)}, {p, q}, rational(6)));
        check(make(OP_PB_EQ, {rational(-2)}, {p}, rational(-2)));
        check(make(OP_PB_GE, {rational(1), rational(2), rational(3)}, {yes, p, q}, rational(4)));
        check(make(OP_PB_LE, {rational(2), rational(3)}, {p, q}, rational(3)));
        check(make(OP_PB_GE, {rational(-3), rational(2)}, {not_p, q}, rational(1)));
        check(make(OP_PB_GE, {rational(2), rational(3), rational(1)}, {p, p, q}, rational(3)));
        check(make(OP_PB_GE, {rational(-2), rational(3)}, {p, q}, rational(1)));
        check(make(OP_PB_GE, {rational(1, 2), rational(1, 3)}, {p, q}, rational(1, 2)));
        check(make(OP_PB_GE, {rational(7), rational(2)}, {p, q}, rational(3)));
        check(make(OP_PB_GE, {rational(1), rational(1), rational(1)}, {p, p, q}, rational(2)));
        check(make(OP_PB_GE, {rational(-2), rational(1)}, {p, q}, rational(0)));
        check(make(OP_PB_GE, {rational(5), rational(1)}, {p, q}, rational(2)));
        auto basic = [&](decl_kind kind, std::initializer_list<expr*> args) -> expr* {
            pins.push_back(m.mk_app(m.get_basic_family_id(), kind,
                                    static_cast<unsigned>(args.size()), args.begin()));
            return pins.back();
        };
        auto and_pq = basic(OP_AND, {p, q});
        auto or_pq = basic(OP_OR, {p, q});
        auto and_pqr = basic(OP_AND, {p, q, r});
        auto or_pqr = basic(OP_OR, {p, q, r});
        auto not_or_pq = basic(OP_NOT, {or_pq});
        auto or_qr = basic(OP_OR, {q, r});
        auto mandatory = basic(OP_AND, {p, or_qr});
        auto and_qr = basic(OP_AND, {q, r});
        auto sufficient = basic(OP_OR, {p, and_qr});
        expr* triple[] = {p, q, r};
        pins.push_back(u.mk_at_least_k(3, triple, 1));
        auto at_least_one = pins.back();
        pins.push_back(u.mk_at_least_k(3, triple, 2));
        auto majority = pins.back();
        pins.push_back(u.mk_at_least_k(3, triple, 3));
        auto at_least_all = pins.back();
        check(make(OP_PB_GE, {rational(2), rational(4)}, {p, q}, rational(6)), true, and_pq);
        check(make(OP_PB_GE, {rational(2), rational(2), rational(2)}, {p, q, r}, rational(3)), true, majority);
        check(make(OP_PB_GE, {rational(3), rational(3), rational(3)}, {p, q, r}, rational(3)), true, or_pqr);
        check(make(OP_PB_GE, {rational(5), rational(5), rational(1)}, {p, q, r}, rational(5)), true, or_pq);
        check(make(OP_PB_EQ, {rational(2), rational(3)}, {p, q}, rational(0)), true, not_or_pq);
        check(make(OP_PB_EQ, {rational(2), rational(3)}, {p, q}, rational(5)), true, and_pq);
        check(at_least_one, true, or_pqr);
        check(at_least_all, true, and_pqr);
        check(make(OP_PB_GE, {rational(3), rational(2), rational(1)}, {p, q, r}, rational(4)), true, mandatory);
        check(make(OP_PB_GE, {rational(3), rational(2), rational(1)}, {p, q, r}, rational(3)), true, sufficient);
        check(make(OP_PB_GE, {rational(3), rational(4), rational(4)}, {p, q, r}, rational(5)), true, majority);
        check(make(OP_PB_GE, {rational(5), rational(4), rational(2)}, {p, q, r}, rational(5)), true, sufficient);
        auto interval_boundary = make(OP_PB_GE, {rational(2), rational(3), rational(3)}, {p, q, r}, rational(5));
        check(make(OP_PB_GE, {rational(-2), rational(3), rational(3)}, {not_p, q, r}, rational(3)),
              true, interval_boundary);
        check(make(OP_PB_GE, {rational(129), rational(1)}, {p, q}, rational(1)), false);
        check(make(OP_PB_GE, {rational(1), rational(1), rational(1), rational(1)}, {p, q, r, w}, rational(2)), false);
        check(make(OP_PB_GE, {rational(1), rational(1), rational(1), rational(1), rational(1),
                             rational(1), rational(1), rational(1), rational(1)},
                   {p, p, p, p, p, p, p, p, p}, rational(2)), false);
        expr* deep = p;
        for (unsigned i = 0; i < 14; ++i) {
            pins.push_back(m.mk_not(deep));
            deep = pins.back();
        }
        check(make(OP_PB_GE, {rational(1), rational(1)}, {deep, q}, rational(1)), false);
    }
    ENSURE(applications == 54 && fallbacks == 8);
    std::cout << "PB twenty-one-schema direct/public checks: " << applications
              << "; unsupported fallbacks: " << fallbacks << "\n";
}

void fpa_adapter() {
    struct reset_globals { ~reset_globals() { gparams::reset(); } } reset;
    gparams::set("rewriter.arena_certified", "true");
    unsigned applications = 0, fallbacks = 0, bridged = 0;
    for (bool proofs : {false, true}) {
        ast_manager m(ast_config{proofs ? PGM_ENABLED : PGM_DISABLED});
        reg_decl_plugins(m);
        fpa_util u(m);
        sort_ref s(u.mk_float_sort(8, 24), m);
        expr_ref x(m.mk_const(symbol("fp_x"), s), m), y(m.mk_const(symbol("fp_y"), s), m);
        expr_ref_vector pins(m);
        auto app = [&](decl_kind op, std::initializer_list<expr*> args) -> expr* {
            pins.push_back(m.mk_app(u.get_family_id(), op, 0, nullptr,
                                   static_cast<unsigned>(args.size()), args.begin()));
            return pins.back();
        };
        auto special = [&](decl_kind op) -> expr* {
            parameter dims[] = {parameter(8), parameter(24)};
            pins.push_back(m.mk_app(u.get_family_id(), op, 2, dims, 0, nullptr));
            return pins.back();
        };
        expr_ref nan(special(OP_FPA_NAN), m), inf(special(OP_FPA_PLUS_INF), m);
        expr_ref pzero(special(OP_FPA_PLUS_ZERO), m), nzero(special(OP_FPA_MINUS_ZERO), m);
        expr_ref t(m.mk_true(), m), f(m.mk_false(), m);
        arena::rewrite_arena a(m);
        arena::rewrite_arena_bridge bridge(a);
        arena::rewrite_builder builder(a);
        arena::rewrite_arena::statistics statistics;
        a.set_statistics(&statistics);
        params_ref params;
        arena::certified_fpa_rewriter producer(builder, params);
        auto check = [&](expr* source, expr* expected) {
            expr_ref before(source, m), after(expected, m);
            auto mark = a.mark();
            auto root = bridge.import_expr(before);
            if (expected) bridge.import_expr(after);
            auto nodes = a.num_nodes();
            auto asts = m.get_num_asts();
            auto imports = statistics.import_visits, exports = statistics.export_visits;
            auto materializations = statistics.materializations;
            arena::node_id result;
            auto [status, rule] = m.is_eq(before) ?
                producer.reduce_eq(a.arg(root, 0), a.arg(root, 1), result) :
                producer.reduce(root, result);
            // arena1's native fpa producer stayed inside the arena; arena's candidate producer is
            // the legacy fpa_rewriter (N4, N5.12), which exports arguments and imports its result.
            if (statistics.import_visits != imports || statistics.export_visits != exports ||
                statistics.materializations != materializations || m.get_num_asts() != asts)
                ++bridged;
            if (!expected) {
                if (status != BR_FAILED)
                    std::cerr << "Unexpected certified FP reduction: " << mk_pp(before, m)
                              << " -> " << mk_pp(bridge.export_expr(result), m) << "\n";
                ENSURE(status == BR_FAILED && a.num_nodes() == nodes);
                ++fallbacks;
            }
            else {
                if (status == BR_FAILED || bridge.export_expr(result) != after)
                    std::cerr << "Certified FP mismatch: " << mk_pp(before, m)
                              << "\nExpected " << mk_pp(after, m) << "\n";
                ENSURE(status != BR_FAILED && bridge.export_expr(result) == after);
                a.replace(root, result, rule);
                ENSURE(a.check_invariant());
                if (proofs) {
                    proof_ref proof = a.extract_proof(root);
                    ENSURE(m.get_fact(proof) == m.mk_eq(before, after));
                    proof_checker checker(m);
                    expr_ref_vector conditions(m);
                    ENSURE(checker.check(proof, conditions));
                }
                ++applications;
            }
            a.rollback(mark);
            ENSURE(a.num_nodes() == 0 && a.num_proof_records() == 0 && a.check_invariant());
            if (expected) {
                arena::arena_rewriter rewriter(m, params);
                expr_ref actual(m), canonical(m);
                proof_ref proof(m), canonical_proof(m);
                rewriter(before, actual, proof);
                rewriter(after, canonical, canonical_proof);
                ENSURE(actual == canonical);
                if (proofs) ENSURE(m.get_fact(proof) == m.mk_eq(before, actual));
            }
        };
        check(app(OP_FPA_NEG, {pzero}), nzero);
        check(app(OP_FPA_ABS, {nzero}), pzero);
        auto nx = app(OP_FPA_NEG, {x});
        auto ax = app(OP_FPA_ABS, {x});
        check(app(OP_FPA_NEG, {nx}), x);
        // N6.e: the legacy fpa_rewriter proposes these under fpa_arena_rules (on in arena).
        check(app(OP_FPA_ABS, {ax}), ax);
        check(app(OP_FPA_EQ, {pzero, nzero}), t);
        check(app(OP_FPA_LT, {nan, x}), f);
        check(app(OP_FPA_EQ, {nan, x}), f);
        check(app(OP_FPA_LT, {x, x}), f);
        check(app(OP_FPA_IS_NORMAL, {inf}), f);
        check(m.mk_eq(pzero, nzero), f);
        auto rne = app(OP_FPA_RM_NEAREST_TIES_TO_EVEN, {});
        auto rtz = app(OP_FPA_RM_TOWARD_ZERO, {});
        // N5.12 decision A: the legacy producer proposes no kernel-accepted candidate here.
        check(m.mk_eq(rne, rtz), nullptr);
        check(app(OP_FPA_MAX, {nan, x}), x);
        auto swapped = app(OP_FPA_LT, {y, x});
        check(app(OP_FPA_GT, {x, y}), swapped);
        check(app(OP_FPA_ADD, {rne, inf, inf}), inf);
        check(app(OP_FPA_SUB, {rne, inf, inf}), nan);
        check(app(OP_FPA_MUL, {rne, pzero, inf}), nan);
        check(app(OP_FPA_DIV, {rne, pzero, inf}), pzero);
        check(app(OP_FPA_FMA, {rne, pzero, pzero, inf}), inf);
        check(app(OP_FPA_SQRT, {rne, nzero}), nzero);
        check(app(OP_FPA_ROUND_TO_INTEGRAL, {rne, inf}), inf);
        check(app(OP_FPA_REM, {nzero, inf}), nzero);
        sort_ref rounding_sort(u.mk_rm_sort(), m);
        expr_ref rounding_mode(m.mk_const(symbol("fp_rm"), rounding_sort), m);
        auto neg_y = app(OP_FPA_NEG, {y});
        auto add_neg = app(OP_FPA_ADD, {rounding_mode, x, neg_y});
        check(app(OP_FPA_SUB, {rounding_mode, x, y}), add_neg);
        check(app(OP_FPA_FMA, {rne, x, nan, y}), nan);
        check(app(OP_FPA_FMA, {rne, nan, x, y}), nan);
        check(app(OP_FPA_FMA, {rounding_mode, x, y, nan}), nan);
        check(app(OP_FPA_MIN, {pzero, nzero}), nullptr);
        check(app(OP_FPA_NEG, {x}), nullptr);
        check(app(OP_FPA_IS_NORMAL, {x}), nullptr);
        check(app(OP_FPA_MIN, {x, y}), nullptr);
        scoped_mpf one(u.fm());
        u.fm().set(one, 8, 24, 1);
        expr_ref finite(u.mk_value(one), m);
        check(app(OP_FPA_NEG, {finite}), nullptr);
        check(app(OP_FPA_ADD, {rne, finite, finite}), nullptr);
        check(app(OP_FPA_FMA, {rne, x, y, x}), nullptr);
        check(app(OP_FPA_SQRT, {rne, finite}), nullptr);
        func_decl_ref fake(m.mk_func_decl(symbol("fp.neg"), s, s), m);
        expr_ref spoof(m.mk_app(fake.get(), x.get()), m);
        check(spoof, nullptr);
        sort* domains[] = {rounding_sort, s, s};
        func_decl_ref fake_add(m.mk_func_decl(symbol("fp.add"), 3, domains, s), m);
        expr* arguments[] = {rne, x, y};
        expr_ref spoof_add(m.mk_app(fake_add.get(), 3, arguments), m);
        check(spoof_add, nullptr);
        auto root = bridge.import_expr(app(OP_FPA_NEG, {pzero}));
        m.limit().push(1);
        while (m.inc()) {}
        arena::node_id result;
        auto nodes = a.num_nodes();
        bool canceled = false;
        try { producer.reduce(root, result); }
        catch (rewriter_exception const&) { canceled = true; }
        m.limit().pop();
        ENSURE(canceled && a.num_nodes() == nodes && a.check_invariant());
    }
    ENSURE(applications == 48 && fallbacks == 22 && bridged > 0);
    Z3_Arena_FloatingPoint_Rewriter_request p{};
    p.a.id=1; p.a.sort=100; p.a.kind=1; p.a.ebits=8; p.a.sbits=24; p.a.op=903;
    p.source=p.a; p.source.id=2; p.source.op=905; p.source.arity=1;
    p.source.arg0=1; p.source.domain=100; p.source.domain_kind=1;
    p.target=p.a; p.target.id=3; p.target.op=904;
    ENSURE(Z3_Arena_FloatingPoint_Rewriter_classify(p) == 1);
    auto valid = p;
    p.target.op=903;
    ENSURE(!Z3_Arena_FloatingPoint_Rewriter_classify(p));
    p=valid; p.source.parameters=1;
    ENSURE(!Z3_Arena_FloatingPoint_Rewriter_classify(p));
    p=valid; p.source.arg0=99;
    ENSURE(!Z3_Arena_FloatingPoint_Rewriter_classify(p));
    p=valid; p.a.sort=101;
    ENSURE(!Z3_Arena_FloatingPoint_Rewriter_classify(p));
    p=valid; p.target.kind=3;
    ENSURE(!Z3_Arena_FloatingPoint_Rewriter_classify(p));
    p=valid; p.a.sbits=129;
    ENSURE(!Z3_Arena_FloatingPoint_Rewriter_classify(p));
    p=valid; p.target.id=0xe0000000u;
    ENSURE(!Z3_Arena_FloatingPoint_Rewriter_classify(p));
    Z3_Arena_FloatingPoint_Arithmetic_request q{};
    q.a.id=1; q.a.sort=100; q.a.kind=1; q.a.ebits=8; q.a.sbits=24; q.a.op=901;
    q.b=q.a; q.b.id=2;
    q.rm.id=3; q.rm.sort=200; q.rm.kind=2; q.rm.op=921;
    q.source=q.a; q.source.id=4; q.source.op=922; q.source.arity=3;
    q.source.arg0=3; q.source.arg1=1; q.source.arg2=2;
    q.target=q.a;
    ENSURE(Z3_Arena_FloatingPoint_Arithmetic_classify(q) == 922);
    auto arithmetic = q;
    q.target.op=902;
    ENSURE(!Z3_Arena_FloatingPoint_Arithmetic_classify(q));
    q=arithmetic; q.rm.mode=5;
    ENSURE(!Z3_Arena_FloatingPoint_Arithmetic_classify(q));
    q=arithmetic; q.source.arg2=99;
    ENSURE(!Z3_Arena_FloatingPoint_Arithmetic_classify(q));
    q=arithmetic; q.target.kind=3;
    ENSURE(!Z3_Arena_FloatingPoint_Arithmetic_classify(q));
    q=arithmetic; q.b.sbits=129;
    ENSURE(!Z3_Arena_FloatingPoint_Arithmetic_classify(q));
    q=arithmetic; q.source.parameters=1;
    ENSURE(!Z3_Arena_FloatingPoint_Arithmetic_classify(q));
    q=arithmetic; q.source.arity=4;
    ENSURE(!Z3_Arena_FloatingPoint_Arithmetic_classify(q));
    q=arithmetic; q.source.op=0;
    ENSURE(!Z3_Arena_FloatingPoint_Arithmetic_classify(q));
    std::cout << "FP structural/arithmetic direct/public checks: " << applications
              << "; guarded refusals: " << fallbacks
              << "; legacy-producer bridged checks: " << bridged
              << "; cancellation rollback: 2; generated packet controls: 17\n";
}

void tst_arena_certified() {
    run_mode(false);
    run_mode(true);
    basic_adapter();
    complex_adapter();
    bv_groups();
    bv_sign_ext_options();
    finite_set_adapter();
    array_adapter();
    datatype_adapter();
    ff_adapter();
    pb_adapter();
    fpa_adapter();
}
