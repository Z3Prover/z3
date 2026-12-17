/*++
Copyright (c) 2026 Microsoft Corporation

--*/
#include "ast/arena/arena_rewriter.h"
#include "ast/arena/certified_basic_rewriter.h"
#include "ast/arena/certified_arith_rewriter.h"
#include "ast/arena/certified_bv_rewriter.h"
#include "ast/arena/certified_seq_rewriter.h"
#include "ast/arena/certified_array_rewriter.h"
#include "ast/seq_decl_plugin.h"
#include "ast/array_decl_plugin.h"
#include "ast/datatype_decl_plugin.h"
#include "ast/dl_decl_plugin.h"
#include "ast/finite_set_decl_plugin.h"
#include "ast/fpa_decl_plugin.h"
#include "ast/ff_decl_plugin.h"
#include "ast/arena/rewrite_arena_bridge.h"
#include "ast/proofs/proof_checker.h"
#include "ast/ast_pp.h"
#include "ast/reg_decl_plugins.h"
#include "ast/rewriter/th_rewriter.h"
#include "solver/solver.h"
#include "smt/smt_solver.h"
#include <iostream>

void tst_arena_certified_expansion() {
    unsigned applications = 0, rejected = 0;
    unsigned arithmetic_applications = 0, arithmetic_fallbacks = 0;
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
        arena::certified_bv_rewriter bitvectors(builder, params);
        arena::certified_seq_rewriter sequences(builder, params);
        arena::certified_array_rewriter array_plugin(builder, params);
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
            symbol label;
            if (equality) label = to_app(before)->get_decl()->get_name();
            auto status = equality
                ? plugin.reduce_eq(a.arg(id, 0), a.arg(id, 1), result, label)
                : plugin.reduce(id, result, label);
            ENSURE(statistics.import_visits == imports && statistics.export_visits == exports);
            ENSURE(statistics.materializations == materializations && m.get_num_asts() == asts);
            if (!expected) {
                if (status != BR_FAILED || a.num_nodes() != nodes)
                    std::cerr << "Unexpected certified reduction: " << mk_pp(before, m) << "\n";
                ENSURE(status == BR_FAILED && a.num_nodes() == nodes);
                ++rejected;
                arithmetic_fallbacks += &plugin == &arithmetic;
                bv_fallbacks += &plugin == &bitvectors;
                seq_fallbacks += &plugin == &sequences;
            }
            else {
                bool reduced = status != BR_FAILED && bridge.export_expr(result) == after;
                if (!reduced)
                    std::cerr << "Missing certified reduction: " << mk_pp(before, m)
                              << "\nExpected: " << mk_pp(after, m) << "\n";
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
            arena::arena_rewriter rw(m, boolean_params);
            proof_ref proof(m);
            rw(before, actual, proof);
            if (proofs) ENSURE(m.get_fact(proof) == m.mk_eq(before, actual));
            th_rewriter canonical(m);
            canonical(actual);
            canonical(after);
            if (semantic) {
                solver_ref solver = mk_smt_solver(m, params_ref(), symbol::null);
                expr_ref negated(m.mk_not(m.mk_eq(actual, after)), m);
                solver->assert_expr(negated);
                scoped_rlimit limit(m.limit(), 1000000);
                ENSURE(solver->check_sat(0, nullptr) == l_false);
            }
            else if (actual != after) {
                std::cerr << "Public mismatch: " << mk_pp(before, m)
                          << "\nActual: " << mk_pp(actual, m)
                          << "\nExpected: " << mk_pp(after, m) << "\n";
                ENSURE(actual == after);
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
        {
            auto distinct_check = [&](expr* left, expr* right, expr* expected, bool semantic = false) {
                expr* args[] = {left, right};
                expr_ref source(m.mk_distinct(2, args), m);
                if (expected) boolean_check(source, expected, semantic);
                else check(basic, source, nullptr);
            };
            distinct_check(p, q, not_iff);
            expr_ref p_not_q(m.mk_eq(p, not_q), m), negative(m.mk_not(p_not_q), m);
            distinct_check(p, not_q, negative);
            distinct_check(not_p, not_q, not_iff);
            distinct_check(p, t, not_p);
            distinct_check(p, f, p);
            expr_ref and_r(m.mk_eq(pq, r), m), not_and_r(m.mk_not(and_r), m);
            distinct_check(pq, r, not_and_r);
            expr_ref or_r(m.mk_eq(p_or_q, r), m), not_or_r(m.mk_not(or_r), m);
            distinct_check(p_or_q, r, not_or_r);
            expr_ref implies(m.mk_implies(p, q), m);
            expr_ref implies_r(m.mk_eq(implies, r), m), not_implies_r(m.mk_not(implies_r), m);
            distinct_check(implies, r, not_implies_r);
            expr_ref iff_r(m.mk_eq(iff, r), m), not_iff_r(m.mk_not(iff_r), m);
            distinct_check(iff, r, not_iff_r);
            expr_ref choice_q(m.mk_eq(qr_ite, q), m), not_choice_q(m.mk_not(choice_q), m);
            distinct_check(qr_ite, q, not_choice_q, true);

            expr_ref other_pair(m.mk_or(r, fourth), m);
            distinct_check(pq, other_pair, nullptr);
            expr_ref deep(p, m);
            for (unsigned i = 0; i < 13; ++i) deep = m.mk_not(deep);
            distinct_check(deep, q, nullptr);
            expr_ref forward(m.mk_xor(p, q), m), backward(m.mk_xor(r, q), m);
            forward = m.mk_xor(forward, r);
            backward = m.mk_xor(backward, p);
            distinct_check(forward, backward, nullptr);
            expr* four[] = {p, q, r, fourth};
            expr_ref over_arity(m.mk_distinct(4, four), m);
            check(basic, over_arity, nullptr);
        }
        {
            auto saved_params = boolean_params;
            boolean_params.set_bool("ite_extra_rules", true);
            boolean_params.set_bool("elim_ite", true);
            basic.updt_params(boolean_params);
            sort_ref carrier(m.mk_uninterpreted_sort(symbol("choice_guard_carrier")), m);
            expr_ref a_value(m.mk_const(symbol("choice_guard_a"), carrier), m);
            expr_ref b_value(m.mk_const(symbol("choice_guard_b"), carrier), m);
            auto guarded_choice = [&](expr* condition, bool accepted) {
                expr_ref guard(condition, m);
                expr_ref inner(m.mk_ite(p, a_value, b_value), m);
                expr_ref source(m.mk_ite(guard, inner, a_value), m);
                expr_ref combined(m.mk_and(guard, not_p), m);
                expr_ref expected(m.mk_ite(combined, b_value, a_value), m);
                if (accepted) boolean_check(source, expected, true);
                else check(basic, source, nullptr);
            };
            auto distinct_guard = [&](expr* left, expr* right, bool accepted) {
                expr* args[] = {left, right};
                expr_ref different(m.mk_distinct(2, args), m);
                expr* conjuncts[] = {p, q, r, different};
                expr_ref guard(m.mk_and(conjuncts), m);
                guarded_choice(guard, accepted);
            };
            expr_ref implies(m.mk_implies(p, q), m);
            expr* left[] = {p, p, not_p, p, p, pq, p_or_q, implies, iff, qr_ite};
            expr* right[] = {q, not_q, not_q, t, f, r, r, r, r, q};
            for (unsigned i = 0; i < 10; ++i)
                distinct_guard(left[i], right[i], true);

            auto ternary_guard = [&](expr* left, expr* right, bool accepted) {
                expr* args[] = {left, right, r};
                expr_ref different(m.mk_distinct(3, args), m);
                expr* conjuncts[] = {p, q, r, different};
                expr_ref guard(m.mk_and(conjuncts), m);
                guarded_choice(guard, accepted);
            };
            for (unsigned i = 0; i < 10; ++i)
                ternary_guard(left[i], right[i], true);
            ternary_guard(p, fourth, false);

            expr* pair[] = {p, q};
            expr_ref different(m.mk_distinct(2, pair), m);
            expr* over_atoms[] = {p, q, r, fourth, different};
            expr_ref guard(m.mk_and(over_atoms), m);
            guarded_choice(guard, false);
            expr_ref deep(p, m);
            for (unsigned i = 0; i < 13; ++i) deep = m.mk_not(deep);
            distinct_guard(deep, q, false);
            ternary_guard(deep, q, false);
            expr_ref forward(m.mk_xor(p, q), m), backward(m.mk_xor(r, q), m);
            forward = m.mk_xor(forward, r);
            backward = m.mk_xor(backward, p);
            distinct_guard(forward, backward, false);
            ternary_guard(forward, backward, false);
            expr* four[] = {p, q, r, p};
            expr_ref quaternary(m.mk_distinct(4, four), m);
            expr* over_arity[] = {p, q, r, quaternary};
            guard = m.mk_and(over_arity);
            guarded_choice(guard, false);
            expr_ref c_value(m.mk_const(symbol("choice_guard_c"), carrier), m);
            expr* opaque_args[] = {a_value, b_value, c_value};
            expr_ref opaque_distinct(m.mk_distinct(3, opaque_args), m);
            expr* opaque_guard[] = {p, q, r, opaque_distinct};
            guard = m.mk_and(opaque_guard);
            guarded_choice(guard, false);

            expr_ref relation_x(m.mk_const(symbol("choice_relation_x"), carrier), m);
            expr_ref relation_y(m.mk_const(symbol("choice_relation_y"), carrier), m);
            expr_ref relation_z(m.mk_const(symbol("choice_relation_z"), carrier), m);
            func_decl_ref relation_f(m.mk_func_decl(symbol("choice_relation_f"), carrier, carrier), m);
            func_decl_ref relation_g(m.mk_func_decl(symbol("choice_relation_g"), carrier, carrier), m);
            expr_ref fx(m.mk_app(relation_f, relation_x.get()), m);
            expr_ref fy(m.mk_app(relation_f, relation_y.get()), m);
            expr_ref gx(m.mk_app(relation_g, relation_x.get()), m);
            expr_ref gy(m.mk_app(relation_g, relation_y.get()), m);
            expr_ref ffx(m.mk_app(relation_f, fx.get()), m);
            expr_ref fgx(m.mk_app(relation_f, gx.get()), m);
            expr_ref gfy(m.mk_app(relation_g, fy.get()), m);
            auto relation_guard = [&](expr* left, expr* right, bool accepted) {
                expr_ref equal(m.mk_eq(left, right), m), reverse(m.mk_eq(right, left), m);
                expr* conjuncts[] = {p, q, equal, reverse};
                expr_ref condition(m.mk_and(conjuncts), m);
                guarded_choice(condition, accepted);
            };
            expr* relation_left[] = {relation_x, relation_x, relation_y, fx, fy, fx, ffx, gx, fx, fgx};
            expr* relation_right[] = {relation_y, relation_z, relation_z, relation_y, relation_x,
                                      gy, relation_z, gy, fy, gfy};
            for (unsigned i = 0; i < 10; ++i)
                relation_guard(relation_left[i], relation_right[i], true);

            expr_ref xy(m.mk_eq(relation_x, relation_y), m), yx(m.mk_eq(relation_y, relation_x), m);
            expr* relation_over_atoms[] = {p, q, r, xy, yx};
            guard = m.mk_and(relation_over_atoms);
            guarded_choice(guard, false);
            expr_ref xz(m.mk_eq(relation_x, relation_z), m), zx(m.mk_eq(relation_z, relation_x), m);
            expr* independent_relations[] = {p, q, xy, yx, xz, zx};
            guard = m.mk_and(independent_relations);
            guarded_choice(guard, false);
            expr_ref deep_relation(xy, m);
            for (unsigned i = 0; i < 13; ++i) deep_relation = m.mk_not(deep_relation);
            expr* relation_over_depth[] = {p, q, deep_relation, yx};
            guard = m.mk_and(relation_over_depth);
            guarded_choice(guard, false);
            expr_ref relation_forward(m.mk_xor(p, q), m), relation_backward(m.mk_xor(yx, q), m);
            relation_forward = m.mk_xor(relation_forward, xy);
            relation_backward = m.mk_xor(relation_backward, p);
            expr* relation_over_nodes[] = {p, q, relation_forward, relation_backward};
            guard = m.mk_and(relation_over_nodes);
            guarded_choice(guard, false);
            arith_util refusal_arith(m);
            expr_ref integer_guard(m.mk_const(symbol("choice_relation_int"), refusal_arith.mk_int()), m);
            expr_ref integer_zero(refusal_arith.mk_int(0), m);
            relation_guard(integer_guard, integer_zero, false);
            expr_ref shared_inner(m.mk_ite(p, a_value, b_value), m);
            expr_ref shared_term(m.mk_app(relation_f, shared_inner.get()), m);
            relation_guard(shared_term, relation_z, false);
            auto disequality_guard = [&](expr* left, expr* right, bool accepted) {
                expr_ref equal(m.mk_eq(left, right), m);
                expr* args[] = {right, left};
                expr_ref different(m.mk_distinct(2, args), m);
                expr* conjuncts[] = {p, q, equal, different};
                expr_ref condition(m.mk_and(conjuncts), m);
                guarded_choice(condition, accepted);
            };
            for (unsigned i = 0; i < 10; ++i)
                disequality_guard(relation_left[i], relation_right[i], true);

            expr* yx_pair[] = {relation_y, relation_x};
            expr_ref different_yx(m.mk_distinct(2, yx_pair), m);
            expr* disequality_over_atoms[] = {p, q, r, xy, different_yx};
            guard = m.mk_and(disequality_over_atoms);
            guarded_choice(guard, false);
            expr* zx_pair[] = {relation_z, relation_x};
            expr_ref different_zx(m.mk_distinct(2, zx_pair), m);
            expr* independent_disequality[] = {p, q, xy, different_zx};
            guard = m.mk_and(independent_disequality);
            guarded_choice(guard, false);
            expr_ref deep_disequality(different_yx, m);
            for (unsigned i = 0; i < 13; ++i) deep_disequality = m.mk_not(deep_disequality);
            expr* disequality_over_depth[] = {p, q, xy, deep_disequality};
            guard = m.mk_and(disequality_over_depth);
            guarded_choice(guard, false);
            expr_ref disequality_forward(m.mk_xor(p, q), m), disequality_backward(m.mk_xor(different_yx, q), m);
            disequality_forward = m.mk_xor(disequality_forward, xy);
            disequality_backward = m.mk_xor(disequality_backward, p);
            expr* disequality_over_nodes[] = {p, q, disequality_forward, disequality_backward};
            guard = m.mk_and(disequality_over_nodes);
            guarded_choice(guard, false);
            disequality_guard(integer_guard, integer_zero, false);
            disequality_guard(shared_term, relation_z, false);
            array_util guard_arrays(m);
            sort_ref guard_array(guard_arrays.mk_array_sort(carrier, carrier), m);
            expr_ref ax(m.mk_const(symbol("choice_array_x"), guard_array), m);
            expr_ref ay(m.mk_const(symbol("choice_array_y"), guard_array), m);
            expr_ref az(m.mk_const(symbol("choice_array_z"), guard_array), m);
            func_decl_ref af(m.mk_func_decl(symbol("choice_array_f"), guard_array, guard_array), m);
            func_decl_ref ag(m.mk_func_decl(symbol("choice_array_g"), guard_array, guard_array), m);
            expr_ref afx(m.mk_app(af, ax.get()), m), afy(m.mk_app(af, ay.get()), m);
            expr_ref agx(m.mk_app(ag, ax.get()), m), agy(m.mk_app(ag, ay.get()), m);
            expr_ref affx(m.mk_app(af, afx.get()), m);
            expr_ref afgx(m.mk_app(af, agx.get()), m), agfy(m.mk_app(ag, afy.get()), m);
            expr* array_left[] = {ax, ax, ay, afx, afy, afx, affx, agx, afx, afgx};
            expr* array_right[] = {ay, az, az, ay, ax, agy, az, agy, afy, agfy};
            for (unsigned i = 0; i < 10; ++i) {
                if (i < 5) relation_guard(array_left[i], array_right[i], true);
                else disequality_guard(array_left[i], array_right[i], true);
            }

            expr_ref axy(m.mk_eq(ax, ay), m), ayx(m.mk_eq(ay, ax), m), axz(m.mk_eq(ax, az), m);
            expr* array_over_atoms[] = {p, q, r, axy, ayx};
            guard = m.mk_and(array_over_atoms);
            guarded_choice(guard, false);
            expr* array_independent[] = {p, q, axy, axz};
            guard = m.mk_and(array_independent);
            guarded_choice(guard, false);
            expr* array_mixed_atoms[] = {p, q, axy, xy};
            guard = m.mk_and(array_mixed_atoms);
            guarded_choice(guard, false);
            expr_ref deep_array(axy, m);
            for (unsigned i = 0; i < 13; ++i) deep_array = m.mk_not(deep_array);
            expr* array_over_depth[] = {p, q, deep_array, ayx};
            guard = m.mk_and(array_over_depth);
            guarded_choice(guard, false);
            expr_ref array_forward(m.mk_xor(p, q), m), array_backward(m.mk_xor(ayx, q), m);
            array_forward = m.mk_xor(array_forward, axy);
            array_backward = m.mk_xor(array_backward, p);
            expr* array_over_nodes[] = {p, q, array_forward, array_backward};
            guard = m.mk_and(array_over_nodes);
            guarded_choice(guard, false);
            expr* array_three[] = {ax, ay, az};
            expr_ref array_distinct(m.mk_distinct(3, array_three), m);
            expr* array_over_arity[] = {p, q, r, array_distinct};
            guard = m.mk_and(array_over_arity);
            guarded_choice(guard, false);
            func_decl_ref array_from_value(m.mk_func_decl(symbol("choice_array_from_value"), carrier, guard_array), m);
            expr_ref shared_array(m.mk_app(array_from_value, shared_inner.get()), m);
            relation_guard(shared_array, az, false);
            datatype_util guard_datatypes(m);
            func_decl_ref dt_first(m), dt_second(m), dt_pair(m);
            sort_ref guard_datatype = guard_datatypes.mk_pair_datatype(
                carrier, m.mk_bool_sort(), dt_first, dt_second, dt_pair);
            expr_ref dx(m.mk_const(symbol("choice_datatype_x"), guard_datatype), m);
            expr_ref dy(m.mk_const(symbol("choice_datatype_y"), guard_datatype), m);
            expr_ref dz(m.mk_const(symbol("choice_datatype_z"), guard_datatype), m);
            func_decl_ref df(m.mk_func_decl(symbol("choice_datatype_f"), guard_datatype, guard_datatype), m);
            func_decl_ref dg(m.mk_func_decl(symbol("choice_datatype_g"), guard_datatype, guard_datatype), m);
            expr_ref dfx(m.mk_app(df, dx.get()), m), dfy(m.mk_app(df, dy.get()), m);
            expr_ref dgx(m.mk_app(dg, dx.get()), m), dgy(m.mk_app(dg, dy.get()), m);
            expr_ref dffx(m.mk_app(df, dfx.get()), m);
            expr_ref dfgx(m.mk_app(df, dgx.get()), m), dgfy(m.mk_app(dg, dfy.get()), m);
            expr* datatype_left[] = {dx, dx, dy, dfx, dfy, dfx, dffx, dgx, dfx, dfgx};
            expr* datatype_right[] = {dy, dz, dz, dy, dx, dgy, dz, dgy, dfy, dgfy};
            for (unsigned i = 0; i < 10; ++i) {
                if (i < 5) relation_guard(datatype_left[i], datatype_right[i], true);
                else disequality_guard(datatype_left[i], datatype_right[i], true);
            }

            expr_ref dxy(m.mk_eq(dx, dy), m), dyx(m.mk_eq(dy, dx), m), dxz(m.mk_eq(dx, dz), m);
            expr* datatype_over_atoms[] = {p, q, r, dxy, dyx};
            guard = m.mk_and(datatype_over_atoms);
            guarded_choice(guard, false);
            expr* datatype_independent[] = {p, q, dxy, dxz};
            guard = m.mk_and(datatype_independent);
            guarded_choice(guard, false);
            expr* datatype_mixed_atoms[] = {p, q, dxy, xy};
            guard = m.mk_and(datatype_mixed_atoms);
            guarded_choice(guard, false);
            expr* datatype_array_atoms[] = {p, q, dxy, axy};
            guard = m.mk_and(datatype_array_atoms);
            guarded_choice(guard, false);
            expr_ref deep_datatype(dxy, m);
            for (unsigned i = 0; i < 13; ++i) deep_datatype = m.mk_not(deep_datatype);
            expr* datatype_over_depth[] = {p, q, deep_datatype, dyx};
            guard = m.mk_and(datatype_over_depth);
            guarded_choice(guard, false);
            expr_ref datatype_forward(m.mk_xor(p, q), m), datatype_backward(m.mk_xor(dyx, q), m);
            datatype_forward = m.mk_xor(datatype_forward, dxy);
            datatype_backward = m.mk_xor(datatype_backward, p);
            expr* datatype_over_nodes[] = {p, q, datatype_forward, datatype_backward};
            guard = m.mk_and(datatype_over_nodes);
            guarded_choice(guard, false);
            expr* datatype_three[] = {dx, dy, dz};
            expr_ref datatype_distinct(m.mk_distinct(3, datatype_three), m);
            expr* datatype_over_arity[] = {p, q, r, datatype_distinct};
            guard = m.mk_and(datatype_over_arity);
            guarded_choice(guard, false);
            func_decl_ref datatype_from_value(m.mk_func_decl(symbol("choice_datatype_from_value"), carrier, guard_datatype), m);
            expr_ref shared_datatype(m.mk_app(datatype_from_value, shared_inner.get()), m);
            relation_guard(shared_datatype, dz, false);
            finite_set_util guard_finite_sets(m);
            sort_ref guard_finite_set(guard_finite_sets.mk_finite_set_sort(carrier), m);
            expr_ref sx(m.mk_const(symbol("choice_finite_set_x"), guard_finite_set), m);
            expr_ref sy(m.mk_const(symbol("choice_finite_set_y"), guard_finite_set), m);
            expr_ref sz(m.mk_const(symbol("choice_finite_set_z"), guard_finite_set), m);
            func_decl_ref sf(m.mk_func_decl(symbol("choice_finite_set_f"), guard_finite_set, guard_finite_set), m);
            func_decl_ref sg(m.mk_func_decl(symbol("choice_finite_set_g"), guard_finite_set, guard_finite_set), m);
            expr_ref sfx(m.mk_app(sf, sx.get()), m), sfy(m.mk_app(sf, sy.get()), m);
            expr_ref sgx(m.mk_app(sg, sx.get()), m), sgy(m.mk_app(sg, sy.get()), m);
            expr_ref sffx(m.mk_app(sf, sfx.get()), m);
            expr_ref sfgx(m.mk_app(sf, sgx.get()), m), sgfy(m.mk_app(sg, sfy.get()), m);
            expr* finite_set_left[] = {sx, sx, sy, sfx, sfy, sfx, sffx, sgx, sfx, sfgx};
            expr* finite_set_right[] = {sy, sz, sz, sy, sx, sgy, sz, sgy, sfy, sgfy};
            for (unsigned i = 0; i < 10; ++i) {
                if (i < 5) relation_guard(finite_set_left[i], finite_set_right[i], true);
                else disequality_guard(finite_set_left[i], finite_set_right[i], true);
            }

            expr_ref sxy(m.mk_eq(sx, sy), m), syx(m.mk_eq(sy, sx), m), sxz(m.mk_eq(sx, sz), m);
            expr* finite_set_over_atoms[] = {p, q, r, sxy, syx};
            guard = m.mk_and(finite_set_over_atoms);
            guarded_choice(guard, false);
            expr* finite_set_independent[] = {p, q, sxy, sxz};
            guard = m.mk_and(finite_set_independent);
            guarded_choice(guard, false);
            expr* finite_set_mixed_atoms[] = {p, q, sxy, xy};
            guard = m.mk_and(finite_set_mixed_atoms);
            guarded_choice(guard, false);
            expr* finite_set_array_atoms[] = {p, q, sxy, axy};
            guard = m.mk_and(finite_set_array_atoms);
            guarded_choice(guard, false);
            expr* finite_set_datatype_atoms[] = {p, q, sxy, dxy};
            guard = m.mk_and(finite_set_datatype_atoms);
            guarded_choice(guard, false);
            expr_ref deep_finite_set(sxy, m);
            for (unsigned i = 0; i < 13; ++i) deep_finite_set = m.mk_not(deep_finite_set);
            expr* finite_set_over_depth[] = {p, q, deep_finite_set, syx};
            guard = m.mk_and(finite_set_over_depth);
            guarded_choice(guard, false);
            expr_ref finite_set_forward(m.mk_xor(p, q), m), finite_set_backward(m.mk_xor(syx, q), m);
            finite_set_forward = m.mk_xor(finite_set_forward, sxy);
            finite_set_backward = m.mk_xor(finite_set_backward, p);
            expr* finite_set_over_nodes[] = {p, q, finite_set_forward, finite_set_backward};
            guard = m.mk_and(finite_set_over_nodes);
            guarded_choice(guard, false);
            expr* finite_set_three[] = {sx, sy, sz};
            expr_ref finite_set_distinct(m.mk_distinct(3, finite_set_three), m);
            expr* finite_set_over_arity[] = {p, q, r, finite_set_distinct};
            guard = m.mk_and(finite_set_over_arity);
            guarded_choice(guard, false);
            func_decl_ref finite_set_from_value(m.mk_func_decl(symbol("choice_finite_set_from_value"), carrier, guard_finite_set), m);
            expr_ref shared_finite_set(m.mk_app(finite_set_from_value, shared_inner.get()), m);
            relation_guard(shared_finite_set, sz, false);
            fpa_util guard_rounding_modes(m);
            sort_ref guard_rounding_mode(guard_rounding_modes.mk_rm_sort(), m);
            expr_ref rx(m.mk_const(symbol("choice_rounding_mode_x"), guard_rounding_mode), m);
            expr_ref ry(m.mk_const(symbol("choice_rounding_mode_y"), guard_rounding_mode), m);
            expr_ref rz(m.mk_const(symbol("choice_rounding_mode_z"), guard_rounding_mode), m);
            func_decl_ref rf(m.mk_func_decl(symbol("choice_rounding_mode_f"), guard_rounding_mode, guard_rounding_mode), m);
            func_decl_ref rg(m.mk_func_decl(symbol("choice_rounding_mode_g"), guard_rounding_mode, guard_rounding_mode), m);
            expr_ref rfx(m.mk_app(rf, rx.get()), m), rfy(m.mk_app(rf, ry.get()), m);
            expr_ref rgx(m.mk_app(rg, rx.get()), m), rgy(m.mk_app(rg, ry.get()), m);
            expr_ref rffx(m.mk_app(rf, rfx.get()), m);
            expr_ref rfgx(m.mk_app(rf, rgx.get()), m), rgfy(m.mk_app(rg, rfy.get()), m);
            expr* rounding_mode_left[] = {rx, rx, ry, rfx, rfy, rfx, rffx, rgx, rfx, rfgx};
            expr* rounding_mode_right[] = {ry, rz, rz, ry, rx, rgy, rz, rgy, rfy, rgfy};
            for (unsigned i = 0; i < 10; ++i) {
                if (i < 5) relation_guard(rounding_mode_left[i], rounding_mode_right[i], true);
                else disequality_guard(rounding_mode_left[i], rounding_mode_right[i], true);
            }

            expr_ref rxy(m.mk_eq(rx, ry), m), ryx(m.mk_eq(ry, rx), m), rxz(m.mk_eq(rx, rz), m);
            expr* rounding_mode_over_atoms[] = {p, q, r, rxy, ryx};
            guard = m.mk_and(rounding_mode_over_atoms);
            guarded_choice(guard, false);
            expr* rounding_mode_independent[] = {p, q, rxy, rxz};
            guard = m.mk_and(rounding_mode_independent);
            guarded_choice(guard, false);
            expr* rounding_mode_mixed_atoms[] = {p, q, rxy, xy};
            guard = m.mk_and(rounding_mode_mixed_atoms);
            guarded_choice(guard, false);
            expr* rounding_mode_array_atoms[] = {p, q, rxy, axy};
            guard = m.mk_and(rounding_mode_array_atoms);
            guarded_choice(guard, false);
            expr* rounding_mode_datatype_atoms[] = {p, q, rxy, dxy};
            guard = m.mk_and(rounding_mode_datatype_atoms);
            guarded_choice(guard, false);
            expr* rounding_mode_finite_set_atoms[] = {p, q, rxy, sxy};
            guard = m.mk_and(rounding_mode_finite_set_atoms);
            guarded_choice(guard, false);
            expr_ref deep_rounding_mode(rxy, m);
            for (unsigned i = 0; i < 13; ++i) deep_rounding_mode = m.mk_not(deep_rounding_mode);
            expr* rounding_mode_over_depth[] = {p, q, deep_rounding_mode, ryx};
            guard = m.mk_and(rounding_mode_over_depth);
            guarded_choice(guard, false);
            expr_ref rounding_mode_forward(m.mk_xor(p, q), m), rounding_mode_backward(m.mk_xor(ryx, q), m);
            rounding_mode_forward = m.mk_xor(rounding_mode_forward, rxy);
            rounding_mode_backward = m.mk_xor(rounding_mode_backward, p);
            expr* rounding_mode_over_nodes[] = {p, q, rounding_mode_forward, rounding_mode_backward};
            guard = m.mk_and(rounding_mode_over_nodes);
            guarded_choice(guard, false);
            expr* rounding_mode_three[] = {rx, ry, rz};
            expr_ref rounding_mode_distinct(m.mk_distinct(3, rounding_mode_three), m);
            expr* rounding_mode_over_arity[] = {p, q, r, rounding_mode_distinct};
            guard = m.mk_and(rounding_mode_over_arity);
            guarded_choice(guard, false);
            func_decl_ref rounding_mode_from_value(m.mk_func_decl(symbol("choice_rounding_mode_from_value"), carrier, guard_rounding_mode), m);
            expr_ref shared_rounding_mode(m.mk_app(rounding_mode_from_value, shared_inner.get()), m);
            relation_guard(shared_rounding_mode, rz, false);
            fpa_util guard_floats(m);
            sort_ref guard_float(guard_floats.mk_float_sort(8, 24), m);
            expr_ref vx(m.mk_const(symbol("choice_float_x"), guard_float), m);
            expr_ref vy(m.mk_const(symbol("choice_float_y"), guard_float), m);
            expr_ref vz(m.mk_const(symbol("choice_float_z"), guard_float), m);
            func_decl_ref vf(m.mk_func_decl(symbol("choice_float_f"), guard_float, guard_float), m);
            func_decl_ref vg(m.mk_func_decl(symbol("choice_float_g"), guard_float, guard_float), m);
            expr_ref vfx(m.mk_app(vf, vx.get()), m), vfy(m.mk_app(vf, vy.get()), m);
            expr_ref vgx(m.mk_app(vg, vx.get()), m), vgy(m.mk_app(vg, vy.get()), m);
            expr_ref vffx(m.mk_app(vf, vfx.get()), m);
            expr_ref vfgx(m.mk_app(vf, vgx.get()), m), vgfy(m.mk_app(vg, vfy.get()), m);
            expr* float_left[] = {vx, vx, vy, vfx, vfy, vfx, vffx, vgx, vfx, vfgx};
            expr* float_right[] = {vy, vz, vz, vy, vx, vgy, vz, vgy, vfy, vgfy};
            for (unsigned i = 0; i < 10; ++i) {
                if (i < 5) relation_guard(float_left[i], float_right[i], true);
                else disequality_guard(float_left[i], float_right[i], true);
            }

            expr_ref vxy(m.mk_eq(vx, vy), m), vyx(m.mk_eq(vy, vx), m), vxz(m.mk_eq(vx, vz), m);
            expr* float_over_atoms[] = {p, q, r, vxy, vyx};
            guard = m.mk_and(float_over_atoms);
            guarded_choice(guard, false);
            expr* float_independent[] = {p, q, vxy, vxz};
            guard = m.mk_and(float_independent);
            guarded_choice(guard, false);
            expr* float_mixed_atoms[] = {p, q, vxy, xy};
            guard = m.mk_and(float_mixed_atoms);
            guarded_choice(guard, false);
            expr* float_array_atoms[] = {p, q, vxy, axy};
            guard = m.mk_and(float_array_atoms);
            guarded_choice(guard, false);
            expr* float_datatype_atoms[] = {p, q, vxy, dxy};
            guard = m.mk_and(float_datatype_atoms);
            guarded_choice(guard, false);
            expr* float_finite_set_atoms[] = {p, q, vxy, sxy};
            guard = m.mk_and(float_finite_set_atoms);
            guarded_choice(guard, false);
            expr* float_rounding_mode_atoms[] = {p, q, vxy, rxy};
            guard = m.mk_and(float_rounding_mode_atoms);
            guarded_choice(guard, false);
            expr_ref ieee_equal(guard_floats.mk_float_eq(vx, vy), m);
            expr* float_ieee_atoms[] = {p, q, vxy, ieee_equal};
            guard = m.mk_and(float_ieee_atoms);
            guarded_choice(guard, false);
            sort_ref guard_float64(guard_floats.mk_float_sort(11, 53), m);
            expr_ref wide_x(m.mk_const(symbol("choice_float64_x"), guard_float64), m);
            expr_ref wide_y(m.mk_const(symbol("choice_float64_y"), guard_float64), m);
            expr_ref wide_equal(m.mk_eq(wide_x, wide_y), m);
            expr* float_width_atoms[] = {p, q, vxy, wide_equal};
            guard = m.mk_and(float_width_atoms);
            guarded_choice(guard, false);
            expr_ref deep_float(vxy, m);
            for (unsigned i = 0; i < 13; ++i) deep_float = m.mk_not(deep_float);
            expr* float_over_depth[] = {p, q, deep_float, vyx};
            guard = m.mk_and(float_over_depth);
            guarded_choice(guard, false);
            expr_ref float_forward(m.mk_xor(p, q), m), float_backward(m.mk_xor(vyx, q), m);
            float_forward = m.mk_xor(float_forward, vxy);
            float_backward = m.mk_xor(float_backward, p);
            expr* float_over_nodes[] = {p, q, float_forward, float_backward};
            guard = m.mk_and(float_over_nodes);
            guarded_choice(guard, false);
            expr* float_three[] = {vx, vy, vz};
            expr_ref float_distinct(m.mk_distinct(3, float_three), m);
            expr* float_over_arity[] = {p, q, r, float_distinct};
            guard = m.mk_and(float_over_arity);
            guarded_choice(guard, false);
            func_decl_ref float_from_value(m.mk_func_decl(symbol("choice_float_from_value"), carrier, guard_float), m);
            expr_ref shared_float(m.mk_app(float_from_value, shared_inner.get()), m);
            relation_guard(shared_float, vz, false);
            auto reflexive_guard = [&](expr* left, expr* right, bool distinct, bool accepted) {
                expr_ref first(m.mk_eq(left, left), m), second(m);
                if (distinct) {
                    expr* pair[] = {right, right};
                    second = m.mk_distinct(2, pair);
                }
                else second = m.mk_eq(right, right);
                expr* conjuncts[] = {p, q, first, second};
                expr_ref condition(m.mk_and(conjuncts), m);
                guarded_choice(condition, accepted);
            };
            for (unsigned i = 0; i < 10; ++i)
                reflexive_guard(relation_left[i], relation_right[i], i >= 5, true);
            reflexive_guard(ax, ay, false, true);
            reflexive_guard(dx, dy, true, true);
            reflexive_guard(sx, sy, false, true);
            reflexive_guard(rx, ry, true, true);
            reflexive_guard(vx, vy, false, true);

            expr_ref reflexive_x(m.mk_eq(relation_x, relation_x), m);
            expr_ref reflexive_y(m.mk_eq(relation_y, relation_y), m);
            expr* reflexive_over_atoms[] = {p, q, r, fourth, reflexive_x};
            guard = m.mk_and(reflexive_over_atoms);
            guarded_choice(guard, false);
            expr* reflexive_independent[] = {p, q, xy, xz};
            guard = m.mk_and(reflexive_independent);
            guarded_choice(guard, false);
            expr* reflexive_mixed[] = {p, q, xy, axy};
            guard = m.mk_and(reflexive_mixed);
            guarded_choice(guard, false);
            expr_ref deep_reflexive(reflexive_x, m);
            for (unsigned i = 0; i < 13; ++i) deep_reflexive = m.mk_not(deep_reflexive);
            expr* reflexive_over_depth[] = {p, q, deep_reflexive};
            guard = m.mk_and(reflexive_over_depth);
            guarded_choice(guard, false);
            expr_ref reflexive_forward(m.mk_xor(p, q), m);
            expr_ref reflexive_backward(m.mk_xor(reflexive_y, q), m);
            reflexive_forward = m.mk_xor(reflexive_forward, reflexive_x);
            reflexive_backward = m.mk_xor(reflexive_backward, p);
            expr* reflexive_over_nodes[] = {p, q, reflexive_forward, reflexive_backward};
            guard = m.mk_and(reflexive_over_nodes);
            guarded_choice(guard, false);
            expr* reflexive_triple[] = {relation_x, relation_y, relation_x};
            expr_ref reflexive_distinct(m.mk_distinct(3, reflexive_triple), m);
            expr* reflexive_over_arity[] = {p, q, r, reflexive_distinct};
            guard = m.mk_and(reflexive_over_arity);
            guarded_choice(guard, false);
            reflexive_guard(shared_term, relation_z, false, false);
            reflexive_guard(integer_guard, integer_zero, false, false);
            expr_ref ieee_reflexive(guard_floats.mk_float_eq(vx, vx), m);
            expr* ieee_reflexive_atoms[] = {p, q, r, ieee_reflexive};
            guard = m.mk_and(ieee_reflexive_atoms);
            guarded_choice(guard, false);
            ff_util guard_fields(m);
            sort_ref guard_field(guard_fields.mk_sort(rational(17)), m);
            expr_ref ex(m.mk_const(symbol("choice_field_x"), guard_field), m);
            expr_ref ey(m.mk_const(symbol("choice_field_y"), guard_field), m);
            expr_ref ez(m.mk_const(symbol("choice_field_z"), guard_field), m);
            func_decl_ref ef(m.mk_func_decl(symbol("choice_field_f"), guard_field, guard_field), m);
            func_decl_ref eg(m.mk_func_decl(symbol("choice_field_g"), guard_field, guard_field), m);
            expr_ref efx(m.mk_app(ef, ex.get()), m), efy(m.mk_app(ef, ey.get()), m);
            expr_ref egx(m.mk_app(eg, ex.get()), m), egy(m.mk_app(eg, ey.get()), m);
            expr_ref effx(m.mk_app(ef, efx.get()), m);
            expr_ref efgx(m.mk_app(ef, egx.get()), m), egfy(m.mk_app(eg, efy.get()), m);
            expr* field_left[] = {ex, ex, ey, efx, efy, efx, effx, egx, efx, efgx};
            expr* field_right[] = {ey, ez, ez, ey, ex, egy, ez, egy, efy, egfy};
            for (unsigned i = 0; i < 10; ++i) {
                if (i < 5) relation_guard(field_left[i], field_right[i], true);
                else disequality_guard(field_left[i], field_right[i], true);
            }
            reflexive_guard(ex, ey, false, true);

            expr_ref exy(m.mk_eq(ex, ey), m), eyx(m.mk_eq(ey, ex), m), exz(m.mk_eq(ex, ez), m);
            expr* field_over_atoms[] = {p, q, r, exy, eyx};
            guard = m.mk_and(field_over_atoms);
            guarded_choice(guard, false);
            expr* field_independent[] = {p, q, exy, exz};
            guard = m.mk_and(field_independent);
            guarded_choice(guard, false);
            expr* field_mixed_atoms[] = {p, q, exy, xy};
            guard = m.mk_and(field_mixed_atoms);
            guarded_choice(guard, false);
            expr* field_array_atoms[] = {p, q, exy, axy};
            guard = m.mk_and(field_array_atoms);
            guarded_choice(guard, false);
            expr* field_datatype_atoms[] = {p, q, exy, dxy};
            guard = m.mk_and(field_datatype_atoms);
            guarded_choice(guard, false);
            expr* field_finite_set_atoms[] = {p, q, exy, sxy};
            guard = m.mk_and(field_finite_set_atoms);
            guarded_choice(guard, false);
            expr* field_rounding_mode_atoms[] = {p, q, exy, rxy};
            guard = m.mk_and(field_rounding_mode_atoms);
            guarded_choice(guard, false);
            expr* field_float_atoms[] = {p, q, exy, vxy};
            guard = m.mk_and(field_float_atoms);
            guarded_choice(guard, false);
            sort_ref other_field(guard_fields.mk_sort(rational(19)), m);
            expr_ref other_x(m.mk_const(symbol("choice_field19_x"), other_field), m);
            expr_ref other_y(m.mk_const(symbol("choice_field19_y"), other_field), m);
            expr_ref other_equal(m.mk_eq(other_x, other_y), m);
            expr* field_modulus_atoms[] = {p, q, exy, other_equal};
            guard = m.mk_and(field_modulus_atoms);
            guarded_choice(guard, false);
            expr_ref deep_field(exy, m);
            for (unsigned i = 0; i < 13; ++i) deep_field = m.mk_not(deep_field);
            expr* field_over_depth[] = {p, q, deep_field, eyx};
            guard = m.mk_and(field_over_depth);
            guarded_choice(guard, false);
            expr_ref field_forward(m.mk_xor(p, q), m), field_backward(m.mk_xor(eyx, q), m);
            field_forward = m.mk_xor(field_forward, exy);
            field_backward = m.mk_xor(field_backward, p);
            expr* field_over_nodes[] = {p, q, field_forward, field_backward};
            guard = m.mk_and(field_over_nodes);
            guarded_choice(guard, false);
            expr* field_three[] = {ex, ey, ez};
            expr_ref field_distinct(m.mk_distinct(3, field_three), m);
            expr* field_over_arity[] = {p, q, r, field_distinct};
            guard = m.mk_and(field_over_arity);
            guarded_choice(guard, false);
            func_decl_ref field_from_value(m.mk_func_decl(symbol("choice_field_from_value"), carrier, guard_field), m);
            expr_ref shared_field(m.mk_app(field_from_value, shared_inner.get()), m);
            relation_guard(shared_field, ez, false);

            auto else_opposite = [&](expr* condition, bool accepted) {
                expr_ref inner(m.mk_ite(condition, b_value, a_value), m);
                expr_ref source(m.mk_ite(p, a_value, inner), m);
                expr* positive = nullptr;
                expr_ref negative(m.is_not(condition, positive) ? positive : m.mk_not(condition), m);
                expr_ref combined(m.mk_or(p, negative), m);
                expr_ref expected(m.mk_ite(combined, a_value, b_value), m);
                if (accepted) boolean_check(source, expected, true);
                else check(basic, source, nullptr);
            };
            expr_ref qr_or(m.mk_or(q, r), m), qr_implies(m.mk_implies(q, r), m);
            expr_ref qr_equal(m.mk_eq(q, r), m), qr_xor(m.mk_xor(q, r), m);
            expr_ref not_r(m.mk_not(r), m), qr_opposite(m.mk_eq(q, not_r), m);
            expr* else_conditions[] = {q, r, not_q, not_r, qr, qr_or, qr_implies,
                                        qr_equal, qr_xor, qr_opposite};
            for (expr* condition : else_conditions)
                else_opposite(condition, true);
            expr* else_atoms[] = {q, r, fourth};
            expr_ref else_over_atoms(m.mk_and(else_atoms), m);
            else_opposite(else_over_atoms, false);
            else_opposite(deep, false);
            expr_ref else_over_nodes(m.mk_eq(forward, backward), m);
            else_opposite(else_over_nodes, false);
            expr* else_opaque_atoms[] = {q, r, opaque_distinct};
            expr_ref else_opaque(m.mk_and(else_opaque_atoms), m);
            else_opposite(else_opaque, false);
            expr_ref unrelated_else(m.mk_ite(q, b_value, c_value), m);
            expr_ref unrelated_source(m.mk_ite(p, a_value, unrelated_else), m);
            check(basic, unrelated_source, nullptr);
            expr_ref retained_else(m.mk_ite(q, b_value, a_value), m);
            expr_ref retained_equal(m.mk_eq(retained_else, relation_z), m);
            expr_ref retained_guard(m.mk_and(p, retained_equal), m);
            expr_ref retained_source(m.mk_ite(retained_guard, a_value, retained_else), m);
            check(basic, retained_source, nullptr);
            {
                auto mark = a.mark();
                expr_ref source(m.mk_ite(p, a_value, retained_else), m);
                auto id = bridge.import_expr(source);
                auto slot = a.add_root(a.arg(id, 2));
                auto nodes = a.num_nodes();
                arena::node_id result;
                symbol label;
                ENSURE(basic.reduce(id, result, label) == BR_FAILED && a.num_nodes() == nodes);
                ++rejected;
                a.remove_root(slot);
                a.rollback(mark);
                ENSURE(a.num_nodes() == 0 && a.check_invariant());
            }
            auto else_params = boolean_params;
            for (unsigned i = 0; i < 3; ++i) {
                boolean_params.reset();
                boolean_params.append(else_params);
                boolean_params.set_bool(i == 0 ? "ite_extra_rules" : i == 1 ? "elim_ite" : "elim_and",
                                        i == 2);
                basic.updt_params(boolean_params);
                else_opposite(q, false);
            }
            boolean_params.reset();
            boolean_params.append(else_params);
            basic.updt_params(boolean_params);
            auto complementary_source = [&](expr* condition, bool left) {
                expr_ref negative(m.mk_not(condition), m);
                expr_ref inner(m.mk_ite(negative, left ? a_value : b_value, left ? b_value : c_value), m);
                return expr_ref(left ? m.mk_ite(condition, inner, c_value) :
                                       m.mk_ite(condition, a_value, inner), m);
            };
            auto complementary = [&](expr* condition, bool left, bool accepted) {
                expr_ref source(complementary_source(condition, left), m);
                expr_ref expected(m.mk_ite(condition, left ? b_value : a_value, left ? c_value : b_value), m);
                if (accepted) boolean_check(source, expected, true);
                else check(basic, source, nullptr);
            };
            expr_ref pq_xor(m.mk_xor(p, q), m);
            expr* complementary_conditions[] = {p, q, pq, p_or_q, pq_xor};
            expr* complementary_atoms[] = {p, q, r, fourth};
            expr_ref complementary_over_atoms(m.mk_and(complementary_atoms), m);
            expr_ref complementary_over_depth(m.mk_and(q, deep), m);
            for (bool left : {true, false}) {
                for (expr* condition : complementary_conditions)
                    complementary(condition, left, true);
                complementary(complementary_over_atoms, left, false);
                complementary(complementary_over_depth, left, false);
                complementary(else_over_nodes, left, false);
                expr_ref unrelated(m.mk_ite(not_q, left ? a_value : b_value, left ? b_value : c_value), m);
                expr_ref unrelated_source(left ? m.mk_ite(p, unrelated, c_value) :
                                                 m.mk_ite(p, a_value, unrelated), m);
                check(basic, unrelated_source, nullptr);
                expr_ref source(complementary_source(p, left), m);
                expr* inner = to_app(source)->get_arg(left ? 1 : 2);
                expr_ref observer(m.mk_app(relation_f, inner), m);
                expr_ref shared(left ? m.mk_ite(p, inner, observer) : m.mk_ite(p, observer, inner), m);
                check(basic, shared, nullptr);
                {
                    auto mark = a.mark();
                    auto id = bridge.import_expr(source);
                    auto slot = a.add_root(a.arg(id, left ? 1 : 2));
                    auto nodes = a.num_nodes();
                    arena::node_id result;
                    symbol label;
                    ENSURE(basic.reduce(id, result, label) == BR_FAILED && a.num_nodes() == nodes);
                    ++rejected;
                    a.remove_root(slot);
                    a.rollback(mark);
                    ENSURE(a.num_nodes() == 0 && a.check_invariant());
                }
            }
            for (unsigned i = 0; i < 3; ++i) {
                boolean_params.reset();
                boolean_params.append(else_params);
                boolean_params.set_bool(i == 0 ? "ite_extra_rules" : i == 1 ? "elim_ite" : "elim_and",
                                        i == 2);
                basic.updt_params(boolean_params);
                complementary(p, true, false);
                complementary(p, false, false);
            }
            boolean_params.reset();
            boolean_params.append(else_params);
            basic.updt_params(boolean_params);
            auto contextual_source = [&](expr* condition, bool left) {
                expr_ref inner(m.mk_ite(condition, left ? a_value : b_value, left ? b_value : c_value), m);
                return expr_ref(left ? m.mk_ite(p, inner, c_value) :
                                       m.mk_ite(p, a_value, inner), m);
            };
            auto contextual = [&](expr* condition, expr* specialized, bool left, bool accepted, bool select_middle = false) {
                expr_ref source(contextual_source(condition, left), m);
                expr_ref selected(select_middle ? b_value : left ? a_value : c_value, m);
                if (specialized)
                    selected = m.mk_ite(specialized, left ? a_value : b_value, left ? b_value : c_value);
                expr_ref expected(left ? m.mk_ite(p, selected, c_value) :
                                         m.mk_ite(p, a_value, selected), m);
                if (accepted) boolean_check(source, expected, true);
                else check(basic, source, nullptr);
            };
            expr_ref context_and(m.mk_and(p, q), m), context_and_reverse(m.mk_and(q, p), m);
            expr_ref context_or(m.mk_or(p, q), m), context_or_reverse(m.mk_or(q, p), m);
            expr_ref context_equal(m.mk_eq(p, q), m), context_not_q(m.mk_not(q), m);
            expr* context_guards[] = {context_and, context_and_reverse, context_or, context_or_reverse, context_equal};
            expr* context_true[] = {q, q, nullptr, nullptr, q};
            expr* context_false[] = {nullptr, nullptr, q, q, context_not_q};
            expr_ref context_not_p(m.mk_not(p), m);
            expr_ref negative_and(m.mk_and(context_not_p, q), m), negative_and_reverse(m.mk_and(q, context_not_p), m);
            expr_ref negative_or(m.mk_or(context_not_p, q), m), negative_or_reverse(m.mk_or(q, context_not_p), m);
            expr_ref negative_equal(m.mk_eq(context_not_p, q), m);
            expr* negative_guards[] = {negative_and, negative_and_reverse, negative_or, negative_or_reverse, negative_equal};
            expr* negative_true[] = {nullptr, nullptr, q, q, context_not_q};
            expr* negative_false[] = {q, q, nullptr, nullptr, q};
            expr_ref context_atoms(m.mk_and(q, r, fourth), m);
            expr_ref context_unrelated(m.mk_and(q, r), m);
            expr_ref context_implies(m.mk_implies(p, q), m);
            expr* context_unsupported_args[] = {p, q, r, q};
            expr_ref context_unsupported(m.mk_app(m.get_basic_family_id(), OP_AND, 4, context_unsupported_args), m);
            for (bool complemented : {false, true}) {
                auto* guards = complemented ? negative_guards : context_guards;
                auto* yes = complemented ? negative_true : context_true;
                auto* no = complemented ? negative_false : context_false;
                expr_ref literal(p, m);
                if (complemented) literal = context_not_p;
                expr_ref context_over_atoms(m.mk_and(literal, context_atoms), m);
                expr_ref context_over_depth(m.mk_and(literal, deep), m);
                expr_ref context_over_nodes(m.mk_and(literal, else_over_nodes), m);
                for (bool left : {true, false}) {
                    for (unsigned i = 0; i < 5; ++i)
                        contextual(guards[i], left ? yes[i] : no[i], left, true, complemented);
                    contextual(context_over_atoms, nullptr, left, false);
                    contextual(context_over_depth, nullptr, left, false);
                    contextual(context_over_nodes, nullptr, left, false);
                    contextual(context_unrelated, nullptr, left, false);
                    contextual(context_unsupported, nullptr, left, false);
                    expr_ref source(contextual_source(guards[0], left), m);
                    expr* inner = to_app(source)->get_arg(left ? 1 : 2);
                    expr_ref observer(m.mk_app(relation_f, inner), m);
                    expr_ref shared(left ? m.mk_ite(p, inner, observer) : m.mk_ite(p, observer, inner), m);
                    check(basic, shared, nullptr);
                    {
                        auto mark = a.mark();
                        auto id = bridge.import_expr(source);
                        auto slot = a.add_root(a.arg(id, left ? 1 : 2));
                        auto nodes = a.num_nodes();
                        arena::node_id result;
                        symbol label;
                        ENSURE(basic.reduce(id, result, label) == BR_FAILED && a.num_nodes() == nodes);
                        ++rejected;
                        a.remove_root(slot);
                        a.rollback(mark);
                        ENSURE(a.num_nodes() == 0 && a.check_invariant());
                    }
                }
            }
            expr_ref negative_equal_reverse(m.mk_eq(q, context_not_p), m);
            expr_ref negative_equal_both(m.mk_eq(context_not_p, context_not_q), m);
            contextual(negative_equal_reverse, context_not_q, true, true, true);
            contextual(negative_equal_reverse, q, false, true, true);
            contextual(negative_equal_both, q, true, true, true);
            contextual(negative_equal_both, context_not_q, false, true, true);
            expr_ref xor_reverse(m.mk_xor(q, p), m);
            expr_ref xor_negative(m.mk_xor(context_not_p, q), m);
            expr_ref xor_negative_reverse(m.mk_xor(q, context_not_p), m);
            expr_ref xor_other_negative(m.mk_xor(p, context_not_q), m);
            expr_ref xor_unrelated(m.mk_xor(q, r), m);
            expr* xor_guards[] = {pq_xor, xor_reverse, xor_negative, xor_negative_reverse, xor_other_negative};
            expr* xor_true[] = {context_not_q, context_not_q, q, q, q};
            expr* xor_false[] = {q, q, context_not_q, context_not_q, context_not_q};
            for (bool left : {true, false})
                for (unsigned i = 0; i < 5; ++i)
                    contextual(xor_guards[i], left ? xor_true[i] : xor_false[i], left, true);
            for (bool complemented : {false, true}) {
                expr_ref literal(p, m);
                if (complemented) literal = context_not_p;
                expr_ref xor_over_atoms(m.mk_xor(literal, context_atoms), m);
                expr_ref xor_over_depth(m.mk_xor(literal, deep), m);
                expr_ref xor_over_nodes(m.mk_xor(literal, else_over_nodes), m);
                for (bool left : {true, false}) {
                    contextual(xor_over_atoms, nullptr, left, false);
                    contextual(xor_over_depth, nullptr, left, false);
                    contextual(xor_over_nodes, nullptr, left, false);
                    contextual(xor_unrelated, nullptr, left, false);
                    expr_ref source(contextual_source(complemented ? xor_negative : pq_xor, left), m);
                    expr* inner = to_app(source)->get_arg(left ? 1 : 2);
                    expr_ref observer(m.mk_app(relation_f, inner), m);
                    expr_ref shared(left ? m.mk_ite(p, inner, observer) : m.mk_ite(p, observer, inner), m);
                    check(basic, shared, nullptr);
                    {
                        auto mark = a.mark();
                        auto id = bridge.import_expr(source);
                        auto slot = a.add_root(a.arg(id, left ? 1 : 2));
                        auto nodes = a.num_nodes();
                        arena::node_id result;
                        symbol label;
                        ENSURE(basic.reduce(id, result, label) == BR_FAILED && a.num_nodes() == nodes);
                        ++rejected;
                        a.remove_root(slot);
                        a.rollback(mark);
                        ENSURE(a.num_nodes() == 0 && a.check_invariant());
                    }
                }
            }
            expr_ref implies_reverse(m.mk_implies(q, p), m);
            expr_ref implies_negative(m.mk_implies(context_not_p, q), m);
            expr_ref implies_negative_reverse(m.mk_implies(q, context_not_p), m);
            expr_ref implies_other_negative(m.mk_implies(p, context_not_q), m);
            expr_ref implies_unrelated(m.mk_implies(q, r), m);
            expr* implies_guards[] = {context_implies, implies_reverse, implies_negative,
                                     implies_negative_reverse, implies_other_negative};
            expr* implies_true[] = {q, nullptr, nullptr, context_not_q, context_not_q};
            expr* implies_false[] = {nullptr, context_not_q, q, nullptr, nullptr};
            for (bool left : {true, false})
                for (unsigned i = 0; i < 5; ++i)
                    contextual(implies_guards[i], left ? implies_true[i] : implies_false[i], left, true, !left);
            expr_ref implies_cancel(m.mk_implies(context_not_q, p), m);
            contextual(implies_cancel, nullptr, true, true);
            contextual(implies_cancel, q, false, true);
            for (bool complemented : {false, true}) {
                expr_ref literal(p, m);
                if (complemented) literal = context_not_p;
                expr_ref implies_over_atoms(m.mk_implies(literal, context_atoms), m);
                expr_ref implies_over_depth(m.mk_implies(literal, deep), m);
                expr_ref implies_over_nodes(m.mk_implies(literal, else_over_nodes), m);
                for (bool left : {true, false}) {
                    contextual(implies_over_atoms, nullptr, left, false);
                    contextual(implies_over_depth, nullptr, left, false);
                    contextual(implies_over_nodes, nullptr, left, false);
                    contextual(implies_unrelated, nullptr, left, false);
                    expr_ref source(contextual_source(complemented ? implies_negative : context_implies, left), m);
                    expr* inner = to_app(source)->get_arg(left ? 1 : 2);
                    expr_ref observer(m.mk_app(relation_f, inner), m);
                    expr_ref shared(left ? m.mk_ite(p, inner, observer) : m.mk_ite(p, observer, inner), m);
                    check(basic, shared, nullptr);
                    {
                        auto mark = a.mark();
                        auto id = bridge.import_expr(source);
                        auto slot = a.add_root(a.arg(id, left ? 1 : 2));
                        auto nodes = a.num_nodes();
                        arena::node_id result;
                        symbol label;
                        ENSURE(basic.reduce(id, result, label) == BR_FAILED && a.num_nodes() == nodes);
                        ++rejected;
                        a.remove_root(slot);
                        a.rollback(mark);
                        ENSURE(a.num_nodes() == 0 && a.check_invariant());
                    }
                }
            }
            auto distinct_condition = [&](expr* left, expr* right) {
                expr* args[] = {left, right};
                return expr_ref(m.mk_distinct(2, args), m);
            };
            expr_ref context_distinct(distinct_condition(p, q), m);
            expr_ref distinct_reverse(distinct_condition(q, p), m);
            expr_ref distinct_negative(distinct_condition(context_not_p, q), m);
            expr_ref distinct_negative_reverse(distinct_condition(q, context_not_p), m);
            expr_ref distinct_other_negative(distinct_condition(p, context_not_q), m);
            expr_ref distinct_unrelated(distinct_condition(q, r), m);
            expr* distinct_guards[] = {context_distinct, distinct_reverse, distinct_negative,
                                      distinct_negative_reverse, distinct_other_negative};
            expr* distinct_true[] = {context_not_q, context_not_q, q, q, q};
            expr* distinct_false[] = {q, q, context_not_q, context_not_q, context_not_q};
            for (bool left : {true, false})
                for (unsigned i = 0; i < 5; ++i)
                    contextual(distinct_guards[i], left ? distinct_true[i] : distinct_false[i], left, true);
            for (bool complemented : {false, true}) {
                expr_ref literal(p, m);
                if (complemented) literal = context_not_p;
                expr_ref distinct_over_atoms(distinct_condition(literal, context_atoms), m);
                expr_ref distinct_over_depth(distinct_condition(literal, deep), m);
                expr_ref distinct_over_nodes(distinct_condition(literal, else_over_nodes), m);
                for (bool left : {true, false}) {
                    contextual(distinct_over_atoms, nullptr, left, false);
                    contextual(distinct_over_depth, nullptr, left, false);
                    contextual(distinct_over_nodes, nullptr, left, false);
                    contextual(distinct_unrelated, nullptr, left, false);
                    expr_ref source(contextual_source(complemented ? distinct_negative : context_distinct, left), m);
                    expr* inner = to_app(source)->get_arg(left ? 1 : 2);
                    expr_ref observer(m.mk_app(relation_f, inner), m);
                    expr_ref shared(left ? m.mk_ite(p, inner, observer) : m.mk_ite(p, observer, inner), m);
                    check(basic, shared, nullptr);
                    {
                        auto mark = a.mark();
                        auto id = bridge.import_expr(source);
                        auto slot = a.add_root(a.arg(id, left ? 1 : 2));
                        auto nodes = a.num_nodes();
                        arena::node_id result;
                        symbol label;
                        ENSURE(basic.reduce(id, result, label) == BR_FAILED && a.num_nodes() == nodes);
                        ++rejected;
                        a.remove_root(slot);
                        a.rollback(mark);
                        ENSURE(a.num_nodes() == 0 && a.check_invariant());
                    }
                }
            }
            expr_ref and3_context(m.mk_and(p, q, r), m);
            expr_ref and3_middle(m.mk_and(q, p, r), m);
            expr_ref and3_last(m.mk_and(q, r, p), m);
            expr_ref and3_negative(m.mk_and(context_not_p, q, r), m);
            expr_ref and3_negative_last(m.mk_and(q, r, context_not_p), m);
            expr_ref and3_negative_middle(m.mk_and(q, context_not_p, r), m);
            expr_ref and3_rest(m.mk_and(q, r), m);
            expr_ref and3_unrelated(m.mk_and(q, r, not_r), m);
            expr* and3_guards[] = {and3_context, and3_middle, and3_last, and3_negative, and3_negative_last};
            for (bool left : {true, false}) {
                for (unsigned i = 0; i < 5; ++i) {
                    bool negative = i >= 3;
                    bool truth = negative ? !left : left;
                    contextual(and3_guards[i], truth ? and3_rest.get() : nullptr, left, true, negative);
                }
                contextual(and3_negative_middle, left ? nullptr : and3_rest.get(), left, true, true);
            }
            for (bool complemented : {false, true}) {
                expr_ref literal(p, m);
                if (complemented) literal = context_not_p;
                expr_ref and3_over_atoms(m.mk_and(literal, context_atoms, q), m);
                expr_ref and3_over_depth(m.mk_and(literal, deep, q), m);
                expr_ref and3_over_nodes(m.mk_and(literal, else_over_nodes, q), m);
                expr* four_args[] = {literal, q, r, q};
                expr_ref and3_unsupported(m.mk_app(m.get_basic_family_id(), OP_AND, 4, four_args), m);
                for (bool left : {true, false}) {
                    contextual(and3_over_atoms, nullptr, left, false);
                    contextual(and3_over_depth, nullptr, left, false);
                    contextual(and3_over_nodes, nullptr, left, false);
                    contextual(and3_unrelated, nullptr, left, false);
                    contextual(and3_unsupported, nullptr, left, false);
                    expr_ref source(contextual_source(complemented ? and3_negative : and3_context, left), m);
                    expr* inner = to_app(source)->get_arg(left ? 1 : 2);
                    expr_ref observer(m.mk_app(relation_f, inner), m);
                    expr_ref shared(left ? m.mk_ite(p, inner, observer) : m.mk_ite(p, observer, inner), m);
                    check(basic, shared, nullptr);
                    {
                        auto mark = a.mark();
                        auto id = bridge.import_expr(source);
                        auto slot = a.add_root(a.arg(id, left ? 1 : 2));
                        auto nodes = a.num_nodes();
                        arena::node_id result;
                        symbol label;
                        ENSURE(basic.reduce(id, result, label) == BR_FAILED && a.num_nodes() == nodes);
                        ++rejected;
                        a.remove_root(slot);
                        a.rollback(mark);
                        ENSURE(a.num_nodes() == 0 && a.check_invariant());
                    }
                }
            }
            expr_ref or3_context(m.mk_or(p, q, r), m);
            expr_ref or3_middle(m.mk_or(q, p, r), m);
            expr_ref or3_last(m.mk_or(q, r, p), m);
            expr_ref or3_negative(m.mk_or(context_not_p, q, r), m);
            expr_ref or3_negative_last(m.mk_or(q, r, context_not_p), m);
            expr_ref or3_negative_middle(m.mk_or(q, context_not_p, r), m);
            expr_ref or3_rest(m.mk_or(q, r), m);
            expr_ref or3_unrelated(m.mk_or(q, r, not_r), m);
            expr* or3_guards[] = {or3_context, or3_middle, or3_last, or3_negative, or3_negative_last};
            for (bool left : {true, false}) {
                for (unsigned i = 0; i < 5; ++i) {
                    bool negative = i >= 3;
                    bool truth = negative ? !left : left;
                    contextual(or3_guards[i], truth ? nullptr : or3_rest.get(), left, true, negative);
                }
                contextual(or3_negative_middle, left ? or3_rest.get() : nullptr, left, true, true);
            }
            for (bool complemented : {false, true}) {
                expr_ref literal(p, m);
                if (complemented) literal = context_not_p;
                expr_ref or3_over_atoms(m.mk_or(literal, context_atoms, q), m);
                expr_ref or3_over_depth(m.mk_or(literal, deep, q), m);
                expr_ref or3_over_nodes(m.mk_or(literal, else_over_nodes, q), m);
                expr* four_args[] = {literal, q, r, q};
                expr_ref or3_unsupported(m.mk_app(m.get_basic_family_id(), OP_OR, 4, four_args), m);
                for (bool left : {true, false}) {
                    contextual(or3_over_atoms, nullptr, left, false);
                    contextual(or3_over_depth, nullptr, left, false);
                    contextual(or3_over_nodes, nullptr, left, false);
                    contextual(or3_unrelated, nullptr, left, false);
                    contextual(or3_unsupported, nullptr, left, false);
                    expr_ref source(contextual_source(complemented ? or3_negative : or3_context, left), m);
                    expr* inner = to_app(source)->get_arg(left ? 1 : 2);
                    expr_ref observer(m.mk_app(relation_f, inner), m);
                    expr_ref shared(left ? m.mk_ite(p, inner, observer) : m.mk_ite(p, observer, inner), m);
                    check(basic, shared, nullptr);
                    {
                        auto mark = a.mark();
                        auto id = bridge.import_expr(source);
                        auto slot = a.add_root(a.arg(id, left ? 1 : 2));
                        auto nodes = a.num_nodes();
                        arena::node_id result;
                        symbol label;
                        ENSURE(basic.reduce(id, result, label) == BR_FAILED && a.num_nodes() == nodes);
                        ++rejected;
                        a.remove_root(slot);
                        a.rollback(mark);
                        ENSURE(a.num_nodes() == 0 && a.check_invariant());
                    }
                }
            }
            expr_ref ite_context(m.mk_ite(p, q, r), m);
            expr_ref ite_negative(m.mk_ite(context_not_p, q, r), m);
            expr_ref ite_negative_then(m.mk_ite(p, context_not_q, r), m);
            expr_ref ite_negative_else(m.mk_ite(context_not_p, q, not_r), m);
            expr_ref ite_exchanged(m.mk_ite(p, r, q), m);
            expr_ref ite_unrelated(m.mk_ite(q, r, not_r), m);
            expr* ite_guards[] = {ite_context, ite_negative, ite_negative_then, ite_negative_else, ite_exchanged};
            expr* ite_true[] = {q, r, context_not_q, not_r, r};
            expr* ite_false[] = {r, q, r, q, q};
            for (bool left : {true, false})
                for (unsigned i = 0; i < 5; ++i)
                    contextual(ite_guards[i], left ? ite_true[i] : ite_false[i], left, true);
            for (bool complemented : {false, true}) {
                expr_ref literal(complemented ? context_not_p : p, m);
                expr_ref ite_over_atoms(m.mk_ite(literal, context_atoms, q), m);
                expr_ref ite_over_depth(m.mk_ite(literal, deep, q), m);
                expr_ref ite_over_nodes(m.mk_ite(literal, else_over_nodes, q), m);
                for (bool left : {true, false}) {
                    contextual(ite_over_atoms, nullptr, left, false);
                    contextual(ite_over_depth, nullptr, left, false);
                    contextual(ite_over_nodes, nullptr, left, false);
                    contextual(ite_unrelated, nullptr, left, false);
                    expr_ref source(contextual_source(complemented ? ite_negative : ite_context, left), m);
                    expr* inner = to_app(source)->get_arg(left ? 1 : 2);
                    expr_ref observer(m.mk_app(relation_f, inner), m);
                    expr_ref shared(left ? m.mk_ite(p, inner, observer) : m.mk_ite(p, observer, inner), m);
                    check(basic, shared, nullptr);
                    {
                        auto mark = a.mark();
                        auto id = bridge.import_expr(source);
                        auto slot = a.add_root(a.arg(id, left ? 1 : 2));
                        auto nodes = a.num_nodes();
                        arena::node_id result;
                        symbol label;
                        ENSURE(basic.reduce(id, result, label) == BR_FAILED && a.num_nodes() == nodes);
                        ++rejected;
                        a.remove_root(slot);
                        a.rollback(mark);
                        ENSURE(a.num_nodes() == 0 && a.check_invariant());
                    }
                }
            }
            expr_ref negated_ite_context(m.mk_not(ite_context), m);
            expr_ref negated_ite_negative(m.mk_not(ite_negative), m);
            expr_ref negated_ite_negative_then(m.mk_not(ite_negative_then), m);
            expr_ref negated_ite_negative_else(m.mk_not(ite_negative_else), m);
            expr_ref negated_ite_exchanged(m.mk_not(ite_exchanged), m);
            expr* negated_ite_guards[] = {negated_ite_context, negated_ite_negative, negated_ite_negative_then,
                                         negated_ite_negative_else, negated_ite_exchanged};
            expr* negated_ite_true[] = {context_not_q, not_r, q, r, not_r};
            expr* negated_ite_false[] = {not_r, context_not_q, not_r, context_not_q, context_not_q};
            expr_ref negated_ite_compound_guard(m.mk_ite(p, and3_rest, q), m);
            expr_ref negated_ite_compound(m.mk_not(negated_ite_compound_guard), m);
            expr_ref negated_ite_compound_expected(m.mk_not(and3_rest), m);
            expr_ref negated_ite_unmatched_guard(m.mk_ite(context_and, q, r), m);
            expr_ref negated_ite_unmatched(m.mk_not(negated_ite_unmatched_guard), m);
            expr_ref negated_ite_unrelated(m.mk_not(ite_unrelated), m);
            for (bool left : {true, false}) {
                for (unsigned i = 0; i < 5; ++i)
                    contextual(negated_ite_guards[i], left ? negated_ite_true[i] : negated_ite_false[i], left, true);
                contextual(negated_ite_compound, left ? negated_ite_compound_expected.get() : context_not_q.get(),
                           left, true);
            }
            for (bool complemented : {false, true}) {
                expr_ref literal(complemented ? context_not_p : p, m);
                expr_ref negated_ite_atoms_guard(m.mk_ite(literal, context_atoms, q), m);
                expr_ref negated_ite_depth_guard(m.mk_ite(literal, deep, q), m);
                expr_ref negated_ite_nodes_guard(m.mk_ite(literal, else_over_nodes, q), m);
                expr_ref negated_ite_atoms(m.mk_not(negated_ite_atoms_guard), m);
                expr_ref negated_ite_depth(m.mk_not(negated_ite_depth_guard), m);
                expr_ref negated_ite_nodes(m.mk_not(negated_ite_nodes_guard), m);
                for (bool left : {true, false}) {
                    contextual(negated_ite_atoms, nullptr, left, false);
                    contextual(negated_ite_depth, nullptr, left, false);
                    contextual(negated_ite_nodes, nullptr, left, false);
                    contextual(negated_ite_unmatched, nullptr, left, false);
                    contextual(negated_ite_unrelated, nullptr, left, false);
                    expr_ref source(contextual_source(complemented ? negated_ite_negative : negated_ite_context, left), m);
                    expr* inner = to_app(source)->get_arg(left ? 1 : 2);
                    expr_ref observer(m.mk_app(relation_f, inner), m);
                    expr_ref shared(left ? m.mk_ite(p, inner, observer) : m.mk_ite(p, observer, inner), m);
                    check(basic, shared, nullptr);
                    {
                        auto mark = a.mark();
                        auto id = bridge.import_expr(source);
                        auto slot = a.add_root(a.arg(id, left ? 1 : 2));
                        auto nodes = a.num_nodes();
                        arena::node_id result;
                        symbol label;
                        ENSURE(basic.reduce(id, result, label) == BR_FAILED && a.num_nodes() == nodes);
                        ++rejected;
                        a.remove_root(slot);
                        a.rollback(mark);
                        ENSURE(a.num_nodes() == 0 && a.check_invariant());
                    }
                }
            }
            expr_ref negated_and(m.mk_not(context_and), m);
            expr_ref negated_and_reverse(m.mk_not(context_and_reverse), m);
            expr_ref negated_or(m.mk_not(context_or), m);
            expr_ref negated_or_reverse(m.mk_not(context_or_reverse), m);
            expr_ref negated_negative_and(m.mk_not(negative_and), m);
            expr_ref negated_negative_or(m.mk_not(negative_or), m);
            expr_ref negated_negative_and_reverse(m.mk_not(negative_and_reverse), m);
            expr_ref negated_other_guard(m.mk_and(p, context_not_q), m);
            expr_ref negated_other(m.mk_not(negated_other_guard), m);
            expr_ref negated_unrelated(m.mk_not(context_unrelated), m);
            expr_ref negated_unsupported_guard(m.mk_ite(q, r, q), m);
            expr_ref negated_unsupported(m.mk_not(negated_unsupported_guard), m);
            expr* negated_guards[] = {negated_and, negated_and_reverse, negated_or,
                                     negated_or_reverse, negated_negative_and};
            expr* negated_true[] = {context_not_q, context_not_q, nullptr, nullptr, nullptr};
            expr* negated_false[] = {nullptr, nullptr, context_not_q, context_not_q, context_not_q};
            for (bool left : {true, false}) {
                for (unsigned i = 0; i < 5; ++i)
                    contextual(negated_guards[i], left ? negated_true[i] : negated_false[i],
                               left, true, left ? i == 2 || i == 3 : i < 2);
                contextual(negated_negative_or, left ? context_not_q.get() : nullptr, left, true);
                contextual(negated_negative_and_reverse, left ? nullptr : context_not_q.get(), left, true);
                contextual(negated_other, left ? q.get() : nullptr, left, true, !left);
            }
            for (bool complemented : {false, true}) {
                expr_ref literal(complemented ? context_not_p : p, m);
                expr_ref negated_atoms_guard(m.mk_and(literal, context_atoms), m);
                expr_ref negated_depth_guard(m.mk_and(literal, deep), m);
                expr_ref negated_nodes_guard(m.mk_and(literal, else_over_nodes), m);
                expr* negated_nary_args[] = {literal, q, r, q};
                expr_ref negated_nary_guard(m.mk_app(m.get_basic_family_id(), OP_AND, 4, negated_nary_args), m);
                expr_ref negated_over_atoms(m.mk_not(negated_atoms_guard), m);
                expr_ref negated_over_depth(m.mk_not(negated_depth_guard), m);
                expr_ref negated_over_nodes(m.mk_not(negated_nodes_guard), m);
                expr_ref negated_nary(m.mk_not(negated_nary_guard), m);
                for (bool left : {true, false}) {
                    contextual(negated_over_atoms, nullptr, left, false);
                    contextual(negated_over_depth, nullptr, left, false);
                    contextual(negated_over_nodes, nullptr, left, false);
                    contextual(negated_unrelated, nullptr, left, false);
                    contextual(negated_unsupported, nullptr, left, false);
                    contextual(negated_nary, nullptr, left, false);
                    expr_ref source(contextual_source(complemented ? negated_negative_and : negated_and, left), m);
                    expr* inner = to_app(source)->get_arg(left ? 1 : 2);
                    expr_ref observer(m.mk_app(relation_f, inner), m);
                    expr_ref shared(left ? m.mk_ite(p, inner, observer) : m.mk_ite(p, observer, inner), m);
                    check(basic, shared, nullptr);
                    {
                        auto mark = a.mark();
                        auto id = bridge.import_expr(source);
                        auto slot = a.add_root(a.arg(id, left ? 1 : 2));
                        auto nodes = a.num_nodes();
                        arena::node_id result;
                        symbol label;
                        ENSURE(basic.reduce(id, result, label) == BR_FAILED && a.num_nodes() == nodes);
                        ++rejected;
                        a.remove_root(slot);
                        a.rollback(mark);
                        ENSURE(a.num_nodes() == 0 && a.check_invariant());
                    }
                }
            }
            expr_ref negated_and3_context(m.mk_not(and3_context), m);
            expr_ref negated_or3_context(m.mk_not(or3_context), m);
            for (bool disjunction : {false, true}) {
                for (bool complemented : {false, true}) {
                    expr_ref literal(complemented ? context_not_p : p, m);
                    expr_ref remaining(disjunction ? or3_rest : and3_rest, m);
                    expr_ref residual(m.mk_not(remaining), m);
                    for (unsigned position = 0; position < 3; ++position) {
                        expr* args[] = {literal, q, r};
                        if (position > 0) std::swap(args[0], args[1]);
                        if (position > 1) std::swap(args[1], args[2]);
                        expr_ref positive(m.mk_app(m.get_basic_family_id(), disjunction ? OP_OR : OP_AND, 3, args), m);
                        expr_ref guard(m.mk_not(positive), m);
                        for (bool left : {true, false}) {
                            bool truth = complemented ? !left : left;
                            bool dominating = disjunction ? truth : !truth;
                            contextual(guard, dominating ? nullptr : residual.get(), left, true,
                                       dominating && (disjunction ? left : !left));
                        }
                    }
                    expr* args[] = {literal, q, r};
                    expr_ref positive(m.mk_app(m.get_basic_family_id(), disjunction ? OP_OR : OP_AND, 3, args), m);
                    expr_ref guard(m.mk_not(positive), m);
                    expr* atoms_args[] = {literal, context_atoms, q};
                    expr* depth_args[] = {literal, deep, q};
                    expr* nodes_args[] = {literal, else_over_nodes, q};
                    expr* unrelated_args[] = {q, r, q};
                    expr_ref atoms(m.mk_app(m.get_basic_family_id(), disjunction ? OP_OR : OP_AND, 3, atoms_args), m);
                    expr_ref depth(m.mk_app(m.get_basic_family_id(), disjunction ? OP_OR : OP_AND, 3, depth_args), m);
                    expr_ref nodes(m.mk_app(m.get_basic_family_id(), disjunction ? OP_OR : OP_AND, 3, nodes_args), m);
                    expr_ref unrelated(m.mk_app(m.get_basic_family_id(), disjunction ? OP_OR : OP_AND, 3, unrelated_args), m);
                    expr_ref over_atoms(m.mk_not(atoms), m), over_depth(m.mk_not(depth), m);
                    expr_ref over_nodes(m.mk_not(nodes), m), unmatched(m.mk_not(unrelated), m);
                    for (bool left : {true, false}) {
                        contextual(over_atoms, nullptr, left, false);
                        contextual(over_depth, nullptr, left, false);
                        contextual(over_nodes, nullptr, left, false);
                        contextual(unmatched, nullptr, left, false);
                        expr_ref source(contextual_source(guard, left), m);
                        expr* inner = to_app(source)->get_arg(left ? 1 : 2);
                        expr_ref observer(m.mk_app(relation_f, inner), m);
                        expr_ref shared(left ? m.mk_ite(p, inner, observer) : m.mk_ite(p, observer, inner), m);
                        check(basic, shared, nullptr);
                        {
                            auto mark = a.mark();
                            auto id = bridge.import_expr(source);
                            auto slot = a.add_root(a.arg(id, left ? 1 : 2));
                            auto nodes = a.num_nodes();
                            arena::node_id result;
                            symbol label;
                            ENSURE(basic.reduce(id, result, label) == BR_FAILED && a.num_nodes() == nodes);
                            ++rejected;
                            a.remove_root(slot);
                            a.rollback(mark);
                            ENSURE(a.num_nodes() == 0 && a.check_invariant());
                        }
                    }
                }
            }
            expr_ref negated_xor(m.mk_not(pq_xor), m);
            expr_ref negated_xor_reverse(m.mk_not(xor_reverse), m);
            expr_ref negated_equal(m.mk_not(context_equal), m);
            expr_ref negated_equal_reverse_guard(m.mk_eq(q, p), m);
            expr_ref negated_equal_reverse(m.mk_not(negated_equal_reverse_guard), m);
            expr_ref negated_implies(m.mk_not(context_implies), m);
            expr* negated_relation_guards[] = {negated_xor, negated_xor_reverse, negated_equal,
                                              negated_equal_reverse, negated_implies};
            expr* negated_relation_true[] = {q, q, context_not_q, context_not_q, context_not_q};
            expr* negated_relation_false[] = {context_not_q, context_not_q, q, q, nullptr};
            expr_ref negated_xor_negative(m.mk_not(xor_negative), m);
            expr_ref negated_equal_negative(m.mk_not(negative_equal), m);
            expr_ref negated_equal_other_guard(m.mk_eq(p, context_not_q), m);
            expr_ref negated_equal_other(m.mk_not(negated_equal_other_guard), m);
            expr_ref negated_implies_reverse(m.mk_not(implies_reverse), m);
            expr_ref negated_implies_negative(m.mk_not(implies_negative), m);
            expr_ref negated_implies_negative_consequent(m.mk_not(implies_negative_reverse), m);
            expr_ref negated_distinct(m.mk_not(context_distinct), m);
            expr_ref negated_relation_unrelated(m.mk_not(xor_unrelated), m);
            for (bool left : {true, false}) {
                for (unsigned i = 0; i < 5; ++i)
                    contextual(negated_relation_guards[i],
                               left ? negated_relation_true[i] : negated_relation_false[i], left, true);
                contextual(negated_xor_negative, left ? context_not_q.get() : q.get(), left, true);
                contextual(negated_equal_negative, left ? q.get() : context_not_q.get(), left, true);
                contextual(negated_equal_other, left ? q.get() : context_not_q.get(), left, true);
                contextual(negated_implies_reverse, left ? nullptr : q.get(), left, true, left);
                contextual(negated_implies_negative, left ? nullptr : context_not_q.get(), left, true, left);
                contextual(negated_implies_negative_consequent, left ? q.get() : nullptr, left, true);
                contextual(negated_distinct, left ? q.get() : context_not_q.get(), left, true);
            }
            for (bool complemented : {false, true}) {
                expr_ref literal(complemented ? context_not_p : p, m);
                expr_ref negated_relation_atoms_guard(m.mk_eq(literal, context_atoms), m);
                expr_ref negated_relation_depth_guard(m.mk_xor(literal, deep), m);
                expr_ref negated_relation_nodes_guard(m.mk_implies(literal, else_over_nodes), m);
                expr_ref negated_relation_atoms(m.mk_not(negated_relation_atoms_guard), m);
                expr_ref negated_relation_depth(m.mk_not(negated_relation_depth_guard), m);
                expr_ref negated_relation_nodes(m.mk_not(negated_relation_nodes_guard), m);
                for (bool left : {true, false}) {
                    contextual(negated_relation_atoms, nullptr, left, false);
                    contextual(negated_relation_depth, nullptr, left, false);
                    contextual(negated_relation_nodes, nullptr, left, false);
                    contextual(negated_relation_unrelated, nullptr, left, false);
                    expr_ref source(contextual_source(complemented ? negated_xor_negative : negated_xor, left), m);
                    expr* inner = to_app(source)->get_arg(left ? 1 : 2);
                    expr_ref observer(m.mk_app(relation_f, inner), m);
                    expr_ref shared(left ? m.mk_ite(p, inner, observer) : m.mk_ite(p, observer, inner), m);
                    check(basic, shared, nullptr);
                    {
                        auto mark = a.mark();
                        auto id = bridge.import_expr(source);
                        auto slot = a.add_root(a.arg(id, left ? 1 : 2));
                        auto nodes = a.num_nodes();
                        arena::node_id result;
                        symbol label;
                        ENSURE(basic.reduce(id, result, label) == BR_FAILED && a.num_nodes() == nodes);
                        ++rejected;
                        a.remove_root(slot);
                        a.rollback(mark);
                        ENSURE(a.num_nodes() == 0 && a.check_invariant());
                    }
                }
            }
            expr_ref ite_arm_then(m.mk_ite(q, p, r), m);
            expr_ref ite_arm_negative_then(m.mk_ite(q, context_not_p, r), m);
            expr_ref ite_arm_else(m.mk_ite(q, r, p), m);
            expr_ref ite_arm_negative_else(m.mk_ite(q, r, context_not_p), m);
            expr_ref ite_arm_negative_other(m.mk_ite(q, p, not_r), m);
            expr_ref ite_arm_and_not_q(m.mk_and(context_not_q, r), m);
            expr_ref ite_arm_or_not_q(m.mk_or(context_not_q, r), m);
            expr_ref ite_arm_or_not_r(m.mk_or(q, not_r), m);
            expr_ref ite_arm_and_not_q_not_r(m.mk_and(context_not_q, not_r), m);
            expr_ref ite_arm_both(m.mk_ite(q, p, context_not_p), m);
            expr_ref ite_arm_same(m.mk_ite(q, p, p), m);
            expr* ite_arm_guards[] = {ite_arm_then, ite_arm_negative_then, ite_arm_else,
                                     ite_arm_negative_else, ite_arm_negative_other};
            expr* ite_arm_true[] = {or3_rest, ite_arm_and_not_q, ite_arm_or_not_q,
                                   and3_rest, ite_arm_or_not_r};
            expr* ite_arm_false[] = {ite_arm_and_not_q, or3_rest, and3_rest,
                                    ite_arm_or_not_q, ite_arm_and_not_q_not_r};
            for (bool left : {true, false})
                for (unsigned i = 0; i < 5; ++i)
                    contextual(ite_arm_guards[i], left ? ite_arm_true[i] : ite_arm_false[i], left, true);
            for (bool complemented : {false, true}) {
                expr_ref literal(complemented ? context_not_p : p, m);
                expr_ref ite_arm_over_atoms(m.mk_ite(q, literal, context_atoms), m);
                expr_ref ite_arm_over_depth(m.mk_ite(q, literal, deep), m);
                expr_ref ite_arm_over_nodes(m.mk_ite(q, literal, else_over_nodes), m);
                for (bool left : {true, false}) {
                    contextual(ite_arm_over_atoms, nullptr, left, false);
                    contextual(ite_arm_over_depth, nullptr, left, false);
                    contextual(ite_arm_over_nodes, nullptr, left, false);
                    contextual(ite_unrelated, nullptr, left, false);
                    expr_ref source(contextual_source(complemented ? ite_arm_negative_then : ite_arm_then, left), m);
                    expr* inner = to_app(source)->get_arg(left ? 1 : 2);
                    expr_ref observer(m.mk_app(relation_f, inner), m);
                    expr_ref shared(left ? m.mk_ite(p, inner, observer) : m.mk_ite(p, observer, inner), m);
                    check(basic, shared, nullptr);
                    {
                        auto mark = a.mark();
                        auto id = bridge.import_expr(source);
                        auto slot = a.add_root(a.arg(id, left ? 1 : 2));
                        auto nodes = a.num_nodes();
                        arena::node_id result;
                        symbol label;
                        ENSURE(basic.reduce(id, result, label) == BR_FAILED && a.num_nodes() == nodes);
                        ++rejected;
                        a.remove_root(slot);
                        a.rollback(mark);
                        ENSURE(a.num_nodes() == 0 && a.check_invariant());
                    }
                }
            }
            expr_ref negated_ite_arm_then(m.mk_not(ite_arm_then), m);
            expr_ref negated_ite_arm_negative_else(m.mk_not(ite_arm_negative_else), m);
            expr_ref ite_arm_negative_selector(m.mk_ite(context_not_q, p, r), m);
            expr_ref negated_ite_arm_negative_selector(m.mk_not(ite_arm_negative_selector), m);
            expr_ref negated_ite_arm_same(m.mk_not(ite_arm_same), m);
            for (bool left : {true, false}) {
                for (unsigned i = 0; i < 5; ++i) {
                    expr_ref guard(m.mk_not(ite_arm_guards[i]), m);
                    expr_ref expected(m.mk_not(left ? ite_arm_true[i] : ite_arm_false[i]), m);
                    contextual(guard, expected, left, true);
                }
                expr_ref expected(m.mk_not(left ? ite_arm_or_not_q : and3_rest), m);
                contextual(negated_ite_arm_negative_selector, expected, left, true);
            }
            for (bool complemented : {false, true}) {
                expr_ref literal(complemented ? context_not_p : p, m);
                expr_ref atoms(m.mk_ite(q, literal, context_atoms), m);
                expr_ref depth(m.mk_ite(q, literal, deep), m);
                expr_ref nodes(m.mk_ite(q, literal, else_over_nodes), m);
                expr_ref over_atoms(m.mk_not(atoms), m), over_depth(m.mk_not(depth), m);
                expr_ref over_nodes(m.mk_not(nodes), m);
                expr_ref positive(m.mk_ite(q, literal, r), m);
                expr_ref guard(m.mk_not(positive), m);
                for (bool left : {true, false}) {
                    contextual(over_atoms, nullptr, left, false);
                    contextual(over_depth, nullptr, left, false);
                    contextual(over_nodes, nullptr, left, false);
                    contextual(negated_ite_unrelated, nullptr, left, false);
                    expr_ref source(contextual_source(guard, left), m);
                    expr* inner = to_app(source)->get_arg(left ? 1 : 2);
                    expr_ref observer(m.mk_app(relation_f, inner), m);
                    expr_ref shared(left ? m.mk_ite(p, inner, observer) : m.mk_ite(p, observer, inner), m);
                    check(basic, shared, nullptr);
                    {
                        auto mark = a.mark();
                        auto id = bridge.import_expr(source);
                        auto slot = a.add_root(a.arg(id, left ? 1 : 2));
                        auto nodes = a.num_nodes();
                        arena::node_id result;
                        symbol label;
                        ENSURE(basic.reduce(id, result, label) == BR_FAILED && a.num_nodes() == nodes);
                        ++rejected;
                        a.remove_root(slot);
                        a.rollback(mark);
                        ENSURE(a.num_nodes() == 0 && a.check_invariant());
                    }
                }
            }
            expr_ref opposite_reversed(m.mk_ite(q, context_not_p, p), m);
            expr_ref opposite_negative_selector(m.mk_ite(context_not_q, p, context_not_p), m);
            expr_ref opposite_negative_reversed(m.mk_ite(context_not_q, context_not_p, p), m);
            expr_ref opposite_compound(m.mk_ite(context_unrelated, p, context_not_p), m);
            expr_ref opposite_not_compound(m.mk_not(context_unrelated), m);
            expr_ref negated_opposite(m.mk_not(ite_arm_both), m);
            expr* opposite_guards[] = {ite_arm_both, opposite_reversed, opposite_negative_selector,
                                      opposite_negative_reversed, opposite_compound};
            expr* opposite_true[] = {context_not_q, q, q, context_not_q, opposite_not_compound};
            expr* opposite_false[] = {q, context_not_q, context_not_q, q, context_unrelated};
            for (bool negated : {false, true})
                for (bool left : {true, false})
                    for (unsigned i = 0; i < 5; ++i) {
                        expr_ref guard(opposite_guards[i], m);
                        if (negated) guard = m.mk_not(guard);
                        contextual(guard, left == negated ? opposite_true[i] : opposite_false[i], left, true);
                    }
            expr_ref duplicate_negative(m.mk_ite(q, context_not_p, context_not_p), m);
            expr_ref negated_duplicate_negative(m.mk_not(duplicate_negative), m);
            expr_ref duplicate_compound(m.mk_ite(context_unrelated, p, p), m);
            expr* duplicate_guards[] = {ite_arm_same, duplicate_negative, negated_ite_arm_same,
                                       negated_duplicate_negative, duplicate_compound};
            bool duplicate_middle[] = {false, true, true, false, false};
            for (bool left : {true, false})
                for (unsigned i = 0; i < 5; ++i)
                    contextual(duplicate_guards[i], nullptr, left, true, duplicate_middle[i]);
            for (bool complemented : {false, true})
                for (bool duplicated : {false, true}) {
                    expr_ref literal(complemented ? context_not_p : p, m);
                    expr_ref opposite(complemented ? p : context_not_p, m);
                    expr_ref other(duplicated ? literal : opposite, m);
                    expr_ref atoms(m.mk_ite(context_atoms, literal, other), m);
                    expr_ref depth(m.mk_ite(deep, literal, other), m);
                    expr_ref nodes(m.mk_ite(else_over_nodes, literal, other), m);
                    expr_ref over_atoms(m.mk_not(atoms), m), over_depth(m.mk_not(depth), m);
                    expr_ref over_nodes(m.mk_not(nodes), m);
                    expr_ref positive(m.mk_ite(q, literal, other), m);
                    expr_ref guard(m.mk_not(positive), m);
                    for (bool negated : {false, true})
                        for (bool left : {true, false}) {
                            contextual(negated ? over_atoms : atoms, nullptr, left, false);
                            contextual(negated ? over_depth : depth, nullptr, left, false);
                            contextual(negated ? over_nodes : nodes, nullptr, left, false);
                            contextual(negated ? negated_ite_unrelated : ite_unrelated, nullptr, left, false);
                            expr_ref source(contextual_source(negated ? guard : positive, left), m);
                            expr* inner = to_app(source)->get_arg(left ? 1 : 2);
                            expr_ref observer(m.mk_app(relation_f, inner), m);
                            expr_ref shared(left ? m.mk_ite(p, inner, observer) : m.mk_ite(p, observer, inner), m);
                            check(basic, shared, nullptr);
                            {
                                auto mark = a.mark();
                                auto id = bridge.import_expr(source);
                                auto slot = a.add_root(a.arg(id, left ? 1 : 2));
                                auto nodes = a.num_nodes();
                                arena::node_id result;
                                symbol label;
                                ENSURE(basic.reduce(id, result, label) == BR_FAILED && a.num_nodes() == nodes);
                                ++rejected;
                                a.remove_root(slot);
                                a.rollback(mark);
                                ENSURE(a.num_nodes() == 0 && a.check_invariant());
                            }
                        }
                }
            for (unsigned i = 0; i < 3; ++i) {
                boolean_params.reset();
                boolean_params.append(else_params);
                boolean_params.set_bool(i == 0 ? "ite_extra_rules" : i == 1 ? "elim_ite" : "elim_and",
                                        i == 2);
                basic.updt_params(boolean_params);
                contextual(context_and, q, true, false);
                contextual(context_and, nullptr, false, false);
                contextual(negative_and, nullptr, true, false, true);
                contextual(negative_and, q, false, false, true);
                contextual(pq_xor, context_not_q, true, false);
                contextual(pq_xor, q, false, false);
                contextual(xor_negative, q, true, false);
                contextual(xor_negative, context_not_q, false, false);
                contextual(context_implies, q, true, false);
                contextual(context_implies, nullptr, false, false, true);
                contextual(implies_negative, nullptr, true, false);
                contextual(implies_negative, q, false, false);
                contextual(context_distinct, context_not_q, true, false);
                contextual(context_distinct, q, false, false);
                contextual(distinct_negative, q, true, false);
                contextual(distinct_negative, context_not_q, false, false);
                contextual(ite_context, q, true, false);
                contextual(ite_context, r, false, false);
                contextual(ite_negative, r, true, false);
                contextual(ite_negative, q, false, false);
                contextual(and3_context, and3_rest, true, false);
                contextual(and3_context, nullptr, false, false);
                contextual(and3_negative, nullptr, true, false, true);
                contextual(and3_negative, and3_rest, false, false);
                contextual(or3_context, nullptr, true, false);
                contextual(or3_context, or3_rest, false, false);
                contextual(or3_negative, or3_rest, true, false);
                contextual(or3_negative, nullptr, false, false, true);
                contextual(ite_arm_then, or3_rest, true, false);
                contextual(ite_arm_then, ite_arm_and_not_q, false, false);
                contextual(ite_arm_negative_else, and3_rest, true, false);
                contextual(ite_arm_negative_else, ite_arm_or_not_q, false, false);
                contextual(negated_and, context_not_q, true, false);
                contextual(negated_and, nullptr, false, false);
                contextual(negated_or, nullptr, true, false);
                contextual(negated_or, context_not_q, false, false);
                contextual(negated_xor, q, true, false);
                contextual(negated_xor, context_not_q, false, false);
                contextual(negated_equal, context_not_q, true, false);
                contextual(negated_equal, q, false, false);
                contextual(negated_implies, context_not_q, true, false);
                contextual(negated_implies, nullptr, false, false);
                contextual(negated_ite_context, context_not_q, true, false);
                contextual(negated_ite_context, not_r, false, false);
                contextual(negated_ite_negative_else, r, true, false);
                contextual(negated_ite_negative_else, context_not_q, false, false);
                contextual(negated_and3_context, nullptr, true, false);
                contextual(negated_and3_context, nullptr, false, false);
                contextual(negated_or3_context, nullptr, true, false);
                contextual(negated_or3_context, nullptr, false, false);
                contextual(negated_ite_arm_then, nullptr, true, false);
                contextual(negated_ite_arm_then, nullptr, false, false);
                contextual(negated_ite_arm_negative_else, nullptr, true, false);
                contextual(negated_ite_arm_negative_else, nullptr, false, false);
                contextual(negated_opposite, nullptr, true, false);
                contextual(negated_opposite, nullptr, false, false);
                contextual(ite_arm_both, nullptr, true, false);
                contextual(ite_arm_both, nullptr, false, false);
                contextual(ite_arm_same, nullptr, true, false);
                contextual(ite_arm_same, nullptr, false, false);
                contextual(negated_ite_arm_same, nullptr, true, false);
                contextual(negated_ite_arm_same, nullptr, false, false);
            }
            boolean_params.reset();
            boolean_params.append(else_params);
            basic.updt_params(boolean_params);
            auto sibling_source = [&](expr* condition, bool common_then, unsigned orientation = 0, bool crossed = false) {
                expr_ref left_condition(orientation == 2 ? m.mk_not(condition) : condition, m);
                expr_ref left(m.mk_ite(left_condition, a_value, common_then ? b_value : c_value), m);
                expr_ref right_condition(orientation == 1 ? m.mk_not(condition) : condition, m);
                expr* yes = common_then ? a_value.get() : b_value.get();
                expr* no = c_value.get();
                if (crossed) std::swap(yes, no);
                if (orientation != 0) std::swap(yes, no);
                expr_ref right(m.mk_ite(right_condition, yes, no), m);
                return expr_ref(m.mk_ite(p, left, right), m);
            };
            auto siblings = [&](expr* condition, bool common_then, bool accepted, unsigned orientation = 0, bool crossed = false) {
                expr_ref source(sibling_source(condition, common_then, orientation, crossed), m);
                expr_ref other(m.mk_ite(p, common_then ? b_value : a_value,
                                         common_then ? c_value : b_value), m);
                expr_ref guard(orientation == 2 ? m.mk_not(condition) : condition, m);
                if (crossed) guard = m.mk_eq(p, guard);
                expr_ref expected(common_then ? m.mk_ite(guard, a_value, other) :
                                                m.mk_ite(guard, other, c_value), m);
                if (accepted) boolean_check(source, expected, true);
                else check(basic, source, nullptr);
            };
            expr* sibling_conditions[] = {q, r, not_q, not_r, qr_equal, qr};
            for (bool crossed : {false, true}) {
                boolean_params.reset();
                boolean_params.append(else_params);
                basic.updt_params(boolean_params);
                for (unsigned orientation : {0u, 1u, 2u}) {
                    for (bool common_then : {true, false}) {
                        for (expr* condition : sibling_conditions) {
                            bool accepted = !crossed || (condition != qr_equal.get() &&
                                (orientation == 0 || condition != qr.get()));
                            siblings(condition, common_then, accepted, orientation, crossed);
                        }
                        siblings(else_over_atoms, common_then, false, orientation, crossed);
                        siblings(deep, common_then, false, orientation, crossed);
                        siblings(else_over_nodes, common_then, false, orientation, crossed);
                        expr_ref source(sibling_source(q, common_then, orientation, crossed), m);
                        expr* left = to_app(source)->get_arg(1);
                        expr* right = to_app(source)->get_arg(2);
                        expr_ref unmatched(m.mk_ite(r, common_then ? a_value : b_value, c_value), m);
                        expr_ref unmatched_source(m.mk_ite(p, left, unmatched), m);
                        expr_ref unmatched_guard(m.mk_ite(p, to_app(left)->get_arg(0), r), m);
                        expr_ref unmatched_other(m.mk_ite(p, common_then ? b_value : a_value,
                                                             common_then ? c_value : b_value), m);
                        expr_ref unmatched_expected(common_then ? m.mk_ite(unmatched_guard, a_value, unmatched_other) :
                                                                 m.mk_ite(unmatched_guard, unmatched_other, c_value), m);
                        boolean_check(unmatched_source, unmatched_expected, true);
                        expr_ref no_common(m.mk_ite(orientation == 1 ? not_q : q,
                                                   common_then ? c_value : b_value, relation_z), m);
                        expr_ref no_common_source(m.mk_ite(p, left, no_common), m);
                        check(basic, no_common_source, nullptr);
                        for (unsigned side : {1u, 2u}) {
                            expr* inner = side == 1 ? left : right;
                            expr_ref observed(m.mk_eq(inner, relation_z), m);
                            expr_ref shared_guard(m.mk_and(p, observed), m);
                            expr_ref shared(m.mk_ite(shared_guard, left, right), m);
                            check(basic, shared, nullptr);
                            auto mark = a.mark();
                            auto id = bridge.import_expr(source);
                            auto slot = a.add_root(a.arg(id, side));
                            auto nodes = a.num_nodes();
                            arena::node_id result;
                            symbol label;
                            ENSURE(basic.reduce(id, result, label) == BR_FAILED && a.num_nodes() == nodes);
                            ++rejected;
                            a.remove_root(slot);
                            a.rollback(mark);
                            ENSURE(a.num_nodes() == 0 && a.check_invariant());
                        }
                    }
                }
                for (unsigned i = 0; i < 3; ++i) {
                    boolean_params.reset();
                    boolean_params.append(else_params);
                    boolean_params.set_bool(i == 0 ? "ite_extra_rules" : i == 1 ? "elim_ite" : "elim_and",
                                            i == 2);
                    basic.updt_params(boolean_params);
                    for (unsigned orientation : {0u, 1u, 2u}) {
                        siblings(q, true, false, orientation, crossed);
                        siblings(q, false, false, orientation, crossed);
                    }
                }
            }
            boolean_params.reset();
            boolean_params.append(else_params);
            basic.updt_params(boolean_params);
            auto independent_source = [&](expr* left_guard, expr* right_guard, bool common_then, bool crossed = false) {
                expr_ref left(m.mk_ite(left_guard, a_value, common_then ? b_value : c_value), m);
                expr* yes = common_then ? a_value.get() : b_value.get();
                expr* no = c_value.get();
                if (crossed) std::swap(yes, no);
                expr_ref right(m.mk_ite(right_guard, yes, no), m);
                return expr_ref(m.mk_ite(p, left, right), m);
            };
            auto independent = [&](expr* left_guard, expr* right_guard, bool common_then, bool accepted, bool crossed = false) {
                expr_ref source(independent_source(left_guard, right_guard, common_then, crossed), m);
                expr_ref right(right_guard, m);
                if (crossed) right = m.is_not(right_guard) ? to_app(right_guard)->get_arg(0) : m.mk_not(right_guard);
                expr_ref guard(m.mk_ite(p, left_guard, right), m);
                expr_ref other(m.mk_ite(p, common_then ? b_value : a_value,
                                         common_then ? c_value : b_value), m);
                expr_ref expected(common_then ? m.mk_ite(guard, a_value, other) :
                                                m.mk_ite(guard, other, c_value), m);
                if (accepted) boolean_check(source, expected, true);
                else check(basic, source, nullptr);
            };
            expr* independent_guards[][2] = {{q, r}, {q, not_r}, {not_q, r}, {not_q, not_r}, {r, q}};
            expr_ref fourth_guard(m.mk_and(r, fourth), m);
            for (bool crossed : {false, true}) {
                for (bool common_then : {true, false}) {
                    for (auto const& guards : independent_guards)
                        independent(guards[0], guards[1], common_then, true, crossed);
                    independent(q, fourth_guard, common_then, false, crossed);
                    independent(q, deep, common_then, false, crossed);
                    independent(q, else_over_nodes, common_then, false, crossed);
                    expr_ref source(independent_source(q, r, common_then, crossed), m);
                    expr* left = to_app(source)->get_arg(1);
                    expr* right = to_app(source)->get_arg(2);
                    for (unsigned side : {1u, 2u}) {
                        expr* inner = side == 1 ? left : right;
                        expr_ref observed(m.mk_eq(inner, relation_z), m);
                        expr_ref shared_guard(m.mk_and(p, observed), m);
                        expr_ref shared(m.mk_ite(shared_guard, left, right), m);
                        check(basic, shared, nullptr);
                        auto mark = a.mark();
                        auto id = bridge.import_expr(source);
                        auto slot = a.add_root(a.arg(id, side));
                        auto nodes = a.num_nodes();
                        arena::node_id result;
                        symbol label;
                        ENSURE(basic.reduce(id, result, label) == BR_FAILED && a.num_nodes() == nodes);
                        ++rejected;
                        a.remove_root(slot);
                        a.rollback(mark);
                        ENSURE(a.num_nodes() == 0 && a.check_invariant());
                    }
                }
            }
            for (unsigned i = 0; i < 3; ++i) {
                boolean_params.reset();
                boolean_params.append(else_params);
                boolean_params.set_bool(i == 0 ? "ite_extra_rules" : i == 1 ? "elim_ite" : "elim_and",
                                        i == 2);
                basic.updt_params(boolean_params);
                independent(q, r, true, false);
                independent(q, r, false, false);
                independent(q, r, true, false, true);
                independent(q, r, false, false, true);
            }
            boolean_params.reset();
            boolean_params.append(saved_params);
            basic.updt_params(params);
        }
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
            fpa_util floats(m);
            sort_ref half(floats.mk_float_sort(5, 11), m), single(floats.mk_float_sort(8, 24), m);
            sort_ref double_precision(floats.mk_float_sort(11, 53), m), rounding(floats.mk_rm_sort(), m);
            ff_util fields(m);
            sort_ref field_two(fields.mk_sort(rational(2)), m), field_seventeen(fields.mk_sort(rational(17)), m);
            sort_ref field_large(fields.mk_sort(rational(257)), m);
            datalog::dl_decl_util domains(m);
            sort_ref domain_one(domains.mk_sort(symbol("basic_domain_one"), 1), m);
            sort_ref domain_two(domains.mk_sort(symbol("basic_domain_two"), 2), m);
            sort_ref domain_seventeen(domains.mk_sort(symbol("basic_domain_seventeen"), 17), m);
            sort_ref domain_large(domains.mk_sort(symbol("basic_domain_large"), 257), m);
            sort_ref rules(domains.mk_rule_sort(), m);
            parameter relation_columns[] = {parameter(m.mk_bool_sort()), parameter(m.mk_bool_sort())};
            sort_ref relation_zero(m.mk_sort(domains.get_family_id(), datalog::DL_RELATION_SORT, 0, nullptr), m);
            sort_ref relation_one(m.mk_sort(domains.get_family_id(), datalog::DL_RELATION_SORT, 1, relation_columns), m);
            sort_ref relation_two(m.mk_sort(domains.get_family_id(), datalog::DL_RELATION_SORT, 2, relation_columns), m);
            for (sort* carrier : {int_sets.get(), bool_sets.get(), nested_sets.get(),
                                  half.get(), single.get(), double_precision.get(), rounding.get(),
                                  field_two.get(), field_seventeen.get(), field_large.get(),
                                  domain_one.get(), domain_two.get(), domain_seventeen.get(), domain_large.get(),
                                  rules.get(), relation_zero.get(), relation_one.get(), relation_two.get()}) {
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
            expr_ref clause0(m.mk_or(p, q), m), clause1(m.mk_or(not_p, q), m);
            expr_ref clause2(m.mk_or(p, not_q), m);
            expr* clauses[] = {clause1, clause2, clause0};
            expr_ref expanded_equality(m.mk_and(clauses), m);
            boolean_check(m.mk_eq(one_two, one_three), expanded_equality);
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
            bool xy_ordered = to_app(x)->get_decl()->get_id() < to_app(y)->get_decl()->get_id();
            boolean_check(xy_ordered ? yx : xy, xy_ordered ? xy : yx, true);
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
        seq_util seq(m);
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
            expr_ref ordered_xor(binary_re(OP_RE_XOR, r, united), m);
            check(sequences, binary_re(OP_RE_XOR, united, r), ordered_xor);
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

        // The normal driver must retain rule-labelled, locally reconstructible proofs.
        arena::arena_rewriter rewriter(a, params);
        expr_ref source(m.mk_implies(p, p), m), result(m);
        proof_ref proof(m);
        rewriter(source, result, proof);
        ENSURE(result == t && a.num_nodes() == 0);
        if (proofs) {
            ENSURE(m.get_fact(proof) == m.mk_eq(source, t));
            ENSURE(m.get_rewrite_rule(proof) == to_app(source)->get_decl()->get_name());
        }
    }
    std::cout << "certified Basic/Arithmetic applications: " << applications - bv_applications - seq_applications
              << ", native-fallback controls: " << rejected - bv_fallbacks - seq_fallbacks << "\n";
    std::cout << "arithmetic certified applications: " << arithmetic_applications
              << ", native-fallback controls: " << arithmetic_fallbacks << "\n";
    std::cout << "BV certified applications: " << bv_applications
              << ", native-fallback controls: " << bv_fallbacks << "\n";
    std::cout << "Seq/regex certified applications: " << seq_applications
              << ", native-fallback controls: " << seq_fallbacks << "\n";
}
