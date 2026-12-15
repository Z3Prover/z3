/*++
Copyright (c) 2026 Microsoft Corporation

--*/
#include "ast/arena/arena_rewriter.h"
#include "ast/arena/certified_finite_set_rewriter.h"
#include "ast/arena/rewrite_arena_bridge.h"
#include "ast/arith_decl_plugin.h"
#include "ast/finite_set_decl_plugin.h"
#include "ast/array_decl_plugin.h"
#include "ast/datatype_decl_plugin.h"
#include "ast/expr_substitution.h"
#include "ast/proofs/proof_checker.h"
#include "ast/ast_pp.h"
#include "ast/reg_decl_plugins.h"
#include <iostream>
#include <utility>

void tst_arena_certified_finite_set() {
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
                symbol rule;
                auto status = m.is_eq(before) ?
                    producer.reduce_eq(a.arg(id, 0), a.arg(id, 1), result, rule) :
                    producer.reduce(id, result, rule);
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
            {
                expr_ref guard_equality(m.mk_eq(guard, falsity), m);
                proof_ref assumed(proofs ? m.mk_hypothesis(guard_equality) : nullptr, m);
                expr_dependency_ref dependency(m.mk_leaf(guard), m);
                expr_substitution substitution(m, true, proofs);
                substitution.insert(guard, falsity, assumed, dependency);
                public_rewriter.set_substitution(&substitution);
                source = m.mk_eq(constant_filter, s);
                expr_ref normalized(m);
                proof_ref proof(m);
                public_rewriter(source, normalized, proof);
                ENSURE(normalized == absent);
                ENSURE(public_rewriter.get_used_dependencies() == dependency);
                if (proofs) {
                    ENSURE(m.get_fact(proof) == m.mk_eq(source, normalized));
                    proof_checker checker(m);
                    expr_ref_vector conditions(m);
                    ENSURE(checker.check(proof, conditions));
                }
                public_rewriter.set_substitution(nullptr);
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
    std::cout << "Certified finite-set applications: " << applications
              << "; public applications: " << public_applications
              << "; unsupported fallbacks: " << fallbacks << "\n";
}
