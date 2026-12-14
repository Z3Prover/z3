/*++
Copyright (c) 2026 Microsoft Corporation

--*/
#include "ast/arena/arena_rewriter.h"
#include "ast/arena/certified_finite_set_rewriter.h"
#include "ast/arena/rewrite_arena_bridge.h"
#include "ast/arith_decl_plugin.h"
#include "ast/finite_set_decl_plugin.h"
#include "ast/proofs/proof_checker.h"
#include "ast/ast_pp.h"
#include "ast/reg_decl_plugins.h"
#include <iostream>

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
                auto status = producer.reduce(id, result, rule);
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
        }
    }
    ENSURE(applications >= 140 && applications == public_applications && fallbacks >= 36);
    std::cout << "Certified finite-set applications: " << applications
              << "; public applications: " << public_applications
              << "; unsupported fallbacks: " << fallbacks << "\n";
}
