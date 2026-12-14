/*++
Copyright (c) 2026 Microsoft Corporation

--*/
#include "ast/arena/arena_rewriter.h"
#include "ast/arena/certified_array_rewriter.h"
#include "ast/arena/rewrite_arena_bridge.h"
#include "ast/arith_decl_plugin.h"
#include "ast/proofs/proof_checker.h"
#include "ast/reg_decl_plugins.h"
#include "ast/ast_pp.h"
#include <iostream>

void tst_arena_certified_array() {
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
                symbol rule;
                arena::certified_array_rewriter configured(builder, options ? *options : params);
                auto& active = options ? configured : producer;
                br_status status = m.is_eq(before) ?
                    active.reduce_eq(a.arg(root, 0), a.arg(root, 1), result, rule) :
                    active.reduce(root, result, rule);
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
            expr* unsupported_args[] = {multi_base, x, index, y};
            expr_ref unsupported(arrays.mk_store(4, unsupported_args), m);
            check(arrays.mk_select(unsupported, x, index), nullptr);
            sort_ref opaque_domain(arrays.mk_array_sort(opaque, opaque), m);
            expr_ref opaque_base(m.mk_const(symbol("array_opaque_index"), opaque_domain), m);
            expr_ref opaque_store(store(opaque_base, x, y), m);
            check(arrays.mk_select(opaque_store, x), nullptr);
        }
    }
    ENSURE(applications >= 80 && fallbacks >= 36);
    std::cout << "Certified array applications/public checks: " << applications
              << "; unsupported fallbacks: " << fallbacks << "\n";
}
