/*++
Copyright (c) 2026 Microsoft Corporation

--*/
#include "util/gparams.h"
#include "ast/arena/arena_rewriter.h"
#include "ast/arena/certified_array_rewriter.h"
#include "ast/arena/rewrite_arena_bridge.h"
#include "ast/arith_decl_plugin.h"
#include "ast/proofs/proof_checker.h"
#include "ast/reg_decl_plugins.h"
#include "ast/ast_pp.h"
#include <iostream>

void tst_arena_certified_array() {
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
    std::cout << "Certified array applications/public checks: " << applications
              << "; unsupported fallbacks: " << fallbacks << "\n";
}
