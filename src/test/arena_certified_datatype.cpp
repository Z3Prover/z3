/*++
Copyright (c) 2026 Microsoft Corporation

--*/
#include "ast/arena/arena_rewriter.h"
#include "ast/arena/certified_datatype_rewriter.h"
#include "ast/arena/datatype_rewriter.h"
#include "ast/arena/rewrite_arena_bridge.h"
#include "ast/arith_decl_plugin.h"
#include "ast/proofs/proof_checker.h"
#include "ast/reg_decl_plugins.h"
#include "ast/ast_pp.h"
#include <iostream>

void tst_arena_certified_datatype() {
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
        arena::datatype_rewriter native(builder, params);
        auto check = [&](expr* source, expr* expected, bool native_only = false) {
            expr_ref before(source, m), after(expected, m);
            auto mark = a.mark();
            auto root = bridge.import_expr(before);
            if (expected) bridge.import_expr(after);
            auto nodes = a.num_nodes();
            auto asts = m.get_num_asts();
            arena::node_id result;
            symbol rule;
            br_status status;
            if (native_only) {
                status = native.reduce(root, result).first;
                rule = to_app(before)->get_decl()->get_name();
            }
            else std::tie(status, rule) = m.is_eq(before) ?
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
                if (native_only) ++native_applications; else ++applications;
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
              << "; native canonicalizations: " << native_applications << "\n";
}
