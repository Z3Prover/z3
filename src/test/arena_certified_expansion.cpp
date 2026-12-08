/*++
Copyright (c) 2026 Microsoft Corporation

--*/
#include "ast/arena/arena_rewriter.h"
#include "ast/arena/certified_basic_rewriter.h"
#include "ast/arena/certified_arith_rewriter.h"
#include "ast/arena/rewrite_arena_bridge.h"
#include "ast/proofs/proof_checker.h"
#include "ast/reg_decl_plugins.h"
#include "ast/rewriter/th_rewriter.h"
#include <iostream>

void tst_arena_certified_expansion() {
    unsigned applications = 0, rejected = 0;
    for (bool proofs : {false, true}) {
        ast_manager m(proofs ? PGM_ENABLED : PGM_DISABLED);
        reg_decl_plugins(m);
        arena::rewrite_arena a(m);
        arena::rewrite_arena_bridge bridge(a);
        arena::rewrite_builder builder(a);
        arena::rewrite_arena::statistics statistics;
        a.set_statistics(&statistics);
        params_ref params;
        arena::certified_basic_rewriter basic(builder, params);
        arena::certified_arith_rewriter arithmetic(builder, params);
        auto check = [&](arena::certified_rewriter_plugin& plugin, expr* source, expr* expected) {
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
            auto status = plugin.reduce(id, result, label);
            ENSURE(statistics.import_visits == imports && statistics.export_visits == exports);
            ENSURE(statistics.materializations == materializations && m.get_num_asts() == asts);
            if (!expected) {
                ENSURE(status == BR_FAILED && a.num_nodes() == nodes);
                ++rejected;
            }
            else {
                ENSURE(status != BR_FAILED && bridge.export_expr(result) == after);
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
                        ENSURE(m.is_true(simplified));
                    }
                }
                ++applications;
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
        check(basic, m.mk_xor(p, t), nullptr);
        check(basic, m.mk_implies(p, q), nullptr);
        check(basic, m.mk_ite(p, t, q), nullptr);
        expr* conjuncts[] = {p, t, q};
        check(basic, m.mk_and(conjuncts), nullptr);

        arith_util arith(m);
        for (bool integer : {true, false}) {
            auto* s = integer ? arith.mk_int() : arith.mk_real();
            expr_ref x(m.mk_const(symbol("expansion_x"), s), m);
            expr_ref zero(arith.mk_numeral(rational(0), integer), m);
            expr_ref one(arith.mk_numeral(rational(1), integer), m);
            expr_ref two(arith.mk_numeral(rational(2), integer), m);
            expr_ref negative(arith.mk_uminus(x), m);
            check(arithmetic, arith.mk_mul(x, one), x);
            check(arithmetic, arith.mk_mul(one, x), x);
            check(arithmetic, arith.mk_mul(x, zero), zero);
            check(arithmetic, arith.mk_mul(zero, x), zero);
            check(arithmetic, arith.mk_sub(x, zero), x);
            check(arithmetic, arith.mk_uminus(negative), x);
            check(arithmetic, arith.mk_uminus(zero), zero);
            check(arithmetic, arith.mk_mul(x, two), nullptr);
            check(arithmetic, arith.mk_sub(zero, x), nullptr);
            check(arithmetic, arith.mk_uminus(x), nullptr);
            expr* factors[] = {x, one, two};
            check(arithmetic, arith.mk_mul(3, factors), nullptr);
        }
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
    std::cout << "certified Basic/Arithmetic applications: " << applications
              << ", native-fallback controls: " << rejected << "\n";
}
