/*++
Copyright (c) 2026 Microsoft Corporation
--*/
#include "ast/arena/arena_rewriter.h"
#include "ast/arena/certified_pb_rewriter.h"
#include "ast/arena/rewrite_arena_bridge.h"
#include "ast/rewriter/expr_safe_replace.h"
#include "ast/rewriter/th_rewriter.h"
#include "ast/proofs/proof_checker.h"
#include "ast/reg_decl_plugins.h"
#include <iostream>

void tst_arena_certified_pb() {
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
            symbol rule;
            auto status = producer.reduce(root, result, rule);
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
                    ENSURE(normalized == wanted);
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
