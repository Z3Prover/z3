/*++
Copyright (c) 2026 Microsoft Corporation
--*/
#include "ast/arena/arena_rewriter.h"
#include "ast/arena/certified_ff_rewriter.h"
#include "ast/arena/generated/Z3_Arena_FiniteField_Rewriter.h"
#include "ast/arena/rewrite_arena_bridge.h"
#include "ast/proofs/proof_checker.h"
#include "ast/reg_decl_plugins.h"
#include "ast/ast_pp.h"
#include <algorithm>
#include <array>
#include <iostream>

void tst_arena_certified_ff() {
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
                symbol rule;
                auto status = m.is_eq(before) ?
                    producer.reduce_eq(a.arg(root, 0), a.arg(root, 1), result, rule) :
                    producer.reduce(root, result, rule);
                ENSURE(m.get_num_asts() == asts);
                if (!expected) {
                    if (status != BR_FAILED || a.num_nodes() != nodes)
                        std::cerr << "Unexpected finite-field reduction: " << mk_pp(before, m)
                                  << "; status " << status << "; nodes " << nodes << " -> "
                                  << a.num_nodes() << "\n";
                    ENSURE(status == BR_FAILED && a.num_nodes() == nodes);
                    ++fallbacks;
                }
                else {
                    if (status == BR_FAILED || bridge.export_expr(result) != after)
                        std::cerr << "Finite-field mismatch mod " << prime << ": " << mk_pp(before, m)
                                  << "\nExpected " << mk_pp(after, m) << "; status " << status << "\n";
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
            check(app(OP_FF_NEG, {negative}), x);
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
