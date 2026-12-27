/*++
Copyright (c) 2026 Microsoft Corporation
--*/
#include "util/gparams.h"
#include "ast/arena/arena_rewriter.h"
#include "ast/arena/certified_arith_rewriter.h"
#include "ast/arena/rewrite_arena_bridge.h"
#include "ast/rewriter/th_rewriter.h"
#include "ast/proofs/proof_checker.h"
#include "ast/reg_decl_plugins.h"
#include <iostream>

void tst_arena_certified_complex() {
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
    std::cout << "certified complex applications: " << applications
              << ", unsupported fallbacks: " << fallbacks << "\n";
}
