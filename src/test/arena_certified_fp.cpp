/*++
Copyright (c) 2026 Microsoft Corporation
--*/
#include "util/gparams.h"
#include "ast/arena/arena_rewriter.h"
#include "ast/arena/certified_fpa_rewriter.h"
#include "ast/arena/generated/Z3_Arena_FloatingPoint_Rewriter.h"
#include "ast/arena/generated/Z3_Arena_FloatingPoint_Arithmetic.h"
#include "ast/arena/rewrite_arena_bridge.h"
#include "ast/proofs/proof_checker.h"
#include "ast/reg_decl_plugins.h"
#include "ast/ast_pp.h"
#include <iostream>

void tst_arena_certified_fp() {
    struct reset_globals { ~reset_globals() { gparams::reset(); } } reset;
    gparams::set("rewriter.arena_certified", "true");
    unsigned applications = 0, fallbacks = 0;
    for (bool proofs : {false, true}) {
        ast_manager m(ast_config{proofs ? PGM_ENABLED : PGM_DISABLED});
        reg_decl_plugins(m);
        fpa_util u(m);
        sort_ref s(u.mk_float_sort(8, 24), m);
        expr_ref x(m.mk_const(symbol("fp_x"), s), m), y(m.mk_const(symbol("fp_y"), s), m);
        expr_ref_vector pins(m);
        auto app = [&](decl_kind op, std::initializer_list<expr*> args) -> expr* {
            pins.push_back(m.mk_app(u.get_family_id(), op, 0, nullptr,
                                   static_cast<unsigned>(args.size()), args.begin()));
            return pins.back();
        };
        auto special = [&](decl_kind op) -> expr* {
            parameter dims[] = {parameter(8), parameter(24)};
            pins.push_back(m.mk_app(u.get_family_id(), op, 2, dims, 0, nullptr));
            return pins.back();
        };
        expr_ref nan(special(OP_FPA_NAN), m), inf(special(OP_FPA_PLUS_INF), m);
        expr_ref pzero(special(OP_FPA_PLUS_ZERO), m), nzero(special(OP_FPA_MINUS_ZERO), m);
        expr_ref t(m.mk_true(), m), f(m.mk_false(), m);
        arena::rewrite_arena a(m);
        arena::rewrite_arena_bridge bridge(a);
        arena::rewrite_builder builder(a);
        arena::rewrite_arena::statistics statistics;
        a.set_statistics(&statistics);
        params_ref params;
        arena::certified_fpa_rewriter producer(builder, params);
        auto check = [&](expr* source, expr* expected) {
            expr_ref before(source, m), after(expected, m);
            auto mark = a.mark();
            auto root = bridge.import_expr(before);
            if (expected) bridge.import_expr(after);
            auto nodes = a.num_nodes();
            auto asts = m.get_num_asts();
            auto imports = statistics.import_visits, exports = statistics.export_visits;
            auto materializations = statistics.materializations;
            arena::node_id result;
            auto [status, rule] = m.is_eq(before) ?
                producer.reduce_eq(a.arg(root, 0), a.arg(root, 1), result) :
                producer.reduce(root, result);
            ENSURE(statistics.import_visits == imports && statistics.export_visits == exports);
            ENSURE(statistics.materializations == materializations && m.get_num_asts() == asts);
            if (!expected) {
                ENSURE(status == BR_FAILED && a.num_nodes() == nodes);
                ++fallbacks;
            }
            else {
                if (status == BR_FAILED || bridge.export_expr(result) != after)
                    std::cerr << "Certified FP mismatch: " << mk_pp(before, m)
                              << "\nExpected " << mk_pp(after, m) << "\n";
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
                expr_ref actual(m), canonical(m);
                proof_ref proof(m), canonical_proof(m);
                rewriter(before, actual, proof);
                rewriter(after, canonical, canonical_proof);
                ENSURE(actual == canonical);
                if (proofs) ENSURE(m.get_fact(proof) == m.mk_eq(before, actual));
            }
        };
        check(app(OP_FPA_NEG, {pzero}), nzero);
        check(app(OP_FPA_ABS, {nzero}), pzero);
        auto nx = app(OP_FPA_NEG, {x});
        auto ax = app(OP_FPA_ABS, {x});
        check(app(OP_FPA_NEG, {nx}), x);
        check(app(OP_FPA_ABS, {ax}), ax);
        check(app(OP_FPA_EQ, {pzero, nzero}), t);
        check(app(OP_FPA_LT, {nan, x}), f);
        check(app(OP_FPA_EQ, {nan, x}), f);
        check(app(OP_FPA_LT, {x, x}), f);
        check(app(OP_FPA_IS_NORMAL, {inf}), f);
        check(m.mk_eq(pzero, nzero), f);
        auto rne = app(OP_FPA_RM_NEAREST_TIES_TO_EVEN, {});
        auto rtz = app(OP_FPA_RM_TOWARD_ZERO, {});
        check(m.mk_eq(rne, rtz), f);
        check(app(OP_FPA_MAX, {nan, x}), x);
        auto swapped = app(OP_FPA_LT, {y, x});
        check(app(OP_FPA_GT, {x, y}), swapped);
        check(app(OP_FPA_ADD, {rne, inf, inf}), inf);
        check(app(OP_FPA_SUB, {rne, inf, inf}), nan);
        check(app(OP_FPA_MUL, {rne, pzero, inf}), nan);
        check(app(OP_FPA_DIV, {rne, pzero, inf}), pzero);
        check(app(OP_FPA_FMA, {rne, pzero, pzero, inf}), inf);
        check(app(OP_FPA_SQRT, {rne, nzero}), nzero);
        check(app(OP_FPA_ROUND_TO_INTEGRAL, {rne, inf}), inf);
        check(app(OP_FPA_REM, {nzero, inf}), nzero);
        sort_ref rounding_sort(u.mk_rm_sort(), m);
        expr_ref rounding_mode(m.mk_const(symbol("fp_rm"), rounding_sort), m);
        auto neg_y = app(OP_FPA_NEG, {y});
        auto add_neg = app(OP_FPA_ADD, {rounding_mode, x, neg_y});
        check(app(OP_FPA_SUB, {rounding_mode, x, y}), add_neg);
        check(app(OP_FPA_FMA, {rne, x, nan, y}), nan);
        check(app(OP_FPA_FMA, {rne, nan, x, y}), nan);
        check(app(OP_FPA_FMA, {rounding_mode, x, y, nan}), nan);
        check(app(OP_FPA_MIN, {pzero, nzero}), nullptr);
        check(app(OP_FPA_NEG, {x}), nullptr);
        check(app(OP_FPA_IS_NORMAL, {x}), nullptr);
        check(app(OP_FPA_MIN, {x, y}), nullptr);
        scoped_mpf one(u.fm());
        u.fm().set(one, 8, 24, 1);
        expr_ref finite(u.mk_value(one), m);
        check(app(OP_FPA_NEG, {finite}), nullptr);
        check(app(OP_FPA_ADD, {rne, finite, finite}), nullptr);
        check(app(OP_FPA_FMA, {rne, x, y, x}), nullptr);
        check(app(OP_FPA_SQRT, {rne, finite}), nullptr);
        func_decl_ref fake(m.mk_func_decl(symbol("fp.neg"), s, s), m);
        expr_ref spoof(m.mk_app(fake.get(), x.get()), m);
        check(spoof, nullptr);
        sort* domains[] = {rounding_sort, s, s};
        func_decl_ref fake_add(m.mk_func_decl(symbol("fp.add"), 3, domains, s), m);
        expr* arguments[] = {rne, x, y};
        expr_ref spoof_add(m.mk_app(fake_add.get(), 3, arguments), m);
        check(spoof_add, nullptr);
        auto root = bridge.import_expr(app(OP_FPA_NEG, {pzero}));
        m.limit().push(1);
        while (m.inc()) {}
        arena::node_id result;
        auto nodes = a.num_nodes();
        bool canceled = false;
        try { producer.reduce(root, result); }
        catch (rewriter_exception const&) { canceled = true; }
        m.limit().pop();
        ENSURE(canceled && a.num_nodes() == nodes && a.check_invariant());
    }
    ENSURE(applications == 50 && fallbacks == 20);
    Z3_Arena_FloatingPoint_Rewriter_request p{};
    p.a.id=1; p.a.sort=100; p.a.kind=1; p.a.ebits=8; p.a.sbits=24; p.a.op=903;
    p.source=p.a; p.source.id=2; p.source.op=905; p.source.arity=1;
    p.source.arg0=1; p.source.domain=100; p.source.domain_kind=1;
    p.target=p.a; p.target.id=3; p.target.op=904;
    ENSURE(Z3_Arena_FloatingPoint_Rewriter_classify(p) == 1);
    auto valid = p;
    p.target.op=903;
    ENSURE(!Z3_Arena_FloatingPoint_Rewriter_classify(p));
    p=valid; p.source.parameters=1;
    ENSURE(!Z3_Arena_FloatingPoint_Rewriter_classify(p));
    p=valid; p.source.arg0=99;
    ENSURE(!Z3_Arena_FloatingPoint_Rewriter_classify(p));
    p=valid; p.a.sort=101;
    ENSURE(!Z3_Arena_FloatingPoint_Rewriter_classify(p));
    p=valid; p.target.kind=3;
    ENSURE(!Z3_Arena_FloatingPoint_Rewriter_classify(p));
    p=valid; p.a.sbits=129;
    ENSURE(!Z3_Arena_FloatingPoint_Rewriter_classify(p));
    p=valid; p.target.id=0xe0000000u;
    ENSURE(!Z3_Arena_FloatingPoint_Rewriter_classify(p));
    Z3_Arena_FloatingPoint_Arithmetic_request q{};
    q.a.id=1; q.a.sort=100; q.a.kind=1; q.a.ebits=8; q.a.sbits=24; q.a.op=901;
    q.b=q.a; q.b.id=2;
    q.rm.id=3; q.rm.sort=200; q.rm.kind=2; q.rm.op=921;
    q.source=q.a; q.source.id=4; q.source.op=922; q.source.arity=3;
    q.source.arg0=3; q.source.arg1=1; q.source.arg2=2;
    q.target=q.a;
    ENSURE(Z3_Arena_FloatingPoint_Arithmetic_classify(q) == 922);
    auto arithmetic = q;
    q.target.op=902;
    ENSURE(!Z3_Arena_FloatingPoint_Arithmetic_classify(q));
    q=arithmetic; q.rm.mode=5;
    ENSURE(!Z3_Arena_FloatingPoint_Arithmetic_classify(q));
    q=arithmetic; q.source.arg2=99;
    ENSURE(!Z3_Arena_FloatingPoint_Arithmetic_classify(q));
    q=arithmetic; q.target.kind=3;
    ENSURE(!Z3_Arena_FloatingPoint_Arithmetic_classify(q));
    q=arithmetic; q.b.sbits=129;
    ENSURE(!Z3_Arena_FloatingPoint_Arithmetic_classify(q));
    q=arithmetic; q.source.parameters=1;
    ENSURE(!Z3_Arena_FloatingPoint_Arithmetic_classify(q));
    q=arithmetic; q.source.arity=4;
    ENSURE(!Z3_Arena_FloatingPoint_Arithmetic_classify(q));
    q=arithmetic; q.source.op=0;
    ENSURE(!Z3_Arena_FloatingPoint_Arithmetic_classify(q));
    std::cout << "FP structural/arithmetic direct/public checks: " << applications
              << "; guarded refusals: " << fallbacks
              << "; cancellation rollback: 2; generated packet controls: 17\n";
}
