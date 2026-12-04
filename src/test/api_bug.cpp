
/*++
Copyright (c) 2015 Microsoft Corporation

--*/

#include<stdio.h>
#include "api/z3.h"
#include "api/c++/z3++.h"
#include "util/debug.h"

static void tst_intblast_lra_context_reuse() {
    z3::context ctx;
    auto assertions = ctx.parse_string(R"(
(declare-fun a0 () (_ BitVec 256))
(declare-fun b1 () (_ BitVec 160))
(declare-fun b2 () (_ BitVec 160))
(declare-fun b3 () (_ BitVec 160))
(declare-fun b4 () (_ BitVec 160))
(declare-fun b5 () (_ BitVec 160))
(declare-fun s1 () (_ BitVec 160))
(declare-fun s2 () (_ BitVec 160))
(declare-fun op () (_ BitVec 160))
(declare-fun avs () (_ BitVec 160))
(declare-fun salt () (_ BitVec 256))
(declare-fun i1 () Int)
(declare-fun i2 () Int)
(declare-fun i3 () Int)
(declare-fun h ((_ BitVec 256) (_ BitVec 160) (_ BitVec 160) (_ BitVec 256) Int) (_ BitVec 256))
(declare-fun inv0 ((_ BitVec 256)) (_ BitVec 256))
(declare-fun inv1 ((_ BitVec 256)) (_ BitVec 160))
(declare-fun inv2 ((_ BitVec 256)) (_ BitVec 160))
(declare-fun inv3 ((_ BitVec 256)) (_ BitVec 256))
(assert (or (= b1 #x0000000000000000000000000000000000000000) (and (bvugt b1 #x0000000000000000000000000000000000000011) (not (= b1 #x0000000000000000000000000000000000000100)))))
(assert (or (= b2 #x0000000000000000000000000000000000000000) (and (bvugt b2 #x0000000000000000000000000000000000000011) (not (= b2 #x0000000000000000000000000000000000000100)))))
(assert (or (= b3 #x0000000000000000000000000000000000000000) (and (bvugt b3 #x0000000000000000000000000000000000000011) (not (= b3 #x0000000000000000000000000000000000000100)))))
(assert (or (= b4 #x0000000000000000000000000000000000000000) (and (bvugt b4 #x0000000000000000000000000000000000000011) (not (= b4 #x0000000000000000000000000000000000000100)))))
(assert (or (= b5 #x0000000000000000000000000000000000000000) (and (bvugt b5 #x0000000000000000000000000000000000000011) (not (= b5 #x0000000000000000000000000000000000000100)))))
(assert (not (= s1 #x0000000000000000000000000000000000000000)))
(assert (not (= s2 b2)))
(assert (<= i1 115792089237316195423570985008687907853269984665640564039457584007913129639935))
(assert (= avs s2))
(assert (<= i2 115792089237316195423570985008687907853269984665640564039457584007913129639935))
(assert (= (inv0 (h a0 op avs salt i2)) a0))
(assert (= (inv1 (h a0 op avs salt i2)) op))
(assert (= (inv2 (h a0 op avs salt i2)) avs))
(assert (= (inv3 (h a0 op avs salt i2)) salt))
(assert (<= i3 115792089237316195423570985008687907853269984665640564039457584007913129639935))
)");
    z3::params p(ctx);
    p.set("smt.bv.solver", 2u);
    p.set("smt.arith.solver", 6u);
    auto mk_tactic = [&]() {
        return z3::tactic(ctx, "simplify") & z3::tactic(ctx, "solve-eqs") &
            z3::with(z3::tactic(ctx, "smt"), p);
    };
    auto tactic = mk_tactic();
    for (bool reuse : {false, true}) {
        for (unsigned i = 0; i < 50; ++i) {
            auto solver = (reuse ? tactic : mk_tactic()).mk_solver();
            solver.add(assertions);
            ENSURE(solver.check() == z3::sat);
        }
    }
}

void tst_api_bug() {
    unsigned vmajor, vminor, vbuild, vrevision;

    Z3_get_version(&vmajor, &vminor, &vbuild, &vrevision);

    printf("Using Z3 Version %u.%u (build %u, revision %u)\n", vmajor, vminor, vbuild, vrevision);


    Z3_config  cfg = Z3_mk_config();
    Z3_set_param_value(cfg, "MODEL", "true");
    Z3_context ctx = Z3_mk_context(cfg);
    Z3_solver s = Z3_mk_solver(ctx);
    Z3_solver_inc_ref(ctx, s);

    Z3_sort is = Z3_mk_int_sort(ctx);
    Z3_sort ss = Z3_mk_set_sort(ctx, is);
    Z3_ast e = Z3_mk_empty_set(ctx, is);
    // { 42 }
    Z3_ast fortytwo = Z3_mk_set_add(ctx, e, Z3_mk_int(ctx, 42, is));
    // { 42, 43 }
    Z3_ast fortythree = Z3_mk_set_add(ctx, fortytwo, Z3_mk_int(ctx, 43, is));
    // { 42 } U { 42, 43 }

    Z3_ast uargs[2] = { fortytwo, fortythree };
    Z3_ast u = Z3_mk_set_union(ctx, 2, uargs);

    Z3_symbol sym = Z3_mk_string_symbol(ctx, "mySet");
    Z3_ast sc = Z3_mk_const(ctx, sym, ss);
    Z3_ast c = Z3_mk_eq(ctx, sc, u);

    Z3_solver_push(ctx, s);
    Z3_solver_assert(ctx, s, c);

    printf("result %d\n", Z3_solver_check(ctx, s));
    Z3_model m = Z3_solver_get_model(ctx, s);
    Z3_string ms = Z3_model_to_string(ctx, m);
    printf("model : %s\n", ms);
    Z3_solver_dec_ref(ctx, s);
    Z3_del_config(cfg);
    Z3_del_context(ctx);    

    tst_intblast_lra_context_reuse();
}

