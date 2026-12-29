/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    psmt.cpp

Abstract:

    Tests for the parallel SMT tactic (psmt).
    Regression test for GitHub issue #9985 (deadlock on psmt).

--*/
#ifndef SINGLE_THREAD

#include "ast/reg_decl_plugins.h"
#include "ast/array_decl_plugin.h"
#include "ast/arith_decl_plugin.h"
#include "cmd_context/cmd_context.h"
#include "parsers/smt2/smt2parser.h"
#include "smt/smt_solver.h"
#include "smt/tactic/smt_tactic_core.h"
#include "tactic/goal.h"
#include "tactic/tactic.h"
#include "tactic/smtlogics/qfbv_tactic.h"
#include "util/cancel_eh.h"
#include "util/gparams.h"
#include "util/scoped_timer.h"
#include <iostream>
#include <sstream>
#include <thread>

// Regression test for GitHub issue #9985:
//
// psmt used to deadlock when every CDCL worker returned l_undef with a
// reason other than "max-conflicts-reached" (e.g., theory incompleteness).
// batch_manager::set_unknown() changed the terminal state but did not
// notify backbone workers or the core-minimizer worker that were blocked on
// their condition variables.  Those workers blocked forever.
//
// Fix: set_unknown() now calls m_bb_cv.notify_all() and
// m_core_min_cv.notify_all() so all waiting helper threads observe the
// state change and exit cleanly.
//
// We exercise three cases:
//   1. SAT  – trivially satisfiable boolean formula.
//   2. UNSAT – trivially unsatisfiable boolean formula.
//   3. UNKNOWN (no deadlock) – formula whose root cube is theory-incomplete.
//      The formula uses (as-array f) terms for a function f : Int -> Bool.
//      The array theory marks itself incomplete for as-array, so every
//      CDCL worker returns l_undef with "(incomplete (theory array))",
//      triggering the set_unknown path that used to deadlock.
static void tst_psmt_worker() {
    ast_manager m;
    reg_decl_plugins(m);
    params_ref p;

    // ------------------------------------------------------------------
    // 1. SAT test: assert (or x (not x)) – always true
    // ------------------------------------------------------------------
    {
        tactic_ref t = mk_parallel_smt_tactic(m, p);
        goal_ref   g = alloc(goal, m, false, true, false);
        expr_ref   x(m.mk_const(symbol("x"), m.mk_bool_sort()), m);
        g->assert_expr(m.mk_or(x, m.mk_not(x)));

        model_ref           md;
        labels_vec          labels;
        proof_ref           pr(m);
        expr_dependency_ref core(m);
        std::string         reason_unknown;
        lbool r = check_sat(*t, g, md, labels, pr, core, reason_unknown);
        ENSURE(r == l_true);
        (void)r;
        std::cout << "psmt SAT: " << r << "\n";
    }

    // ------------------------------------------------------------------
    // 2. UNSAT test: assert (and x (not x))
    // ------------------------------------------------------------------
    {
        tactic_ref t = mk_parallel_smt_tactic(m, p);
        goal_ref   g = alloc(goal, m, false, true, false);
        expr_ref   x(m.mk_const(symbol("x"), m.mk_bool_sort()), m);
        g->assert_expr(m.mk_and(x, m.mk_not(x)));

        model_ref           md;
        labels_vec          labels;
        proof_ref           pr(m);
        expr_dependency_ref core(m);
        std::string         reason_unknown;
        lbool r = check_sat(*t, g, md, labels, pr, core, reason_unknown);
        ENSURE(r == l_false);
        (void)r;
        std::cout << "psmt UNSAT: " << r << "\n";
    }

    // ------------------------------------------------------------------
    // 3. UNKNOWN (deadlock regression) test.
    //
    // Reproduce: (declare-fun f (Int) Bool)
    //            (declare-fun g (Int) Bool)
    //            (assert (distinct f g))
    //            (check-sat-using psmt)
    //
    // In SMT-LIB2, the function symbols f and g are lifted to array terms
    // via (as-array f) and (as-array g).  The array theory is explicitly
    // incomplete for as-array, so check_sat returns l_undef with reason
    // "(incomplete (theory array))".  Previously set_unknown() forgot to
    // notify backbone and core-minimizer workers' condition variables,
    // causing a deadlock; now it does.
    // ------------------------------------------------------------------
    {
        tactic_ref t = mk_parallel_smt_tactic(m, p);
        goal_ref   g = alloc(goal, m, false, true, false);

        // Build func_decls: f : Int -> Bool, g : Int -> Bool
        arith_util arith(m);
        sort* int_s     = arith.mk_int();
        sort* domain[1] = { int_s };
        func_decl* f_decl = m.mk_func_decl(symbol("f_fn"), 1, domain, m.mk_bool_sort());
        func_decl* g_decl = m.mk_func_decl(symbol("g_fn"), 1, domain, m.mk_bool_sort());

        // (as-array f) and (as-array g): array representations of f and g
        array_util autil(m);
        expr_ref f_arr(autil.mk_as_array(f_decl), m);
        expr_ref g_arr(autil.mk_as_array(g_decl), m);

        // (distinct (as-array f) (as-array g))
        expr* dist_args[2] = { f_arr, g_arr };
        expr_ref distinct_fg(m.mk_distinct(2, dist_args), m);
        g->assert_expr(distinct_fg);

        model_ref           md;
        labels_vec          labels;
        proof_ref           pr(m);
        expr_dependency_ref core(m);
        std::string         reason_unknown;
        lbool r = check_sat(*t, g, md, labels, pr, core, reason_unknown);
        // The result must be l_undef (theory-incomplete).
        // If the fix is absent, this call deadlocks instead of returning.
        ENSURE(r == l_undef);
        (void)r;
        std::cout << "psmt UNKNOWN (no deadlock): " << r << "\n";
    }

    // Exercise native smt.threads, which uses smt_parallel rather than the psmt tactic.
    {
        cmd_context cmd(false, &m);
        std::istringstream input(R"(
(declare-fun g (Real) Real)
(declare-fun f ((_ FloatingPoint 8 24)) (_ FloatingPoint 8 24))
(declare-fun y () (_ FloatingPoint 8 24))
(declare-fun x () (_ FloatingPoint 8 24))
(assert (forall ((q Real)) (! (> (g q) 0.0) :pattern ((g q)))))
(assert (forall ((q Real)) (! (>= (g q) (+ 1.0 q)) :pattern ((g q)))))
(assert (=> (not (fp.isNaN (fp.sub roundNearestTiesToEven x y)))
            (fp.geq (f (fp.sub roundNearestTiesToEven x y)) (_ +zero 8 24))))
(assert (not (fp.geq (f (fp.sub roundNearestTiesToEven x y)) (_ +zero 8 24))))
)");
        VERIFY(parse_smt2_commands(cmd, input));
        params_ref parallel_params;
        parallel_params.set_uint("threads", 2);
        parallel_params.set_uint("random_seed", 66);
        ref<solver> s = mk_smt_solver(m, parallel_params, symbol::null);
        for (expr* a : cmd.assertions())
            s->assert_expr(a);

        cancel_eh<reslimit> eh(m.limit());
        scoped_timer timer(10000, &eh);
        s->check_sat(0, nullptr);
        statistics st;
        s->collect_statistics(st);
        bool split = false;
        for (unsigned i = 0; i < st.size(); ++i) {
            if (std::string(st.get_key(i)) == "parallel-max-cube-size") {
                split = st.get_uint_value(i) > 0;
                break;
            }
        }
        ENSURE(split);
    }

    std::cout << "psmt tests passed\n";
}

// Regression test for GitHub issue #11158:
//
// (check-sat-using qfbv) on a quantified array formula does not match the
// QF_BV probes, so qfbv falls back to the smt tactic, which with
// parallel.enable=true becomes the parallel (cube-and-conquer) solver.  That
// configuration spawns CDCL workers, a core-minimizer worker and backbone
// workers, and used to crash intermittently.
//
// The formula below is the one from the issue.  It is UNSAT; the test mainly
// guards against crashes, hangs, and unsoundness in that fallback path, so a
// resource-limited l_undef is tolerated but l_true is not.
static void tst_parallel_qfbv() {
    ast_manager m;
    reg_decl_plugins(m);
    cmd_context cmd(false, &m);
    std::istringstream input(R"(
(declare-fun a (Int Int) Int)
(declare-fun b ((Array Int (Array Int Int))) (Array Int (Array Int Int)))
(declare-fun c (Int Int Int) (Array Int (Array Int Int)))
(assert (forall ((d Int) (e Int))
    (= (<= d e) (= (select (select (c 0 (a e e) e) d) e) e))))
(assert (forall ((f Int) (g Int) (h (Array Int (Array Int Int))) (i Int))
    (let ((j (b h)))
    (= (or (<= f i) (<= g i)) (= 0 (select (j g) f))))))
)");
    VERIFY(parse_smt2_commands(cmd, input));

    for (unsigned seed = 0; seed < 6; ++seed) {
        params_ref p;
        p.set_bool("enable", true);
        p.set_uint("random_seed", seed);
        p.set_uint("num_bb_threads", seed % 3);
        tactic_ref t = mk_qfbv_tactic(m, p);
        goal_ref g = alloc(goal, m, false, true, false);
        for (expr* a : cmd.assertions())
            g->assert_expr(a);

        model_ref md;
        labels_vec labels;
        proof_ref pr(m);
        expr_dependency_ref core(m);
        std::string reason_unknown;
        cancel_eh<reslimit> eh(m.limit());
        scoped_timer timer(60000, &eh);
        lbool r = check_sat(*t, g, md, labels, pr, core, reason_unknown);
        m.limit().reset_cancel();
        ENSURE(r != l_true);
        std::cout << "psmt qfbv fallback (seed=" << seed << "): " << r << "\n";
    }
}

static void tst_parallel_incomplete_worker() {
    if (std::thread::hardware_concurrency() < 3)
        return;
    struct scoped_threads {
        std::string saved = gparams::get_value("smt.threads");
        ~scoped_threads() { gparams::set("smt.threads", saved.c_str()); }
    } restore_threads;
    ast_manager m;
    reg_decl_plugins(m);
    cmd_context cmd(false, &m);
    cmd.set_solver_factory(mk_smt_strategic_solver_factory());
    std::ostringstream output;
    cmd.set_regular_stream(output);
    std::istringstream input(R"(
(set-option :smt.threads 3)
(set-option :model_validate true)
(declare-fun x () String)
(assert
 (let ((?x9 (str.len x)))
 (let (($x28 (> ?x9 3)))
 (let (($x26 (forall ((n Int) )(! (let ((?x14 (str.to_code (str.at x n))))
 (let (($x17 (<= ?x14 90)))
 (let (($x24 (and (> 60 ?x14) $x17 (>= (+ 1 (str.to_code (str.at x (- n 1)))) ?x14))))
 (=> (and (<= 0 n) (< n (str.len x))) $x24)))) :qid k!4))))
 (and $x26 $x28)))))
(check-sat)
)");
    cancel_eh<reslimit> eh(m.limit());
    scoped_timer timer(60000, &eh);
    VERIFY(parse_smt2_commands(cmd, input));
    ENSURE(output.str() == "sat\n");
}

void tst_psmt() {
    tst_parallel_incomplete_worker();
    tst_psmt_worker();
    tst_parallel_qfbv();
}

#else

void tst_psmt() {
    // Single-threaded build: parallel tactic degrades to sequential.
    // No deadlock is possible; nothing to test.
}

#endif
