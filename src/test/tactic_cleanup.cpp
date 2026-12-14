/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    tactic_cleanup.cpp

Abstract:

    cleanup() of a tactical must reach every tactic that the tactical has run, also
    when that tactic threw (a canceled or resource-limited run). Otherwise the state
    of the interrupted run (e.g. the scopes pushed by ctx-simplify, the names cached
    by elim-term-ite) is used by the next run of the same tactic: tactic2solver
    reuses its tactic across check-sat calls.

    A tactical that has not run its tactic does not pass cleanup() on to it.

    exec() cleans the tactic up after a run that threw, also when the exception is
    not a tactic_exception: a canceled rewriter throws a rewriter_exception, a
    canceled SAT solver a subclass of default_exception. It does not clean the
    tactic up after a z3_error (out of memory).

    The checks with the counting tactic are the regression tests. The last parts are
    a cross-check with the inputs of #12133 and with a goal for exec(): a run that
    stops at a resource limit, followed by the same run without the limit. Which
    limits stop a tactic while it holds state depends on the build.

--*/
#include "api/z3.h"
#include "ast/arith_decl_plugin.h"
#include "ast/reg_decl_plugins.h"
#include "ast/rewriter/rewriter_types.h"
#include "smt/tactic/smt_tactic_core.h"
#include "tactic/core/elim_term_ite_tactic.h"
#include "tactic/goal.h"
#include "tactic/tactic.h"
#include "tactic/tactical.h"
#include "tactic/probe.h"
#include "util/debug.h"
#include "util/error_codes.h"
#include "util/rlimit.h"
#include <cstdlib>
#include <functional>
#include <iostream>
#include <string>

namespace {

    struct counters {
        unsigned m_runs = 0;
        unsigned m_cleanups = 0;
    };

    // What the counting tactic throws: nothing, what a canceled tactic or a canceled rewriter throws,
    // the base class of the other exceptions of a canceled run (SAT solver, polynomials), or an
    // out-of-memory error.
    enum throw_kind { no_throw, throw_tactic, throw_rewriter, throw_default, throw_error };

    // Counts its runs and the calls of cleanup().
    class counting_tactic : public tactic {
        counters & m_c;
        throw_kind m_throw;
    public:
        counting_tactic(counters & c, throw_kind thrw) : m_c(c), m_throw(thrw) {}
        void operator()(goal_ref const & in, goal_ref_buffer & result) override {
            ++m_c.m_runs;
            if (m_throw == throw_tactic)
                throw tactic_exception("canceled");
            if (m_throw == throw_rewriter)
                throw rewriter_exception("canceled");
            if (m_throw == throw_default)
                throw default_exception("canceled");
            if (m_throw == throw_error)
                throw z3_error(ERR_MEMOUT);   // the exception object only: the memory manager is not involved
            result.push_back(in.get());
        }
        void cleanup() override { ++m_c.m_cleanups; }
        tactic * translate(ast_manager &) override { return alloc(counting_tactic, m_c, m_throw); }
        char const * name() const override { return "counting"; }
    };

    typedef std::function<tactic*(tactic*)> wrap_fn;

    struct test_case {
        char const * m_name;
        bool         m_guarded;  // cleanup() is passed on only after a run (unary and binary tacticals)
        wrap_fn      m_wrap;
    };

    unsigned g_failures = 0;

    void expect(bool ok, char const * name, char const * what, counters const & c) {
        if (ok)
            return;
        ++g_failures;
        std::cerr << name << ", " << what << ": runs " << c.m_runs << ", cleanup() calls " << c.m_cleanups << "\n";
    }

    void fail(char const * name, std::string what) {
        ++g_failures;
        for (char & c : what)
            if (c == '\n')
                c = ' ';
        std::cerr << name << ", " << what << "\n";
    }

    goal_ref mk_goal(ast_manager & m) {
        goal_ref g = alloc(goal, m, false, false, false);
        g->assert_expr(m.mk_const(symbol("p"), m.mk_bool_sort()));   // undecided, so every tactical runs its tactic
        return g;
    }

    void run(ast_manager & m, tactic & t) {
        goal_ref g = mk_goal(m);
        goal_ref_buffer result;
        try {
            t(g, result);
        }
        catch (z3_exception &) {
            // or-else absorbs the exception; only the cleanup is checked
        }
    }

    // The tactic throws: the cleanup() that follows reaches it, in every run, and once if the tactical is guarded.
    void check_throw(ast_manager & m, test_case const & tc) {
        counters c;
        tactic_ref t = tc.m_wrap(alloc(counting_tactic, c, throw_tactic));
        for (unsigned i = 1; i <= 2; ++i) {
            run(m, *t);
            t->cleanup();
            bool cleaned = tc.m_guarded ? c.m_cleanups == i : c.m_cleanups >= i;
            expect(c.m_runs == i && cleaned, tc.m_name, i == 1 ? "tactic throws" : "tactic throws again", c);
        }
    }

    // A normal run is cleaned once: a second cleanup() is not passed on.
    void check_normal(ast_manager & m, test_case const & tc) {
        counters c;
        tactic_ref t = tc.m_wrap(alloc(counting_tactic, c, no_throw));
        run(m, *t);
        t->cleanup();
        t->cleanup();
        expect(c.m_runs == 1 && c.m_cleanups == 1, tc.m_name, "normal run", c);
    }

    // Without a run, cleanup() is not passed on.
    void check_not_run(ast_manager & m, test_case const & tc) {
        counters c;
        tactic_ref t = tc.m_wrap(alloc(counting_tactic, c, no_throw));
        t->cleanup();
        expect(c.m_runs == 0 && c.m_cleanups == 0, tc.m_name, "no run", c);
    }

    // exec() cleans the tactic up once after every run, whatever the run throws. The caller does not call cleanup().
    // The exception is a z3_error (out of memory): exec() passes it on and leaves the tactic as it is,
    // because cleanup() allocates.
    void check_exec(ast_manager & m, char const * name, throw_kind thrw, wrap_fn const & wrap) {
        counters c;
        tactic_ref t = wrap(alloc(counting_tactic, c, thrw));
        for (unsigned i = 1; i <= 2; ++i) {
            goal_ref g = mk_goal(m);
            goal_ref_buffer result;
            throw_kind caught = no_throw;
            try {
                exec(*t, g, result);
            }
            catch (z3_error &) {
                caught = throw_error;
            }
            catch (z3_exception &) {
                caught = thrw == throw_error ? no_throw : thrw;
            }
            unsigned cleanups = thrw == throw_error ? 0 : i;
            expect(caught == thrw && c.m_runs == i && c.m_cleanups == cleanups, name, i == 1 ? "first run" : "second run", c);
        }
    }

    tactic * skip() { return mk_skip_tactic(); }

    std::string eval(std::string const & spec) {
        Z3_config cfg = Z3_mk_config();
        Z3_context ctx = Z3_mk_context(cfg);
        Z3_del_config(cfg);
        std::string result = Z3_eval_smtlib2_string(ctx, spec.c_str());
        Z3_del_context(ctx);
        return result;
    }

    // A check-sat that stops at a resource limit, then the same check-sat without the limit:
    // the second answer is unsat, as without the first check. Every limit is tried up to the
    // resource count of the check without a limit, which no stopped check can exceed.
    void check_limits(char const * name, char const * assertions) {
        std::string fresh = eval(std::string(assertions) + "(check-sat)(get-info :rlimit)");
        size_t pos = fresh.find("(:rlimit ");
        unsigned max_limit = pos == std::string::npos ? 0 : static_cast<unsigned>(strtoul(fresh.c_str() + pos + 9, nullptr, 10));
        if (fresh.compare(0, 6, "unsat\n") != 0 || max_limit == 0 || max_limit > 100000) {
            fail(name, "without a limit: " + fresh);
            return;
        }
        unsigned stopped = 0;
        for (unsigned limit = 1; limit <= max_limit; ++limit) {
            std::string result = eval(std::string(assertions) + "(set-option :rlimit " + std::to_string(limit) + ")(check-sat)(set-option :rlimit 0)(check-sat)");
            if (result == "unknown\nunsat\n")
                ++stopped;
            else if (result != "unsat\nunsat\n") {
                fail(name, "rlimit " + std::to_string(limit) + ": " + result);
                return;
            }
        }
        // limit 1 stops the first check in any build
        if (stopped == 0)
            fail(name, "no limit stopped the first check");
    }

    // x = (ite b 1 0), x = 1, not b
    goal_ref mk_ite_goal(ast_manager & m) {
        arith_util a(m);
        goal_ref g = alloc(goal, m, false, true, false);
        expr_ref b(m.mk_const(symbol("b"), m.mk_bool_sort()), m);
        expr_ref x(m.mk_const(symbol("x"), a.mk_int()), m);
        expr_ref one(a.mk_int(1), m), zero(a.mk_int(0), m);
        g->assert_expr(m.mk_eq(x, m.mk_ite(b, one, zero)));
        g->assert_expr(m.mk_eq(x, one));
        g->assert_expr(m.mk_not(b));
        return g;
    }

    // exec() of (then elim-term-ite smt) that stops at a resource limit, then the same tactic on
    // the same goal without a limit: the answer is unsat. limit == 0 runs without the first run
    // and returns its resource count.
    uint64_t check_exec_limit(unsigned limit, unsigned & stopped) {
        ast_manager m;
        reg_decl_plugins(m);
        tactic_ref t = and_then(mk_elim_term_ite_tactic(m), mk_smt_tactic_core(m));
        if (limit > 0) {
            goal_ref g = mk_ite_goal(m);
            goal_ref_buffer result;
            scoped_rlimit _rl(m.limit(), limit);
            try {
                exec(*t, g, result);
            }
            catch (z3_exception &) {
                ++stopped;
            }
        }
        goal_ref g = mk_ite_goal(m);
        model_ref md;
        labels_vec labels;
        proof_ref pr(m);
        expr_dependency_ref core(m);
        std::string reason;
        lbool r = check_sat(*t, g, md, labels, pr, core, reason);
        if (r != l_false)
            fail("exec elim-term-ite", "rlimit " + std::to_string(limit) + ": " + (r == l_true ? "sat" : "unknown " + reason));
        return m.limit().count();
    }

    void check_exec_limits() {
        unsigned stopped = 0;
        unsigned failures = g_failures;
        uint64_t max_limit = check_exec_limit(0, stopped);
        if (max_limit > 100000)
            fail("exec elim-term-ite", "resource count " + std::to_string(max_limit));
        for (unsigned limit = 1; limit <= max_limit && g_failures == failures; ++limit)
            check_exec_limit(limit, stopped);
        // limit 1 stops the first run in any build
        if (stopped == 0 && g_failures == failures)
            fail("exec elim-term-ite", "no limit stopped the first run");
    }
}

void tst_tactic_cleanup() {
    ast_manager m;
    reg_decl_plugins(m);
    test_case cases[] = {
        // unary tacticals
        { "annotate",          true,  [](tactic * t) { return annotate_tactic("t", t); } },
        { "clean",             true,  [](tactic * t) { return clean(t); } },
        { "repeat",            true,  [](tactic * t) { return repeat(t, 2); } },
        { "fail-if-branching", true,  [](tactic * t) { return fail_if_branching(t, 2); } },
        { "try-for",           true,  [](tactic * t) { return try_for(t, 100000); } },
        { "if-no-proofs",      true,  [](tactic * t) { return if_no_proofs(t); } },
        { "if-no-unsat-cores", true,  [](tactic * t) { return if_no_unsat_cores(t); } },
        { "if-no-models",      true,  [](tactic * t) { return if_no_models(t); } },
        { "using-params",      true,  [](tactic * t) { return using_params(t, params_ref()); } },
        { "scope",             true,  [](tactic * t) { return scope_tactic("tactic_cleanup_test", t); } },
        // binary tacticals: the tactic as first, middle and last step
        { "and-then 1",        true,  [](tactic * t) { return and_then(t, skip(), skip()); } },
        { "and-then 2",        true,  [](tactic * t) { return and_then(skip(), t, skip()); } },
        { "and-then 3",        true,  [](tactic * t) { return and_then(skip(), skip(), t); } },
        { "par-then 1",        true,  [](tactic * t) { return par_and_then(t, skip()); } },
        { "par-then 2",        true,  [](tactic * t) { return par_and_then(skip(), t); } },
        { "cond then",         true,  [](tactic * t) { return cond(mk_const_probe(1), t, skip()); } },
        { "cond else",         true,  [](tactic * t) { return cond(mk_const_probe(0), skip(), t); } },
        { "when",              true,  [](tactic * t) { return when(mk_const_probe(1), t); } },
        // n-ary tacticals: cleanup() is always passed on
        { "or-else 1",         false, [](tactic * t) { return or_else(t, skip()); } },
        { "or-else 2",         false, [](tactic * t) { return or_else(mk_fail_tactic(), t, skip()); } },
        { "or-else 3",         false, [](tactic * t) { return or_else(mk_fail_tactic(), mk_fail_tactic(), t); } },
        { "skip-if-failed",    false, [](tactic * t) { return skip_if_failed(t); } },
        { "par-or",            false, [](tactic * t) { return par(t, mk_fail_tactic()); } },
        // nested, as in the pipelines of the logics
        { "annotate(and-then(clean))", true,
          [](tactic * t) { return annotate_tactic("t", and_then(skip(), clean(t))); } },
        { "annotate(using-params(and-then(try-for(clean))))", true,
          [](tactic * t) { return annotate_tactic("t", using_params(and_then(skip(), try_for(clean(t), 100000)), params_ref())); } },
        { "cond(or-else(if-no-proofs(repeat)))", true,
          [](tactic * t) { return cond(mk_const_probe(1), or_else(if_no_proofs(repeat(t, 2)), mk_fail_tactic()), skip()); } },
    };
    for (test_case const & tc : cases) {
        check_throw(m, tc);
        if (tc.m_guarded) {
            check_normal(m, tc);
            check_not_run(m, tc);
        }
    }
    // exec(): the tactic alone and below tacticals
    wrap_fn alone = [](tactic * t) { return t; };
    wrap_fn nested = [](tactic * t) { return annotate_tactic("t", and_then(skip(), clean(t))); };
    check_exec(m, "exec, normal run", no_throw, alone);
    check_exec(m, "exec, tactic_exception", throw_tactic, alone);
    check_exec(m, "exec, rewriter_exception", throw_rewriter, alone);
    check_exec(m, "exec, default_exception", throw_default, alone);
    check_exec(m, "exec, z3_error", throw_error, alone);
    check_exec(m, "exec annotate(and-then(clean)), normal run", no_throw, nested);
    check_exec(m, "exec annotate(and-then(clean)), tactic_exception", throw_tactic, nested);
    check_exec(m, "exec annotate(and-then(clean)), rewriter_exception", throw_rewriter, nested);
    check_exec(m, "exec annotate(and-then(clean)), default_exception", throw_default, nested);
    check_exec(m, "exec annotate(and-then(clean)), z3_error", throw_error, nested);
    // ctx-simplify stopped with pushed scopes
    check_limits("nl",
                 "(declare-const x Int)(declare-fun f (Int) Int)"
                 "(assert (and (= (* x x) 1) (= (f x) 1) (= (f 1) 0) (= (f (- 1)) 0)))");
    // elim-term-ite stopped with a cached name, in the tactic solver of QF_FF
    check_limits("ff",
                 "(set-logic QF_FF)(declare-const b Bool)(declare-const x (_ FiniteField 17))"
                 "(assert (= x (ite b (as ff1 (_ FiniteField 17)) (as ff0 (_ FiniteField 17)))))"
                 "(assert (= x (as ff1 (_ FiniteField 17))))(assert (not b))");
    // elim-term-ite stopped with a cached name, under exec()
    check_exec_limits();
    ENSURE(g_failures == 0);
}
