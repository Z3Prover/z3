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

    The checks with the counting tactic are the regression tests. The last part is
    a cross-check with the inputs of #12133: a check-sat that stops at a resource
    limit, followed by the same check-sat without the limit. Which limits stop a
    tactic while it holds state depends on the build.

--*/
#include "api/z3.h"
#include "ast/reg_decl_plugins.h"
#include "tactic/goal.h"
#include "tactic/tactic.h"
#include "tactic/tactical.h"
#include "tactic/probe.h"
#include "util/debug.h"
#include <cstdlib>
#include <functional>
#include <iostream>
#include <string>

namespace {

    struct counters {
        unsigned m_runs = 0;
        unsigned m_cleanups = 0;
    };

    // Counts its runs and the calls of cleanup(). Throws like a canceled run if m_throw.
    class counting_tactic : public tactic {
        counters & m_c;
        bool       m_throw;
    public:
        counting_tactic(counters & c, bool thrw) : m_c(c), m_throw(thrw) {}
        void operator()(goal_ref const & in, goal_ref_buffer & result) override {
            ++m_c.m_runs;
            if (m_throw)
                throw tactic_exception("canceled");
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
        tactic_ref t = tc.m_wrap(alloc(counting_tactic, c, true));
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
        tactic_ref t = tc.m_wrap(alloc(counting_tactic, c, false));
        run(m, *t);
        t->cleanup();
        t->cleanup();
        expect(c.m_runs == 1 && c.m_cleanups == 1, tc.m_name, "normal run", c);
    }

    // Without a run, cleanup() is not passed on.
    void check_not_run(ast_manager & m, test_case const & tc) {
        counters c;
        tactic_ref t = tc.m_wrap(alloc(counting_tactic, c, false));
        t->cleanup();
        expect(c.m_runs == 0 && c.m_cleanups == 0, tc.m_name, "no run", c);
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
    // ctx-simplify stopped with pushed scopes
    check_limits("nl",
                 "(declare-const x Int)(declare-fun f (Int) Int)"
                 "(assert (and (= (* x x) 1) (= (f x) 1) (= (f 1) 0) (= (f (- 1)) 0)))");
    // elim-term-ite stopped with a cached name, in the tactic solver of QF_FF
    check_limits("ff",
                 "(set-logic QF_FF)(declare-const b Bool)(declare-const x (_ FiniteField 17))"
                 "(assert (= x (ite b (as ff1 (_ FiniteField 17)) (as ff0 (_ FiniteField 17)))))"
                 "(assert (= x (as ff1 (_ FiniteField 17))))(assert (not b))");
    ENSURE(g_failures == 0);
}
