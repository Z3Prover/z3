/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    opt_bounds.cpp

Abstract:

    Tests for the optimization API's lower and upper bounds, including
    exact algebraic values, rational values, infinity, and epsilon.
    Check both expression results and the three-element coefficient vector
    [a, b, c], which represents a * infinity + b + c * epsilon.

--*/
#include "api/z3.h"
#include "ast/reg_decl_plugins.h"
#include "cmd_context/cmd_context.h"
#include "opt/opt_cmds.h"
#include "opt/opt_context.h"
#include "opt/opt_curve_certificate.h"
#include "opt/opt_geometric.h"
#include "opt/opt_nlsat.h"
#include "opt/opt_search.h"
#include "parsers/smt2/smt2parser.h"
#include "smt/smt_context.h"
#include "util/common_msgs.h"
#include "util/debug.h"
#include "util/gparams.h"
#include <climits>
#include <cstring>
#include <initializer_list>
#include <iostream>
#include <sstream>

namespace {

// #12274: only (0,b,0,0) and (1,b,4,1) are possible. For b = 0 or 22,
// both contains predicates agree. Negating the xor admits both tuples.
static void check_itos_contains(unsigned b, bool negate) {
    std::ostringstream script;
    script << "(declare-const a Int)(declare-const b Int)(declare-const c Int)(declare-const d Int)"
           << "(assert (<= b " << (b == 0 ? 5 : b) << "))"
           << "(assert (and (<= 0 c) (<= c 5)))(assert (<= 0 d))"
           << "(assert " << (negate ? "(not " : "")
           << "(xor (str.contains (str.++ (str.from_int a) (str.from_int b)) (str.from_int c))"
           << "     (str.contains (str.++ (str.from_int b) (str.from_int c)) (str.from_int d)))"
           << (negate ? "))" : ")")
           << "(assert (or (and (= a 0) (= b " << b << ") (= c 0))"
           << "            (and (= a 0) (= b 1) (= c 2))"
           << "            (and (= a 0) (= b 4) (= c 1))"
           << "            (and (= a 1) (= b " << b << ") (= c 4))"
           << "            (and (= a 2) (= b 3) (= c 4))"
           << "            (and (= a 4) (= b 4) (= c 4))))"
           << "(assert (or (and (= b " << b << ") (= c 0) (= d 0))"
           << "            (and (= b " << b << ") (= c 4) (= d 1))"
           << "            (and (= b 1) (= c 0) (= d 4))"
           << "            (and (= b 1) (= c 3) (= d 1))"
           << "            (and (= b 4) (= c 0) (= d 3))))"
           << "(minimize (+ a d))(check-sat)";

    std::ostringstream out;
    cmd_context cmd;
    cmd.set_regular_stream(out);
    cmd.set_solver_factory(mk_smt_strategic_solver_factory());
    install_opt_cmds(cmd);
    std::istringstream in(script.str());
    ENSURE(parse_smt2_commands(cmd, in));
    auto* result = cmd.get_check_sat_result();
    ENSURE(result && result->status() == (negate ? l_true : l_false));
    if (!negate)
        return;

    model_ref mdl;
    result->get_model(mdl);
    ENSURE(mdl);
    ast_manager& m = cmd.m();
    arith_util arith(m);
    auto variable = [&](char const* name) {
        func_decl* decl = cmd.find_func_decl(symbol(name));
        ENSURE(decl);
        return expr_ref(m.mk_const(decl), m);
    };
    auto check_value = [&](expr* term, unsigned expected) {
        rational value;
        ENSURE(arith.is_numeral((*mdl)(term), value) && value == rational(expected));
    };
    expr_ref a = variable("a"), d = variable("d");
    check_value(a, 0);
    check_value(variable("b"), b);
    check_value(variable("c"), 0);
    check_value(d, 0);
    check_value(arith.mk_add(a, d), 0);
}

static void tst_objective_search() {
    using opt::inf_eps;
    inf_eps infinity(rational(1), inf_rational(0));
    opt::objective_search search(infinity);
    opt::maximize_result result{false, inf_eps(rational(3)), l_undef, {}};
    search.update(result);
    ENSURE(search.upper() == infinity);
    result.bound_valid = true;
    result.hint_status = l_true;
    search.update(result);
    ENSURE(search.upper() == infinity);
    result.upper_bound = rational(10);
    search.update(result);
    ENSURE(search.upper() == inf_eps(rational(10)));
    result = {false, inf_eps(rational(7)), l_false, {}};
    search.update(result);
    ENSURE(search.upper() == inf_eps(rational(7)));
    result.hint = infinity;
    search.update(result);
    ENSURE(search.upper() == inf_eps(rational(7)));

    search.enter_region(inf_eps(rational(2)));
    search.enter_region(inf_eps(rational(5)));
    search.tighten_upper(inf_eps(rational(4)));
    ENSURE(search.upper() == inf_eps(rational(5)));
    search.leave_region(l_undef);
    search.tighten_upper(inf_eps(rational(3)));
    ENSURE(search.upper() == inf_eps(rational(3)));
    search.reset_regions();
    ENSURE(search.upper() == inf_eps(rational(3)));

    for (lbool status : {l_true, l_false, l_undef}) {
        opt::objective_search trial(infinity);
        trial.enter_region(inf_eps(rational(2)));
        trial.enter_region(inf_eps(rational(1)));
        trial.leave_region(status);
        ENSURE(trial.upper() == (status == l_false ? inf_eps(rational(2)) : infinity));
        trial.leave_region(l_undef);
        ENSURE(trial.upper() == (status == l_false ? inf_eps(rational(2)) : infinity));
    }
    opt::objective_search bounded(inf_eps(rational(1)));
    bounded.enter_region(inf_eps(rational(2)));
    bounded.leave_region(l_false);
    ENSURE(bounded.upper() == inf_eps(rational(1)));

    opt::objective_search blockers(infinity);
    blockers.exclude_below(inf_eps(rational(1)));
    blockers.enter_region(inf_eps(rational(2)));
    blockers.exclude_below(inf_eps(rational(6)));
    blockers.leave_region(l_false);
    ENSURE(blockers.upper() == inf_eps(rational(6)));
    blockers.tighten_upper(inf_eps(rational(3)));
    ENSURE(blockers.upper() == inf_eps(rational(3)));
    blockers.enter_region(inf_eps(rational(10)));
    blockers.reset_regions();
    blockers.refute_region();
    ENSURE(blockers.upper() == inf_eps(rational(1)));
}

// Solve two independent maximization problems over real x and y, both under
// the constraints x <= 3 and y <= 7: first maximize x, then maximize y.
// The maxima are attained at x = 3 and y = 7; neither variable constrains
// the other, so both expected answers follow directly from the upper bounds.
//
// For each call, check that the returned maximize_result accepts the bound
// (bound_valid), reports an accepted hint (hint_status == l_true), and holds
// the exact expected value. Also check that the solver's saved objective
// value agrees and that a blocker was produced.
//
// Keep the first result while making the second call, then check its value
// and status again. This checks the new per-call ownership: maximizing y
// must not replace the retained result for x with the latest hint, 7.
static void tst_maximize_result() {
    ast_manager m;
    reg_decl_plugins(m);
    arith_util a(m);
    params_ref p;
    p.set_uint("arith.solver", 6);
    generic_model_converter fm(m, "maximize result");
    opt::opt_solver s(m, p, fm);
    expr_ref x(m.mk_const(symbol("x"), a.mk_real()), m);
    expr_ref y(m.mk_const(symbol("y"), a.mk_real()), m);
    s.assert_expr(a.mk_le(x, a.mk_numeral(rational(3), false)));
    s.assert_expr(a.mk_le(y, a.mk_numeral(rational(7), false)));
    ENSURE(s.check_sat(0, nullptr) == l_true);
    s.add_objective(to_app(x));
    s.add_objective(to_app(y));
    expr_ref blocker(m);
    auto first = s.maximize_objective(0, blocker);
    ENSURE(first.bound_valid && first.hint_status == l_true);
    ENSURE(first.hint == opt::inf_eps(rational(3)));
    ENSURE(blocker);
    ENSURE(s.saved_objective_value(0) == first.hint);
    ENSURE(s.check_sat(0, nullptr) == l_true);
    auto second = s.maximize_objective(1, blocker);
    ENSURE(second.bound_valid && second.hint_status == l_true);
    ENSURE(second.hint == opt::inf_eps(rational(7)));
    ENSURE(blocker);
    ENSURE(s.saved_objective_value(1) == second.hint);
    // A later objective must not overwrite the earlier call's result.
    ENSURE(first.bound_valid && first.hint_status == l_true);
    ENSURE(first.hint == opt::inf_eps(rational(3)));
}

// Maximize real x under 0 <= x <= 3 and x*x <= 2. The maximum is sqrt(2),
// so an arithmetic-relaxation hint above it must be rejected, not committed.
// Throw after asserting the temporary validation bound, both directly and
// inside isolated maximization. Neither internal scope may survive the throw
// or a normal rejection, and the caller's scope must still allow x = 0.
static void tst_arithmetic_scope_exits() {
    for (bool isolated : {false, true})
        for (bool interrupt : {false, true}) {
            ast_manager m;
            reg_decl_plugins(m);
            arith_util a(m);
            params_ref p;
            p.set_uint("arith.solver", 6);
            generic_model_converter fm(m, "arithmetic scopes");
            struct bound_exit_solver : opt::opt_solver {
                using opt_solver::opt_solver;
                bool armed = false;
                bool stopped = false;

                void assert_expr_core(expr* e) override {
                    opt_solver::assert_expr_core(e);
                    if (armed) {
                        armed = false;
                        stopped = true;
                        // Internal probes must not change the public assumption stack.
                        ENSURE(get_scope_level() == 1);
                        throw default_exception("arithmetic scope test");
                    }
                }
            } s(m, p, fm);
            expr_ref x(m.mk_const(symbol("x"), a.mk_real()), m);
            expr_ref zero(a.mk_numeral(rational(0), false), m);
            s.assert_expr(a.mk_le(x, a.mk_numeral(rational(3), false)));
            {
                expr_ref lhs(a.mk_mul(x, x), m);
                expr_ref rhs(a.mk_numeral(rational(2), false), m);
                s.assert_expr(a.mk_le(lhs, rhs));
            }
            solver::scoped_push caller_scope(s);
            s.assert_expr(a.mk_ge(x, zero));
            ENSURE(s.check_sat(0, nullptr) == l_true);
            model_ref baseline;
            s.get_model(baseline);
            s.add_objective(to_app(x));
            unsigned base_level = s.get_context().get_base_level();
            unsigned assertions = s.get_num_assertions();
            expr_ref blocker(m);
            auto maximize = [&]() {
                if (isolated)
                    return s.maximize_objective_isolated(0, baseline, blocker);
                auto result = s.maximize_objective(0, blocker);
                ENSURE(result.hint_status == l_false);
                return result.bound_valid;
            };
            auto ensure_scopes = [&]() {
                ENSURE(s.get_scope_level() == 1);
                ENSURE(s.get_context().get_base_level() == base_level);
                ENSURE(s.get_num_assertions() == assertions);
            };
            s.armed = interrupt;
            bool threw = false;
            try {
                ENSURE(!maximize());
            }
            catch (default_exception const& ex) {
                ENSURE(std::strcmp(ex.what(), "arithmetic scope test") == 0);
                threw = true;
            }
            ENSURE(threw == interrupt && s.stopped == interrupt);
            ensure_scopes();
            {
                solver::scoped_push check_scope(s);
                s.assert_expr(m.mk_eq(x, zero));
                ENSURE(s.check_sat(0, nullptr) == l_true);
            }
            // Retry the same objects after cleanup; the unsupported arithmetic
            // hint must still be rejected without leaving validation constraints.
            ENSURE(s.check_sat(0, nullptr) == l_true);
            ENSURE(!maximize());
            ensure_scopes();
        }
}

static void tst_isolated_maximize_assumption() {
    for (bool named : {false, true}) {
        ast_manager m;
        reg_decl_plugins(m);
        arith_util a(m);
        params_ref p;
        p.set_uint("arith.solver", 5);
        generic_model_converter fm(m, "isolated assumption");
        opt::opt_solver s(m, p, fm);
        expr_ref x(m.mk_const(symbol("x"), a.mk_real()), m);
        expr_ref b(m.mk_const(symbol("b"), m.mk_bool_sort()), m);
        expr_ref zero(a.mk_numeral(rational(0), false), m);
        if (named)
            s.assert_expr(m.mk_eq(x, zero), b);
        else
            s.assert_expr(m.mk_implies(b, m.mk_eq(x, zero)));
        expr* assumptions[] = {b};
        ENSURE(s.check_sat(named ? 0 : 1, assumptions) == l_true);
        model_ref baseline;
        s.get_model(baseline);
        // As in optsmt::setup, register objectives at the base level.
        {
            solver::scoped_push scope(s);
        }
        s.add_objective(to_app(x));
        expr_ref blocker(m);
        ENSURE(s.maximize_objective_isolated(0, baseline, blocker, named ? 0 : 1, assumptions));
        ENSURE(s.saved_objective_value(0) == opt::inf_eps(rational(0)));
    }
}

// A branch may cap x at 1 although another branch permits x > 1. Test both
// an inequality premise and a congruence equality x = y with y <= 1.
// Besides x >= 0, 0 <= y <= 1, and x^2 <= 3, the four cases assert:
//   conditional  equality  additional constraints
//   false        false     x <= 1
//   false        true      x = y
//   true         false     (b => x <= 1) && (!b => x <= 2)
//   true         true      (b => x = y)  && (!b => x = 2*y)
// Only the unconditional versions may publish 1 as a global dual bound.
static void tst_dual_bound_premises() {
    for (bool conditional : {false, true})
        for (bool equality : {false, true}) {
            ast_manager m;
            reg_decl_plugins(m);
            arith_util a(m);
            params_ref p;
            p.set_uint("arith.solver", 6);
            generic_model_converter fm(m, "dual premises");
            opt::opt_solver s(m, p, fm);
            expr_ref x(m.mk_const(symbol("x"), a.mk_real()), m);
            expr_ref y(m.mk_const(symbol("y"), a.mk_real()), m);
            expr_ref b(m.mk_const(symbol("b"), m.mk_bool_sort()), m);
            expr_ref zero(a.mk_numeral(rational(0), false), m);
            expr_ref one(a.mk_numeral(rational(1), false), m);
            expr_ref two(a.mk_numeral(rational(2), false), m);
            s.assert_expr(a.mk_ge(x, zero));
            s.assert_expr(a.mk_ge(y, zero));
            s.assert_expr(a.mk_le(y, one));
            {
                expr_ref lhs(a.mk_mul(x, x), m);
                expr_ref rhs(a.mk_numeral(rational(3), false), m);
                s.assert_expr(a.mk_le(lhs, rhs));
            }
            expr_ref cap(equality ? m.mk_eq(x, y) : a.mk_le(x, one), m);
            // With conditional=false, cap is a hard constraint and max x = 1.
            if (conditional) {
                // Worked example: conditional=true and equality=true.
                // Maximize x over real x,y and Boolean b, subject to
                //   x >= 0, 0 <= y <= 1, x^2 <= 3,
                //   (b => x = y) && (!b => x = 2*y).
                //
                // The test first assumes b=true. Then x=y <= 1, and x=y=1
                // attains the branch maximum 1.
                // Without that assumption, b=false permits x=2*y.
                // Now x=sqrt(3), y=sqrt(3)/2 is feasible and attains the
                // upper bound from x^2 <= 3. The full optimum is sqrt(3).
                // Therefore the accepted hint 1 must not be returned as a
                // global upper bound: it depends on the temporary assumption b.
                s.assert_expr(m.mk_implies(b, cap));
                {
                    expr_ref lhs(m.mk_not(b), m);
                    expr_ref rhs(equality ? m.mk_eq(x, a.mk_mul(two, y)) : a.mk_le(x, two), m);
                    s.assert_expr(m.mk_implies(lhs, rhs));
                }
            }
            else
                s.assert_expr(cap);
            // In conditional mode, select b only as a check-sat assumption.
            // Both modes yield hint 1, but only the unconditional cap is global.
            expr* assumption = b;
            ENSURE(s.check_sat(conditional ? 1 : 0, conditional ? &assumption : nullptr) == l_true);
            s.add_objective(to_app(x));
            expr_ref blocker(m);
            auto result = s.maximize_objective(0, blocker, true);
            ENSURE(result.bound_valid && result.hint == opt::inf_eps(rational(1)));
            ENSURE(result.upper_bound.has_value() == !conditional);
            if (result.upper_bound)
                ENSURE(*result.upper_bound == rational(1));
            // Drop the branch assumption: x > 1 is feasible exactly when
            // the cap was conditional, so that local bound cannot be global.
            // For example, x = 3/2 and y = 3/4 satisfy either !b branch.
            solver::scoped_push scope(s);
            s.assert_expr(a.mk_gt(x, one));
            ENSURE(s.check_sat(0, nullptr) == (conditional ? l_true : l_false));
        }
}

// Maximize x+y on [0,1]^2 intersected with x*x+y*y <= 1. The nonlinear
// optimum is sqrt(2), but the exact linear relaxation proves x+y <= 2.
// Cancel hint validation after its bound is asserted: feasibility remains
// undecided, yet the independent dual certificate must survive. Disabling
// dual bounds leaves +oo unless the caller already supplied a finite cap.
static void tst_dual_bound_cancellation() {
    for (unsigned region : {0u, 1u, 2u})
    for (unsigned probe_budget : {0u, 1u, 1000u})
    for (bool known_upper : {false, true})
    for (bool enabled : {false, true}) {
        bool conditional = region != 0;
        ast_manager m;
        reg_decl_plugins(m);
        arith_util a(m);
        opt::context ctx(m);
        params_ref p;
        p.set_uint("arith.solver", 6);
        p.set_bool("optsmt_dual_bounds", enabled);
        p.set_uint("optsmt_dual_bound_rlimit", probe_budget);
        generic_model_converter fm(m, "dual cancellation");
        struct cancel_bound_solver : opt::opt_solver {
            using opt_solver::opt_solver;
            bool armed = false;
            bool stopped = false;

            void assert_expr_core(expr* e) override {
                opt_solver::assert_expr_core(e);
                arith_util a(get_manager());
                expr *lhs, *rhs;
                rational value;
                if (armed && a.is_ge(e, lhs, rhs) && a.is_numeral(rhs, value) && value == rational(2)) {
                    armed = false;
                    stopped = true;
                    get_manager().limit().cancel();
                }
            }
        } s(m, p, fm);
        opt::optsmt optimizer(m, ctx);
        expr_ref x(m.mk_const(symbol("x"), a.mk_real()), m);
        expr_ref y(m.mk_const(symbol("y"), a.mk_real()), m);
        expr_ref zero(a.mk_numeral(rational(0), false), m);
        expr_ref one(a.mk_numeral(rational(1), false), m);
        expr_ref sum(a.mk_add(x, y), m);
        s.assert_expr(a.mk_ge(x, zero));
        s.assert_expr(a.mk_ge(y, zero));
        if (conditional) {
            expr_ref b(m.mk_const(symbol("b"), m.mk_bool_sort()), m);
            s.assert_expr(m.mk_implies(b, region == 2 ? m.mk_eq(x, y) : a.mk_le(x, one)));
            {
                expr_ref lhs1(m.mk_not(b), m);
                expr_ref rhs1(region == 2 ? m.mk_eq(x, one) : a.mk_le(x, y), m);
                s.assert_expr(m.mk_implies(lhs1, rhs1));
            }
        }
        else
            s.assert_expr(a.mk_le(x, one));
        s.assert_expr(a.mk_le(y, one));
        {
            expr_ref lhs1(a.mk_mul(x, x), m);
            expr_ref rhs1(a.mk_mul(y, y), m);
            s.assert_expr(a.mk_le(a.mk_add(lhs1, rhs1), one));
        }
        solver::scoped_push caller_scope(s);
        ENSURE(s.check_sat(0, nullptr) == l_true);
        model_ref mdl;
        s.get_model(mdl);
        ctx.set_model(mdl);
        unsigned h = optimizer.add(to_app(sum));
        optimizer.setup(s);
        optimizer.updt_params(p);
        rational initial;
        ENSURE(opt::model_value_bound(a, (*mdl)(sum), true, initial));
        optimizer.update_lower(h, opt::inf_eps(initial));
        if (known_upper)
            optimizer.update_upper(h, opt::inf_eps(rational(2)));
        auto probe_count = [&]() {
            statistics st;
            s.collect_statistics(st);
            for (unsigned i = 0; i < st.size(); ++i)
                if (std::strcmp(st.get_key(i), "opt-dual-bound-checks") == 0)
                    return st.get_uint_value(i);
            return 0u;
        };
        unsigned base_level = s.get_context().get_base_level();
        unsigned assertions = s.get_num_assertions();
        // Ignore smaller branch candidates: interrupt the query at the box
        // endpoint, after any strict probe of sum > 2 has had a chance to run.
        s.armed = true;
        ENSURE(optimizer.lex(h, true) == l_undef);
        ENSURE(s.stopped && m.limit().is_canceled());
        m.limit().reset_cancel();
        ENSURE(s.get_scope_level() == 1);
        ENSURE(s.get_context().get_base_level() == base_level);
        ENSURE(s.get_num_assertions() == assertions);
        auto lower = optimizer.get_lower(h).rational_bound();
        auto upper = optimizer.get_upper(h).rational_bound();
        ENSURE(lower.is_finite() && lower.get_rational() >= rational(0));
        ENSURE(lower.get_rational() * lower.get_rational() <= rational(2));
        bool certified = known_upper || (enabled && (!conditional || probe_budget >= 1000));
        if (certified ? upper != opt::inf_eps(rational(2)) : upper.is_finite() || !upper.is_pos())
            std::cerr << "dual bound: region=" << region << " budget=" << probe_budget
                      << " enabled=" << enabled << " upper=" << upper << "\n";
        ENSURE(certified ? upper == opt::inf_eps(rational(2)) : !upper.is_finite() && upper.is_pos());
        unsigned probes = probe_count();
        if (known_upper || !enabled || probe_budget == 0)
            ENSURE(probes == 0);
        if (conditional && !known_upper && enabled && probe_budget != 0)
            ENSURE(probes > 0);
        svector<symbol> labels;
        optimizer.get_model(mdl, labels);
        rational value;
        ENSURE(mdl && opt::model_value_bound(a, (*mdl)(sum), true, value));
        ENSURE(value == lower.get_rational());
        // Reuse after cancellation must still compute the exact optimum.
        ENSURE(optimizer.lex(h, true) == l_true);
        ENSURE(optimizer.get_lower(h).exact_finite());
        ENSURE(optimizer.get_lower(h) == optimizer.get_upper(h));
        if (certified)
            ENSURE(probe_count() == probes);
    }
}

// Interrupt the cross-branch probe itself. Its private resource budget must
// not erase an external cancellation, and neither it nor a thrown error may
// leave a strict threshold in the caller's assertions.
static void tst_dual_bound_probe_exits() {
    for (unsigned interruption : {0u, 1u, 2u, 3u}) {
        ast_manager m;
        reg_decl_plugins(m);
        arith_util a(m);
        params_ref p;
        p.set_uint("arith.solver", 6);
        generic_model_converter fm(m, "dual probe exits");
        struct probe_exit_solver : opt::opt_solver {
            using opt_solver::opt_solver;
            bool armed = false;
            unsigned interruption = 0;

            void assert_expr_core(expr* e) override {
                opt_solver::assert_expr_core(e);
                if (!armed)
                    return;
                armed = false;
                if (interruption == 2) {
                    get_manager().limit().inc(2000);
                    throw default_exception(Z3_MAX_RESOURCE_MSG);
                }
                get_manager().limit().cancel();
                if (interruption == 1)
                    throw default_exception("dual probe test");
                if (interruption == 3)
                    throw default_exception(Z3_CANCELED_MSG);
            }
        } s(m, p, fm);
        expr_ref x(m.mk_const(symbol("x"), a.mk_real()), m);
        expr_ref b(m.mk_const(symbol("b"), m.mk_bool_sort()), m);
        expr_ref zero(a.mk_numeral(rational(0), false), m);
        expr_ref one(a.mk_numeral(rational(1), false), m);
        expr_ref two(a.mk_numeral(rational(2), false), m);
        s.assert_expr(a.mk_ge(x, zero));
        s.assert_expr(a.mk_le(a.mk_mul(x, x), two));
        s.assert_expr(m.mk_implies(b, a.mk_le(x, one)));
        {
            expr_ref lhs(m.mk_not(b), m);
            expr_ref rhs(a.mk_le(x, two), m);
            s.assert_expr(m.mk_implies(lhs, rhs));
        }
        solver::scoped_push caller_scope(s);
        expr* assumption = b;
        ENSURE(s.check_sat(1, &assumption) == l_true);
        s.add_objective(to_app(x));
        unsigned base_level = s.get_context().get_base_level();
        unsigned assertions = s.get_num_assertions();
        s.armed = true;
        s.interruption = interruption;
        expr_ref blocker(m);
        bool threw = false;
        try {
            auto result = s.maximize_objective(0, blocker, true);
            ENSURE(!result.upper_bound);
            ENSURE(result.bound_valid == (interruption == 2));
        }
        catch (default_exception const& ex) {
            ENSURE(std::strcmp(ex.what(), "dual probe test") == 0);
            threw = true;
        }
        ENSURE(threw == (interruption == 1) && !s.armed);
        ENSURE(m.limit().is_canceled() == (interruption != 2));
        m.limit().reset_cancel();
        ENSURE(s.get_scope_level() == 1);
        ENSURE(s.get_context().get_base_level() == base_level);
        ENSURE(s.get_num_assertions() == assertions);
        {
            solver::scoped_push scope(s);
            s.assert_expr(m.mk_eq(x, zero));
            ENSURE(s.check_sat(0, nullptr) == l_true);
        }
        ENSURE(s.check_sat(1, &assumption) == l_true);
        auto result = s.maximize_objective(0, blocker, true);
        ENSURE(result.bound_valid && !result.upper_bound);
    }
}

static void tst_geometric_step() {
    opt::geometric_step step;
    ENSURE(step.value() == rational(1));

    // The first doubling takes two eligible rounds, the next takes three,
    // then four, then five. A full reset must restart that same sequence.
    for (unsigned repeat = 0; repeat < 2; ++repeat) {
        for (unsigned expected : {1u, 2u, 2u, 2u, 4u, 4u, 4u, 4u, 8u, 8u, 8u, 8u, 8u, 16u}) {
            step.update(true);
            ENSURE(step.value() == rational(expected));
        }
        step.reset();
        ENSURE(step.value() == rational(1));
    }

    // Turning growth off must not erase a round already counted toward doubling.
    step.update(true);
    step.update(false);
    ENSURE(step.value() == rational(1));
    step.update(true);
    ENSURE(step.value() == rational(2));

    // Keep the count of earlier doublings too. After growth is turned back on,
    // the next doubling still needs three rounds in total, then four.
    step.update(true);
    step.update(false);
    step.update(false);
    ENSURE(step.value() == rational(1));
    for (unsigned expected : {1u, 2u, 2u, 2u, 2u, 4u}) {
        step.update(true);
        ENSURE(step.value() == rational(expected));
    }

    // Unlike turning growth off, a failed larger trial clears both counters.
    step.update(true);
    step.reset();
    step.reset();
    step.update(true);
    ENSURE(step.value() == rational(1));
    step.update(true);
    ENSURE(step.value() == rational(2));

    // The step remains an exact rational even after it outgrows a machine word.
    step.reset();
    rational expected(1);
    for (unsigned doubles = 0; doubles < 70; ++doubles) {
        for (unsigned round = 0; round < doubles + 1; ++round) {
            step.update(true);
            ENSURE(step.value() == expected);
        }
        step.update(true);
        expected *= rational(2);
        ENSURE(step.value() == expected);
    }
    step.update(false);
    ENSURE(step.value() == rational(1));
    step.reset();
    step.update(true);
    ENSURE(step.value() == rational(1));
    step.update(true);
    ENSURE(step.value() == rational(2));
}

// Own a separate C API context for each test and pin the optimizer settings.
struct opt_fixture {
    Z3_context ctx;
    Z3_optimize opt;

    opt_fixture(char const* priority = "lex", unsigned rounds = 64, bool nlsat = true,
                unsigned supremum_rlimit = 100000, char const* engine = "basic") {
        Z3_config cfg = Z3_mk_config();
        ctx = Z3_mk_context(cfg);
        Z3_del_config(cfg);
        Z3_set_error_handler(ctx, [](Z3_context, Z3_error_code) {});
        opt = Z3_mk_optimize(ctx);
        // Keep the optimizer alive for this fixture; the destructor releases it.
        Z3_optimize_inc_ref(ctx, opt);
        Z3_params p = Z3_mk_params(ctx);
        // Parameter sets need reference counting even with Z3_mk_context.
        // Hold p while filling it and applying its settings to the optimizer.
        Z3_params_inc_ref(ctx, p);
        Z3_params_set_symbol(ctx, p, symbol("priority"), symbol(priority));
        Z3_params_set_symbol(ctx, p, symbol("optsmt_engine"), symbol(engine));
        Z3_params_set_bool(ctx, p, symbol("optsmt_nlsat"), nlsat);
        Z3_params_set_uint(ctx, p, symbol("optsmt_bisect_rounds"), rounds);
        // Bound the extra finite-limit proof independently of the overall work limit.
        Z3_params_set_uint(ctx, p, symbol("optsmt_nlsat_supremum_rlimit"), supremum_rlimit);
        Z3_params_set_uint(ctx, p, symbol("smt.arith.solver"), std::strcmp(engine, "symba") == 0 ? 5 : 6);
        // Limit solver work without counting time spent paused in the debugger.
        Z3_params_set_uint(ctx, p, symbol("timeout"), 0);
        Z3_params_set_uint(ctx, p, symbol("rlimit"), 1000000);
        // The optimizer copies the settings; it does not take ownership of p.
        Z3_optimize_set_params(ctx, opt, p);
        ENSURE(Z3_get_error_code(ctx) == Z3_OK);
        // Release our reference to the temporary set; opt keeps the copied settings.
        Z3_params_dec_ref(ctx, p);
    }

    ~opt_fixture() {
        // Balance the constructor's reference before deleting the context.
        Z3_optimize_dec_ref(ctx, opt);
        Z3_del_context(ctx);
    }

    opt_fixture(opt_fixture const&) = delete;
    opt_fixture& operator=(opt_fixture const&) = delete;

    Z3_symbol symbol(char const* name) { return Z3_mk_string_symbol(ctx, name); }
    Z3_ast real(char const* name) { return Z3_mk_const(ctx, symbol(name), Z3_mk_real_sort(ctx)); }
    Z3_ast num(int n, int d = 1) { return Z3_mk_real(ctx, n, d); }
    Z3_ast sum(Z3_ast a, Z3_ast b) {
        Z3_ast args[] = {a, b};
        return Z3_mk_add(ctx, 2, args);
    }
    Z3_ast sub(Z3_ast a, Z3_ast b) {
        Z3_ast args[] = {a, b};
        return Z3_mk_sub(ctx, 2, args);
    }
    Z3_ast square(Z3_ast a) {
        Z3_ast args[] = {a, a};
        return Z3_mk_mul(ctx, 2, args);
    }
    void add(Z3_ast a) {
        Z3_optimize_assert(ctx, opt, a);
        ENSURE(Z3_get_error_code(ctx) == Z3_OK);
    }
    unsigned objective(Z3_ast a, bool maximize = true) {
        // Register an objective; this does not run the optimizer.
        unsigned h = maximize ? Z3_optimize_maximize(ctx, opt, a) : Z3_optimize_minimize(ctx, opt, a);
        ENSURE(Z3_get_error_code(ctx) == Z3_OK);
        return h;
    }
    Z3_lbool check() {
        // This is the solving call; objective registration and bound getters do not solve.
        // In box mode, subsequent calls enumerate the already optimized models.
        Z3_lbool r = Z3_optimize_check(ctx, opt, 0, nullptr);
        ENSURE(Z3_get_error_code(ctx) == Z3_OK);
        return r;
    }
};

// Construct sqrt(2), or another positive root of 2, independently of Optimize.
static Z3_ast root(opt_fixture& f, unsigned degree = 2) {
    Z3_ast r = Z3_algebraic_root(f.ctx, f.num(2), degree);
    ENSURE(r && Z3_is_algebraic_number(f.ctx, r));
    ENSURE(Z3_algebraic_is_pos(f.ctx, r));
    ENSURE(Z3_algebraic_eq(f.ctx, Z3_algebraic_power(f.ctx, r, degree), f.num(2)));
    return r;
}

// Build offset +/- sqrt(2) without introducing a rational approximation.
static Z3_ast shifted_root(opt_fixture& f, Z3_ast offset, bool positive) {
    return positive ? Z3_algebraic_add(f.ctx, offset, root(f)) :
                      Z3_algebraic_sub(f.ctx, offset, root(f));
}

// Check exact equality and whether each value is rational or irrational algebraic.
static void ensure_value(opt_fixture& f, Z3_ast actual, Z3_ast expected) {
    ENSURE(actual && Z3_algebraic_is_value(f.ctx, actual));
    ENSURE(Z3_is_algebraic_number(f.ctx, actual) == Z3_is_algebraic_number(f.ctx, expected));
    ENSURE(Z3_algebraic_eq(f.ctx, actual, expected));
}

// Check the numeral's sort independently of its value.
static void ensure_sort(opt_fixture& f, Z3_ast a, Z3_sort_kind kind) {
    ENSURE(Z3_get_sort_kind(f.ctx, Z3_get_sort(f.ctx, a)) == kind);
}

// Read a bound from the latest optimization result; this call does not solve.
static Z3_ast scalar_bound(opt_fixture& f, unsigned h, bool lower) {
    Z3_ast r = lower ? Z3_optimize_get_lower(f.ctx, f.opt, h) :
                       Z3_optimize_get_upper(f.ctx, f.opt, h);
    ENSURE(r && Z3_get_error_code(f.ctx) == Z3_OK);
    return r;
}

// Check the [infinity, finite value, epsilon] coefficients and their numeral sorts.
static void ensure_vector(opt_fixture& f, unsigned h, bool lower, int infinity,
                          Z3_ast finite, int epsilon, Z3_sort_kind finite_sort) {
    Z3_ast_vector v = lower ? Z3_optimize_get_lower_as_vector(f.ctx, f.opt, h) :
                              Z3_optimize_get_upper_as_vector(f.ctx, f.opt, h);
    ENSURE(v && Z3_get_error_code(f.ctx) == Z3_OK);
    Z3_ast_vector_inc_ref(f.ctx, v);
    ENSURE(Z3_ast_vector_size(f.ctx, v) == 3);
    ensure_value(f, Z3_ast_vector_get(f.ctx, v, 0), f.num(infinity));
    ensure_value(f, Z3_ast_vector_get(f.ctx, v, 1), finite);
    ensure_value(f, Z3_ast_vector_get(f.ctx, v, 2), f.num(epsilon));
    ensure_sort(f, Z3_ast_vector_get(f.ctx, v, 0), Z3_INT_SORT);
    ensure_sort(f, Z3_ast_vector_get(f.ctx, v, 1), finite_sort);
    ensure_sort(f, Z3_ast_vector_get(f.ctx, v, 2), Z3_INT_SORT);
    Z3_ast_vector_dec_ref(f.ctx, v);
}

// The box-constrained four-dimensional sphere has max sum = sqrt(8).
// Under a fixed work budget retain the exact relaxation bound sum <= 4,
// including offset/sign conversion in both scalar and coefficient-vector APIs.
static void tst_dual_bound_api() {
    for (bool conditional : {false, true})
    for (bool maximize : {false, true}) {
        opt_fixture f;
        Z3_params p = Z3_mk_params(f.ctx);
        Z3_params_inc_ref(f.ctx, p);
        Z3_params_set_uint(f.ctx, p, f.symbol("rlimit"), 20000);
        Z3_optimize_set_params(f.ctx, f.opt, p);
        Z3_params_dec_ref(f.ctx, p);
        Z3_ast sum = f.num(0), squares = f.num(0);
        for (char const* name : {"x", "y", "z", "w"}) {
            Z3_ast x = f.real(name);
            f.add(Z3_mk_ge(f.ctx, x, f.num(0)));
            if (conditional && std::strcmp(name, "x") == 0) {
                Z3_ast b = Z3_mk_const(f.ctx, f.symbol("b"), Z3_mk_bool_sort(f.ctx));
                f.add(Z3_mk_implies(f.ctx, b, Z3_mk_le(f.ctx, x, f.num(1))));
                f.add(Z3_mk_implies(f.ctx, Z3_mk_not(f.ctx, b), Z3_mk_le(f.ctx, x, f.real("y"))));
            }
            else
                f.add(Z3_mk_le(f.ctx, x, f.num(1)));
            sum = f.sum(sum, x);
            squares = f.sum(squares, f.square(x));
        }
        f.add(Z3_mk_le(f.ctx, squares, f.num(2)));
        unsigned h = f.objective(maximize ? f.sum(f.num(7), sum) : f.sub(f.num(7), sum), maximize);
        ENSURE(f.check() == Z3_L_UNDEF);
        Z3_ast bound = f.num(maximize ? 11 : 3);
        ensure_value(f, scalar_bound(f, h, !maximize), bound);
        ensure_vector(f, h, !maximize, 0, bound, 0, Z3_INT_SORT);
        Z3_ast optimum = Z3_algebraic_root(f.ctx, f.num(8), 2);
        optimum = maximize ? Z3_algebraic_add(f.ctx, f.num(7), optimum) :
                             Z3_algebraic_sub(f.ctx, f.num(7), optimum);
        ENSURE(Z3_algebraic_le(f.ctx, scalar_bound(f, h, true), optimum));
        ENSURE(Z3_algebraic_le(f.ctx, optimum, scalar_bound(f, h, false)));
    }
    // Exhaust the exact-cell fallback while a finite bracket is already known.
    // Algebraic cancellation must remain UNKNOWN with bounds, not an API error.
    opt_fixture f;
    Z3_params p = Z3_mk_params(f.ctx);
    Z3_params_inc_ref(f.ctx, p);
    Z3_params_set_uint(f.ctx, p, f.symbol("rlimit"), 2000);
    Z3_optimize_set_params(f.ctx, f.opt, p);
    Z3_params_dec_ref(f.ctx, p);
    Z3_ast x = f.real("x");
    f.add(Z3_mk_ge(f.ctx, x, f.num(0)));
    f.add(Z3_mk_le(f.ctx, x, f.num(2)));
    f.add(Z3_mk_le(f.ctx, f.square(x), f.num(2)));
    unsigned h = f.objective(x);
    ENSURE(f.check() == Z3_L_UNDEF);
    Z3_ast hi = scalar_bound(f, h, false);
    ENSURE(Z3_algebraic_is_value(f.ctx, hi));
    ENSURE(Z3_algebraic_le(f.ctx, root(f), hi));
    ENSURE(Z3_algebraic_le(f.ctx, hi, f.num(2)));

    // Cross-branch probes can leave the enclosing budget exhausted during
    // the next arithmetic maximization. Model evaluation must not turn that
    // interruption into an API error.
    for (char const* constraints : {
            "(assert (and (>= x 0) (>= y 0) (<= y 2) (< (* x x) 2)"
            " (=> b (<= x 2)) (=> (not b) (<= x y))))",
            "(assert (and (> x 0) (> y 0) (= (* x y) 1) (=> b (<= x 1))))"}) {
        opt_fixture interrupted;
        Z3_params params = Z3_mk_params(interrupted.ctx);
        Z3_params_inc_ref(interrupted.ctx, params);
        Z3_params_set_uint(interrupted.ctx, params, interrupted.symbol("rlimit"), 2000);
        Z3_optimize_set_params(interrupted.ctx, interrupted.opt, params);
        Z3_params_dec_ref(interrupted.ctx, params);
        std::string problem = "(declare-const x Real)(declare-const y Real)(declare-const b Bool)";
        problem += constraints;
        problem += "(maximize x)";
        Z3_optimize_from_string(interrupted.ctx, interrupted.opt, problem.c_str());
        ENSURE(Z3_get_error_code(interrupted.ctx) == Z3_OK);
        ENSURE(interrupted.check() == Z3_L_UNDEF);
        // An incomplete internal probe may leave the generic "unknown" reason.
        char const* reason = Z3_optimize_get_reason_unknown(interrupted.ctx, interrupted.opt);
        ENSURE(reason && reason[0]);
        ENSURE(Z3_get_error_code(interrupted.ctx) == Z3_OK);
        ENSURE(Z3_algebraic_is_value(interrupted.ctx, scalar_bound(interrupted, 0, true)));
        ENSURE(scalar_bound(interrupted, 0, false));
    }
}

// All four getters must agree on an attained finite optimum.
static void ensure_finite_bounds(opt_fixture& f, unsigned h, Z3_ast expected,
                                 Z3_sort_kind kind = Z3_REAL_SORT) {
    for (bool lower : {true, false}) {
        Z3_ast b = scalar_bound(f, h, lower);
        ensure_value(f, b, expected);
        ensure_sort(f, b, kind);
        ensure_vector(f, h, lower, 0, expected, 0, kind);
    }
}

// An open scalar bound is finite +/- epsilon, not an algebraic numeral.
// Check its exact finite part and epsilon sign in all four getters.
static void ensure_open_bounds(opt_fixture& f, unsigned h, Z3_ast finite, int epsilon,
                               Z3_sort_kind finite_sort = Z3_REAL_SORT) {
    ENSURE(epsilon == -1 || epsilon == 1);
    Z3_ast ep = f.real("epsilon");
    Z3_ast expected = epsilon < 0 ? f.sub(finite, ep) : f.sum(finite, ep);
    for (bool lower : {true, false}) {
        Z3_ast b = scalar_bound(f, h, lower);
        ENSURE(!Z3_algebraic_is_value(f.ctx, b));
        ensure_sort(f, b, Z3_REAL_SORT);
        Z3_ast same = Z3_simplify(f.ctx, Z3_mk_eq(f.ctx, b, expected));
        ENSURE(Z3_get_bool_value(f.ctx, same) == Z3_L_TRUE);
        ensure_vector(f, h, lower, 0, finite, epsilon, finite_sort);
    }
}

// Check that the witness actually attains the independently computed optimum.
static void ensure_model_value(opt_fixture& f, Z3_ast objective, Z3_ast expected) {
    Z3_model m = Z3_optimize_get_model(f.ctx, f.opt);
    ENSURE(m);
    Z3_model_inc_ref(f.ctx, m);
    Z3_ast value = nullptr;
    ENSURE(Z3_model_eval(f.ctx, m, objective, true, &value));
    ensure_value(f, value, expected);
    Z3_model_dec_ref(f.ctx, m);
}

// A model for an open optimum must satisfy every hard assertion and remain
// strictly on the feasible side of the limit, rather than attain that limit.
static void ensure_open_model(opt_fixture& f, Z3_ast objective, Z3_ast limit, bool maximize) {
    Z3_model m = Z3_optimize_get_model(f.ctx, f.opt);
    ENSURE(m);
    Z3_model_inc_ref(f.ctx, m);
    Z3_ast_vector hard = Z3_optimize_get_assertions(f.ctx, f.opt);
    ENSURE(hard);
    Z3_ast_vector_inc_ref(f.ctx, hard);
    Z3_ast value = nullptr;
    for (unsigned i = 0; i < Z3_ast_vector_size(f.ctx, hard); ++i) {
        ENSURE(Z3_model_eval(f.ctx, m, Z3_ast_vector_get(f.ctx, hard, i), true, &value));
        ENSURE(Z3_get_bool_value(f.ctx, value) == Z3_L_TRUE);
    }
    ENSURE(Z3_model_eval(f.ctx, m, objective, true, &value));
    ENSURE(Z3_algebraic_is_value(f.ctx, value));
    ENSURE(maximize ? Z3_algebraic_lt(f.ctx, value, limit) : Z3_algebraic_gt(f.ctx, value, limit));
    Z3_ast_vector_dec_ref(f.ctx, hard);
    Z3_model_dec_ref(f.ctx, m);
}

// Maximize and minimize offset +/- x over x^2 <= 2. All four bound getters
// and the witness must give the corresponding exact shifted root.
static void tst_signed_offsets() {
    struct objective_case { int numerator, denominator; bool negate; };
    // x - 3/2 has a negative maximum as well as a negative minimum.
    objective_case const cases[] = {{0, 1, false}, {3, 1, false}, {3, 1, true}, {-3, 2, false}};
    for (auto const& t : cases) {
        for (bool maximize : {true, false}) {
            opt_fixture f;
            Z3_ast x = f.real("x");
            f.add(Z3_mk_le(f.ctx, f.square(x), f.num(2)));
            Z3_ast offset = f.num(t.numerator, t.denominator);
            Z3_ast objective = t.negate ? f.sub(offset, x) : f.sum(x, offset);
            unsigned h = f.objective(objective, maximize);
            // Run optimization for this objective, sign, and offset.
            ENSURE(f.check() == Z3_L_TRUE);
            // The shifted root is checked algebraically, not through a rounded display.
            Z3_ast expected = shifted_root(f, offset, maximize);
            ensure_finite_bounds(f, h, expected);
            ensure_model_value(f, objective, expected);
        }
    }
}

// Exercise both signs of sqrt(2) from inside and outside the parabola,
// followed by integral finite limits 2, -2, and 0 with Int vector entries.
static void tst_open_bounds() {
    for (bool outside : {false, true}) {
        for (bool maximize : {true, false}) {
            opt_fixture f("lex", 8);
            Z3_ast x = f.real("x");
            f.add(outside ? Z3_mk_gt(f.ctx, f.square(x), f.num(2)) :
                            Z3_mk_lt(f.ctx, f.square(x), f.num(2)));
            if (outside)
                f.add(maximize ? Z3_mk_lt(f.ctx, x, f.num(0)) : Z3_mk_gt(f.ctx, x, f.num(0)));
            unsigned h = f.objective(x, maximize);
            // Optimize a single open objective; its internal commitment must be skipped.
            ENSURE(f.check() == Z3_L_TRUE);
            Z3_ast limit = shifted_root(f, f.num(0), maximize != outside);
            ensure_open_bounds(f, h, limit, maximize ? -1 : 1);
            ensure_open_model(f, x, limit, maximize);
        }
    }
    for (int limit : {2, -2, 0}) {
        opt_fixture f("lex", 8);
        Z3_ast x = f.real("x");
        if (limit > 0) {
            // A disconnected feasible set still approaches 2 from below.
            f.add(Z3_mk_lt(f.ctx, f.square(x), f.num(4)));
            f.add(Z3_mk_ge(f.ctx, f.square(f.sub(x, f.num(1))), f.num(1, 4)));
        }
        else {
            f.add(Z3_mk_gt(f.ctx, f.square(x), f.num(limit * limit)));
            f.add(Z3_mk_lt(f.ctx, x, f.num(0)));
        }
        unsigned h = f.objective(x);
        // Optimize the nonlinear problem with a rational, unattained finite limit.
        ENSURE(f.check() == Z3_L_TRUE);
        ensure_open_bounds(f, h, f.num(limit), -1, Z3_INT_SORT);
        ensure_open_model(f, x, f.num(limit), true);
    }
}

// Cover shifted/scaled limits, a cubic root, a coupled disk objective, and
// a quadratic infimum whose quantified certificate needs a larger budget.
static void tst_open_polynomial_objectives() {
    struct objective_case { int scale, numerator, denominator; };
    objective_case const cases[] = {{1, 3, 1}, {2, 3, 1}, {-1, 3, 1}, {1, -3, 2}};
    for (auto const& t : cases) {
        for (bool maximize : {true, false}) {
            opt_fixture f("lex", 8);
            Z3_ast x = f.real("x");
            f.add(Z3_mk_lt(f.ctx, f.square(x), f.num(2)));
            Z3_ast offset = f.num(t.numerator, t.denominator);
            Z3_ast factors[] = {f.num(t.scale), x};
            Z3_ast objective = f.sum(Z3_mk_mul(f.ctx, 2, factors), offset);
            unsigned h = f.objective(objective, maximize);
            // Optimize each sign, scale, and offset without rounding the finite part.
            ENSURE(f.check() == Z3_L_TRUE);
            Z3_ast radius = Z3_algebraic_mul(f.ctx, f.num(t.scale < 0 ? -t.scale : t.scale), root(f));
            Z3_ast limit = maximize ? Z3_algebraic_add(f.ctx, offset, radius) :
                                      Z3_algebraic_sub(f.ctx, offset, radius);
            ensure_open_bounds(f, h, limit, maximize ? -1 : 1);
            ensure_open_model(f, objective, limit, maximize);
        }
    }
    {
        opt_fixture f("lex", 8);
        Z3_ast x = f.real("x");
        Z3_ast factors[] = {x, x, x};
        f.add(Z3_mk_lt(f.ctx, Z3_mk_mul(f.ctx, 3, factors), f.num(2)));
        unsigned h = f.objective(x);
        // Optimize x^3 < 2 to obtain cubert(2) - epsilon.
        ENSURE(f.check() == Z3_L_TRUE);
        ensure_open_bounds(f, h, root(f, 3), -1);
        ensure_open_model(f, x, root(f, 3), true);
    }
    {
        opt_fixture f("lex", 8);
        Z3_ast x = f.real("x"), y = f.real("y");
        f.add(Z3_mk_lt(f.ctx, f.sum(f.square(x), f.square(y)), f.num(1)));
        Z3_ast objective = f.sum(x, y);
        unsigned h = f.objective(objective);
        // Optimize over the open unit disk; the limit of x+y is sqrt(2).
        ENSURE(f.check() == Z3_L_TRUE);
        ensure_open_bounds(f, h, root(f), -1);
        ensure_open_model(f, objective, root(f), true);
    }
    {
        opt_fixture f("lex", 8, true, 1000000);
        Z3_ast x = f.real("x"), y = f.real("y");
        f.add(Z3_mk_gt(f.ctx, f.sum(x, y), f.num(1)));
        Z3_ast objective = f.sum(f.square(x), f.square(y));
        unsigned h = f.objective(objective, false);
        // Minimize x^2+y^2 with the larger private proof budget to certify 1/2+epsilon.
        ENSURE(f.check() == Z3_L_TRUE);
        ensure_open_bounds(f, h, f.num(1, 2), 1);
        ensure_open_model(f, objective, f.num(1, 2), false);
    }
}

// A fixed soft cost precedes max(x), min(x+3), testing handle remapping.
// Lex fixes x at sqrt(2); box minimizes x+3 independently to 3-sqrt(2).
static void tst_multiobjective(bool box) {
    opt_fixture f(box ? "box" : "lex");
    Z3_ast x = f.real("x");
    f.add(Z3_mk_le(f.ctx, f.square(x), f.num(2)));
    Z3_ast p = Z3_mk_const(f.ctx, f.symbol("p"), Z3_mk_bool_sort(f.ctx));
    f.add(Z3_mk_not(f.ctx, p));
    // A soft objective makes public handles differ from the optsmt indices.
    unsigned soft = Z3_optimize_assert_soft(f.ctx, f.opt, p, "5/2", f.symbol("cost"));
    unsigned hi = f.objective(x);
    Z3_ast shifted = f.sum(x, f.num(3));
    unsigned lo = f.objective(shifted, false);
    ENSURE(soft == 0 && hi == 1 && lo == 2);
    // Optimize the full objective list under the selected priority.
    ENSURE(f.check() == Z3_L_TRUE);
    Z3_ast high_value = root(f);
    Z3_ast low_value = shifted_root(f, f.num(3), !box);
    auto ensure_bounds = [&]() {
        ensure_finite_bounds(f, soft, f.num(5, 2));
        ensure_finite_bounds(f, hi, high_value);
        ensure_finite_bounds(f, lo, low_value);
    };
    ensure_bounds();
    if (box) {
        // These checks select cached box models rather than optimizing again.
        // Selecting a model must not overwrite another objective's value.
        ENSURE(f.check() == Z3_L_TRUE);
        ensure_model_value(f, x, high_value);
        ensure_bounds();
        ENSURE(f.check() == Z3_L_TRUE);
        ensure_model_value(f, shifted, low_value);
        ensure_bounds();
        ENSURE(f.check() == Z3_L_FALSE);
    }
    else {
        ensure_model_value(f, x, high_value);
        ensure_model_value(f, shifted, low_value);
    }
}

// set-option assigns the global parameter auto_config; later tests in this
// process create contexts that read it.
struct scoped_auto_config {
    std::string saved = gparams::get_value("auto_config");
    ~scoped_auto_config() { gparams::set("auto_config", saved.c_str()); }
};

static void tst_ufidl_offset_objective() {
    cmd_context cmd;
    std::ostringstream output;
    cmd.set_regular_stream(output);
    install_opt_cmds(cmd);
    std::istringstream input(R"(
(set-logic QF_UFIDL)
(declare-const x Int)
(assert (or (= x 0) (= x 1) (= x 2) (= x 3) (= x 4)
            (= x 5) (= x 6) (= x 7) (= x 8) (= x 9)))
(minimize (+ x 5))
(check-sat)
(get-objectives)
(get-value (x))
)");
    ENSURE(parse_smt2_commands(cmd, input));
    ENSURE(output.str() == "sat\n(objectives\n ((+ x 5) 5)\n)\n((x 0))\n");
}

static void tst_ufidl_scaled_objective() {
    scoped_auto_config restore_auto_config;
    struct scoped_arith_solver {
        std::string saved = gparams::get_value("smt.arith.solver");
        ~scoped_arith_solver() { gparams::set("smt.arith.solver", saved.c_str()); }
    } restore_arith_solver;
    char const* script = R"(
(set-logic QF_UFIDL)
(declare-const x Int)
(assert (or (and (>= x 0) (<= x 1))
            (and (>= x 2) (<= x 3))
            (and (>= x 4) (<= x 5))
            (and (>= x 6) (<= x 7))
            (and (>= x 8) (<= x 9))))
(maximize (* 2 x))
(check-sat)
(get-objectives)
(get-value (x))
)";
    auto check = [&]() {
        cmd_context cmd;
        std::ostringstream output;
        cmd.set_regular_stream(output);
        install_opt_cmds(cmd);
        std::istringstream input(script);
        ENSURE(parse_smt2_commands(cmd, input));
        ENSURE(output.str() == "sat\n(objectives\n ((* 2 x) 18)\n)\n((x 9))\n");
    };
    gparams::set("auto_config", "true");
    check();
    gparams::set("auto_config", "false");
    for (char const* solver : {"1", "3"}) {
        gparams::set("smt.arith.solver", solver);
        check();
    }
}

static void tst_labels_after_maximize() {
    scoped_auto_config restore_auto_config;
    // The search cannot improve on the model of the initial check here, so
    // the reported model is that base model. Its labels must come with it:
    // optsmt used to return the base model with an empty label list, which
    // replaced the labels the context had recorded for it.
    char const* input =
        "(set-option :auto_config false)\n"
        "(declare-fun x () Int)\n"
        "(declare-fun f (Int) Bool)\n"
        "(declare-fun l1 () Bool)\n"
        "(declare-fun l2 () Bool)\n"
        "(declare-fun l3 () Bool)\n"
        "(declare-fun l4 () Bool)\n"
        "(assert (not\n"
        "  (let ((ok (=> (! (and l1 true) :lblpos L1) (! (or l2 (f x)) :lblneg L2))))\n"
        "    (=> (! (and l3 true) :lblpos L3)\n"
        "        (and (=> (= x 2) ok) (=> (= x 1) (=> (! (and l4 true) :lblpos L4) ok)))))))\n"
        "(maximize x)\n"
        "(check-sat)\n";
    cmd_context cmd(false);
    install_opt_cmds(cmd);
    std::istringstream is(input);
    VERIFY(parse_smt2_commands(cmd, is));
    check_sat_result* result = cmd.get_check_sat_result();
    ENSURE(result && result->status() == l_true);
    svector<symbol> labels;
    result->get_labels(labels);
    for (char const* name : {"L1", "L2", "L3"})
        ENSURE(labels.contains(symbol(name)));
    ENSURE(!labels.contains(symbol("L4")));
}

// For x >= 0, y >= 0, x + y <= 5, lexicographic maximization gives (5, 0).
// Box optimization instead gives max(x) = max(y) = 5 in different models.
// Call optsmt directly: the public context also fixes earlier objectives,
// which could hide a missing constraint in optsmt::lex itself.
static void tst_lex_box_search() {
    ast_manager m;
    reg_decl_plugins(m);
    arith_util a(m);
    opt::context ctx(m);
    params_ref p;
    p.set_uint("arith.solver", 6);
    generic_model_converter fm(m, "lex and box");
    struct solver_with_unknown : opt::opt_solver {
        using opt_solver::opt_solver;
        bool unknown_on_next_check = false;

        lbool check_sat_core2(unsigned n, expr* const* assumptions) override {
            if (unknown_on_next_check) {
                unknown_on_next_check = false;
                return l_undef;
            }
            return opt_solver::check_sat_core2(n, assumptions);
        }
    } s(m, p, fm);
    opt::optsmt optimizer(m, ctx);
    expr_ref x(m.mk_const(symbol("x"), a.mk_real()), m);
    expr_ref y(m.mk_const(symbol("y"), a.mk_real()), m);
    expr_ref zero(a.mk_numeral(rational(0), false), m);
    s.assert_expr(a.mk_ge(x, zero));
    s.assert_expr(a.mk_ge(y, zero));
    solver::scoped_push problem_scope(s);
    {
        expr_ref lhs(a.mk_add(x, y), m);
        expr_ref rhs(a.mk_numeral(rational(5), false), m);
        s.assert_expr(a.mk_le(lhs, rhs));
    }
    ENSURE(s.check_sat(0, nullptr) == l_true);
    model_ref mdl;
    s.get_model(mdl);
    ctx.set_model(mdl);
    unsigned first = optimizer.add(to_app(x));
    unsigned second = optimizer.add(to_app(y));
    optimizer.setup(s);
    optimizer.updt_params(p);
    rational initial_x, initial_y;
    ENSURE(a.is_numeral((*mdl)(x), initial_x));
    ENSURE(a.is_numeral((*mdl)(y), initial_y));
    optimizer.update_lower(first, opt::inf_eps(initial_x));
    optimizer.update_lower(second, opt::inf_eps(initial_y));
    unsigned assertions = s.get_num_assertions();
    auto ensure_problem_unchanged = [&]() {
        ENSURE(s.get_scope_level() == 1);
        ENSURE(s.get_num_assertions() == assertions);
    };
    auto ensure_bounds = [&](unsigned h, int expected) {
        ENSURE(optimizer.get_lower(h).rational_bound() == opt::inf_eps(rational(expected)));
        ENSURE(optimizer.get_upper(h).rational_bound() == opt::inf_eps(rational(expected)));
    };
    auto ensure_model = [&](model* witness, int expected_x, int expected_y) {
        ENSURE(witness);
        rational q;
        ENSURE(a.is_numeral((*witness)(x), q) && q == rational(expected_x));
        ENSURE(a.is_numeral((*witness)(y), q) && q == rational(expected_y));
    };

    // An unfinished first objective must not erase the later model-derived bound.
    s.unknown_on_next_check = true;
    ENSURE(optimizer.lex(first, true) == l_undef);
    ENSURE(!s.unknown_on_next_check);
    ENSURE(optimizer.get_lower(second).rational_bound() == opt::inf_eps(initial_y));
    ensure_problem_unchanged();

    // Success clears the later lower bound. The next call must fix x = 5
    // while optimizing y, even though the first call's solver scope is gone.
    ENSURE(optimizer.lex(first, true) == l_true);
    ensure_bounds(first, 5);
    ENSURE(!optimizer.get_lower(second).is_finite());
    ENSURE(optimizer.get_lower(second).rational_bound().is_neg());
    ensure_problem_unchanged();
    ENSURE(optimizer.lex(second, true) == l_true);
    ensure_bounds(first, 5);
    ensure_bounds(second, 0);
    svector<symbol> labels;
    optimizer.get_model(mdl, labels);
    ensure_model(mdl.get(), 5, 0);
    ensure_problem_unchanged();

    // Reuse the same solver in box mode. Neither objective may be constrained
    // by the other's optimum, and each cached model must attain its own bound.
    ENSURE(optimizer.box() == l_true);
    ensure_bounds(first, 5);
    ensure_bounds(second, 5);
    ensure_model(optimizer.get_model(first), 5, 0);
    ensure_model(optimizer.get_model(second), 0, 5);
    ensure_problem_unchanged();
}

// Earlier open lex objectives conservatively stop before later objectives.
// Last-lex and independent box objectives succeed, also with a preceding soft handle.
static void tst_open_multiobjective(bool box, bool open_first, bool with_soft) {
    opt_fixture f(box ? "box" : "lex", 8);
    Z3_ast x = f.real("x"), y = f.real("y");
    f.add(Z3_mk_lt(f.ctx, f.square(x), f.num(2)));
    f.add(Z3_mk_le(f.ctx, y, f.num(3)));
    unsigned soft = UINT_MAX;
    if (with_soft) {
        Z3_ast p = Z3_mk_const(f.ctx, f.symbol("p"), Z3_mk_bool_sort(f.ctx));
        f.add(Z3_mk_not(f.ctx, p));
        soft = Z3_optimize_assert_soft(f.ctx, f.opt, p, "5/2", f.symbol("cost"));
        ENSURE(soft == 0);
    }
    unsigned first = f.objective(open_first ? x : y);
    unsigned second = f.objective(open_first ? y : x);
    ENSURE(first == (with_soft ? 1u : 0u) && second == first + 1);
    unsigned open = open_first ? first : second;
    unsigned closed = open_first ? second : first;
    bool incomplete = !box && open_first;
    // Optimize the full list; only an earlier open lex objective must return unknown.
    ENSURE(f.check() == (incomplete ? Z3_L_UNDEF : Z3_L_TRUE));
    Z3_ast limit = root(f);
    // Bound caches must remain attached to their public handles while models change.
    auto ensure_bounds = [&]() {
        ensure_open_bounds(f, open, limit, -1);
        if (with_soft)
            ensure_finite_bounds(f, soft, f.num(5, 2));
        if (!incomplete)
            ensure_finite_bounds(f, closed, f.num(3), Z3_INT_SORT);
    };
    ensure_bounds();
    ensure_open_model(f, x, limit, true);
    if (incomplete) {
        char const* reason = Z3_optimize_get_reason_unknown(f.ctx, f.opt);
        ENSURE(reason && std::strstr(reason,
            "later lexicographic objectives after an unattained nonlinear optimum are not supported"));
        // The later objective retains an unproved interval, not the first handle's limit.
        ENSURE(!Z3_is_eq_ast(f.ctx, scalar_bound(f, closed, true), scalar_bound(f, closed, false)));
        for (bool lower : {true, false}) {
            Z3_ast_vector v = lower ? Z3_optimize_get_lower_as_vector(f.ctx, f.opt, closed) :
                                      Z3_optimize_get_upper_as_vector(f.ctx, f.opt, closed);
            ENSURE(v && Z3_get_error_code(f.ctx) == Z3_OK);
            Z3_ast_vector_inc_ref(f.ctx, v);
            ENSURE(Z3_ast_vector_size(f.ctx, v) == 3);
            Z3_ast finite = Z3_ast_vector_get(f.ctx, v, 1);
            ENSURE(Z3_is_numeral_ast(f.ctx, finite) && !Z3_is_algebraic_number(f.ctx, finite));
            ensure_value(f, Z3_ast_vector_get(f.ctx, v, 2), f.num(0));
            Z3_ast_vector_dec_ref(f.ctx, v);
        }
    }
    else if (box) {
        for (unsigned index = 1; index < (with_soft ? 3u : 2u); ++index) {
            // Select each remaining cached box model without optimizing again.
            ENSURE(f.check() == Z3_L_TRUE);
            ensure_bounds();
            ensure_open_model(f, x, limit, true);
            if (index == closed)
                ensure_model_value(f, y, f.num(3));
        }
        // No cached box model remains after one has been returned for each objective.
        ENSURE(f.check() == Z3_L_FALSE);
    }
    else {
        ensure_model_value(f, y, f.num(3));
    }
}

// Unknown results must retain a strict rational bracket around sqrt(2),
// with the vector getters reporting the same endpoints as the scalar getters.
static void ensure_rational_interval(opt_fixture& f, unsigned h) {
    Z3_ast lo = scalar_bound(f, h, true);
    Z3_ast hi = scalar_bound(f, h, false);
    ENSURE(Z3_is_numeral_ast(f.ctx, lo) && !Z3_is_algebraic_number(f.ctx, lo));
    ENSURE(Z3_is_numeral_ast(f.ctx, hi) && !Z3_is_algebraic_number(f.ctx, hi));
    Z3_ast optimum = root(f);
    ENSURE(Z3_algebraic_ge(f.ctx, lo, f.num(0)));
    ENSURE(Z3_algebraic_lt(f.ctx, lo, optimum));
    ENSURE(Z3_algebraic_lt(f.ctx, optimum, hi));
    ENSURE(Z3_algebraic_le(f.ctx, hi, f.num(2)));
    ensure_vector(f, h, true, 0, lo, 0, Z3_get_sort_kind(f.ctx, Z3_get_sort(f.ctx, lo)));
    ensure_vector(f, h, false, 0, hi, 0, Z3_get_sort_kind(f.ctx, Z3_get_sort(f.ctx, hi)));
}

// Budgets zero and one disable or exhaust only the extra certificate.
// Closed optima still work, while an open problem keeps a rational gap and witness.
static void tst_open_proof_budget() {
    for (unsigned proof_budget : {0u, 1u}) {
        opt_fixture f("lex", 8, true, proof_budget);
        Z3_ast x = f.real("x");
        f.add(Z3_mk_ge(f.ctx, x, f.num(0)));
        f.add(Z3_mk_le(f.ctx, f.square(x), f.num(2)));
        unsigned h = f.objective(x);
        // Optimize the closed problem even though the extra proof cannot run to completion.
        ENSURE(f.check() == Z3_L_TRUE);
        ensure_finite_bounds(f, h, root(f));
        Z3_optimize_push(f.ctx, f.opt);
        f.add(Z3_mk_lt(f.ctx, f.square(x), f.num(2)));
        // Re-optimize the open problem with disabled or exhausted certification.
        ENSURE(f.check() == Z3_L_UNDEF);
        ensure_rational_interval(f, h);
        ensure_open_model(f, x, root(f), true);
        Z3_optimize_pop(f.ctx, f.opt);
        // Re-optimize after popping the failed proof; its private limit must not leak.
        ENSURE(f.check() == Z3_L_TRUE);
        ensure_finite_bounds(f, h, root(f));
    }
}

// Check bounds across repeated solves, additional constraints, and pop.
// The rational cap gives 1; the strict square bound gives an open limit;
// popping either condition restores the attained sqrt(2).
static void tst_recheck_and_scopes() {
    opt_fixture f("lex", 8);
    Z3_ast x = f.real("x");
    f.add(Z3_mk_ge(f.ctx, x, f.num(0)));
    f.add(Z3_mk_le(f.ctx, f.square(x), f.num(2)));
    unsigned h = f.objective(x);
    // Optimize the closed problem, then repeat without changing its inputs.
    ENSURE(f.check() == Z3_L_TRUE);
    ensure_finite_bounds(f, h, root(f));
    ENSURE(f.check() == Z3_L_TRUE);
    ensure_finite_bounds(f, h, root(f));

    Z3_optimize_push(f.ctx, f.opt);
    f.add(Z3_mk_le(f.ctx, x, f.num(1)));
    // Re-optimize with a rational cap; the cached sqrt(2) must be replaced.
    ENSURE(f.check() == Z3_L_TRUE);
    ensure_finite_bounds(f, h, f.num(1), Z3_INT_SORT);
    Z3_optimize_pop(f.ctx, f.opt);
    // Re-optimize after removing the cap to recover the algebraic optimum.
    ENSURE(f.check() == Z3_L_TRUE);
    ensure_finite_bounds(f, h, root(f));

    Z3_optimize_push(f.ctx, f.opt);
    f.add(Z3_mk_lt(f.ctx, f.square(x), f.num(2)));
    // Re-optimize the open problem; the cached attained optimum is no longer valid.
    ENSURE(f.check() == Z3_L_TRUE);
    ensure_open_bounds(f, h, root(f), -1);
    ensure_open_model(f, x, root(f), true);
    // Solve the same open problem again and check its bound and feasible witness.
    ENSURE(f.check() == Z3_L_TRUE);
    ensure_open_bounds(f, h, root(f), -1);
    ensure_open_model(f, x, root(f), true);
    Z3_optimize_pop(f.ctx, f.opt);
    // After pop, the closed optimum must have a zero epsilon coefficient.
    ENSURE(f.check() == Z3_L_TRUE);
    ensure_finite_bounds(f, h, root(f));
}

static void tst_incremental_callback_bounds() {
    for (bool maximize : {false, true}) {
        opt_fixture f;
        Z3_params p = Z3_mk_params(f.ctx);
        Z3_params_inc_ref(f.ctx, p);
        Z3_params_set_bool(f.ctx, p, f.symbol("incremental"), true);
        Z3_optimize_set_params(f.ctx, f.opt, p);
        ENSURE(Z3_get_error_code(f.ctx) == Z3_OK);
        Z3_params_dec_ref(f.ctx, p);

        Z3_ast x = f.real("x");
        f.add(Z3_mk_le(f.ctx, f.square(x), f.num(2)));
        unsigned first = f.objective(x, maximize);
        unsigned second = f.objective(f.sum(x, f.num(3)), !maximize);
        struct callback_state {
            opt_fixture& f;
            unsigned first;
            bool maximize;
            bool added = false;
        } state{f, first, maximize};
        Z3_model model = Z3_mk_model(f.ctx);
        Z3_model_inc_ref(f.ctx, model);
        Z3_optimize_register_model_eh(f.ctx, f.opt, model, &state, [](void* data) {
            auto& s = *static_cast<callback_state*>(data);
            auto& f = s.f;
            bool lower = !s.maximize;
            if (s.added || !Z3_is_algebraic_number(f.ctx, scalar_bound(f, s.first, lower)))
                return;
            s.added = true;
            // Wait for the first exact optimum, then invalidate bounds without
            // changing feasibility. Infinity must not retain its algebraic part.
            f.add(Z3_mk_true(f.ctx));
            ensure_vector(f, s.first, lower, s.maximize ? 1 : -1, f.num(0), 0, Z3_INT_SORT);
            Z3_ast oo = Z3_mk_const(f.ctx, f.symbol("oo"), Z3_mk_int_sort(f.ctx));
            Z3_ast expected = s.maximize ? oo : Z3_mk_unary_minus(f.ctx, oo);
            Z3_ast same = Z3_simplify(f.ctx, Z3_mk_eq(f.ctx, scalar_bound(f, s.first, lower), expected));
            ENSURE(Z3_get_bool_value(f.ctx, same) == Z3_L_TRUE);
        });
        ENSURE(f.check() == Z3_L_TRUE);
        ENSURE(state.added);
        Z3_ast value = shifted_root(f, f.num(0), maximize);
        ensure_value(f, scalar_bound(f, first, maximize), value);
        ensure_finite_bounds(f, second, shifted_root(f, f.num(3), maximize));
        ensure_model_value(f, x, value);

        // A later solve must recover tight bounds after the one-off invalidation.
        ENSURE(f.check() == Z3_L_TRUE);
        ensure_finite_bounds(f, first, value);
        ensure_finite_bounds(f, second, shifted_root(f, f.num(3), maximize));
        Z3_model_dec_ref(f.ctx, model);
    }
}

// Disabling nlsat cells or adding a UF prevents the exact-cell proof.
// Both cases must expose the remaining rational gap, not an algebraic optimum.
static void tst_fallback_intervals() {
    for (bool uf : {false, true}) {
        opt_fixture f("lex", 8, uf);
        Z3_ast x = f.real("x");
        f.add(Z3_mk_ge(f.ctx, x, f.num(0)));
        f.add(Z3_mk_le(f.ctx, f.square(x), f.num(2)));
        if (uf) {
            // This does not restrict x, but keeps the formula outside pure NRA.
            Z3_sort real = Z3_mk_real_sort(f.ctx);
            Z3_func_decl g = Z3_mk_func_decl(f.ctx, f.symbol("g"), 1, &real, real);
            Z3_ast gx = Z3_mk_app(f.ctx, g, 1, &x);
            f.add(Z3_mk_ge(f.ctx, gx, f.num(0)));
        }
        unsigned h = f.objective(x);
        // Run fallback optimization with a small round budget; expect unknown.
        ENSURE(f.check() == Z3_L_UNDEF);
        ensure_rational_interval(f, h);
    }
}

enum class search_exit { unknown, cancel, exception };

class search_exit_solver : public opt::opt_solver {
public:
    search_exit kind;
    unsigned probe = 0;
    unsigned stop_at;
    bool stopped = false;

    search_exit_solver(ast_manager& m, params_ref const& p, generic_model_converter& fm,
                       search_exit kind, unsigned stop_at):
        opt_solver(m, p, fm), kind(kind), stop_at(stop_at) {}

    void assert_expr_core(expr* e) override {
        opt_solver::assert_expr_core(e);
        // Cancel between iterations, while the newly pushed probe is still live.
        if (kind == search_exit::cancel && stop_here())
            get_manager().limit().cancel();
    }

    lbool check_sat_core2(unsigned n, expr* const* assumptions) override {
        if (kind != search_exit::cancel && stop_here()) {
            if (kind == search_exit::exception)
                throw default_exception("search scope test");
            return l_undef;
        }
        return opt_solver::check_sat_core2(n, assumptions);
    }

private:
    bool stop_here() {
        // The test opens level one and optsmt::lex opens level two.
        // Wait for a deeper push, where a trial bound is active, and stop once.
        if (stopped || get_scope_level() <= 2 || ++probe != stop_at)
            return false;
        stopped = true;
        return true;
    }
};

// Objects shared by the steps of one run of tst_refuted_hint_exits. The
// helpers below take it by reference so the driver reads step by step.
struct refuted_hint_run {
    ast_manager& m;
    arith_util& a;
    search_exit_solver& s;
    opt::optsmt& optimizer;
    expr_ref x;
    expr_ref zero;
    unsigned h = 0;            // optsmt handle of the objective x
    unsigned assertions = 0;   // solver assertion count before the search
};

// Make the LP hint the only source of an upper bound: no exact nlsat
// optimization and no dual-bound certificates. arith.solver 6 is the
// arithmetic core whose relaxation produces the hint.
static params_ref refuted_hint_params() {
    params_ref p;
    p.set_bool("optsmt_nlsat", false);
    p.set_bool("optsmt_dual_bounds", false);
    p.set_uint("arith.solver", 6);
    return p;
}

// Assert the problem. The linear bound x <= 3 keeps the LP relaxation
// bounded, so maximize_objective proposes the hint x = 3. The nonlinear
// constraint x*x <= 2 makes that hint unattainable: validating x >= 3
// against it is refuted, which by itself proves the cap x <= 3. The true
// maximum is sqrt(2).
static void assert_refuted_hint_problem(refuted_hint_run& r) {
    r.s.assert_expr(r.a.mk_le(r.x, r.a.mk_numeral(rational(3), false)));
    {
        expr_ref lhs(r.a.mk_mul(r.x, r.x), r.m);
        expr_ref rhs(r.a.mk_numeral(rational(2), false), r.m);
        r.s.assert_expr(r.a.mk_le(lhs, rhs));
    }
}

// Register x as the objective and seed its lower bound from the model of an
// initial check, as the optimization entry point does. On return the solver
// is in the state optsmt::lex expects: satisfiable, with a model available.
static void seed_objective(refuted_hint_run& r, params_ref& p, opt::context& ctx) {
    ENSURE(r.s.check_sat(0, nullptr) == l_true);
    model_ref mdl;
    r.s.get_model(mdl);
    ctx.set_model(mdl);
    r.h = r.optimizer.add(to_app(r.x));
    r.optimizer.setup(r.s);
    r.optimizer.updt_params(p);
    rational initial;
    ENSURE(opt::model_value_bound(r.a, (*mdl)(r.x), true, initial));
    r.optimizer.update_lower(r.h, opt::inf_eps(initial));
}

// Run one maximization with the forced stop armed. UNKNOWN and cancellation
// make lex return l_undef; the test exception must escape unchanged. Either
// way the stop must have fired, and a cancellation request must still be
// pending afterwards: cleanup may not swallow it. Clear it only so the
// remaining checks can use the solver.
static void run_interrupted_lex(refuted_hint_run& r, search_exit exit) {
    bool threw = false;
    try {
        ENSURE(r.optimizer.lex(r.h, true) == l_undef);
    }
    catch (default_exception const& ex) {
        ENSURE(std::strcmp(ex.what(), "search scope test") == 0);
        threw = true;
    }
    ENSURE(r.s.stopped);
    ENSURE(threw == (exit == search_exit::exception));
    if (exit == search_exit::cancel) {
        ENSURE(r.m.limit().is_canceled());
        r.m.limit().reset_cancel();
    }
}

// The cap proven by refuting the hint must survive the interrupted trial:
// the upper bound is finite and at most 3, also when a looser cap was known
// before the search. It must also stay sound. The interrupted trial
// x >= best + 1 was never decided, so treating it as refuted would push the
// cap below sqrt(2), the true maximum; hence upper * upper >= 2.
static void check_refuted_cap(refuted_hint_run const& r) {
    auto upper = r.optimizer.get_upper(r.h).rational_bound();
    ENSURE(upper.is_finite() && upper <= opt::inf_eps(rational(3)));
    ENSURE(upper.get_rational() * upper.get_rational() >= rational(2));
}

// Only the caller's scope may remain open and the assertion count must be
// unchanged: every search scope and trial bound has been removed.
static void check_solver_state_restored(refuted_hint_run const& r) {
    ENSURE(r.s.get_scope_level() == 1);
    ENSURE(r.s.get_num_assertions() == r.assertions);
}

// x = 0 satisfies the original constraints but violates every trial bound
// x >= best + step. A leaked bound would make this check UNSAT.
static void check_no_leaked_trial_bound(refuted_hint_run& r) {
    solver::scoped_push check_scope(r.s);
    r.s.assert_expr(r.m.mk_eq(r.x, r.zero));
    ENSURE(r.s.check_sat(0, nullptr) == l_true);
}

// The model the optimizer reports must witness the lower bound it reports.
static void check_best_model_matches_lower(refuted_hint_run& r) {
    model_ref mdl;
    svector<symbol> labels;
    r.optimizer.get_model(mdl, labels);
    rational value;
    ENSURE(mdl && opt::model_value_bound(r.a, (*mdl)(r.x), true, value));
    ENSURE(value == r.optimizer.get_lower(r.h).rational_bound().get_rational());
}

// Maximize real x subject to x <= 3 and x*x <= 2 with exact nlsat
// optimization and LP dual-bound certificates disabled. The arithmetic
// relaxation proposes the hint x = 3; validating x >= 3 fails because of
// x*x <= 2. Rejecting that hint already proves the cap x <= 3. The search
// then opens a trial scope with x >= best + 1, and the test forces an exit
// there: an UNKNOWN answer, a cancellation, or an exception. Expect the cap
// to survive the interruption and stay sound, and the solver and optimizer
// to remain reusable with no leaked scopes or bounds.
static void tst_refuted_hint_exits() {
    for (search_exit exit : {search_exit::unknown, search_exit::cancel, search_exit::exception})
    for (bool known_upper : {false, true}) {
        ast_manager m;
        reg_decl_plugins(m);
        arith_util a(m);
        opt::context ctx(m);
        params_ref p = refuted_hint_params();
        generic_model_converter fm(m, "refuted hint");
        // stop_at = 1: stop at the first scope opened below the caller's and
        // optsmt::lex's own. Validating the hint uses push_core directly and
        // does not raise the scope level, so the first such scope is the
        // geometric trial x >= best + 1 that follows the refuted hint.
        search_exit_solver s(m, p, fm, exit, 1);
        opt::optsmt optimizer(m, ctx);
        refuted_hint_run r{m, a, s, optimizer,
                           expr_ref(m.mk_const(symbol("x"), a.mk_real()), m),
                           expr_ref(a.mk_numeral(rational(0), false), m)};
        assert_refuted_hint_problem(r);
        // Put x >= 0 in a scope that must survive the optimization call.
        solver::scoped_push caller_scope(s);
        s.assert_expr(a.mk_ge(r.x, r.zero));
        seed_objective(r, p, ctx);
        // A looser cap known before the search must be tightened to the
        // refuted hint, not kept.
        if (known_upper)
            optimizer.update_upper(r.h, opt::inf_eps(rational(5)));
        r.assertions = s.get_num_assertions();

        run_interrupted_lex(r, exit);
        check_refuted_cap(r);
        check_solver_state_restored(r);
        check_best_model_matches_lower(r);
        check_no_leaked_trial_bound(r);

        // The forced stop fires only once. Rerun on the same objects: with
        // exact optimization disabled the rational bounds still leave a gap
        // around sqrt(2), so UNKNOWN is expected, again without leaks.
        ENSURE(optimizer.lex(r.h, true) == l_undef);
        check_solver_state_restored(r);
    }
}

// Maximize the real variable x subject to x >= 0 and x*x <= 2.
// The feasible interval is [0, sqrt(2)], so the true maximum is sqrt(2).
// With exact nlsat optimization disabled, this search keeps rational lower
// and upper bounds. A short bisection run leaves a gap, so we expect UNKNOWN,
// not a claim that one of those rational bounds is the exact maximum.
//
// The search first tries a temporary bound x >= best + step. When that bound
// is infeasible, it removes it and switches to bisection. Bisection alternates
// between asking for any improvement (x > lo) and trying the midpoint
// (x >= (lo + hi)/2). Each question gets its own temporary solver scope.
//
// Force an early exit while a trial bound is active, then check that all
// search scopes were removed, the original constraints still allow x = 0,
// and the same optimizer and solver can be used again.
static void tst_search_scope_exits() {
    // Run all three exit types at both locations, with a fresh solver each time:
    // stop_at = 1 stops the geometric trial; stop_at = 2 lets it fail normally
    // and stops the first bisection trial. Counting trials avoids timing limits
    // or resource counts that could stop at different places on other machines.
    for (search_exit exit : {search_exit::unknown, search_exit::cancel, search_exit::exception})
        for (unsigned stop_at : {1u, 2u}) {
            ast_manager m;
            reg_decl_plugins(m);
            arith_util a(m);
            opt::context ctx(m);
            params_ref p;
            // Keep the exact-cell shortcut out of the test so the failed
            // geometric step leads to the bisection code we want to exercise.
            p.set_bool("optsmt_nlsat", false);
            p.set_uint("optsmt_bisect_rounds", 8);
            p.set_uint("arith.solver", 6);
            generic_model_converter fm(m, "search scopes");
            search_exit_solver s(m, p, fm, exit, stop_at);
            opt::optsmt optimizer(m, ctx);
            expr_ref x(m.mk_const(symbol("x"), a.mk_real()), m);
            expr_ref zero(a.mk_numeral(rational(0), false), m);
            {
                expr_ref lhs(a.mk_mul(x, x), m);
                expr_ref rhs(a.mk_numeral(rational(2), false), m);
                s.assert_expr(a.mk_le(lhs, rhs));
            }
            // Put x >= 0 in a scope that must survive the optimization call.
            // After the search, this must still be the only open scope.
            solver::scoped_push caller_scope(s);
            s.assert_expr(a.mk_ge(x, zero));
            ENSURE(s.check_sat(0, nullptr) == l_true);
            model_ref mdl;
            s.get_model(mdl);
            ctx.set_model(mdl);
            unsigned h = optimizer.add(to_app(x));
            optimizer.setup(s);
            optimizer.updt_params(p);
            rational initial;
            // Start the search with a valid lower bound from a feasible model,
            // just as the normal optimization entry point does.
            ENSURE(opt::model_value_bound(a, (*mdl)(x), true, initial));
            optimizer.update_lower(h, opt::inf_eps(initial));
            unsigned assertions = s.get_num_assertions();
            bool threw = false;
            // UNKNOWN and cancellation should return l_undef. The test exception
            // should escape unchanged, but still trigger scope cleanup.
            try {
                ENSURE(optimizer.lex(h, true) == l_undef);
            }
            catch (default_exception const& ex) {
                ENSURE(std::strcmp(ex.what(), "search scope test") == 0);
                threw = true;
            }
            // Ensure the intended stop was reached, then check that neither
            // extra pushes nor temporary assertions remain.
            ENSURE(s.stopped);
            ENSURE(threw == (exit == search_exit::exception));
            ENSURE(s.get_scope_level() == 1);
            ENSURE(s.get_num_assertions() == assertions);
            if (exit == search_exit::cancel) {
                // Cleanup must not swallow the cancellation request. Clear it
                // here only so the remaining checks can use the solver again.
                ENSURE(m.limit().is_canceled());
                m.limit().reset_cancel();
            }
            // x = 0 satisfies both original constraints, but violates the trial
            // improvement bounds. A leaked bound would make this check UNSAT.
            {
                solver::scoped_push check_scope(s);
                s.assert_expr(m.mk_eq(x, zero));
                ENSURE(s.check_sat(0, nullptr) == l_true);
            }
            // The forced stop happens only once. Retry without it on the same
            // objects: eight bisection rounds still leave a rational gap around
            // sqrt(2), so UNKNOWN is expected, with no extra scopes or assertions.
            ENSURE(optimizer.lex(h, true) == l_undef);
            ENSURE(s.get_scope_level() == 1);
            ENSURE(s.get_num_assertions() == assertions);
        }
}

// A real relaxation would approach 2, but integer n < 2 forces x < 1.
// Keep this mixed-arithmetic problem incomplete rather than certify the wrong limit.
static void tst_open_integer_fallback() {
    opt_fixture f("lex", 8);
    Z3_ast x = f.real("x");
    Z3_sort integer = Z3_mk_int_sort(f.ctx);
    Z3_ast n = Z3_mk_const(f.ctx, f.symbol("n"), integer);
    f.add(Z3_mk_lt(f.ctx, x, Z3_mk_int2real(f.ctx, n)));
    f.add(Z3_mk_lt(f.ctx, n, Z3_mk_int(f.ctx, 2, integer)));
    f.add(Z3_mk_lt(f.ctx, f.square(x), f.num(4)));
    unsigned h = f.objective(x);
    // Optimization must not use the real-only quantified certificate for integer n.
    ENSURE(f.check() == Z3_L_UNDEF);
    ensure_open_model(f, x, f.num(1), true);
    // Do not prescribe fallback endpoints, but a finite lower bound cannot exceed 1.
    for (bool lower : {true, false}) {
        scalar_bound(f, h, lower);
        Z3_ast_vector v = lower ? Z3_optimize_get_lower_as_vector(f.ctx, f.opt, h) :
                                  Z3_optimize_get_upper_as_vector(f.ctx, f.opt, h);
        ENSURE(v && Z3_get_error_code(f.ctx) == Z3_OK);
        Z3_ast_vector_inc_ref(f.ctx, v);
        ENSURE(Z3_ast_vector_size(f.ctx, v) == 3);
        Z3_ast infinity = Z3_ast_vector_get(f.ctx, v, 0);
        Z3_ast finite = Z3_ast_vector_get(f.ctx, v, 1);
        ENSURE(Z3_algebraic_is_value(f.ctx, finite));
        ensure_sort(f, infinity, Z3_INT_SORT);
        ensure_sort(f, Z3_ast_vector_get(f.ctx, v, 2), Z3_INT_SORT);
        ENSURE(lower ? Z3_algebraic_le(f.ctx, infinity, f.num(0)) :
                       Z3_algebraic_ge(f.ctx, infinity, f.num(0)));
        if (Z3_algebraic_eq(f.ctx, infinity, f.num(0)))
            ENSURE(lower ? Z3_algebraic_le(f.ctx, finite, f.num(1)) :
                           Z3_algebraic_ge(f.ctx, finite, f.num(1)));
        Z3_ast_vector_dec_ref(f.ctx, v);
    }
}

// Invalid objective handles report Z3_EXCEPTION and "index out of bounds".
static void ensure_index_error(opt_fixture& f) {
    ENSURE(Z3_get_error_code(f.ctx) == Z3_EXCEPTION);
    ENSURE(std::strcmp(Z3_get_error_msg(f.ctx, Z3_EXCEPTION), "index out of bounds") == 0);
}

// All four getters must reject an invalid handle without accessing objective storage.
static void ensure_invalid_index(opt_fixture& f, unsigned h) {
    ENSURE(!Z3_optimize_get_lower(f.ctx, f.opt, h));
    ensure_index_error(f);
    ENSURE(!Z3_optimize_get_upper(f.ctx, f.opt, h));
    ensure_index_error(f);
    ENSURE(!Z3_optimize_get_lower_as_vector(f.ctx, f.opt, h));
    ensure_index_error(f);
    ENSURE(!Z3_optimize_get_upper_as_vector(f.ctx, f.opt, h));
    ensure_index_error(f);
}

// Check invalid handles before and after solving and after removing all objectives.
// A reused index must report the bounds of its replacement objective.
static void tst_reset_and_invalid_indices(bool open) {
    opt_fixture f("lex", 8);
    ensure_invalid_index(f, 0);
    ensure_invalid_index(f, UINT_MAX);
    Z3_ast x = f.real("x");
    Z3_optimize_push(f.ctx, f.opt);
    f.add(open ? Z3_mk_lt(f.ctx, f.square(x), f.num(2)) : Z3_mk_le(f.ctx, f.square(x), f.num(2)));
    unsigned h = f.objective(x);
    ENSURE(h == 0);
    // Optimize once to populate the exact-value cache before testing its lifetime.
    ENSURE(f.check() == Z3_L_TRUE);
    ensure_invalid_index(f, h + 1);
    ensure_invalid_index(f, UINT_MAX);
    if (open) {
        ensure_open_bounds(f, h, root(f), -1);
        ensure_open_model(f, x, root(f), true);
    }
    else {
        ensure_finite_bounds(f, h, root(f));
    }

    // There is no Optimize reset API: pop all objectives, then reuse handle zero.
    Z3_optimize_pop(f.ctx, f.opt);
    // With no objectives, this only checks feasibility and refreshes internal state.
    ENSURE(f.check() == Z3_L_TRUE);
    ensure_invalid_index(f, h);
    ensure_invalid_index(f, UINT_MAX);
    f.add(Z3_mk_le(f.ctx, x, f.num(-1)));
    unsigned replacement = f.objective(x);
    ENSURE(replacement == h);
    // Optimize the replacement objective; its rational result must replace the root.
    ENSURE(f.check() == Z3_L_TRUE);
    ensure_finite_bounds(f, replacement, f.num(-1), Z3_INT_SORT);
}

static void tst_nested_objective() {
    for (bool maximize : {false, true})
    for (bool reverse : {false, true}) {
        opt_fixture f;
        Z3_ast p = Z3_mk_const(f.ctx, f.symbol("p"), Z3_mk_bool_sort(f.ctx));
        Z3_ast q = Z3_mk_const(f.ctx, f.symbol("q"), Z3_mk_bool_sort(f.ctx));
        Z3_sort ints = Z3_mk_int_sort(f.ctx);
        Z3_ast zero = Z3_mk_int(f.ctx, 0, ints);
        Z3_ast one = Z3_mk_int(f.ctx, 1, ints);
        Z3_ast two = Z3_mk_int(f.ctx, 2, ints);
        Z3_ast sum = f.sum(Z3_mk_ite(f.ctx, p, one, zero), Z3_mk_ite(f.ctx, q, two, zero));
        // Preprocessing removes p, but verification still evaluates the original objective.
        Z3_ast objective = Z3_mk_ite(f.ctx, Z3_mk_ge(f.ctx, one, sum),
                                   reverse ? zero : one, reverse ? one : zero);
        Z3_ast expected = maximize ? one : zero;
        Z3_ast forced = reverse ? one : zero;
        unsigned h = f.objective(objective, maximize);
        ENSURE(f.check() == Z3_L_TRUE);
        ensure_finite_bounds(f, h, expected, Z3_INT_SORT);
        ensure_model_value(f, objective, expected);

        Z3_optimize_push(f.ctx, f.opt);
        f.add(q);
        f.add(Z3_mk_not(f.ctx, p));
        ENSURE(f.check() == Z3_L_TRUE);
        ensure_finite_bounds(f, h, forced, Z3_INT_SORT);
        ensure_model_value(f, objective, forced);
        Z3_optimize_pop(f.ctx, f.opt);
        ENSURE(f.check() == Z3_L_TRUE);
        ensure_finite_bounds(f, h, expected, Z3_INT_SORT);
        ensure_model_value(f, objective, expected);
    }
}

// Check max 7/3, min -5/2, and max 2 under x^2 <= 4.
// Fractional bounds use Real numerals; the integral bound 2 uses Int numerals.
static void tst_rational_bounds() {
    for (bool maximize : {true, false}) {
        opt_fixture f;
        Z3_ast x = f.real("x");
        f.add(Z3_mk_ge(f.ctx, x, f.num(-5, 2)));
        f.add(Z3_mk_le(f.ctx, x, f.num(7, 3)));
        unsigned h = f.objective(x, maximize);
        // Optimize the rational interval in each direction.
        ENSURE(f.check() == Z3_L_TRUE);
        ensure_finite_bounds(f, h, maximize ? f.num(7, 3) : f.num(-5, 2));
    }
    opt_fixture f;
    Z3_ast x = f.real("x");
    f.add(Z3_mk_le(f.ctx, f.square(x), f.num(4)));
    unsigned h = f.objective(x);
    // Optimize a nonlinear problem whose attained optimum is nevertheless rational.
    ENSURE(f.check() == Z3_L_TRUE);
    // Require Int numerals for the integral bounds of this Real objective.
    ensure_finite_bounds(f, h, f.num(2), Z3_INT_SORT);
}

// Infinity and epsilon are symbolic bounds, not algebraic values. Check the
// scalar expression and its corresponding coefficient-vector representation.
static void ensure_symbolic_bounds(opt_fixture& f, unsigned h, int infinity, int finite, int epsilon) {
    Z3_sort sort = epsilon ? Z3_mk_real_sort(f.ctx) : Z3_mk_int_sort(f.ctx);
    Z3_ast terms[3];
    unsigned size = 0;
    if (infinity) {
        Z3_ast oo = Z3_mk_const(f.ctx, f.symbol("oo"), sort);
        terms[size++] = infinity > 0 ? oo : Z3_mk_unary_minus(f.ctx, oo);
    }
    if (finite)
        terms[size++] = Z3_mk_int(f.ctx, finite, sort);
    if (epsilon) {
        Z3_ast ep = Z3_mk_const(f.ctx, f.symbol("epsilon"), Z3_mk_real_sort(f.ctx));
        terms[size++] = epsilon > 0 ? ep : Z3_mk_unary_minus(f.ctx, ep);
    }
    ENSURE(size > 0);
    Z3_ast expected = size == 1 ? terms[0] : Z3_mk_add(f.ctx, size, terms);
    for (bool lower : {true, false}) {
        Z3_ast b = scalar_bound(f, h, lower);
        ENSURE(!Z3_algebraic_is_value(f.ctx, b));
        Z3_ast same = Z3_simplify(f.ctx, Z3_mk_eq(f.ctx, b, expected));
        ENSURE(Z3_get_bool_value(f.ctx, same) == Z3_L_TRUE);
        ensure_vector(f, h, lower, infinity, f.num(finite), epsilon, Z3_INT_SORT);
    }
}

// The strict optimum of x with |x| > x is 0 - epsilon / 2. The bound that validates it does not imply x >= 0,
// so x <= 0 must not fix x to 0 in a check with an assumption.
static void tst_strict_optimum_with_assumption() {
    for (unsigned seed = 0; seed < 4; ++seed) {
        opt_fixture f;
        Z3_params p = Z3_mk_params(f.ctx);
        Z3_params_inc_ref(f.ctx, p);
        Z3_params_set_uint(f.ctx, p, f.symbol("smt.random_seed"), seed);
        Z3_optimize_set_params(f.ctx, f.opt, p);
        ENSURE(Z3_get_error_code(f.ctx) == Z3_OK);
        Z3_params_dec_ref(f.ctx, p);

        Z3_ast x = f.real("x"), zero = f.num(0);
        Z3_ast g = Z3_mk_const(f.ctx, f.symbol("g"), Z3_mk_bool_sort(f.ctx));
        Z3_ast abs_x = Z3_mk_ite(f.ctx, Z3_mk_le(f.ctx, x, zero), Z3_mk_unary_minus(f.ctx, x), x);
        f.add(Z3_mk_gt(f.ctx, abs_x, x));
        f.objective(x);
        ENSURE(Z3_optimize_check(f.ctx, f.opt, 1, &g) == Z3_L_TRUE);
        Z3_model m = Z3_optimize_get_model(f.ctx, f.opt);
        ENSURE(m);
        Z3_model_inc_ref(f.ctx, m);
        Z3_ast value = nullptr;
        ENSURE(Z3_model_eval(f.ctx, m, x, true, &value));
        ENSURE(Z3_algebraic_is_neg(f.ctx, value));
        Z3_model_dec_ref(f.ctx, m);
    }
}

// Unconstrained max/min must yield +/-oo. Strict bounds x<1 and x>1 must
// yield 1-epsilon and 1+epsilon, with matching scalar/vector encodings.
static void tst_infinity_and_epsilon() {
    for (bool maximize : {true, false}) {
        opt_fixture unbounded;
        unsigned h = unbounded.objective(unbounded.real("x"), maximize);
        // Optimize without constraints to obtain the signed infinite bound.
        ENSURE(unbounded.check() == Z3_L_TRUE);
        ensure_symbolic_bounds(unbounded, h, maximize ? 1 : -1, 0, 0);

        opt_fixture strict;
        Z3_ast x = strict.real("x");
        strict.add(maximize ? Z3_mk_lt(strict.ctx, x, strict.num(1)) :
                               Z3_mk_gt(strict.ctx, x, strict.num(1)));
        h = strict.objective(x, maximize);
        // Optimize the strict linear bound, whose finite limit is not attained.
        ENSURE(strict.check() == Z3_L_TRUE);
        ensure_symbolic_bounds(strict, h, 0, 1, maximize ? -1 : 1);
    }
}

// Refreshing later Lex objectives must preserve an earlier infinitesimal optimum.
static void tst_lex_epsilon_bounds() {
    for (bool maximize : {false, true})
    for (bool bounded : {false, true})
    for (bool with_soft : {false, true})
    for (unsigned arith_solver : {2u, 6u}) {
        opt_fixture f;
        Z3_params p = Z3_mk_params(f.ctx);
        Z3_params_inc_ref(f.ctx, p);
        Z3_params_set_bool(f.ctx, p, f.symbol("smt.auto_config"), false);
        Z3_params_set_uint(f.ctx, p, f.symbol("smt.arith.solver"), arith_solver);
        Z3_optimize_set_params(f.ctx, f.opt, p);
        Z3_params_dec_ref(f.ctx, p);
        if (with_soft) {
            Z3_ast b = Z3_mk_const(f.ctx, f.symbol("b"), Z3_mk_bool_sort(f.ctx));
            Z3_optimize_assert_soft(f.ctx, f.opt, b, "1", nullptr);
        }
        Z3_ast a = f.real("a");
        Z3_sort ints = Z3_mk_int_sort(f.ctx);
        Z3_ast q = Z3_mk_const(f.ctx, f.symbol("q"), ints);
        f.add(Z3_mk_gt(f.ctx, a, f.num(0)));
        if (bounded)
            f.add(Z3_mk_ge(f.ctx, q, Z3_mk_int(f.ctx, 0, ints)));
        unsigned first = f.objective(maximize ? Z3_mk_unary_minus(f.ctx, a) : a, maximize);
        Z3_ast next = f.sum(Z3_mk_int(f.ctx, 1, ints), q);
        unsigned second = f.objective(Z3_mk_int2real(f.ctx, next), false);
        ENSURE(f.check() == Z3_L_TRUE);
        ensure_symbolic_bounds(f, first, 0, 0, maximize ? -1 : 1);
        if (bounded)
            ensure_finite_bounds(f, second, f.num(1), Z3_INT_SORT);
        else
            ensure_symbolic_bounds(f, second, -1, 0, 0);
    }
}

// The optimum r - epsilon is validated with a lower bound that replaces the weaker lower bounds of the objective.
// The number that the model takes for epsilon must satisfy the replaced bounds as well.
static void tst_strict_bound_models() {
    for (bool maximize : {false, true})
    for (bool guarded : {false, true})
    for (bool sum : {false, true})
    for (unsigned arith_solver : {2u, 6u}) {
        opt_fixture f;
        Z3_params p = Z3_mk_params(f.ctx);
        Z3_params_inc_ref(f.ctx, p);
        Z3_params_set_bool(f.ctx, p, f.symbol("smt.auto_config"), false);
        Z3_params_set_uint(f.ctx, p, f.symbol("smt.arith.solver"), arith_solver);
        Z3_optimize_set_params(f.ctx, f.opt, p);
        Z3_params_dec_ref(f.ctx, p);
        Z3_ast t = sum ? f.sum(f.real("x"), f.real("y")) : f.real("x");
        Z3_ast above = Z3_mk_gt(f.ctx, t, f.num(7, 2));
        if (guarded) {
            Z3_ast b = Z3_mk_const(f.ctx, f.symbol("b"), Z3_mk_bool_sort(f.ctx));
            f.add(Z3_mk_implies(f.ctx, b, above));
            f.add(Z3_mk_implies(f.ctx, Z3_mk_not(f.ctx, b), Z3_mk_gt(f.ctx, t, f.num(15, 4))));
        }
        else
            f.add(above);
        f.add(Z3_mk_lt(f.ctx, t, f.num(4)));
        unsigned h = f.objective(maximize ? t : Z3_mk_unary_minus(f.ctx, t), maximize);
        ENSURE(f.check() == Z3_L_TRUE);
        ensure_symbolic_bounds(f, h, 0, maximize ? 4 : -4, maximize ? -1 : 1);
        // every assertion holds in the model, also the bound that the guard selects, and the optimum is not attained
        ensure_open_model(f, t, f.num(4), true);
    }
}

// After an unbounded lexicographic objective, a later objective takes the
// limit of its optima as the unbounded objective grows. With y <= 10 and
// x >= y the limit of y is 10 and the next objective z <= y - 3 gives 7.
// A limit that is itself infinite keeps a sound interval and the sat status.
static void tst_lex_after_unbounded() {
    for (bool is_real : {false, true}) {
        for (bool maximize : {false, true}) {
            opt_fixture f;
            Z3_sort sort = is_real ? Z3_mk_real_sort(f.ctx) : Z3_mk_int_sort(f.ctx);
            Z3_ast x = Z3_mk_const(f.ctx, f.symbol("x"), sort);
            Z3_ast b = is_real && maximize ?
                Z3_mk_not(f.ctx, Z3_mk_eq(f.ctx, x, f.num(5))) :
                Z3_mk_const(f.ctx, f.symbol("b"), Z3_mk_bool_sort(f.ctx));
            Z3_ast hi = Z3_mk_int(f.ctx, is_real ? 3 : 2, sort);
            Z3_ast lo = Z3_mk_int(f.ctx, is_real ? 1 : 0, sort);
            unsigned first = is_real ? f.objective(Z3_mk_unary_minus(f.ctx, x)) : f.objective(x, false);
            unsigned h = f.objective(Z3_mk_ite(f.ctx, b, hi, lo), maximize);
            ENSURE(f.check() == Z3_L_TRUE);
            ensure_symbolic_bounds(f, first, is_real ? 1 : -1, 0, 0);
            ensure_finite_bounds(f, h, maximize ? hi : lo, Z3_INT_SORT);
        }
    }
    {
        // #11820: e = 1 is feasible, but cannot persist as e tends to -oo.
        opt_fixture f;
        Z3_ast e = f.real("e");
        f.objective(e, false);
        Z3_ast cost = Z3_mk_ite(f.ctx, Z3_mk_eq(f.ctx, e, f.num(1)), f.num(1), f.num(3));
        unsigned h = f.objective(cost, false);
        ENSURE(f.check() == Z3_L_TRUE);
        ensure_finite_bounds(f, h, f.num(3), Z3_INT_SORT);
        ensure_model_value(f, cost, f.num(3));
    }
    for (unsigned rounds : {0u, 64u}) {
        opt_fixture f("lex", rounds);
        Z3_ast e = f.real("e"), y = f.real("y");
        Z3_ast b = Z3_mk_const(f.ctx, f.symbol("b"), Z3_mk_bool_sort(f.ctx));
        f.add(Z3_mk_le(f.ctx, y, Z3_mk_ite(f.ctx, b, f.num(2), f.num(5))));
        f.objective(e, false);
        unsigned h = Z3_optimize_assert_soft(f.ctx, f.opt, Z3_mk_eq(f.ctx, e, f.num(1)), "1/2", nullptr);
        Z3_optimize_assert_soft(f.ctx, f.opt, b, "3/4", nullptr);
        unsigned last = f.objective(y);
        ENSURE(f.check() == Z3_L_TRUE);
        if (rounds == 0) {
            // No probes: report the full penalty range, including its limiting optimum.
            ensure_value(f, scalar_bound(f, h, true), f.num(0));
            ensure_value(f, scalar_bound(f, h, false), f.num(5, 4));
        }
        else {
            ensure_finite_bounds(f, h, f.num(1, 2));
            // The minimum limiting penalty forces b before maximizing y.
            ensure_finite_bounds(f, last, f.num(2), Z3_INT_SORT);
            ensure_model_value(f, y, f.num(2));
        }
    }
    for (bool minimize_first : {false, true}) {
        opt_fixture f;
        Z3_ast x = f.real("x"), y = f.real("y"), z = f.real("z");
        f.add(Z3_mk_le(f.ctx, y, f.num(10)));
        f.add(minimize_first ? Z3_mk_le(f.ctx, f.sum(x, y), f.num(0)) : Z3_mk_ge(f.ctx, x, y));
        f.add(Z3_mk_le(f.ctx, z, f.sub(y, f.num(3))));
        unsigned hx = f.objective(x, !minimize_first);
        unsigned hy = f.objective(y);
        unsigned hz = f.objective(z);
        ENSURE(f.check() == Z3_L_TRUE);
        ensure_symbolic_bounds(f, hx, minimize_first ? -1 : 1, 0, 0);
        ensure_finite_bounds(f, hy, f.num(10), Z3_INT_SORT);
        ensure_finite_bounds(f, hz, f.num(7), Z3_INT_SORT);
        ensure_model_value(f, y, f.num(10));
        ensure_model_value(f, z, f.num(7));
    }
    {
        // A region with a larger y but bounded x does not raise the limit.
        opt_fixture f;
        Z3_ast x = f.real("x"), y = f.real("y");
        Z3_ast b = Z3_mk_const(f.ctx, f.symbol("b"), Z3_mk_bool_sort(f.ctx));
        Z3_ast capped[] = {Z3_mk_le(f.ctx, y, f.num(20)), Z3_mk_le(f.ctx, x, f.num(100))};
        f.add(Z3_mk_implies(f.ctx, b, Z3_mk_and(f.ctx, 2, capped)));
        f.add(Z3_mk_implies(f.ctx, Z3_mk_not(f.ctx, b), Z3_mk_le(f.ctx, y, f.num(10))));
        unsigned hx = f.objective(x);
        unsigned hy = f.objective(y);
        ENSURE(f.check() == Z3_L_TRUE);
        ensure_symbolic_bounds(f, hx, 1, 0, 0);
        ensure_finite_bounds(f, hy, f.num(10), Z3_INT_SORT);
    }
    {
        // Integer objectives: the strict trial is the next integer.
        opt_fixture f;
        Z3_sort ints = Z3_mk_int_sort(f.ctx);
        Z3_ast x = Z3_mk_const(f.ctx, f.symbol("x"), ints);
        Z3_ast y = Z3_mk_const(f.ctx, f.symbol("y"), ints);
        f.add(Z3_mk_le(f.ctx, y, Z3_mk_int(f.ctx, 10, ints)));
        f.add(Z3_mk_ge(f.ctx, x, y));
        unsigned hx = f.objective(x);
        unsigned hy = f.objective(y);
        ENSURE(f.check() == Z3_L_TRUE);
        ensure_symbolic_bounds(f, hx, 1, 0, 0);
        ensure_finite_bounds(f, hy, Z3_mk_int(f.ctx, 10, ints), Z3_INT_SORT);
    }
    {
        // y >= x grows with x: the limit +oo is not certified, the interval stays sound.
        opt_fixture f;
        Z3_ast x = f.real("x"), y = f.real("y");
        f.add(Z3_mk_ge(f.ctx, y, x));
        unsigned hx = f.objective(x);
        unsigned hy = f.objective(y);
        ENSURE(f.check() == Z3_L_TRUE);
        ensure_symbolic_bounds(f, hx, 1, 0, 0);
        Z3_ast lo = scalar_bound(f, hy, true);
        ENSURE(Z3_is_numeral_ast(f.ctx, lo) && Z3_algebraic_is_pos(f.ctx, lo));
        Z3_ast_vector v = Z3_optimize_get_upper_as_vector(f.ctx, f.opt, hy);
        ENSURE(v && Z3_get_error_code(f.ctx) == Z3_OK);
        Z3_ast_vector_inc_ref(f.ctx, v);
        ensure_value(f, Z3_ast_vector_get(f.ctx, v, 0), f.num(1));
        Z3_ast_vector_dec_ref(f.ctx, v);
    }
    for (bool minimize_first : {false, true})
    for (bool minimize_last : {false, true})
    for (bool enabled : {false, true})
    for (unsigned arith_solver : {2u, 6u}) {
        opt_fixture f;
        Z3_params p = Z3_mk_params(f.ctx);
        Z3_params_inc_ref(f.ctx, p);
        Z3_params_set_bool(f.ctx, p, f.symbol("optsmt_lex_after_unbounded"), enabled);
        Z3_params_set_bool(f.ctx, p, f.symbol("smt.auto_config"), false);
        Z3_params_set_uint(f.ctx, p, f.symbol("smt.arith.solver"), arith_solver);
        Z3_optimize_set_params(f.ctx, f.opt, p);
        Z3_params_dec_ref(f.ctx, p);
        Z3_sort ints = Z3_mk_int_sort(f.ctx);
        Z3_ast m = Z3_mk_const(f.ctx, f.symbol("m"), ints);
        Z3_ast r = Z3_mk_const(f.ctx, f.symbol("r"), ints);
        Z3_ast zero = Z3_mk_int(f.ctx, 0, ints);
        f.add(Z3_mk_lt(f.ctx, m, zero));
        unsigned first = f.objective(minimize_first ? f.sub(m, r) : f.sub(r, m), !minimize_first);
        unsigned middle = f.objective(m);
        unsigned last = f.objective(minimize_last ? r : Z3_mk_unary_minus(f.ctx, r), !minimize_last);
        ENSURE(f.check() == Z3_L_TRUE);
        ensure_symbolic_bounds(f, first, minimize_first ? -1 : 1, 0, 0);
        if (enabled)
            ensure_finite_bounds(f, middle, Z3_mk_int(f.ctx, -1, ints), Z3_INT_SORT);
        else {
            ensure_vector(f, middle, true, -1, f.num(0), 0, Z3_INT_SORT);
            ensure_vector(f, middle, false, 1, f.num(0), 0, Z3_INT_SORT);
        }
        ensure_vector(f, last, !minimize_last, minimize_last ? 1 : -1, f.num(0), 0, Z3_INT_SORT);
    }
    for (unsigned arith_solver : {2u, 6u}) {
        opt_fixture f;
        Z3_params p = Z3_mk_params(f.ctx);
        Z3_params_inc_ref(f.ctx, p);
        Z3_params_set_bool(f.ctx, p, f.symbol("smt.auto_config"), false);
        Z3_params_set_uint(f.ctx, p, f.symbol("smt.arith.solver"), arith_solver);
        Z3_optimize_set_params(f.ctx, f.opt, p);
        Z3_params_dec_ref(f.ctx, p);
        Z3_sort ints = Z3_mk_int_sort(f.ctx);
        Z3_ast m = Z3_mk_const(f.ctx, f.symbol("m"), ints);
        Z3_ast r = Z3_mk_const(f.ctx, f.symbol("r"), ints);
        f.add(Z3_mk_lt(f.ctx, m, Z3_mk_int(f.ctx, 0, ints)));
        unsigned first = f.objective(m);
        unsigned middle = f.objective(f.sub(m, r), false);
        unsigned last = f.objective(r, false);
        ENSURE(f.check() == Z3_L_TRUE);
        ensure_finite_bounds(f, first, Z3_mk_int(f.ctx, -1, ints), Z3_INT_SORT);
        ensure_symbolic_bounds(f, middle, -1, 0, 0);
        ensure_vector(f, last, false, 1, f.num(0), 0, Z3_INT_SORT);
    }
}

static void set_unbounded_curve(opt_fixture& f, bool enabled) {
    Z3_params p = Z3_mk_params(f.ctx);
    Z3_params_inc_ref(f.ctx, p);
    Z3_params_set_bool(f.ctx, p, f.symbol("optsmt_unbounded_curve"), enabled);
    Z3_optimize_set_params(f.ctx, f.opt, p);
    ENSURE(Z3_get_error_code(f.ctx) == Z3_OK);
    Z3_params_dec_ref(f.ctx, p);
}

static void tst_bounded_product_curve() {
    for (bool curve : {false, true}) {
        opt_fixture f;
        Z3_params p = Z3_mk_params(f.ctx);
        Z3_params_inc_ref(f.ctx, p);
        Z3_params_set_uint(f.ctx, p, f.symbol("smt.arith.solver"), 2);
        Z3_params_set_bool(f.ctx, p, f.symbol("elim_01"), false);
        Z3_params_set_bool(f.ctx, p, f.symbol("optsmt_unbounded_curve"), curve);
        Z3_params_set_uint(f.ctx, p, f.symbol("rlimit"), 0);
        Z3_optimize_set_params(f.ctx, f.opt, p);
        Z3_params_dec_ref(f.ctx, p);
        Z3_optimize_from_string(f.ctx, f.opt,
            "(declare-fun jbnal () Int)"
            "(declare-fun idqbn () Int)"
            "(declare-fun bclvd () Int)"
            "(assert (>= idqbn 1))"
            "(assert (>= bclvd 1))"
            "(assert (<= idqbn 4))"
            "(assert (<= jbnal 24))"
            "(assert (<= bclvd 128))"
            "(assert (>= jbnal 1))"
            "(maximize (* idqbn jbnal bclvd))");
        ENSURE(Z3_get_error_code(f.ctx) == Z3_OK);
        ENSURE(f.check() == Z3_L_TRUE);
        ensure_finite_bounds(f, 0, f.num(12288), Z3_INT_SORT);
        Z3_ast_vector objectives = Z3_optimize_get_objectives(f.ctx, f.opt);
        Z3_ast_vector_inc_ref(f.ctx, objectives);
        ensure_model_value(f, Z3_ast_vector_get(f.ctx, objectives, 0), f.num(-12288));
        Z3_ast_vector_dec_ref(f.ctx, objectives);
    }
}

static void tst_unbounded_curve_cancellation() {
    for (bool throw_after_cancel : {false, true}) {
        ast_manager m;
        reg_decl_plugins(m);
        scoped_rlimit budget(m.limit(), 1000000);
        arith_util a(m);
        opt::context ctx(m);
        params_ref p;
        p.set_uint("arith.solver", 6);
        generic_model_converter fm(m, "curve cancellation");
        struct completion_model : model {
            expr_ref value;
            bool &canceled;
            bool throw_after_cancel;

            completion_model(ast_manager &m, expr *value, bool &canceled, bool throw_after_cancel)
                : model(m), value(value, m), canceled(canceled), throw_after_cancel(throw_after_cancel) {}

            expr *get_some_value(sort *s) override {
                if (s != value->get_sort())
                    return model::get_some_value(s);
                if (!canceled) {
                    canceled = true;
                    m.limit().cancel();
                    if (throw_after_cancel)
                        throw default_exception(Z3_CANCELED_MSG);
                }
                return value;
            }
        };
        struct completion_solver : opt::opt_solver {
            using opt_solver::opt_solver;
            func_decl *missing = nullptr;
            bool canceled = false;
            bool throw_after_cancel = false;

            void get_model_core(model_ref &mdl) override {
                opt_solver::get_model_core(mdl);
                ENSURE(mdl);
                expr *value = mdl->get_const_interp(missing);
                ENSURE(value);
                model_ref copy = alloc(completion_model, get_manager(), value, canceled, throw_after_cancel);
                copy->copy_const_interps(*mdl);
                copy->copy_func_interps(*mdl);
                copy->copy_usort_interps(*mdl);
                copy->unregister_decl(missing);
                mdl = copy;
            }
        } s(m, p, fm);
        opt::optsmt optimizer(m, ctx);
        expr_ref x(m.mk_const(symbol("x"), a.mk_int()), m);
        expr_ref y(m.mk_const(symbol("y"), a.mk_int()), m);
        expr_ref z(m.mk_const(symbol("z"), a.mk_real()), m);
        expr_ref one(a.mk_int(1), m), two(a.mk_real(2), m);
        s.missing = to_app(z)->get_decl();
        s.throw_after_cancel = throw_after_cancel;
        s.assert_expr(a.mk_ge(a.mk_mul(x, y), one));
        s.assert_expr(a.mk_ge(y, one));
        // Completing z cancels inside the probe's private budget. Its algebraic
        // value makes the curve check return l_undef without a solver exception.
        s.assert_expr(m.mk_eq(a.mk_mul(z, z), two));
        ENSURE(s.check_sat(0, nullptr) == l_true);
        model_ref mdl;
        s.get_model(mdl);
        ctx.set_model(mdl);
        unsigned h = optimizer.add(to_app(x));
        optimizer.setup(s);
        optimizer.updt_params(p);
        rational initial;
        ENSURE(opt::model_value_bound(a, (*mdl)(x), true, initial));
        optimizer.update_lower(h, opt::inf_eps(initial));
        ENSURE(optimizer.lex(h, true) == l_undef);
        ENSURE(s.canceled && m.limit().is_canceled());
        ENSURE(m.limit().get_cancel_msg() == Z3_CANCELED_MSG);
        m.limit().reset_cancel();
        solver::scoped_push scope(s);
        s.assert_expr(m.mk_eq(x, one));
        ENSURE(s.check_sat(0, nullptr) == l_true);
    }
}

// nlsat's limit check gives up on integer variables, so a real objective over
// an integer variable is rejected before preprocessing spends any budget.
static void tst_nlsat_unbounded_reals_only() {
    ast_manager m;
    reg_decl_plugins(m);
    arith_util a(m);
    params_ref p;
    expr_ref x(m.mk_const(symbol("x"), a.mk_real()), m);
    expr_ref y(m.mk_const(symbol("y"), a.mk_real()), m);
    expr_ref n(m.mk_const(symbol("n"), a.mk_int()), m);
    expr_ref r(a.mk_to_real(n), m);
    expr_ref_vector hard(m);
    hard.push_back(a.mk_ge(x, a.mk_mul(r, r)));
    uint64_t start = m.limit().count();
    {
        opt::nlsat_opt engine(m, p);
        ENSURE(engine.prove_unbounded(hard, x, rational(0)) == l_undef);
    }
    ENSURE(m.limit().count() == start);
    hard.reset();
    hard.push_back(a.mk_ge(x, a.mk_mul(y, y)));
    opt::nlsat_opt engine(m, p);
    ENSURE(engine.prove_unbounded(hard, x, rational(0)) == l_true);
}

// Integer and mixed objectives cannot use the nlsat projection. A polynomial
// curve through the recent models certifies unboundedness instead: a ray,
// a quadratic, a cubic, or a unit direction of an objective variable.
static void tst_unbounded_curve() {
    {
        // x*y >= 1, y >= 1: the ray through the last two models
        opt_fixture f;
        Z3_sort integer = Z3_mk_int_sort(f.ctx);
        Z3_ast x = Z3_mk_const(f.ctx, f.symbol("x"), integer);
        Z3_ast y = Z3_mk_const(f.ctx, f.symbol("y"), integer);
        Z3_ast xy[] = {x, y};
        f.add(Z3_mk_ge(f.ctx, Z3_mk_mul(f.ctx, 2, xy), Z3_mk_int(f.ctx, 1, integer)));
        f.add(Z3_mk_ge(f.ctx, y, Z3_mk_int(f.ctx, 1, integer)));
        unsigned h = f.objective(x);
        ENSURE(f.check() == Z3_L_TRUE);
        ensure_symbolic_bounds(f, h, 1, 0, 0);
    }
    for (unsigned degree : {2u, 3u}) {
        // x = y^2 and x = y^3 with y >= 0: curves through three or four models
        opt_fixture f;
        Z3_sort integer = Z3_mk_int_sort(f.ctx);
        Z3_ast x = Z3_mk_const(f.ctx, f.symbol("x"), integer);
        Z3_ast y = Z3_mk_const(f.ctx, f.symbol("y"), integer);
        Z3_ast ys[] = {y, y, y};
        f.add(Z3_mk_eq(f.ctx, x, Z3_mk_mul(f.ctx, degree, ys)));
        f.add(Z3_mk_ge(f.ctx, y, Z3_mk_int(f.ctx, 0, integer)));
        unsigned h = f.objective(x);
        ENSURE(f.check() == Z3_L_TRUE);
        ensure_symbolic_bounds(f, h, 1, 0, 0);
    }
    {
        // minimize x = -y^2: unbounded below
        opt_fixture f;
        Z3_sort integer = Z3_mk_int_sort(f.ctx);
        Z3_ast x = Z3_mk_const(f.ctx, f.symbol("x"), integer);
        Z3_ast y = Z3_mk_const(f.ctx, f.symbol("y"), integer);
        f.add(Z3_mk_eq(f.ctx, x, Z3_mk_unary_minus(f.ctx, f.square(y))));
        unsigned h = f.objective(x, false);
        ENSURE(f.check() == Z3_L_TRUE);
        ensure_symbolic_bounds(f, h, -1, 0, 0);
    }
    {
        // mixed sorts: integer x, real y with x*y >= 1, y >= 1
        opt_fixture f;
        Z3_sort integer = Z3_mk_int_sort(f.ctx);
        Z3_ast x = Z3_mk_const(f.ctx, f.symbol("x"), integer);
        Z3_ast y = f.real("y");
        Z3_ast xy[] = {Z3_mk_int2real(f.ctx, x), y};
        f.add(Z3_mk_ge(f.ctx, Z3_mk_mul(f.ctx, 2, xy), f.num(1)));
        f.add(Z3_mk_ge(f.ctx, y, f.num(1)));
        unsigned h = f.objective(x);
        ENSURE(f.check() == Z3_L_TRUE);
        ensure_symbolic_bounds(f, h, 1, 0, 0);
    }
    {
        // bounded control: x*y <= 12 with x, y >= 1 has the maximum 12
        opt_fixture f;
        Z3_sort integer = Z3_mk_int_sort(f.ctx);
        Z3_ast x = Z3_mk_const(f.ctx, f.symbol("x"), integer);
        Z3_ast y = Z3_mk_const(f.ctx, f.symbol("y"), integer);
        Z3_ast xy[] = {x, y};
        f.add(Z3_mk_le(f.ctx, Z3_mk_mul(f.ctx, 2, xy), Z3_mk_int(f.ctx, 12, integer)));
        f.add(Z3_mk_ge(f.ctx, x, Z3_mk_int(f.ctx, 1, integer)));
        f.add(Z3_mk_ge(f.ctx, y, Z3_mk_int(f.ctx, 1, integer)));
        unsigned h = f.objective(x);
        ENSURE(f.check() == Z3_L_TRUE);
        ensure_finite_bounds(f, h, Z3_mk_int(f.ctx, 12, integer), Z3_INT_SORT);
    }
    {
        // lexicographic: after the unbounded x, y takes its limit 10
        opt_fixture f;
        Z3_sort integer = Z3_mk_int_sort(f.ctx);
        Z3_ast x = Z3_mk_const(f.ctx, f.symbol("x"), integer);
        Z3_ast y = Z3_mk_const(f.ctx, f.symbol("y"), integer);
        Z3_ast xy[] = {x, y};
        f.add(Z3_mk_ge(f.ctx, Z3_mk_mul(f.ctx, 2, xy), Z3_mk_int(f.ctx, 1, integer)));
        f.add(Z3_mk_le(f.ctx, y, Z3_mk_int(f.ctx, 10, integer)));
        unsigned hx = f.objective(x);
        unsigned hy = f.objective(y);
        ENSURE(f.check() == Z3_L_TRUE);
        ensure_symbolic_bounds(f, hx, 1, 0, 0);
        ensure_finite_bounds(f, hy, Z3_mk_int(f.ctx, 10, integer), Z3_INT_SORT);
    }
    for (bool curve : {true, false}) {
        // a real objective keeps the nlsat projection when the curve is disabled
        opt_fixture f;
        set_unbounded_curve(f, curve);
        Z3_ast x = f.real("x"), y = f.real("y");
        Z3_ast xy[] = {x, y};
        f.add(Z3_mk_ge(f.ctx, Z3_mk_mul(f.ctx, 2, xy), f.num(1)));
        f.add(Z3_mk_ge(f.ctx, y, f.num(1)));
        unsigned h = f.objective(x);
        ENSURE(f.check() == Z3_L_TRUE);
        ensure_symbolic_bounds(f, h, 1, 0, 0);
    }
}

// Issue #11690: a product of three bounded integers climbs for many rounds
// under the legacy arithmetic solver, so the curve certificate is tried. Every
// curve through the recent models leaves the box, which evaluating it at a few
// parameters shows; no solver query on the curve is needed. The cubic's query
// used to spend minutes in nlsat on resultants with large coefficients. The
// search itself takes about 45000 units, so it completes within 100000 only
// when the certificate attempts stay cheap.
static void tst_unbounded_curve_bounded_product() {
    opt_fixture f;
    Z3_params p = Z3_mk_params(f.ctx);
    Z3_params_inc_ref(f.ctx, p);
    Z3_params_set_uint(f.ctx, p, f.symbol("smt.arith.solver"), 2);
    Z3_params_set_bool(f.ctx, p, f.symbol("elim_01"), false);
    Z3_params_set_uint(f.ctx, p, f.symbol("rlimit"), 100000);
    Z3_optimize_set_params(f.ctx, f.opt, p);
    ENSURE(Z3_get_error_code(f.ctx) == Z3_OK);
    Z3_params_dec_ref(f.ctx, p);
    Z3_optimize_from_string(f.ctx, f.opt,
        "(declare-fun jbnal () Int)"
        "(declare-fun idqbn () Int)"
        "(declare-fun bclvd () Int)"
        "(assert (>= idqbn 1))"
        "(assert (>= bclvd 1))"
        "(assert (<= idqbn 4))"
        "(assert (<= jbnal 24))"
        "(assert (<= bclvd 128))"
        "(assert (>= jbnal 1))"
        "(maximize (* idqbn jbnal bclvd))");
    ENSURE(Z3_get_error_code(f.ctx) == Z3_OK);
    ENSURE(f.check() == Z3_L_TRUE);
    ensure_finite_bounds(f, 0, Z3_mk_int(f.ctx, 12288, Z3_mk_int_sort(f.ctx)), Z3_INT_SORT);
}

// maximize y with y = x*x, x >= 0 over the models (5, 25), (6, 36), (7, 49).
// The backward differences at (7, 49) are (1, 13) and (0, 2). The ray
// x = 7 + t, y = 49 + 13 t leaves the parabola at t = 1; the quadratic
// x = 7 + t, y = 49 + 13 t + 2 t (t + 1) / 2 = (7 + t)^2 stays on it.
// With only the last two models neither the ray nor a unit direction holds.
static void tst_unbounded_curve_parabola() {
    ast_manager m;
    reg_decl_plugins(m);
    arith_util a(m);
    params_ref p;
    app_ref x(m.mk_const(symbol("x"), a.mk_int()), m);
    app_ref y(m.mk_const(symbol("y"), a.mk_int()), m);
    expr_ref_vector hard(m);
    hard.push_back(a.mk_ge(x, a.mk_int(0)));
    hard.push_back(m.mk_eq(y, a.mk_mul(x, x)));
    sref_vector<model> models;
    for (int v : {5, 6, 7}) {
        model_ref mdl = alloc(model, m);
        mdl->register_decl(x->get_decl(), a.mk_int(v));
        mdl->register_decl(y->get_decl(), a.mk_int(v * v));
        models.push_back(mdl.get());
    }
    opt::curve_certificate curve(m, p);
    ENSURE(curve.prove_unbounded(hard, y, models) == l_true);
    ENSURE(std::strcmp(curve.kind_name(), "quadratic") == 0);
    sref_vector<model> last_two;
    last_two.push_back(models.get(1));
    last_two.push_back(models.get(2));
    opt::curve_certificate ray(m, p);
    ENSURE(ray.prove_unbounded(hard, y, last_two) == l_undef);
}

static void set_lp_relaxation(opt_fixture& f, bool relax) {
    Z3_params p = Z3_mk_params(f.ctx);
    Z3_params_inc_ref(f.ctx, p);
    Z3_params_set_bool(f.ctx, p, f.symbol("maxres.lp_relaxation"), relax);
    Z3_optimize_set_params(f.ctx, f.opt, p);
    ENSURE(Z3_get_error_code(f.ctx) == Z3_OK);
    Z3_params_dec_ref(f.ctx, p);
}

static void tst_bounded_integer_ite() {
    for (unsigned arith_solver : {2u, 6u})
    for (bool relax : {true, false}) {
        opt_fixture f;
        set_lp_relaxation(f, relax);
        Z3_params p = Z3_mk_params(f.ctx);
        Z3_params_inc_ref(f.ctx, p);
        Z3_params_set_uint(f.ctx, p, f.symbol("smt.arith.solver"), arith_solver);
        Z3_optimize_set_params(f.ctx, f.opt, p);
        ENSURE(Z3_get_error_code(f.ctx) == Z3_OK);
        Z3_params_dec_ref(f.ctx, p);

        Z3_sort ints = Z3_mk_int_sort(f.ctx);
        Z3_ast x = Z3_mk_const(f.ctx, f.symbol("x"), ints);
        Z3_ast y = Z3_mk_const(f.ctx, f.symbol("y"), ints);
        Z3_ast zero = Z3_mk_int(f.ctx, 0, ints);
        Z3_ast one = Z3_mk_int(f.ctx, 1, ints);
        Z3_ast three = Z3_mk_int(f.ctx, 3, ints);
        f.add(Z3_mk_ge(f.ctx, x, zero));
        f.add(Z3_mk_le(f.ctx, x, one));
        f.add(Z3_mk_ge(f.ctx, y, zero));
        f.add(Z3_mk_le(f.ctx, y, three));
        Z3_ast objective = Z3_mk_ite(f.ctx, Z3_mk_eq(f.ctx, x, zero), f.sub(y, one), x);
        unsigned h = f.objective(objective);
        ENSURE(f.check() == Z3_L_TRUE);
        ensure_finite_bounds(f, h, f.num(2), Z3_INT_SORT);
        ensure_model_value(f, objective, f.num(2));
        ensure_model_value(f, x, zero);
        ensure_model_value(f, y, three);
    }
}

// The model of a check has the value that is reported as the optimum of its objective,
// also when the search improves this value several times.
static void tst_model_reaches_optimum() {
    for (unsigned seed = 0; seed < 6; ++seed) {
        auto set_seed = [&](opt_fixture& f) {
            Z3_params p = Z3_mk_params(f.ctx);
            Z3_params_inc_ref(f.ctx, p);
            Z3_params_set_uint(f.ctx, p, f.symbol("smt.random_seed"), seed);
            Z3_optimize_set_params(f.ctx, f.opt, p);
            ENSURE(Z3_get_error_code(f.ctx) == Z3_OK);
            Z3_params_dec_ref(f.ctx, p);
        };
        {
            // Lexicographic: the least square of 3 <= y <= 7 is 9.
            opt_fixture f;
            set_seed(f);
            Z3_sort ints = Z3_mk_int_sort(f.ctx);
            auto num = [&](int n) { return Z3_mk_int(f.ctx, n, ints); };
            Z3_ast y = Z3_mk_const(f.ctx, f.symbol("y"), ints);
            Z3_ast v = Z3_mk_const(f.ctx, f.symbol("v"), ints);
            Z3_ast v_mod_4 = Z3_mk_mod(f.ctx, v, num(4));
            Z3_ast y_squared = f.square(y);
            Z3_ast distinct[] = {y, v};
            f.add(Z3_mk_le(f.ctx, num(1), v));
            f.add(Z3_mk_le(f.ctx, v, num(7)));
            unsigned first = f.objective(v_mod_4, false);
            unsigned second = f.objective(y_squared, false);
            f.add(Z3_mk_distinct(f.ctx, 2, distinct));
            f.add(Z3_mk_le(f.ctx, num(3), y));
            f.add(Z3_mk_le(f.ctx, y, num(7)));
            ENSURE(f.check() == Z3_L_TRUE);
            ensure_finite_bounds(f, first, f.num(0), Z3_INT_SORT);
            ensure_finite_bounds(f, second, f.num(9), Z3_INT_SORT);
            ensure_model_value(f, v_mod_4, num(0));
            ensure_model_value(f, y_squared, num(9));
        }
        {
            // Box: the second check returns the model of the second objective.
            opt_fixture f("box");
            set_seed(f);
            Z3_sort ints = Z3_mk_int_sort(f.ctx);
            auto num = [&](int n) { return Z3_mk_int(f.ctx, n, ints); };
            Z3_ast y = Z3_mk_const(f.ctx, f.symbol("y"), ints);
            Z3_ast v = Z3_mk_const(f.ctx, f.symbol("v"), ints);
            Z3_ast factors[] = {Z3_mk_mod(f.ctx, num(1), y), y};
            Z3_ast product = Z3_mk_mul(f.ctx, 2, factors);
            f.add(Z3_mk_le(f.ctx, num(0), v));
            f.add(Z3_mk_le(f.ctx, v, num(10)));
            f.objective(product, false);
            f.add(Z3_mk_le(f.ctx, num(-3), y));
            f.add(Z3_mk_le(f.ctx, y, num(-2)));
            f.objective(product, true);
            ENSURE(f.check() == Z3_L_TRUE);
            ensure_model_value(f, product, num(-3));
            ENSURE(f.check() == Z3_L_TRUE);
            ensure_model_value(f, product, num(-2));
        }
    }
}

// An initial value is a hint. It must not move a variable out of its bounds, and a
// feasible one must become the value of the variable, not be added to its value.
static void tst_initial_value() {
    for (unsigned arith_solver : {2u, 6u})
    for (int hint : {7, 0, 20}) {
        // The maximum of x with 7 <= x <= 11 and 4*x <= 31 is 31/4.
        opt_fixture f;
        Z3_params p = Z3_mk_params(f.ctx);
        Z3_params_inc_ref(f.ctx, p);
        Z3_params_set_uint(f.ctx, p, f.symbol("smt.arith.solver"), arith_solver);
        Z3_optimize_set_params(f.ctx, f.opt, p);
        ENSURE(Z3_get_error_code(f.ctx) == Z3_OK);
        Z3_params_dec_ref(f.ctx, p);
        Z3_ast x = f.real("x");
        Z3_ast product[] = {f.num(4), x};
        f.add(Z3_mk_ge(f.ctx, x, f.num(7)));
        f.add(Z3_mk_le(f.ctx, x, f.num(11)));
        f.add(Z3_mk_le(f.ctx, Z3_mk_mul(f.ctx, 2, product), f.num(31)));
        unsigned h = f.objective(x, true);
        Z3_optimize_set_initial_value(f.ctx, f.opt, x, f.num(hint));
        ENSURE(Z3_get_error_code(f.ctx) == Z3_OK);
        ENSURE(f.check() == Z3_L_TRUE);
        ensure_finite_bounds(f, h, f.num(31, 4));
        ensure_model_value(f, x, f.num(31, 4));
    }
}

// An initial value can move basic variables out of their bounds. It must not
// change the answer, and the model must satisfy the assertions.
static void tst_initial_value_basic_bounds() {
    auto eval = [](char const* script) {
        Z3_config cfg = Z3_mk_config();
        Z3_context ctx = Z3_mk_context(cfg);
        Z3_del_config(cfg);
        std::string result = Z3_eval_smtlib2_string(ctx, script);
        Z3_del_context(ctx);
        return result;
    };
    ENSURE(eval(R"(
        (set-logic QF_LIA)
        (declare-const x6 Int)
        (declare-const x Int)
        (assert (< x6 6039487805))
        (assert (< (+ (* 13 x) (* x6 (- 1))) x6))
        (maximize (+ x x6))
        (maximize x6)
        (set-initial-value x 0)
        (check-sat)
        (eval (and (< x6 6039487805) (< (+ (* 13 x) (* x6 (- 1))) x6)))
        (eval x6)
    )") == "sat\ntrue\n6039487804\n");
    ENSURE(eval(R"(
        (set-logic QF_LIA)
        (declare-const x Int)
        (declare-const y Int)
        (declare-const k Int)
        (assert (= y (+ (* 11 k) 5)))
        (assert (<= (+ (* 2 x) (* 11 y)) (- 93)))
        (assert (>= y (- 192)))
        (maximize (+ (* 11 x) (* 7 y)))
        (set-initial-value k 5)
        (check-sat)
        (eval (and (= y (+ (* 11 k) 5)) (<= (+ (* 2 x) (* 11 y)) (- 93)) (>= y (- 192))))
        (eval (+ (* 11 x) (* 7 y)))
    )") == "sat\ntrue\n9220\n");
    ENSURE(eval(R"(
        (set-logic QF_LRA)
        (declare-const x Real)
        (declare-const y Real)
        (assert (<= (+ x y) 1))
        (set-initial-value x 5.0)
        (check-sat)
        (push)
        (check-sat)
        (eval (<= (+ x y) 1))
    )") == "sat\nsat\ntrue\n");
}

static void tst_min_max_ite_sums() {
    struct test_case {
        char const* constraints;
        bool maximize;
        int expected;
        bool is_real = false;
        char const* objective = "x";
    };
    test_case const cases[] = {
        {"(assert (or a b))"
         "(assert (>= x (+ (ite a 1 0) (ite b 1 0))))", false, 1},
        {"(assert (or a b))"
         "(assert (>= x (ite a 1 0)))", false, 0},
        {"(assert (or a b))"
         "(assert (>= x (ite a 1 0)))"
         "(assert (>= x (+ (ite a 0 1) (ite b 1 0) (ite c 1 0))))", false, 1},
        {"(assert (or a b))(assert (or a c))(assert (or b c))"
         "(assert (>= x (ite a 1 0)))"
         "(assert (>= x (+ (ite a 1 0) (ite b 1 0) (ite c 1 0))))", false, 2},
        {"(assert (or a b))"
         "(assert (<= x (+ (ite a 1 0) (ite b 1 0))))", true, 2},
        {"(assert (or a b))"
         "(assert (<= x (ite a 1 0)))"
         "(assert (<= x (+ (ite a 0 1) (ite b 1 0) (ite c 1 0))))", true, 1},
        {"(assert (>= x (ite (= x 0) 1 0)))", false, 1},
        {"(assert (or a b))"
         "(assert (>= x (+ (ite a 1 0) (ite b 1 0))))"
         "(assert (>= x (ite (= x 1) 1 0)))", false, 1},
        {"(assert (<= x (ite (= x 0) 1 0)))", true, 0},
        {"(assert (or a b))"
         "(assert (>= x (+ (ite a 1 0) (ite b 1 0))))"
         "(assert (= y (+ x 7)))", false, 1},
        {"(assert (or a b))"
         "(assert (>= x (+ (ite a 1.0 0.0) (ite b 1.0 0.0))))", false, 1, true},
        {"(assert (or a b))"
         "(assert (<= x (+ (ite a 1.0 0.0) (ite b 1.0 0.0))))", true, 2, true},
        {"(define-fun-rec read_x ((n Int)) Int (ite (= n 0) x (read_x (- n 1))))"
         "(assert (= (read_x 0) 5))"
         "(assert (>= x (ite a 1 0)))", false, 5},
        {"(define-fun-rec read_x ((n Int)) Int (ite (= n 0) x (read_x (- n 1))))"
         "(assert (= (read_x 0) (- 1)))"
         "(assert (<= x (ite a 1 0)))", true, -1},
        {"(declare-fun f (Int) Int)(declare-const t Int)(declare-const u Int)"
         "(assert (<= t u))(assert (<= u 0))(assert (>= t 0))"
         "(assert (= (f t) 5))"
         "(assert (>= (f 0) (ite a 1 0)))", false, 5, false, "(f 0)"},
        {"(declare-fun f (Int) Int)(declare-const t Int)(declare-const u Int)"
         "(assert (<= t u))(assert (<= u 0))(assert (>= t 0))"
         "(assert (= (f t) (- 1)))"
         "(assert (<= (f 0) (ite a 1 0)))", true, -1, false, "(f 0)"}
    };
    for (unsigned arith_solver : {2u, 6u})
    for (bool elim_01 : {false, true})
    for (bool incremental : {false, true})
    for (auto const& t : cases) {
        opt_fixture f;
        Z3_params p = Z3_mk_params(f.ctx);
        Z3_params_inc_ref(f.ctx, p);
        Z3_params_set_uint(f.ctx, p, f.symbol("smt.arith.solver"), arith_solver);
        Z3_params_set_bool(f.ctx, p, f.symbol("elim_01"), elim_01);
        Z3_params_set_bool(f.ctx, p, f.symbol("incremental"), incremental);
        Z3_optimize_set_params(f.ctx, f.opt, p);
        Z3_params_dec_ref(f.ctx, p);
        std::string problem =
            "(declare-const a Bool)(declare-const b Bool)(declare-const c Bool)"
            "(declare-const y Int)";
        problem += t.is_real ? "(declare-const x Real)" : "(declare-const x Int)";
        problem += t.constraints;
        problem += t.maximize ? "(maximize " : "(minimize ";
        problem += t.objective;
        problem += ")";
        Z3_optimize_from_string(f.ctx, f.opt, problem.c_str());
        ENSURE(Z3_get_error_code(f.ctx) == Z3_OK);
        ENSURE(f.check() == Z3_L_TRUE);
        ensure_finite_bounds(f, 0, f.num(t.expected), Z3_INT_SORT);
        Z3_ast_vector objectives = Z3_optimize_get_objectives(f.ctx, f.opt);
        Z3_ast_vector_inc_ref(f.ctx, objectives);
        ensure_model_value(f, Z3_ast_vector_get(f.ctx, objectives, 0),
                           f.num(t.maximize ? -t.expected : t.expected));
        Z3_ast_vector_dec_ref(f.ctx, objectives);
        Z3_model model = Z3_optimize_get_model(f.ctx, f.opt);
        Z3_model_inc_ref(f.ctx, model);
        Z3_ast_vector hard = Z3_optimize_get_assertions(f.ctx, f.opt);
        Z3_ast_vector_inc_ref(f.ctx, hard);
        for (unsigned i = 0; i < Z3_ast_vector_size(f.ctx, hard); ++i) {
            Z3_ast value = nullptr;
            ENSURE(Z3_model_eval(f.ctx, model, Z3_ast_vector_get(f.ctx, hard, i), false, &value));
            ENSURE(Z3_get_bool_value(f.ctx, value) == Z3_L_TRUE);
        }
        Z3_ast_vector_dec_ref(f.ctx, hard);
        Z3_model_dec_ref(f.ctx, model);
    }
}

// MaxLex asserts the soft constraints that hold in the model of the last check.
// The solver drops this model then, so MaxLex must keep it as the result.
static void tst_maxlex_model() {
    {
        // x and y are optimized before n.
        opt_fixture f;
        Z3_sort ints = Z3_mk_int_sort(f.ctx);
        Z3_ast x = Z3_mk_const(f.ctx, f.symbol("x"), ints);
        Z3_ast y = Z3_mk_const(f.ctx, f.symbol("y"), ints);
        Z3_ast n = Z3_mk_const(f.ctx, f.symbol("n"), ints);
        f.add(Z3_mk_ge(f.ctx, x, Z3_mk_int(f.ctx, 50, ints)));
        f.add(Z3_mk_ge(f.ctx, y, Z3_mk_int(f.ctx, 2, ints)));
        f.add(Z3_mk_ge(f.ctx, n, Z3_mk_int(f.ctx, 0, ints)));
        f.add(Z3_mk_le(f.ctx, n, Z3_mk_int(f.ctx, 5, ints)));
        f.objective(x, false);
        f.objective(y, false);
        unsigned h = f.objective(n);
        Z3_optimize_assert_soft(f.ctx, f.opt, Z3_mk_le(f.ctx, x, Z3_mk_int(f.ctx, 100, ints)), "1", nullptr);
        ENSURE(f.check() == Z3_L_TRUE);
        ensure_finite_bounds(f, h, f.num(5), Z3_INT_SORT);
        ensure_model_value(f, n, f.num(5));
    }
    // a and b are not both true. The first group costs 1, and in the second
    // group a can hold; with refuted, its other constraint cannot.
    for (bool refuted : {false, true}) {
        opt_fixture f;
        Z3_sort bools = Z3_mk_bool_sort(f.ctx);
        Z3_ast a = Z3_mk_const(f.ctx, f.symbol("a"), bools);
        Z3_ast b = Z3_mk_const(f.ctx, f.symbol("b"), bools);
        Z3_ast both[] = {a, b};
        Z3_ast one_false[] = {Z3_mk_not(f.ctx, a), Z3_mk_not(f.ctx, b)};
        f.add(Z3_mk_or(f.ctx, 2, one_false));
        Z3_optimize_assert_soft(f.ctx, f.opt, Z3_mk_and(f.ctx, 2, both), "1", f.symbol("first"));
        unsigned second = Z3_optimize_assert_soft(f.ctx, f.opt, a, "2", f.symbol("second"));
        if (refuted)
            Z3_optimize_assert_soft(f.ctx, f.opt, Z3_mk_and(f.ctx, 2, both), "1", f.symbol("second"));
        ENSURE(f.check() == Z3_L_TRUE);
        ensure_finite_bounds(f, second, f.num(refuted), Z3_INT_SORT);
        ensure_model_value(f, Z3_mk_ite(f.ctx, a, f.num(1), f.num(0)), f.num(1));
    }
}

// A cardinality constraint over the soft literals has an integral linear
// relaxation, so the relaxation bound n - k meets the first rounded
// assignment. A vertex cover of K4 has relaxation bound 2 and optimum 3, so
// the cores still decide it. Both answers are the same without the relaxation.
static void tst_maxsmt_lp_relaxation() {
    for (bool relax : {true, false}) {
        {
            opt_fixture f;
            set_lp_relaxation(f, relax);
            unsigned const n = 12, k = 5;
            Z3_ast xs[n];
            for (unsigned i = 0; i < n; ++i) {
                std::string name = "x" + std::to_string(i);
                xs[i] = Z3_mk_const(f.ctx, f.symbol(name.c_str()), Z3_mk_bool_sort(f.ctx));
            }
            f.add(Z3_mk_atmost(f.ctx, n, xs, k));
            unsigned cost = 0;
            for (unsigned i = 0; i < n; ++i)
                cost = Z3_optimize_assert_soft(f.ctx, f.opt, xs[i], "1", f.symbol("cost"));
            ENSURE(cost == 0);
            ENSURE(f.check() == Z3_L_TRUE);
            ensure_finite_bounds(f, cost, f.num(n - k), Z3_INT_SORT);
        }
        {
            opt_fixture f;
            set_lp_relaxation(f, relax);
            Z3_ast xs[4];
            for (unsigned i = 0; i < 4; ++i) {
                std::string name = "v" + std::to_string(i);
                xs[i] = Z3_mk_const(f.ctx, f.symbol(name.c_str()), Z3_mk_bool_sort(f.ctx));
            }
            for (unsigned i = 0; i < 4; ++i)
                for (unsigned j = i + 1; j < 4; ++j) {
                    Z3_ast edge[] = {xs[i], xs[j]};
                    f.add(Z3_mk_or(f.ctx, 2, edge));
                }
            unsigned cost = 0;
            for (unsigned i = 0; i < 4; ++i)
                cost = Z3_optimize_assert_soft(f.ctx, f.opt, Z3_mk_not(f.ctx, xs[i]), "1", f.symbol("cost"));
            ENSURE(cost == 0);
            ENSURE(f.check() == Z3_L_TRUE);
            ensure_finite_bounds(f, cost, f.num(3), Z3_INT_SORT);
        }
    }
}

// Three constants of a type with two values are not pairwise distinct. Only the
// soft constraints use the type, so the solver must learn about its theory from them.
static void tst_soft_equalities() {
    for (bool record : {false, true}) {
        opt_fixture f;
        Z3_symbol names[] = {f.symbol("red"), f.symbol("green")};
        Z3_func_decl values[2], testers[2], mk, get;
        Z3_sort bools = Z3_mk_bool_sort(f.ctx);
        Z3_sort s = record ? Z3_mk_tuple_sort(f.ctx, f.symbol("box"), 1, names, &bools, &mk, &get)
                           : Z3_mk_enumeration_sort(f.ctx, f.symbol("color"), 2, names, values, testers);
        Z3_ast a = Z3_mk_const(f.ctx, f.symbol("a"), s);
        Z3_ast b = Z3_mk_const(f.ctx, f.symbol("b"), s);
        Z3_ast c = Z3_mk_const(f.ctx, f.symbol("c"), s);
        Z3_ast x = f.real("x");
        f.add(Z3_mk_le(f.ctx, x, f.num(3)));
        f.objective(x);
        unsigned cost = 0;
        for (Z3_ast e : {Z3_mk_eq(f.ctx, a, b), Z3_mk_eq(f.ctx, a, c), Z3_mk_eq(f.ctx, b, c)})
            cost = Z3_optimize_assert_soft(f.ctx, f.opt, Z3_mk_not(f.ctx, e), "1", f.symbol("cost"));
        ENSURE(f.check() == Z3_L_TRUE);
        ensure_finite_bounds(f, cost, f.num(1), Z3_INT_SORT);
    }
}

// The hard clauses force a2 and a1 to false, so they form a mutex and all
// three soft constraints are violated: the optimum is 2 + 1 + 3 = 6.
// Preprocessing replaces the mutex softs a2 (weight 2) and a1 (weight 1) by
// (or a2 a1) and (or a2), each with weight 1, and raises the lower bound by 1.
// The new (or a2 a1) is the same term as the user's soft (or a2 a1), whose
// weight 3 must be added to, not overwritten. Creating a2 before a1 keeps the
// user's disjunction unchanged until preprocessing, so the two terms meet.
static void tst_maxsmt_mutex_existing_disjunction() {
    for (char const* engine : {"maxres", "wmax", "rc2", "pd-maxres"}) {
        opt_fixture f;
        Z3_params p = Z3_mk_params(f.ctx);
        Z3_params_inc_ref(f.ctx, p);
        Z3_params_set_symbol(f.ctx, p, f.symbol("maxsat_engine"), f.symbol(engine));
        Z3_optimize_set_params(f.ctx, f.opt, p);
        ENSURE(Z3_get_error_code(f.ctx) == Z3_OK);
        Z3_params_dec_ref(f.ctx, p);

        Z3_sort bools = Z3_mk_bool_sort(f.ctx);
        Z3_ast a = Z3_mk_const(f.ctx, f.symbol("a"), bools);
        Z3_ast a2 = Z3_mk_const(f.ctx, f.symbol("a2"), bools);
        Z3_ast a1 = Z3_mk_const(f.ctx, f.symbol("a1"), bools);
        Z3_ast c1[] = {Z3_mk_not(f.ctx, a), Z3_mk_not(f.ctx, a2)};
        Z3_ast c2[] = {a, Z3_mk_not(f.ctx, a2)};
        Z3_ast c3[] = {a2, Z3_mk_not(f.ctx, a1)};
        f.add(Z3_mk_or(f.ctx, 2, c1));
        f.add(Z3_mk_or(f.ctx, 2, c2));
        f.add(Z3_mk_or(f.ctx, 2, c3));
        Z3_ast either[] = {a2, a1};
        unsigned cost = Z3_optimize_assert_soft(f.ctx, f.opt, a2, "2", f.symbol("cost"));
        Z3_optimize_assert_soft(f.ctx, f.opt, a1, "1", f.symbol("cost"));
        Z3_optimize_assert_soft(f.ctx, f.opt, Z3_mk_or(f.ctx, 2, either), "3", f.symbol("cost"));
        ENSURE(cost == 0);
        ENSURE(f.check() == Z3_L_TRUE);
        ensure_finite_bounds(f, cost, f.num(6), Z3_INT_SORT);
    }
}

// #12320: after maximizing x, the witness must also maximize y at x = 1.
static void tst_symba_lex_model() {
    opt_fixture f("lex", 64, true, 100000, "symba");
    Z3_optimize_from_string(f.ctx, f.opt,
        "(declare-const x Int) (declare-const y Real) "
        "(assert (and (>= x 0) (>= y 0) (<= (+ x y) 2) (<= x 1)))");
    ENSURE(Z3_get_error_code(f.ctx) == Z3_OK);
    Z3_ast x = Z3_mk_const(f.ctx, f.symbol("x"), Z3_mk_int_sort(f.ctx));
    Z3_ast y = f.real("y");
    unsigned hx = f.objective(x);
    unsigned hy = f.objective(y);
    ENSURE(f.check() == Z3_L_TRUE);
    ensure_finite_bounds(f, hx, f.num(1), Z3_INT_SORT);
    ensure_finite_bounds(f, hy, f.num(1), Z3_INT_SORT);
    ensure_model_value(f, x, f.num(1));
    ensure_model_value(f, y, f.num(1));
}

// #12320: the initial feasible model need not attain the final bound.
static void tst_symba_optimal_model() {
    opt_fixture f("lex", 64, true, 100000, "symba");
    // A real slack selects theory_inf_arith without changing the integer objectives.
    Z3_optimize_from_string(f.ctx, f.opt,
        "(declare-const a Int) (declare-const b Int) "
        "(declare-const r Real) (assert (>= r 0)) "
        "(assert (or (and (= a 0) (= b 0)) (and (= a 1) (= b 2)))) "
        "(assert (<= b 2))");
    ENSURE(Z3_get_error_code(f.ctx) == Z3_OK);
    Z3_sort integer = Z3_mk_int_sort(f.ctx);
    Z3_ast a = Z3_mk_const(f.ctx, f.symbol("a"), integer);
    Z3_ast b = Z3_mk_const(f.ctx, f.symbol("b"), integer);
    unsigned h = f.objective(b);
    ENSURE(f.check() == Z3_L_TRUE);
    ensure_finite_bounds(f, h, f.num(2), Z3_INT_SORT);
    ensure_model_value(f, b, f.num(2));
    ensure_model_value(f, a, f.num(1));
}

// An unbounded second objective must preserve the first objective's optimum.
static void tst_symba_lex_unbounded_model() {
    for (bool nonnegative_y : {false, true}) {
        opt_fixture f("lex", 64, true, 100000, "symba");
        Z3_optimize_from_string(f.ctx, f.opt,
            "(declare-const x Real) (declare-const y Real) (declare-const z Int) "
            "(assert (<= x 5)) (assert (<= (+ x z) 7)) (assert (>= z 0))");
        ENSURE(Z3_get_error_code(f.ctx) == Z3_OK);
        Z3_ast x = f.real("x");
        Z3_ast y = f.real("y");
        if (nonnegative_y)
            Z3_optimize_assert(f.ctx, f.opt, Z3_mk_ge(f.ctx, y, f.num(0)));
        unsigned hx = f.objective(x);
        unsigned hy = f.objective(y);
        ENSURE(f.check() == Z3_L_TRUE);
        ensure_finite_bounds(f, hx, f.num(5), Z3_INT_SORT);
        ensure_symbolic_bounds(f, hy, 1, 0, 0);
        ensure_model_value(f, x, f.num(5));
    }
}

// The baseline can improve x after a different witness has been cached.
static void tst_symba_lex_baseline_witness() {
    opt_fixture f("lex", 64, true, 100000, "symba");
    // A real slack selects theory_inf_arith without changing the integer objectives.
    Z3_optimize_from_string(f.ctx, f.opt,
        "(declare-const x Int) (declare-const y Int) (declare-const z Int) "
        "(declare-const r Real) (assert (>= r 0)) "
        "(assert (or (and (= z 0) (= x (- 45828867941))) "
        "            (and (= z 1) (= x (- 45697614632))) "
        "            (and (= z 2) (<= x (- 45697614631)))))");
    ENSURE(Z3_get_error_code(f.ctx) == Z3_OK);
    Z3_sort integer = Z3_mk_int_sort(f.ctx);
    Z3_ast x = Z3_mk_const(f.ctx, f.symbol("x"), integer);
    Z3_ast y = Z3_mk_const(f.ctx, f.symbol("y"), integer);
    unsigned hx = f.objective(x);
    unsigned hy = f.objective(y);
    ENSURE(f.check() == Z3_L_TRUE);
    Z3_ast expected = Z3_mk_int64(f.ctx, -45697614631LL, integer);
    ensure_finite_bounds(f, hx, expected, Z3_INT_SORT);
    ensure_symbolic_bounds(f, hy, 1, 0, 0);
    ensure_model_value(f, x, expected);
}

static void tst_symba_bounds() {
    // An integer slack selects theory_inf_arith instead of the pure-LRA
    // shortcut, so these cases exercise SYMBA's vector-bound updates.
    for (bool strict : {false, true}) {
        opt_fixture f("lex", 64, true, 100000, "symba");
        Z3_ast x = f.real("x");
        Z3_ast n = Z3_mk_const(f.ctx, f.symbol("n"), Z3_mk_int_sort(f.ctx));
        Z3_ast slack = Z3_mk_int2real(f.ctx, n);
        f.add(Z3_mk_ge(f.ctx, slack, f.num(0)));
        Z3_ast total = f.sum(x, slack);
        f.add(strict ? Z3_mk_lt(f.ctx, total, f.num(2)) : Z3_mk_le(f.ctx, total, f.num(2)));
        unsigned h = f.objective(x);
        ENSURE(f.check() == Z3_L_TRUE);
        if (strict)
            ensure_symbolic_bounds(f, h, 0, 2, -1);
        else
            ensure_finite_bounds(f, h, f.num(2), Z3_INT_SORT);
    }

    opt_fixture f("lex", 64, true, 100000, "symba");
    Z3_ast x = f.real("x"), y = f.real("y");
    Z3_ast n = Z3_mk_const(f.ctx, f.symbol("n"), Z3_mk_int_sort(f.ctx));
    Z3_ast slack = Z3_mk_int2real(f.ctx, n);
    f.add(Z3_mk_ge(f.ctx, x, f.num(0)));
    f.add(Z3_mk_ge(f.ctx, y, f.num(0)));
    f.add(Z3_mk_ge(f.ctx, slack, f.num(0)));
    f.add(Z3_mk_le(f.ctx, f.sum(f.sum(x, y), slack), f.num(5)));
    unsigned first = f.objective(x), second = f.objective(y);
    ENSURE(f.check() == Z3_L_TRUE);
    ensure_finite_bounds(f, first, f.num(5), Z3_INT_SORT);
    ensure_finite_bounds(f, second, f.num(0), Z3_INT_SORT);
    // Legacy SYMBA may retain its initial feasible model even with tight
    // bounds. Witness selection is not changed by the value representation.
}

static void tst_symba_boolean_equality_bounds() {
    scoped_auto_config restore_auto_config;
    gparams::set("auto_config", "false");
    for (char const* priority : {"box", "lex"}) {
        for (char const* engine : {"basic", "symba"}) {
            for (bool maximize : {false, true}) {
                opt_fixture f(priority, 64, true, 100000, engine);
                Z3_ast x = f.real("x"), y = f.real("y");
                Z3_ast args[] = {Z3_mk_eq(f.ctx, x, f.num(0)),
                                 Z3_mk_eq(f.ctx, f.num(0), y)};
                f.add(Z3_mk_distinct(f.ctx, 2, args));
                f.add(Z3_mk_gt(f.ctx, y, f.num(0)));
                unsigned h = f.objective(x, maximize);
                ENSURE(f.check() == Z3_L_TRUE);
                ensure_finite_bounds(f, h, f.num(0), Z3_INT_SORT);
                ensure_model_value(f, x, f.num(0));
            }
        }
        opt_fixture unbounded(priority, 64, true, 100000, "symba");
        Z3_ast x = unbounded.real("x"), y = unbounded.real("y");
        Z3_ast args[] = {Z3_mk_eq(unbounded.ctx, x, unbounded.num(0)),
                         Z3_mk_eq(unbounded.ctx, unbounded.num(0), y)};
        unbounded.add(Z3_mk_distinct(unbounded.ctx, 2, args));
        unbounded.add(Z3_mk_eq(unbounded.ctx, y, unbounded.num(0)));
        unsigned h = unbounded.objective(x);
        ENSURE(unbounded.check() == Z3_L_TRUE);
        ensure_symbolic_bounds(unbounded, h, 1, 0, 0);
    }
}

// Check unsigned BV maximum 9 and minimum 3 as Int scalar bounds,
// with coefficient vectors [0, 9, 0] and [0, 3, 0].
static void tst_bitvector_bounds() {
    for (bool maximize : {true, false}) {
        opt_fixture f;
        Z3_sort bv = Z3_mk_bv_sort(f.ctx, 8);
        Z3_ast x = Z3_mk_const(f.ctx, f.symbol("x"), bv);
        f.add(Z3_mk_bvuge(f.ctx, x, Z3_mk_int(f.ctx, 3, bv)));
        f.add(Z3_mk_bvule(f.ctx, x, Z3_mk_int(f.ctx, 9, bv)));
        unsigned h = f.objective(x, maximize);
        // Optimize the unsigned eight-bit range [3, 9] in each direction.
        ENSURE(f.check() == Z3_L_TRUE);
        // BV objectives lower to MaxSMT, not to the algebraic-value cache.
        ensure_finite_bounds(f, h, f.num(maximize ? 9 : 3), Z3_INT_SORT);
    }
}

// Only (a,b,c,d) = (1,0,4,2) is feasible. The model gives 2*5 + 252,
// but a missed BV round-trip merge used to give an optimum of 260.
static void tst_bv_roundtrip_bound() {
    std::istringstream input(R"(
(set-logic ALL)
(define-fun f ((x Int) (y Int) (z Int)) Int
  (let ((a ((_ int2bv 8) x)) (b ((_ int2bv 8) y)) (c ((_ int2bv 8) z)))
    (let ((d (bvadd (bvor a b) c)))
      (let ((q (bvsmod (bvnot (bvadd a b)) (ite (= d #x00) #x01 d))))
        (bv2nat (bvadd (bvor q c) (bvnot a)))))))

(declare-const a Int)
(declare-const b Int)
(declare-const c Int) (assert (<= 0 c 5))
(declare-const d Int)
(declare-const u Int) (assert (<= 0 u 5))
(declare-const v Int) (assert (<= 0 v 255))
(assert (exists ((k Int)) (and (or (= k 1) (= k 2)) (= (+ a k) d))))
(assert (= u (f a b c)))
(assert (= v (f c d a)))

(define-fun row ((a Int) (b Int) (c Int) (x Int) (y Int) (z Int)) Bool
  (and (= a x) (= b y) (= c z)))
(assert (or (row a b c 0 0 0) (row a b c 0 1 2) (row a b c 1 0 4) (row a b c 2 0 2)
            (row a b c 3 3 2) (row a b c 4 0 3) (row a b c 4 2 1) (row a b c 4 4 4)))
(assert (or (row c d a 0 0 0) (row c d a 0 1 2) (row c d a 3 3 2)
            (row c d a 4 0 3) (row c d a 4 2 1) (row c d a 4 4 4)))

(declare-const obj Int)
(assert (= obj (+ u u v)))
(minimize obj)
(check-sat)
)");
    std::ostringstream output;
    cmd_context cmd(false);
    cmd.set_regular_stream(output);
    // Match the SMT-LIB shell's solver setup to reproduce the missed merge.
    cmd.set_solver_factory(mk_smt_strategic_solver_factory());
    install_opt_cmds(cmd);
    ENSURE(parse_smt2_commands(cmd, input));
    auto* result = cmd.get_check_sat_result();
    ENSURE(result && result->status() == l_true);
    auto& opt = dynamic_cast<opt::context&>(*cmd.get_opt());
    expr_ref expected(arith_util(cmd.m()).mk_int(262), cmd.m());
    model_ref mdl;
    result->get_model(mdl);
    ENSURE(mdl && (*mdl)(opt.get_objective(0)) == expected);
    ENSURE(opt.get_lower(0) == expected);
    ENSURE(opt.get_upper(0) == expected);

}
// The initial value of a bit-vector is passed on to its bits. Several constants and values make the list of values grow.
static void tst_bitvector_initial_values() {
    for (unsigned size : {1u, 4u, 32u}) {
        opt_fixture f;
        Z3_sort bv = Z3_mk_bv_sort(f.ctx, size);
        for (char const* name : {"x", "y", "z", "w"}) {
            Z3_ast x = Z3_mk_const(f.ctx, f.symbol(name), bv);
            f.add(Z3_mk_bvugt(f.ctx, x, Z3_mk_unsigned_int(f.ctx, 0, bv)));
            Z3_optimize_set_initial_value(f.ctx, f.opt, x, Z3_mk_unsigned_int(f.ctx, 1, bv));
            ENSURE(Z3_get_error_code(f.ctx) == Z3_OK);
        }
        ENSURE(f.check() == Z3_L_TRUE);
        f.add(Z3_mk_eq(f.ctx, Z3_mk_const(f.ctx, f.symbol("x"), bv), Z3_mk_unsigned_int(f.ctx, 0, bv)));
        ENSURE(f.check() == Z3_L_FALSE);
    }
}

}

// #12552: the optimal model may store true at different indices in a and b.
static void tst_array_map_minimum() {
    opt_fixture f;
    Z3_optimize_from_string(f.ctx, f.opt,
        "(declare-const a (Array Int Bool)) (declare-const b (Array Int Bool)) "
        "(declare-const obj Int) (assert (not (= a b))) "
        "(assert (= obj (+ (ite (select a 0) 0 1) "
        "  (ite (= ((_ map and) a b) ((as const (Array Int Bool)) false)) 0 2))))");
    ENSURE(Z3_get_error_code(f.ctx) == Z3_OK);
    Z3_ast obj = Z3_mk_const(f.ctx, f.symbol("obj"), Z3_mk_int_sort(f.ctx));
    unsigned h = f.objective(obj, false);
    ENSURE(f.check() == Z3_L_TRUE);
    ensure_finite_bounds(f, h, f.num(0), Z3_INT_SORT);
    ensure_model_value(f, obj, f.num(0));
}

// Run all the optimization tests defined above.
void tst_opt_bounds() {
    for (unsigned b : {0u, 22u}) {
        check_itos_contains(b, false);
        check_itos_contains(b, true);
    }
    tst_objective_search();
    std::cout << "opt_bounds: per-call arithmetic results\n";
    tst_maximize_result();
    std::cout << "opt_bounds: arithmetic scope exits\n";
    tst_arithmetic_scope_exits();
    tst_isolated_maximize_assumption();
    std::cout << "opt_bounds: certified nonlinear dual bounds\n";
    tst_dual_bound_premises();
    tst_dual_bound_cancellation();
    tst_dual_bound_probe_exits();
    tst_dual_bound_api();
    std::cout << "opt_bounds: geometric step schedule\n";
    tst_geometric_step();
    std::cout << "opt_bounds: signed algebraic optima and offsets\n";
    tst_signed_offsets();
    tst_ufidl_offset_objective();
    tst_ufidl_scaled_objective();
    std::cout << "opt_bounds: lexicographic and box handles\n";
    tst_multiobjective(false);
    tst_multiobjective(true);
    tst_lex_box_search();
    std::cout << "opt_bounds: labels of the reported model\n";
    tst_labels_after_maximize();
    std::cout << "opt_bounds: lexicographic objectives after an unbounded objective\n";
    tst_lex_after_unbounded();
    std::cout << "opt_bounds: unbounded integer objectives along polynomial curves\n";
    tst_nlsat_unbounded_reals_only();
    tst_unbounded_curve_cancellation();
    tst_unbounded_curve();
    tst_unbounded_curve_bounded_product();
    tst_unbounded_curve_parabola();
    tst_bounded_product_curve();
    std::cout << "opt_bounds: linear relaxation bounds for MaxSMT\n";
    tst_maxsmt_lp_relaxation();
    tst_maxlex_model();
    tst_bounded_integer_ite();
    tst_soft_equalities();
    tst_maxsmt_mutex_existing_disjunction();
    tst_initial_value();
    tst_initial_value_basic_bounds();
    tst_min_max_ite_sums();
    std::cout << "opt_bounds: models that reach the reported optimum\n";
    tst_model_reaches_optimum();
    std::cout << "opt_bounds: finite open bounds and polynomial objectives\n";
    tst_open_bounds();
    tst_open_polynomial_objectives();
    std::cout << "opt_bounds: open lexicographic and box handles\n";
    for (bool with_soft : {false, true}) {
        tst_open_multiobjective(false, true, with_soft);
        tst_open_multiobjective(true, true, with_soft);
        tst_open_multiobjective(false, false, with_soft);
    }
    std::cout << "opt_bounds: recheck, scopes, and unknown intervals\n";
    tst_recheck_and_scopes();
    tst_incremental_callback_bounds();
    tst_open_proof_budget();
    tst_fallback_intervals();
    tst_search_scope_exits();
    tst_refuted_hint_exits();
    tst_open_integer_fallback();
    std::cout << "opt_bounds: reset and invalid indices\n";
    tst_reset_and_invalid_indices(false);
    tst_reset_and_invalid_indices(true);
    std::cout << "opt_bounds: rational, infinity, epsilon, and BV compatibility\n";
    tst_nested_objective();
    tst_rational_bounds();
    tst_infinity_and_epsilon();
    tst_strict_optimum_with_assumption();
    tst_lex_epsilon_bounds();
    tst_symba_lex_model();
    tst_symba_optimal_model();
    tst_symba_lex_unbounded_model();
    tst_symba_lex_baseline_witness();
    tst_strict_bound_models();
    tst_array_map_minimum();
    tst_symba_bounds();
    tst_symba_boolean_equality_bounds();
    tst_bitvector_bounds();
    tst_bv_roundtrip_bound();
    tst_bitvector_initial_values();
}
