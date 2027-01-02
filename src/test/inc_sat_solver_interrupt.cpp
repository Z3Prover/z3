/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    inc_sat_solver_interrupt.cpp

Abstract:

    Checks of the incremental SAT solver after a check that stopped at its
    resource limit while it preprocessed new assertions. The bits of the
    bit-vector constants in the earlier assertions are still in use.
    With sat.euf the check stops while the terms of the assertions are
    internalized, and the next check continues with these terms.

--*/

#include "ast/reg_decl_plugins.h"
#include "ast/bv_decl_plugin.h"
#include "cmd_context/cmd_context.h"
#include "model/model.h"
#include "parsers/smt2/smt2parser.h"
#include "sat/sat_solver/inc_sat_solver.h"
#include "solver/solver.h"
#include "util/rlimit.h"
#include "util/util.h"
#include <sstream>

static lbool check_limited(solver& s, unsigned limit) {
    scoped_rlimit _limit(s.get_manager().limit(), limit);
    try {
        return s.check_sat(0, nullptr);
    }
    catch (z3_exception&) {
        return l_undef;
    }
}

enum class scope { none, push, pop_after_stop };

// x = 0 is internalized. The check of x = 1 stops at the limit and is repeated without it.
// Returns false if the limit did not stop the check.
static bool tst_unsat(unsigned limit, scope sc) {
    ast_manager m;
    reg_decl_plugins(m);
    bv_util bv(m);
    params_ref p;
    ref<solver> s = mk_inc_sat_solver(m, p);
    expr_ref x(m.mk_const("x", bv.mk_sort(4)), m);
    expr_ref x_is_1(m.mk_eq(x, bv.mk_numeral(1, 4)), m);
    s->assert_expr(m.mk_eq(x, bv.mk_numeral(0, 4)));
    ENSURE(s->check_sat(0, nullptr) == l_true);
    if (sc != scope::none)
        s->push();
    s->assert_expr(x_is_1);
    lbool r = check_limited(*s, limit);
    ENSURE(r != l_true);
    if (sc == scope::pop_after_stop) {
        s->pop(1);
        ENSURE(s->check_sat(0, nullptr) == l_true);
        s->assert_expr(x_is_1);
    }
    lbool r2 = s->check_sat(0, nullptr);
    ENSURE(r2 != l_true);
    ENSURE(limit > 1 || r2 == l_false);
    return r == l_undef;
}

// The stopped check is the first one that uses y, and bits of y may exist when it stops.
// The model of the next check has to define x and y.
static bool tst_model(unsigned limit, unsigned& num_sat) {
    ast_manager m;
    reg_decl_plugins(m);
    bv_util bv(m);
    params_ref p;
    ref<solver> s = mk_inc_sat_solver(m, p);
    expr_ref x(m.mk_const("x", bv.mk_sort(4)), m), y(m.mk_const("y", bv.mk_sort(4)), m);
    expr_ref_vector fmls(m);
    fmls.push_back(bv.mk_ule(bv.mk_numeral(5, 4), x));
    fmls.push_back(m.mk_eq(bv.mk_bv_mul(x, y), bv.mk_numeral(13, 4)));
    fmls.push_back(m.mk_not(bv.mk_ule(y, x)));
    s->assert_expr(fmls.get(0));
    ENSURE(s->check_sat(0, nullptr) == l_true);
    s->push();
    s->assert_expr(fmls.get(1));
    s->assert_expr(fmls.get(2));
    bool stopped = check_limited(*s, limit) == l_undef;
    lbool r = s->check_sat(0, nullptr);
    ENSURE(r != l_false);
    if (r == l_true) {
        ++num_sat;
        model_ref mdl;
        s->get_model(mdl);
        ENSURE(mdl);
        for (expr* f : fmls)
            ENSURE(mdl->is_true(f));
    }
    return stopped;
}

static void tst_pending_formulas(unsigned limit, bool stop_push, unsigned& num_stopped) {
    ast_manager m;
    reg_decl_plugins(m);
    bv_util bv(m);
    params_ref p;
    ref<solver> s = mk_inc_sat_solver(m, p);
    expr_ref x(m.mk_const("x", bv.mk_sort(8)), m);
    expr_ref assumption(m.mk_const("p", m.mk_bool_sort()), m);
    expr* assumptions[] = { assumption };
    s->assert_expr(bv.mk_ult(x, bv.mk_numeral(5, 8)));
    if (stop_push) {
        {
            scoped_rlimit _limit(m.limit(), limit);
            try {
                s->push();
            }
            catch (z3_exception&) {}
            if (m.limit().is_canceled())
                ++num_stopped;
        }
        ENSURE(s->check_sat(1, assumptions) == l_true);
        s->pop(1);
    }
    else {
        scoped_rlimit _limit(m.limit(), limit);
        try {
            if (s->check_sat(1, assumptions) == l_undef)
                ++num_stopped;
        }
        catch (z3_exception&) {
            ++num_stopped;
        }
    }
    ENSURE(s->check_sat(1, assumptions) == l_true);
}

// Issue #12131. The first check stops while a term is internalized. The next check must not
// use a term without its bits, its definition or its axioms: that crashes, or answers sat
// for an unsatisfiable input.
static bool tst_euf(char const* input, lbool expected, unsigned limit) {
    ast_manager m;
    reg_decl_plugins(m);
    cmd_context ctx(false, &m);
    std::istringstream is(input);
    ENSURE(parse_smt2_commands(ctx, is));
    params_ref p;
    p.set_bool("euf", true);
    ref<solver> s = mk_inc_sat_solver(m, p);
    s->push();
    for (expr* f : ctx.assertions())
        s->assert_expr(f);
    lbool r = check_limited(*s, limit);
    ENSURE(r == l_undef || r == expected);
    ENSURE(s->check_sat(0, nullptr) == expected);
    if (expected == l_true) {
        model_ref mdl;
        s->get_model(mdl);
        ENSURE(mdl);
        for (expr* f : ctx.assertions())
            ENSURE(mdl->is_true(f));
    }
    s->pop(1);
    ENSURE(s->check_sat(0, nullptr) == l_true);
    return r == l_undef;
}

static void tst_euf() {
    std::pair<char const*, lbool> inputs[] = {
        // the inputs of the issue
        { "(declare-const x (_ BitVec 8))"
          "(assert (= x #x11))", l_true },
        { "(declare-const x (_ FloatingPoint 2 3))"
          "(assert (fp.isNegative x))", l_true },
        { "(declare-const x (_ BitVec 8))"
          "(declare-fun f ((_ BitVec 8)) (_ BitVec 8))"
          "(assert (= (f x) (bvadd x #x01)))", l_true },
        // the definition of a predicate
        { "(declare-const x (_ BitVec 4))"
          "(declare-const y (_ BitVec 4))"
          "(assert (bvult x y))"
          "(assert (bvult y x))", l_false },
        // the axioms of if-then-else
        { "(declare-const c Bool)"
          "(declare-const x (_ BitVec 4))"
          "(declare-const y (_ BitVec 4))"
          "(declare-fun f ((_ BitVec 4)) (_ BitVec 4))"
          "(assert (= (f (ite c x y)) #x1))"
          "(assert (= (f x) #x2))"
          "(assert (= (f y) #x3))", l_false },
        // other theories use the bits, too
        { "(declare-const a (Array (_ BitVec 4) (_ BitVec 4)))"
          "(declare-const i (_ BitVec 4))"
          "(declare-const j (_ BitVec 4))"
          "(assert (not (= (select (store a i #x1) j) (ite (= i j) #x1 (select a j)))))", l_false }
    };
    for (auto const& [input, expected] : inputs) {
        unsigned limit = 1;
        while (tst_euf(input, expected, limit))
            ++limit;
        ENSURE(limit > 1);
    }
}

void tst_inc_sat_solver_interrupt() {
    for (scope sc : { scope::none, scope::push, scope::pop_after_stop }) {
        unsigned limit = 1;
        while (tst_unsat(limit, sc))
            ++limit;
        ENSURE(limit > 1);
    }
    unsigned limit = 1, num_sat = 0;
    while (tst_model(limit, num_sat))
        ++limit;
    ENSURE(limit > 1);
    ENSURE(num_sat > 1);
    for (bool stop_push : { false, true }) {
        unsigned num_stopped = 0;
        for (unsigned limit = 1; limit <= 160; ++limit)
            tst_pending_formulas(limit, stop_push, num_stopped);
        ENSURE(num_stopped > 0);
    }
    tst_euf();
}
