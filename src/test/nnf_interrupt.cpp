/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    nnf_interrupt.cpp

Abstract:

    A check stops at its resource limit while the negation normal form of the
    new assertions is computed. Names given to quantifiers inside of terms must
    not be left behind without their definitions: the next check would use them
    as unconstrained Boolean constants.

--*/

#include "ast/arith_decl_plugin.h"
#include "ast/reg_decl_plugins.h"
#include "smt/smt_solver.h"
#include "solver/solver.h"
#include "util/rlimit.h"

static lbool check_limited(solver& s, unsigned limit) {
    scoped_rlimit _limit(s.get_manager().limit(), limit);
    try {
        return s.check_sat(0, nullptr);
    }
    catch (z3_exception&) {
        return l_undef;
    }
}

namespace {
    // where the check without a limit takes place
    enum class scope { same, nested, after_assert };
}

// p(forall x . h(x) > x) & !p(false) & h(5) < 0
// Returns false if the limit did not stop the first check.
static bool tst_nested_quantifier(unsigned limit, scope sc, proof_gen_mode mode) {
    ast_manager m(ast_config{mode});
    reg_decl_plugins(m);
    arith_util a(m);
    params_ref p;
    ref<solver> s = mk_smt_solver(m, p, symbol::null);
    sort* int_sort = a.mk_int();
    sort* bool_sort = m.mk_bool_sort();
    func_decl_ref h(m.mk_func_decl(symbol("h"), int_sort, int_sort), m);
    func_decl_ref q(m.mk_func_decl(symbol("p"), bool_sort, bool_sort), m);
    symbol x("x");
    expr_ref body(a.mk_gt(m.mk_app(h.get(), m.mk_var(0, int_sort)), m.mk_var(0, int_sort)), m);
    expr_ref all(m.mk_forall(1, &int_sort, &x, body), m);
    s->push();
    s->assert_expr(m.mk_app(q.get(), all.get()));
    s->assert_expr(m.mk_not(m.mk_app(q.get(), m.mk_false())));
    expr_ref neg(a.mk_lt(m.mk_app(h.get(), a.mk_int(5)), a.mk_int(0)), m);
    if (sc != scope::after_assert)
        s->assert_expr(neg);
    lbool r = check_limited(*s, limit);
    ENSURE(r != l_true || sc == scope::after_assert);
    if (sc == scope::nested)
        s->push();
    if (sc == scope::after_assert)
        s->assert_expr(neg);
    ENSURE(s->check_sat(0, nullptr) != l_true);
    return r == l_undef;
}

void tst_nnf_interrupt() {
    for (proof_gen_mode mode : { PGM_DISABLED, PGM_ENABLED }) {
        for (scope sc : { scope::same, scope::nested }) {
            // every limit up to the first one that lets the first check complete
            unsigned limit = 1;
            while (tst_nested_quantifier(limit, sc, mode))
                ++limit;
            ENSURE(limit > 1);
        }
        for (unsigned limit = 1; limit < 150; ++limit)
            tst_nested_quantifier(limit, scope::after_assert, mode);
    }
}
