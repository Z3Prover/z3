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

static void tst_nnf_interrupt(proof_gen_mode mode) {
    ast_manager m(ast_config{mode});
    reg_decl_plugins(m);
    arith_util a(m);
    params_ref ps;
    sort* bool_sort = m.mk_bool_sort();
    sort* ints[2] = { a.mk_int(), a.mk_int() };
    symbol xy[2] = { symbol("x"), symbol("y") };
    func_decl_ref h(m.mk_func_decl(symbol("h"), ints[0], ints[0]), m);
    func_decl_ref p(m.mk_func_decl(symbol("p"), bool_sort, bool_sort), m);
    func_decl_ref q(m.mk_func_decl(symbol("q"), ints[0], bool_sort), m);
    func_decl_ref r(m.mk_func_decl(symbol("r"), ints[0], ints[0], bool_sort), m);
    expr_ref v0(m.mk_var(0, ints[0]), m), v2(m.mk_var(2, ints[0]), m), all(m);
    expr_ref_vector fmls(m);
    // p(forall x . h(x) > x) & !p(false) & h(5) < 0
    all = m.mk_forall(1, ints, xy, a.mk_gt(m.mk_app(h.get(), v0.get()), v0));
    fmls.push_back(m.mk_app(p.get(), all.get()));
    fmls.push_back(m.mk_not(m.mk_app(p.get(), m.mk_false())));
    fmls.push_back(a.mk_lt(m.mk_app(h.get(), a.mk_int(5)), a.mk_int(0)));
    // forall x, y . q(y) | p(forall z . r(x, z))
    // The name of the inner quantifier has an argument for y, which its definition does not use.
    // The limit can also stop the removal of this variable from the definition.
    all = m.mk_forall(1, ints, xy, m.mk_app(r.get(), v2.get(), v0.get()));
    all = m.mk_or(m.mk_app(q.get(), v0.get()), m.mk_app(p.get(), all.get()));
    fmls.push_back(m.mk_forall(2, ints, xy, all));

    auto mk_solver = [&]() {
        solver* s = mk_smt_solver(m, ps, symbol::null);
        s->push();
        for (expr* f : fmls)
            s->assert_expr(f);
        return s;
    };

    // The assertions are preprocessed by a push. The limits up to its cost include every stop of this work.
    unsigned cost = 0;
    {
        ref<solver> s = mk_solver();
        uint64_t start = m.limit().count();
        s->push();
        cost = static_cast<unsigned>(m.limit().count() - start);
        ENSURE(s->check_sat(0, nullptr) != l_true);
    }
    for (unsigned limit = 1; limit <= cost; ++limit) {
        ref<solver> s = mk_solver();
        ENSURE(check_limited(*s, limit) != l_true);
        if (limit % 3 == 1)
            s->push();
        if (limit % 3 == 2) {
            s->pop(1);
            ENSURE(s->check_sat(0, nullptr) == l_true);
            for (expr* f : fmls)
                s->assert_expr(f);
        }
        ENSURE(s->check_sat(0, nullptr) != l_true);
    }
}

void tst_nnf_interrupt() {
    tst_nnf_interrupt(PGM_DISABLED);
    tst_nnf_interrupt(PGM_ENABLED);
}
