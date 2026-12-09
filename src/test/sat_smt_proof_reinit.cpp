/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    sat_smt_proof_reinit.cpp

Abstract:

    Proof hints of Tseitin clauses that are created again when the sat.smt
    core replays internalization after backtracking, issue #12063.

--*/
#include "ast/reg_decl_plugins.h"
#include "ast/arith_decl_plugin.h"
#include "solver/solver.h"
#include "tactic/user_propagator_base.h"
#include "util/debug.h"

// (forall ((x Int)) (ite (= x 0) (= (f x) 1) (= (f x) 2)))
// Quantifier instantiation adds instances of the body during search. Such an
// instance is a Boolean ite below the root, so it gets a Tseitin variable.
// When a conflict makes the solver backtrack over the scope that created the
// variable, the variable is kept and the ite is internalized again. The
// hints of the Tseitin clauses created then refer to that variable, which
// had no expression at that point: building the hint dereferenced null.
void tst_sat_smt_proof_reinit() {
    ast_manager m;
    reg_decl_plugins(m);
    arith_util a(m);
    params_ref p;
    p.set_bool("smt", true);
    scoped_ptr<solver> s = mk_smt2_solver(m, p);
    unsigned clauses = 0, tseitin = 0;
    user_propagator::on_clause_eh_t on_clause = [&](void*, expr* hint, unsigned, unsigned const*,
                                                    unsigned n, expr* const* literals) {
        for (unsigned i = 0; i < n; ++i)
            ENSURE(literals[i] && m.is_bool(literals[i]));
        ++clauses;
        if (!hint)
            return;
        ENSURE(is_app(hint));
        if (to_app(hint)->get_decl()->get_name() != "tseitin")
            return;
        ++tseitin;
        // The hint lists the literals of the Tseitin clause.
        ENSURE(to_app(hint)->get_num_args() > 0);
        for (expr* arg : *to_app(hint))
            ENSURE(m.is_bool(arg));
    };
    s->register_on_clause(nullptr, on_clause);

    sort* int_sort = a.mk_int();
    func_decl_ref f(m.mk_func_decl(symbol("f"), int_sort, int_sort), m);
    expr_ref x(m.mk_var(0, int_sort), m);
    expr_ref fx(m.mk_app(f, x.get()), m);
    expr_ref body(m.mk_ite(m.mk_eq(x, a.mk_int(0)),
                           m.mk_eq(fx, a.mk_int(1)),
                           m.mk_eq(fx, a.mk_int(2))), m);
    symbol x_name("x");
    expr_ref q(m.mk_forall(1, &int_sort, &x_name, body), m);
    s->assert_expr(q);
    ENSURE(s->check_sat() == l_true);
    ENSURE(clauses > 0);
    ENSURE(tseitin > 0);
}
