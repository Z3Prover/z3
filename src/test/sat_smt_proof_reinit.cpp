/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    sat_smt_proof_reinit.cpp

Abstract:

    Proof hints of Tseitin clauses that are created by the sat.smt core
    after backtracking, issue #12063.

--*/
#include "ast/reg_decl_plugins.h"
#include "cmd_context/cmd_context.h"
#include "parsers/smt2/smt2parser.h"
#include "solver/solver.h"
#include "tactic/user_propagator_base.h"
#include "util/debug.h"
#include <sstream>

// Check the assertions of input with the sat.smt core while the clauses
// and their proof hints are reported. Building a hint dereferences null
// when a literal of the clause has no expression.
static void check_hints(char const* input) {
    ast_manager m;
    reg_decl_plugins(m);
    cmd_context ctx(false, &m);
    std::istringstream is(input);
    ENSURE(parse_smt2_commands(ctx, is));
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
    for (expr* f : ctx.assertions())
        s->assert_expr(f);
    ENSURE(s->check_sat() == l_true);
    ENSURE(clauses > 0);
    ENSURE(tseitin > 0);
}

void tst_sat_smt_proof_reinit() {
    // Quantifier instantiation adds instances of the body during search. Such an
    // instance is a Boolean ite below the root, so it gets a Tseitin variable.
    // When a conflict makes the solver backtrack over the scope that created the
    // variable, the variable is kept and the ite is internalized again. The
    // hints of the Tseitin clauses created then refer to that variable, which
    // had no expression at that point.
    check_hints(R"(
        (declare-fun f (Int) Int)
        (assert (forall ((x Int)) (ite (= x 0) (= (f x) 1) (= (f x) 2))))
    )");

    // The Tseitin variable of a connective gets an expression in the scope where
    // the connective is clausified. The connective is attached to an e-node within
    // a nested scope later on, which sets the expression of the variable again.
    // Backtracking over the nested scope has to leave the variable with its
    // expression: clauses created after that still refer to it.
    check_hints(R"(
        (declare-fun g ((_ BitVec 4)) (_ BitVec 4))
        (declare-const a (_ BitVec 4))
        (declare-const b (_ BitVec 4))
        (assert (forall ((x (_ BitVec 4)) (z (_ BitVec 4)))
            (ite (= #x1 a) (bvule x z) (ite (bvule (g (bvnot z)) a) (= b (bvadd (g a) a)) true))))
    )");

    // The same for the variable of false. It gets its expression when false is
    // clausified and is attached to an e-node within a nested scope.
    check_hints(R"(
        (declare-fun f (Int) Int)
        (declare-fun g (Int) Int)
        (declare-const a Int)
        (declare-const b Int)
        (declare-const u Bool)
        (declare-const w Bool)
        (assert (forall ((x Int) (z Int)) (ite w (distinct (g x) 2 x) (distinct (f x) b))))
        (assert (=> u (forall ((x Int)) (ite w (> 1 x) (= 0 (f 0))))))
        (assert (= w (= (g 3) a)))
    )");
}
