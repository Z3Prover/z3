#include "ast/ast_util.h"
#include "ast/reg_decl_plugins.h"
#include "solver/solver_pool.h"
#include "smt/smt_solver.h"
#include "tactic/fd_solver/fd_solver.h"
#include <iostream>

// The backtracking level 0 starts a new enumeration of cubes, also when the last one was stopped.
static void test_new_cube_enumeration(bool fd) {
    ast_manager m;
    reg_decl_plugins(m);
    params_ref p;
    ref<solver> s = fd ? mk_fd_solver(m, p) : mk_smt_solver(m, p, symbol::null);
    ref<solver> checker = mk_smt_solver(m, p, symbol::null);
    expr_ref_vector v(m), clauses(m), vars(m);
    for (unsigned i = 0; i < 12; ++i)
        v.push_back(m.mk_const(symbol(i), m.mk_bool_sort()));
    for (unsigned i = 0; i + 1 < v.size(); ++i)
        clauses.push_back(m.mk_or(v.get(i), v.get(i + 1)));
    s->push();
    s->assert_expr(clauses);
    s->cube(vars, 0);
    s->pop(1);
    s->assert_expr(clauses);
    s->cube(vars, 0);

    // The cubes of a new enumeration cover all models.
    checker->assert_expr(clauses);
    vars.reset();
    for (unsigned level = 0; ; level = UINT_MAX) {
        expr_ref_vector cube = s->cube(vars, level);
        ENSURE(!cube.empty());
        if (m.is_false(cube.get(0)))
            break;
        checker->assert_expr(mk_not(mk_and(cube)));
        if (m.is_true(cube.get(0)))
            break;
    }
    ENSURE(checker->check_sat(0, nullptr) == l_false);
}

void tst_cube_clause() {
    test_new_cube_enumeration(false);
    test_new_cube_enumeration(true);
    ast_manager m;
    reg_decl_plugins(m);
    params_ref p;
    lbool r;
    ref<solver> solver = mk_smt_solver(m, p, symbol::null);

    expr_ref a(m.mk_const(symbol("a"), m.mk_bool_sort()), m);
    expr_ref b(m.mk_const(symbol("b"), m.mk_bool_sort()), m);
    expr_ref c(m.mk_const(symbol("c"), m.mk_bool_sort()), m);
    expr_ref d(m.mk_const(symbol("d"), m.mk_bool_sort()), m);
    expr_ref e(m.mk_const(symbol("e"), m.mk_bool_sort()), m);
    expr_ref f(m.mk_const(symbol("f"), m.mk_bool_sort()), m);
    expr_ref g(m.mk_const(symbol("g"), m.mk_bool_sort()), m);
    expr_ref fml(m);
    fml = m.mk_not(m.mk_and(a, b));
    solver->assert_expr(fml);
    fml = m.mk_not(m.mk_and(c, d));
    solver->assert_expr(fml);
    fml = m.mk_not(m.mk_and(e, f));
    solver->assert_expr(fml);
    expr_ref_vector cube(m), clause(m), core(m);
    r = solver->check_sat(cube);
    std::cout << r << "\n";
    cube.push_back(a);
    r = solver->check_sat(cube);
    std::cout << r << "\n";
    cube.push_back(c);
    cube.push_back(e);
    r = solver->check_sat(cube);
    std::cout << r << "\n";
    clause.push_back(b);
    vector<expr_ref_vector> clauses;
    clauses.push_back(clause);
    r = solver->check_sat_cc(cube, clauses);
    std::cout << r << "\n";
    core.reset();
    solver->get_unsat_core(core);
    std::cout << core << "\n";
    clause.push_back(d);
    clauses.reset();
    clauses.push_back(clause);
    r = solver->check_sat_cc(cube, clauses);
    std::cout << r << "\n";
    core.reset();
    solver->get_unsat_core(core);
    std::cout << core << "\n";
    clause.push_back(f);
    clauses.reset();
    clauses.push_back(clause);
    r = solver->check_sat_cc(cube, clauses);
    std::cout << r << "\n";
    core.reset();
    solver->get_unsat_core(core);
    std::cout << core << "\n";
    clause.push_back(g);
    clauses.reset();
    clauses.push_back(clause);
    r = solver->check_sat_cc(cube, clauses);
    std::cout << r << "\n";
}
