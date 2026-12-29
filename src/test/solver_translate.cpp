/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    solver_translate.cpp

Abstract:

    Scoped simplifier solvers cannot be copied until all scopes are popped.
    A solver is copied after a check that stopped at its resource limit.
    The model of the copy has to satisfy the assertions of the solver.
    A solver with a simplifier can be copied after every check.

--*/

#include "api/z3.h"
#include "util/debug.h"
#include <string>

static void tst_copy_qffd_scopes(bool same_context, bool use_lt) {
    Z3_config cfg = Z3_mk_config();
    Z3_context src = Z3_mk_context(cfg);
    Z3_context dst = same_context ? src : Z3_mk_context(cfg);
    Z3_del_config(cfg);
    Z3_set_error_handler(src, [](Z3_context, Z3_error_code) {});
    Z3_sort bv = Z3_mk_bv_sort(src, 4);
    Z3_ast x = Z3_mk_const(src, Z3_mk_string_symbol(src, "x"), bv);
    Z3_ast three = Z3_mk_int(src, 3, bv);
    Z3_ast assertion = use_lt ? Z3_mk_bvslt(src, x, Z3_mk_int(src, 5, bv)) :
                               Z3_mk_not(src, Z3_mk_eq(src, x, three));
    Z3_solver s = Z3_mk_solver_for_logic(src, Z3_mk_string_symbol(src, "QF_FD"));
    Z3_solver_inc_ref(src, s);
    Z3_solver_assert(src, s, assertion);

    auto check_copy = [&]() {
        Z3_solver t = Z3_solver_translate(src, s, dst);
        ENSURE(Z3_get_error_code(src) == Z3_OK);
        ENSURE(t);
        Z3_solver_inc_ref(dst, t);
        ENSURE(Z3_solver_check(dst, t) == Z3_L_TRUE);
        Z3_ast translated = same_context ? assertion : Z3_translate(src, assertion, dst);
        Z3_solver_assert(dst, t, Z3_mk_not(dst, translated));
        ENSURE(Z3_solver_check(dst, t) == Z3_L_FALSE);
        Z3_solver_dec_ref(dst, t);
    };

    check_copy();
    for (unsigned depth = 1; depth <= 2; ++depth) {
        Z3_solver_push(src, s);
        if (depth == 2)
            Z3_solver_assert(src, s, Z3_mk_not(src, assertion));
        ENSURE(Z3_solver_translate(src, s, dst) == nullptr);
        ENSURE(Z3_get_error_code(src) == Z3_EXCEPTION);
        ENSURE(Z3_solver_get_num_scopes(src, s) == depth);
        ENSURE(Z3_solver_check(src, s) == (depth == 1 ? Z3_L_TRUE : Z3_L_FALSE));
    }
    Z3_solver_pop(src, s, 1);
    ENSURE(Z3_solver_translate(src, s, dst) == nullptr);
    ENSURE(Z3_get_error_code(src) == Z3_EXCEPTION);
    ENSURE(Z3_solver_check(src, s) == Z3_L_TRUE);
    Z3_solver_pop(src, s, 1);
    check_copy();
    Z3_solver_dec_ref(src, s);
    if (!same_context)
        Z3_del_context(dst);
    Z3_del_context(src);
}

// x = y + 1, y * y = 49. Returns false if the limit did not stop the check.
static bool tst_copy_after_unknown(unsigned limit) {
    Z3_config cfg = Z3_mk_config();
    Z3_context src = Z3_mk_context(cfg), dst = Z3_mk_context(cfg);
    Z3_del_config(cfg);
    Z3_sort int_sort = Z3_mk_int_sort(src);
    Z3_ast x = Z3_mk_const(src, Z3_mk_string_symbol(src, "x"), int_sort);
    Z3_ast y = Z3_mk_const(src, Z3_mk_string_symbol(src, "y"), int_sort);
    Z3_ast y1[2] = { y, Z3_mk_int(src, 1, int_sort) }, yy[2] = { y, y };
    Z3_ast eqs[2] = { Z3_mk_eq(src, x, Z3_mk_add(src, 2, y1)),
                      Z3_mk_eq(src, Z3_mk_mul(src, 2, yy), Z3_mk_int(src, 49, int_sort)) };
    Z3_ast both = Z3_mk_and(src, 2, eqs);
    Z3_solver s = Z3_mk_solver(src);
    Z3_solver_inc_ref(src, s);
    Z3_solver_assert(src, s, eqs[0]);
    Z3_solver_assert(src, s, eqs[1]);

    Z3_params p = Z3_mk_params(src);
    Z3_params_inc_ref(src, p);
    Z3_params_set_uint(src, p, Z3_mk_string_symbol(src, "rlimit"), limit);
    Z3_solver_set_params(src, s, p);
    bool stopped = Z3_solver_check(src, s) == Z3_L_UNDEF;
    Z3_params_dec_ref(src, p);

    Z3_solver t = Z3_solver_translate(src, s, dst);
    Z3_solver_inc_ref(dst, t);
    p = Z3_mk_params(dst);
    Z3_params_inc_ref(dst, p);
    Z3_params_set_uint(dst, p, Z3_mk_string_symbol(dst, "rlimit"), 0);
    Z3_solver_set_params(dst, t, p);
    Z3_params_dec_ref(dst, p);
    ENSURE(Z3_solver_check(dst, t) == Z3_L_TRUE);
    Z3_model m = Z3_solver_get_model(dst, t);
    Z3_model_inc_ref(dst, m);
    Z3_ast value = nullptr;
    ENSURE(Z3_model_eval(dst, m, Z3_translate(src, both, dst), true, &value));
    ENSURE(Z3_get_bool_value(dst, value) == Z3_L_TRUE);
    Z3_model_dec_ref(dst, m);
    Z3_solver_dec_ref(dst, t);
    Z3_solver_dec_ref(src, s);
    Z3_del_context(dst);
    Z3_del_context(src);
    return stopped;
}

// The default solver or a solver made from the tactics solve-eqs and smt, with a simplifier.
static Z3_solver mk_solver_with_simplifier(Z3_context c, char const* simplifier, bool from_tactic) {
    Z3_tactic t1 = Z3_mk_tactic(c, "solve-eqs");
    Z3_tactic_inc_ref(c, t1);
    Z3_tactic t2 = Z3_mk_tactic(c, "smt");
    Z3_tactic_inc_ref(c, t2);
    Z3_tactic t = Z3_tactic_and_then(c, t1, t2);
    Z3_tactic_inc_ref(c, t);
    Z3_solver base = from_tactic ? Z3_mk_solver_from_tactic(c, t) : Z3_mk_solver(c);
    Z3_solver_inc_ref(c, base);
    Z3_simplifier simp = Z3_mk_simplifier(c, simplifier);
    Z3_simplifier_inc_ref(c, simp);
    Z3_solver s = Z3_solver_add_simplifier(c, base, simp);
    Z3_solver_inc_ref(c, s);
    Z3_simplifier_dec_ref(c, simp);
    Z3_solver_dec_ref(c, base);
    Z3_tactic_dec_ref(c, t);
    Z3_tactic_dec_ref(c, t2);
    Z3_tactic_dec_ref(c, t1);
    return s;
}

static Z3_lbool check_with_limit(Z3_context c, Z3_solver s, unsigned limit) {
    Z3_params p = Z3_mk_params(c);
    Z3_params_inc_ref(c, p);
    Z3_params_set_uint(c, p, Z3_mk_string_symbol(c, "rlimit"), limit);
    Z3_solver_set_params(c, s, p);
    Z3_params_dec_ref(c, p);
    return Z3_solver_check(c, s);
}

// The solver checks the formulas in first, gets the ones in second and is copied into a new context.
// is_sat says whether first and second are satisfiable, negation contradicts them.
// Returns false if the limit did not stop the check.
static bool tst_copy_with_simplifier(char const* simplifier, bool from_tactic, std::string const& first, std::string const& second,
                                     bool is_sat, std::string const& negation, unsigned limit = 0) {
    Z3_config cfg = Z3_mk_config();
    Z3_context src = Z3_mk_context(cfg), dst = Z3_mk_context(cfg);
    Z3_del_config(cfg);
    std::string decls = "(declare-const a Real)(declare-const b Real)(declare-const x Real)(declare-const y Real)";
    Z3_solver s = mk_solver_with_simplifier(src, simplifier, from_tactic);
    Z3_solver_from_string(src, s, (decls + first).c_str());
    Z3_lbool r = check_with_limit(src, s, 0);
    bool stopped = limit > 0 && check_with_limit(src, s, limit) != r;
    Z3_solver_from_string(src, s, second.c_str());

    Z3_solver t = Z3_solver_translate(src, s, dst);
    Z3_solver_inc_ref(dst, t);
    ENSURE(check_with_limit(dst, t, 0) != (is_sat ? Z3_L_FALSE : Z3_L_TRUE));
    Z3_solver_from_string(dst, t, (decls + negation).c_str());
    ENSURE(Z3_solver_check(dst, t) == Z3_L_FALSE);
    Z3_solver_dec_ref(dst, t);
    Z3_solver_dec_ref(src, s);
    Z3_del_context(dst);
    Z3_del_context(src);
    return stopped;
}

static void tst_copy_with_simplifier() {
    // the default solver answers unknown; x = 10, y = 1 is a solution of the second problem
    tst_copy_with_simplifier("simplify", false, "(assert (= x (+ y 1)))(assert (= (^ x y) 10.0))", "", true, "(assert (= x y))");
    tst_copy_with_simplifier("simplify", false, "(assert (<= (+ a b) 3.0))(assert (= (^ x y) 10.0))",
                             "(assert (>= x 5.0))(assert (>= y 1.0))", true, "(assert (< x 5.0))");
    std::string sat = "(assert (= x (+ y 1)))(assert (> (* y y) 2.0))", unsat = "(assert (= x (+ y 1)))(assert (< x y))";
    for (char const* simplifier : { "simplify", "propagate-values", "solve-eqs", "elim-unconstrained" }) {
        for (char const* second : { "", "(assert (< y 5.0))" }) {
            tst_copy_with_simplifier(simplifier, true, sat, second, true, "(assert (= x y))");
            tst_copy_with_simplifier(simplifier, true, unsat, second, false, "(assert (= x y))");
        }
        unsigned limit = 1;
        while (tst_copy_with_simplifier(simplifier, true, sat, "(assert (< y 5.0))", true, "(assert (= x y))", limit))
            limit += 1 + limit / 2;
    }
}

void tst_solver_translate() {
    for (bool same_context : { false, true })
        for (bool use_lt : { false, true })
            tst_copy_qffd_scopes(same_context, use_lt);
    ENSURE(tst_copy_after_unknown(100));
    ENSURE(tst_copy_after_unknown(200));
    tst_copy_with_simplifier();
}
