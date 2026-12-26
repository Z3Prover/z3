/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    opt_nlsat.h

Abstract:

    Exact optimization of a real-valued objective over quantifier-free
    nonlinear real arithmetic using nlsat cells.

    The objective is bound to a fresh variable t that is placed first in
    nlsat's variable order. t is always assigned the largest value that its
    current feasible set allows - an endpoint of a cell, in general an
    algebraic number. Every model found is blocked by the constraint
    t > value (a root atom when the value is irrational) until the problem
    becomes unsatisfiable, which proves the last value optimal
    (GOMT F-Sat / F-Close over nlsat cells).

    For a finite open limit, combine a refutation of t >= limit with a
    budgeted nlsat projection showing that feasible values approach the limit
    from below. The returned model remains a feasible point below the limit.

Author:

    Lev Nachmanson 2026-08-25

--*/
#pragma once

#include <functional>
#include <optional>
#include "ast/ast.h"
#include "ast/arith_decl_plugin.h"
#include "model/model.h"
#include "nlsat/nlsat_types.h"
#include "tactic/goal.h"
#include "util/params.h"
#include "util/lbool.h"

namespace algebraic_numbers { class manager; class anum; }
namespace nlsat { class solver; }
class model_converter;

namespace opt {

    /**
       \brief True when the hard constraints and obj lie in the fragment
       nlsat decides: Boolean structure over polynomial arithmetic atoms,
       with uninterpreted constants as the only free symbols. With
       reals_only, integer terms other than numerals are rejected as well.
    */
    bool in_nra_fragment(ast_manager& m, arith_util& a, expr_ref_vector const& hard, expr* obj, bool reals_only = false);

    /**
       \brief Run query under a private budget of ticks resource-counter ticks;
       zero disables it. An expired budget or an interruption gives l_undef.
       Pushing and popping the budget clear the cancellation flag, so the
       query is not started once the enclosing operation is canceled, and a
       cancellation that arrives during the query is raised again after the pop.
    */
    lbool bounded_limit_query(ast_manager& m, unsigned ticks, std::function<lbool()> const& query);

    // Express equality to a real numeral using rational-coefficient constraints,
    // so the SMT arithmetic solver can commit an exact algebraic value.
    expr_ref mk_algebraic_eq(ast_manager& m, expr* term, expr* value);

    class nlsat_opt {
        ast_manager&  m;
        params_ref    m_params;
        arith_util    m_arith;
    public:
        struct result {
            expr_ref   m_value;              // exact value of the best model (a numeral, possibly algebraic); null if none
            rational   m_lower;              // rational bracket of m_value: m_lower <= m_value <= m_upper
            rational   m_upper;
            bool       m_attained = false;   // m_value is proven optimal
            bool       m_unbounded = false;  // the objective is proven unbounded above; m_value/m_model are only a witness
            bool       m_has_sup = false;    // m_sup is a proven strict upper bound, not necessarily the least one
            bool       m_open = false;       // m_sup is also approachable from below: a certified unattained supremum
            expr_ref   m_sup;
            rational   m_sup_lower;          // rational bracket of m_sup, independent of the best model's bracket
            rational   m_sup_upper;
            model_ref  m_model;              // best model
            unsigned   m_rounds = 0;
            result(ast_manager& m): m_value(m), m_sup(m) {}
            void reset();
        };

        nlsat_opt(ast_manager& m, params_ref const& p);

        /**
           \brief Maximize obj subject to the hard constraints and lo <= obj (<= hi when provided).
           Returns l_true when a verdict is proven: the optimum (r.m_attained),
           a finite unattained supremum (r.m_open), or, with no upper bound
           given, unboundedness (r.m_unbounded);
           l_undef when the problem is outside nlsat's fragment or the round
           budget is exhausted (r.m_model, if set, is the best model found),
           and l_false when hard /\ lo <= obj <= hi has no model.
           supremum_rlimit bounds the extra finite-limit certification query;
           zero disables that query without disabling upper-bound checks.
           With probe_unbounded false, the search never tries to prove the
           objective unbounded; while the model is below the known upper
           endpoint or none is known, it asks for geometrically growing
           improvements, halving them after a refutation, until max_rounds runs out.
        */
        lbool maximize(expr_ref_vector const& hard, expr* obj, rational const& lo, std::optional<rational> const& hi,
                       unsigned max_rounds, result& r, unsigned supremum_rlimit = 100000,
                       bool probe_unbounded = true);

        /**
           \brief Decide whether obj is unbounded above over the hard
           constraints and lo <= obj (lo must be attained by some model):
           nlsat projects feasible regions onto the objective until it finds
           an unbounded ray or covers all feasible values. Returns
           l_true (unbounded above), l_false (some upper bound exists, value
           not computed), l_undef (outside the fragment, an integer term
           occurs, or the solver gave up).
        */
        lbool prove_unbounded(expr_ref_vector const& hard, expr* obj, rational const& lo);

    private:
        struct search_state;
        lbool prove_unbounded(goal const& pg, app* T);
        // forall e > 0. exists xs. pg /\ bound - e < T < bound, for a numeral
        // bound; maximize refutes T >= bound separately.
        lbool can_approach_from_below(goal const& pg, app* T, expr* bound);
        lbool check_limit(goal const& pg, app* T, expr* bound);
        void prove_strict_upper_bound(nlsat::solver& s, nlsat::var t, algebraic_numbers::anum const& sup,
                                      algebraic_numbers::anum const& best, result& res);
        // The steps of maximize, in order.
        lbool preprocess(expr_ref_vector const& hard, expr* obj, rational const& lo, std::optional<rational> const& hi,
                         app_ref& T, goal_ref& pg);
        bool load(goal const& pg, app* T, nlsat::solver& s, nlsat::var& t, expr_ref_vector& x2t, expr_ref_vector& b2a);
        void search_models(search_state& state, unsigned max_rounds, result& res);
        goal_ref fix_integers(search_state& state);
        lbool certify_result(search_state& state, unsigned supremum_rlimit, result& res);

        model_ref extract_model(nlsat::solver& s, expr_ref_vector const& x2t, expr_ref_vector const& b2a, app* T,
                                model_converter* mc);
        void set_value(algebraic_numbers::manager& am, algebraic_numbers::anum const& value,
                       expr_ref& numeral, rational& lower, rational& upper);
    };
}
