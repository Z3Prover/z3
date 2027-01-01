/*++
Copyright (c) 2012 Microsoft Corporation

Module Name:

    qfbv_tactic.cpp

Abstract:

    Tactic for QF_BV based on bit-blasting

Author:

    Leonardo (leonardo) 2012-02-22

Notes:

--*/
#include <cstring>
#include "tactic/tactical.h"
#include "tactic/core/simplify_tactic.h"
#include "tactic/core/propagate_values_tactic.h"
#include "tactic/core/solve_eqs_tactic.h"
#include "tactic/core/elim_uncnstr_tactic.h"
#include "tactic/core/arena_simplify_tactic.h"
#include "tactic/bv/bit_blaster_tactic.h"
#include "tactic/bv/bv1_blaster_tactic.h"
#include "tactic/bv/max_bv_sharing_tactic.h"
#include "tactic/bv/bv_size_reduction_tactic.h"
#include "tactic/bv/bv_divrem_bounds_tactic.h"
#include "tactic/bv/bv_canonical_sums_tactic.h"
#include "tactic/aig/aig_tactic.h"
#include "tactic/aig/aig_arena_tactic.h"
#include "sat/tactic/sat_tactic.h"
#include "sat/sat_solver/inc_sat_solver.h"
#include "ackermannization/ackermannize_bv_tactic.h"
#include "tactic/smtlogics/smt_tactic.h"
#include "tactic/smtlogics/qfbv_tactic_params.hpp"

// Tuned values are set with set_default_*: a value the user gives, locally or in
// the global module of the key, replaces them. The other values are kept forced.
// som requires flat: when the user sets flat=false, the rewriter turns som off
// (poly_rewriter::updt_params), and with som on it turns hoist_mul off.
//
// Steps are named with scope_tactic: tactic.qfbv.preamble.simp2.flat=false sets flat
// for the second simplify pass only, and tactic.qfbv.preamble.solve_eqs.enabled=false
// skips solve-eqs in the preamble. The keys are declared in qfbv_tactic_params.hpp,
// with the tuned values as their defaults. A scope is placed outside the using_params
// of its step, so that the forced values still win.
tactic * mk_qfbv_preamble(ast_manager& m, params_ref const& p) {
    typedef qfbv_tactic_defaults d;

    params_ref solve_eq_p;
    // conservative gaussian elimination.
    solve_eq_p.set_default_uint("solve_eqs.max_occs", d::preamble_solve_eqs_max_occs);

    params_ref flat_and_or_p = p;
    flat_and_or_p.set_bool("flat_and_or", false);

    // not a copy of p: user values in it would beat user values set later
    // (they reach the step through updt_params)
    params_ref simp2_p;
    simp2_p.set_default_bool("som", d::preamble_simp2_som);
    simp2_p.set_bool("pull_cheap_ite", true);
    simp2_p.set_default_bool("push_ite_bv", d::preamble_simp2_push_ite_bv);
    simp2_p.set_bool("local_ctx", true);
    simp2_p.set_uint("local_ctx_limit", 10000000);
    simp2_p.set_default_bool("flat", d::preamble_simp2_flat); // required by som
    simp2_p.set_default_bool("hoist_mul", d::preamble_simp2_hoist_mul); // required by som
    simp2_p.set_bool("flat_and_or", false);

    params_ref hoist_p;
    hoist_p.set_default_bool("hoist_mul", d::preamble_hoist_hoist_mul);
    hoist_p.set_default_bool("som", d::preamble_hoist_som);
    hoist_p.set_bool("flat_and_or", false);

    params_ref canonical_sums_p;
    canonical_sums_p.set_default_bool("size_guard", d::preamble_canonical_sums_size_guard);
    canonical_sums_p.set_default_uint("size_guard_max_bits", d::preamble_canonical_sums_size_guard_max_bits);

    return scope_tactic("qfbv.preamble",
        and_then(
            // Off by default (qfbv.preamble.arena_pipeline.enabled). After the first simplify,
            // which decides goals that local rewriting closes, arena solve-eqs eliminates
            // without the occurrence bound of the legacy solve-eqs below.
            and_then(using_params(mk_simplify_tactic(m), flat_and_or_p),
                     scope_tactic("qfbv.preamble.arena_pipeline", mk_arena_pipeline_tactic(m),
                                  d::preamble_arena_pipeline_enabled)),
            using_params(mk_propagate_values_tactic(m), flat_and_or_p),
            scope_tactic("qfbv.preamble.solve_eqs", using_params(mk_solve_eqs_tactic(m), solve_eq_p)),
            mk_elim_uncnstr_tactic(m),
            mk_bv_divrem_bounds_tactic(m),
            if_no_proofs(if_no_unsat_cores(mk_bv_size_reduction_tactic(m))),
            scope_tactic("qfbv.preamble.simp2", using_params(mk_simplify_tactic(m), simp2_p)),

            //
            // Z3 can solve a couple of extra benchmarks by using hoist_mul
            // but the timeout in SMT-COMP is too small.
            // Moreover, it impacted negatively some easy benchmarks.
            // We should decide later, if we keep it or not.
            //
            scope_tactic("qfbv.preamble.hoist", using_params(mk_simplify_tactic(m), hoist_p)),
            // Controlled by qfbv.preamble.canonical_sums.enabled. Canonical sums and
            // balanced equalities give equal linear forms one adder; max-bv-sharing then
            // associates the n-ary sums, and nothing rewrites them before bit-blasting.
            // The size guard keeps the rewrite only if the blasted linear part shrinks.
            // Off by default (qfbv.preamble.arena_linear.enabled): the arena counterpart of
            // canonical sums, with the same leaf order, sum shape and whole-goal guard.
            and_then(scope_tactic("qfbv.preamble.arena_linear", mk_arena_linear_tactic(m),
                                  d::preamble_arena_linear_enabled),
                     scope_tactic("qfbv.preamble.canonical_sums",
                                  using_params(mk_bv_canonical_sums_tactic(m), canonical_sums_p),
                                  d::preamble_canonical_sums_enabled)),
            mk_max_bv_sharing_tactic(m),
            if_no_proofs(if_no_unsat_cores(mk_ackermannize_bv_tactic(m,p)))
            ));
}

// The entries of p, in order and with their default flags, without the keys of the
// qfbv scopes (qfbv.* and tactic.qfbv.*). The scopes route those keys from the parameters
// each step receives through updt_params; a copy of them in a using_params inside a
// scope would freeze the values given at construction (a switch could not be cleared).
static void copy_without_scope_keys(params_ref const & p, params_ref & r) {
    for (unsigned i = 0; i < p.size(); ++i) {
        symbol k = p.get_key(i);
        if (k.is_numerical() || (strncmp(k.bare_str(), "qfbv.", 5) != 0 && strncmp(k.bare_str(), "tactic.qfbv.", 12) != 0))
            r.copy_entry(p, k);
    }
}

static tactic * main_p(tactic* t) {
    params_ref p;
    p.set_bool("elim_and", true);
    p.set_default_bool("push_ite_bv", true);
    p.set_bool("blast_distinct", true);
    return using_params(t, p);
}


// The AIG step after bit-blasting: aig, aig-arena or aig-arena2, selected by the key
// aig_engine (qfbv.aig_engine routed by the scope qfbv). It runs and displays as the
// selected tactic, so the default pipeline is unchanged.
class qfbv_aig_engine_tactic : public tactic {
    tactic_ref m_engines[3];
    unsigned   m_engine = qfbv_tactic_defaults::aig_engine;

    tactic & selected() const { return *m_engines[m_engine < 3 ? m_engine : 0].get(); }

public:
    qfbv_aig_engine_tactic(tactic * aig, tactic * aig_arena, tactic * aig_arena2) {
        m_engines[0] = aig;
        m_engines[1] = aig_arena;
        m_engines[2] = aig_arena2;
    }

    char const * name() const override { return selected().name(); }

    void updt_params(params_ref const & p) override {
        m_engine = p.get_uint("aig_engine", qfbv_tactic_defaults::aig_engine);
        for (auto & t : m_engines)
            t->updt_params(p);
    }

    void collect_param_descrs(param_descrs & r) override {
        for (auto & t : m_engines)
            t->collect_param_descrs(r);
    }
    void display_pipeline(params_ref const & p, tactic_display_ctx & ctx) override {
        unsigned e = p.get_uint("aig_engine", m_engine);
        m_engines[e < 3 ? e : 0]->display_pipeline(p, ctx);
    }
    void operator()(goal_ref const & in, goal_ref_buffer & result) override { selected()(in, result); }
    void collect_statistics(statistics & st) const override { selected().collect_statistics(st); }
    void reset_statistics() override {
        for (auto & t : m_engines)
            t->reset_statistics();
    }
    void cleanup() override {
        for (auto & t : m_engines)
            t->cleanup();
    }

    tactic * translate(ast_manager & m) override {
        auto * r = alloc(qfbv_aig_engine_tactic, m_engines[0]->translate(m), m_engines[1]->translate(m), m_engines[2]->translate(m));
        r->m_engine = m_engine;
        return r;
    }
};

static tactic * mk_qfbv_aig_engine() {
    return alloc(qfbv_aig_engine_tactic, mk_aig_tactic(), mk_aig_arena_tactic(), mk_aig_arena2_tactic());
}

// A step after bit-blasting. Its input is a Boolean circuit, where the legacy simplify and
// solve-eqs are several times faster than their arena versions and reduce more, so the legacy
// step runs even under tactic.arena_simplify / tactic.arena_solve_eqs unless the row key
// (qfbv.postblast_simp_arena, qfbv.postblast_solve_eqs_arena) selects the default step.
class qfbv_postblast_selector_tactic : public tactic {
    tactic_ref   m_legacy, m_default;
    char const * m_key;
    bool         m_arena = false;

    tactic & selected() const { return m_arena ? *m_default.get() : *m_legacy.get(); }

public:
    qfbv_postblast_selector_tactic(char const * key, tactic * legacy, tactic * dflt): m_legacy(legacy), m_default(dflt), m_key(key) {}

    char const * name() const override { return selected().name(); }

    void updt_params(params_ref const & p) override {
        m_arena = p.get_bool(m_key, false);
        m_legacy->updt_params(p);
        m_default->updt_params(p);
    }
    void collect_param_descrs(param_descrs & r) override {
        m_legacy->collect_param_descrs(r);
        m_default->collect_param_descrs(r);
    }
    void display_pipeline(params_ref const & p, tactic_display_ctx & ctx) override {
        (p.get_bool(m_key, m_arena) ? m_default : m_legacy)->display_pipeline(p, ctx);
    }
    void operator()(goal_ref const & in, goal_ref_buffer & result) override { selected()(in, result); }
    void collect_statistics(statistics & st) const override { selected().collect_statistics(st); }
    void reset_statistics() override {
        m_legacy->reset_statistics();
        m_default->reset_statistics();
    }
    void cleanup() override {
        m_legacy->cleanup();
        m_default->cleanup();
    }
    tactic * translate(ast_manager & m) override {
        auto * r = alloc(qfbv_postblast_selector_tactic, m_key, m_legacy->translate(m), m_default->translate(m));
        r->m_arena = m_arena;
        return r;
    }
};

static tactic * mk_qfbv_postblast_simp(ast_manager & m) {
    static_assert(!qfbv_tactic_defaults::postblast_simp_arena, "the selector defaults to the legacy step");
    return alloc(qfbv_postblast_selector_tactic, "postblast_simp_arena",
                 clean(alloc(simplify_tactic, m, params_ref())), mk_simplify_tactic(m));
}

static tactic * mk_qfbv_postblast_solve_eqs(ast_manager & m) {
    static_assert(!qfbv_tactic_defaults::postblast_solve_eqs_arena, "the selector defaults to the legacy step");
    tactic * legacy = alloc(dependent_expr_state_tactic, m, params_ref(),
                            [](auto & m, auto &, auto & s) -> dependent_expr_simplifier * { return alloc(euf::solve_eqs, m, s); });
    return alloc(qfbv_postblast_selector_tactic, "postblast_solve_eqs_arena", legacy, mk_solve_eqs_tactic(m));
}

tactic * mk_qfbv_tactic(ast_manager& m, params_ref const & p, tactic* sat, tactic* smt) {

    params_ref local_ctx_p;
    copy_without_scope_keys(p, local_ctx_p);
    local_ctx_p.set_bool("local_ctx", true);
    local_ctx_p.set_bool("flat", false);
    local_ctx_p.set_bool("flat_and_or", false);

    params_ref solver_p;
    solver_p.set_bool("preprocess", false); // preprocessor of smt::context is not needed.

    tactic* preamble_st = mk_qfbv_preamble(m, p);
    tactic * st = scope_tactic("qfbv", main_p(and_then(preamble_st,
                                  // If the user sets HI_DIV0=false, then the formula may contain uninterpreted function
                                  // symbols. In this case, we should not use the `sat', but instead `smt'. Alternatively,
                                  // the UFs can be eliminated by eager ackermannization in the preamble.
                                  cond(mk_is_qfbv_eq_probe(),
                                       and_then(mk_bv1_blaster_tactic(m),
                                                using_params(smt, solver_p)),
                                       cond(mk_is_qfbv_probe(),
                                            and_then(mk_bit_blaster_tactic(m),
                                                     // aig.max_memory: megabytes allocated by the process
                                                     when(mk_lt(mk_memory_probe(),
                                                                mk_param_probe("aig.max_memory", qfbv_tactic_defaults::aig_max_memory)),
                                                          // the scopes only have enabled rows: inside the
                                                          // using_params, which passes the same parameters
                                                          // to both steps as before
                                                          and_then(using_params(and_then(scope_tactic("qfbv.postblast.simp", mk_qfbv_postblast_simp(m)),
                                                                                         scope_tactic("qfbv.postblast.solve_eqs", mk_qfbv_postblast_solve_eqs(m))),
                                                                                local_ctx_p),
                                                                   scope_tactic("qfbv.postblast.aig", if_no_proofs(mk_qfbv_aig_engine())))),
                                                     sat),
                                            smt)))));

    st->updt_params(p);
    return st;

}


tactic * mk_qfbv_tactic(ast_manager & m, params_ref const & p) {
    tactic * new_sat = cond(mk_produce_proofs_probe(),
                            and_then(mk_simplify_tactic(m), mk_smt_tactic(m, p)),
                            mk_psat_tactic(m, p));
    return mk_qfbv_tactic(m, p, new_sat, mk_smt_tactic(m, p));

}
