/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    qfbv_tactic_params.hpp

Abstract:

    Keys of the 'tactic' module for the scopes of the QF_BV tactic
    (see scope_tactic in tactic/tactical.h).

    A key qfbv.<path>.<key> sets <key> for the step named qfbv.<path>; <path>.enabled
    false skips the step. The defaults are the values the QF_BV tactic sets as
    defaults (set_default_*), taken from qfbv_tactic_defaults below; a value the user
    sets replaces them.

--*/
#pragma once

#include "util/params.h"
#include "util/gparams.h"

#define QFBV_TACTIC_PARAMS_LIST(UINT_, BOOL_, DOUBLE_, STRING_, SYMBOL_) \
  BOOL_(preamble_arena_pipeline_enabled, "qfbv.preamble.arena_pipeline.enabled", false, "run arena-pipeline (arena normalization, solve-eqs and sharing in one arena) after the first simplify pass of the QF_BV preamble; its options, e.g. arena_query_lookahead, are set under the same scope") \
  BOOL_(preamble_solve_eqs_enabled,  "qfbv.preamble.solve_eqs.enabled",  true,  "run solve-eqs in the QF_BV preamble (smt.solve_eqs=false disables it in any case)") \
  /* reaches solve-eqs as solve_eqs.max_occs through the scope qfbv.preamble, not the step scope */ \
  UINT_(preamble_solve_eqs_max_occs, "qfbv.preamble.solve_eqs.max_occs", 2,     "solve_eqs.max_occs in the QF_BV preamble: maximum number of occurrences for considering a variable for gaussian eliminations") \
  BOOL_(preamble_simp2_enabled,      "qfbv.preamble.simp2.enabled",      true,  "run the second simplify pass of the QF_BV preamble") \
  BOOL_(preamble_simp2_som,          "qfbv.preamble.simp2.som",          true,  "som in the second simplify pass of the QF_BV preamble (needs flat)") \
  BOOL_(preamble_simp2_flat,         "qfbv.preamble.simp2.flat",         true,  "flat in the second simplify pass of the QF_BV preamble") \
  BOOL_(preamble_simp2_hoist_mul,    "qfbv.preamble.simp2.hoist_mul",    false, "hoist_mul in the second simplify pass of the QF_BV preamble (off while som is on)") \
  BOOL_(preamble_simp2_push_ite_bv,  "qfbv.preamble.simp2.push_ite_bv",  false, "push_ite_bv in the second simplify pass of the QF_BV preamble") \
  BOOL_(preamble_hoist_enabled,      "qfbv.preamble.hoist.enabled",      true,  "run the hoist_mul simplify pass of the QF_BV preamble") \
  BOOL_(preamble_hoist_hoist_mul,    "qfbv.preamble.hoist.hoist_mul",    true,  "hoist_mul in the hoist simplify pass of the QF_BV preamble") \
  BOOL_(preamble_hoist_som,          "qfbv.preamble.hoist.som",          false, "som in the hoist simplify pass of the QF_BV preamble") \
  BOOL_(preamble_arena_linear_enabled, "qfbv.preamble.arena_linear.enabled", false, "run arena-linear before canonical sums in the QF_BV preamble: canonicalize linear sums and equalities in an arena, keeping the rewrite only if the bit-blasted goal shrinks (rewriter.arena_linear_* options)") \
  BOOL_(preamble_canonical_sums_enabled, "qfbv.preamble.canonical_sums.enabled", true,  "run bv-canonical-sums before max-bv-sharing in the QF_BV preamble: write linear sums in a canonical form and balance linear equalities") \
  BOOL_(preamble_canonical_sums_size_guard, "qfbv.preamble.canonical_sums.size_guard", true, "keep the rewrite of bv-canonical-sums in the QF_BV preamble only if it shrinks the bit-blasted sums and their context") \
  UINT_(preamble_canonical_sums_size_guard_max_bits, "qfbv.preamble.canonical_sums.size_guard_max_bits", 1000000, "skip bv-canonical-sums in the QF_BV preamble if its size guard would blast more bits than this") \
  /* read by mk_param_probe("aig.max_memory"), routed by the scope qfbv */ \
  UINT_(aig_max_memory,              "qfbv.aig.max_memory",              300,   "run the steps after bit-blasting (simplify, solve-eqs, aig) only while the process has allocated fewer than this many megabytes") \
  BOOL_(postblast_simp_enabled,      "qfbv.postblast.simp.enabled",      true,  "run the simplify pass after bit-blasting") \
  BOOL_(postblast_solve_eqs_enabled, "qfbv.postblast.solve_eqs.enabled", true,  "run solve-eqs after bit-blasting (smt.solve_eqs=false disables it in any case)") \
  /* not a scope qfbv.aig: it would route qfbv.aig.max_memory to the aig tactic's max_memory */ \
  BOOL_(postblast_aig_enabled,       "qfbv.postblast.aig.enabled",       true,  "run the aig pass after bit-blasting") \
  /* read by mk_param_probe("aig_engine"), routed by the scope qfbv */ \
  UINT_(aig_engine,                  "qfbv.aig_engine",                  0,     "AIG simplifier of the aig pass after bit-blasting: 0 aig, 1 aig-arena, 2 aig-arena2") \
  /* read by the post-blast simplify selector, routed by the scope qfbv */ \
  BOOL_(postblast_simp_arena,        "qfbv.postblast_simp_arena",        false, "under tactic.arena_simplify, also use arena-simplify for the simplify pass after bit-blasting (default: legacy simplify, which is faster on Boolean circuits)") \
  /* read by the post-blast solve-eqs selector, routed by the scope qfbv */ \
  BOOL_(postblast_solve_eqs_arena,   "qfbv.postblast_solve_eqs_arena",   false, "under tactic.arena_solve_eqs, also use solve-eqs-arena for the solve-eqs pass after bit-blasting (default: legacy solve-eqs, which is faster and eliminates more on Boolean circuits)")

// No description: tactic_params.hpp registers the description of the "tactic" module.
Z3_DEFINE_MODULE_PARAMS(qfbv_tactic_params, "tactic", QFBV_TACTIC_PARAMS_LIST, nullptr);

// The defaults of the rows as constants, for the factory: it sets them with set_default_*
// and must not read user values, which reach the steps through updt_params.
#define QFBV_TACTIC_DEFAULT_UINT(method, key, deflt, doc) static constexpr unsigned method = deflt;
#define QFBV_TACTIC_DEFAULT_BOOL(method, key, deflt, doc) static constexpr bool method = deflt;
#define QFBV_TACTIC_DEFAULT_NONE(method, key, deflt, doc)
struct qfbv_tactic_defaults {
    QFBV_TACTIC_PARAMS_LIST(QFBV_TACTIC_DEFAULT_UINT, QFBV_TACTIC_DEFAULT_BOOL, QFBV_TACTIC_DEFAULT_NONE,
                            QFBV_TACTIC_DEFAULT_NONE, QFBV_TACTIC_DEFAULT_NONE)
};
#undef QFBV_TACTIC_DEFAULT_UINT
#undef QFBV_TACTIC_DEFAULT_BOOL
#undef QFBV_TACTIC_DEFAULT_NONE

#undef QFBV_TACTIC_PARAMS_LIST
