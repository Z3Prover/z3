/*++
Copyright (c) 2026 Microsoft Corporation

Abstract:

    Parameters for arena rewriting and goal transformations.

--*/
#pragma once

#include "util/params.h"
#include "util/gparams.h"

#define ARENA_PARAMS_LIST(UINT_, BOOL_, DOUBLE_, STRING_, SYMBOL_) \
  BOOL_(hash_consing, "arena_hash_consing", false, "reuse exact construction signatures for arena-built applications and variables") \
  BOOL_(check, "arena_check", false, "independently check arena query reachability and clean current versions") \
  BOOL_(dag_aware, "arena_dag_aware", true, "preserve shared associative children; disable for legacy flattening policy") \
  BOOL_(private_store, "arena_private_store", false, "enable private array-store transformations") \
  BOOL_(factor, "arena_factor", false, "split arithmetic comparisons using syntactic common factors and factor signs") \
  BOOL_(arith_eq_isolate, "arena_arith_eq_isolate", false, "isolate an arithmetic equality term; arith_lhs and eq2ineq take precedence; integer pivots require unit coefficients") \
  UINT_(max_steps, "arena_max_steps", 10000, "maximum committed arena rewrite and substitution steps") \
  UINT_(max_trials, "arena_max_trials", 128, "maximum arena compression candidate trials") \
  BOOL_(lookahead, "arena_lookahead", false, "try bounded result-local arena BV alternatives") \
  UINT_(lookahead_max_candidates, "arena_lookahead_max_candidates", 4, "maximum alternatives per arena node") \
  UINT_(lookahead_max_steps, "arena_lookahead_max_steps", 64, "maximum normalization visits per lookahead trial") \
  UINT_(lookahead_max_nodes, "arena_lookahead_max_nodes", 256, "maximum additional live arena nodes per trial") \
  UINT_(lookahead_max_depth, "arena_lookahead_max_depth", 16, "maximum new-node nesting and rewrite depth per trial") \
  BOOL_(query_lookahead, "arena_query_lookahead", false, "enable whole-query result/user chains in arena-pipeline (suppresses local lookahead)") \
  UINT_(query_lookahead_max_trials, "arena_query_lookahead_max_trials", 128, "maximum whole-query candidate probes per pipeline call") \
  UINT_(query_lookahead_max_depth, "arena_query_lookahead_max_depth", 2, "maximum whole-query candidate chain length (capped at 16)") \
  UINT_(query_lookahead_max_query_nodes, "arena_query_lookahead_max_query_nodes", 4096, "maximum live/retained node entries in whole-query lookahead snapshots")

Z3_DEFINE_MODULE_PARAMS(arena_params, "rewriter", ARENA_PARAMS_LIST, nullptr);

#undef ARENA_PARAMS_LIST

#define ARENA_SOLVE_EQS_PARAMS_LIST(UINT_, BOOL_, DOUBLE_, STRING_, SYMBOL_) \
  BOOL_(cost, "arena_solve_eqs_cost", true, "choose nontrivial equation orientations by whole-query cost") \
  BOOL_(cost_dropped, "arena_solve_eqs_cost_dropped", true, "price the query after dropping reconstructible definitions") \
  UINT_(max_trials, "arena_solve_eqs_max_trials", 128, "maximum optional equation plans costed per phase") \
  UINT_(min_gain, "arena_solve_eqs_min_gain", 1, "minimum lexicographic gate/node/edge improvement") \
  BOOL_(batch, "arena_solve_eqs_batch", true, "commit acyclic equation plans before normalizing") \
  BOOL_(drop_defs, "arena_solve_eqs_drop_defs", false, "drop definitions and export model reconstruction equalities") \
  BOOL_(keep_others, "arena_solve_eqs_keep_others", false, "keep constants not explicitly assigned an elimination policy")

Z3_DEFINE_MODULE_PARAMS(arena_solve_eqs_params, "rewriter", ARENA_SOLVE_EQS_PARAMS_LIST, nullptr);

#undef ARENA_SOLVE_EQS_PARAMS_LIST

#define ARENA_LINEAR_PARAMS_LIST(UINT_, BOOL_, DOUBLE_, STRING_, SYMBOL_) \
  BOOL_(enabled, "arena_linear", false, "canonicalize BV linear forms in the shared pipeline under a whole-query circuit guard") \
  UINT_(max_query_nodes, "arena_linear_max_query_nodes", 16384, "maximum live/retained node entries for arena linear planning") \
  UINT_(max_form_entries, "arena_linear_max_form_entries", 65536, "maximum cumulative linear-form entries before abandoning the plan") \
  UINT_(size_guard_max_bits, "arena_linear_size_guard_max_bits", 1000000, "maximum combined word-bit cost of the before/after linear circuit guard")

Z3_DEFINE_MODULE_PARAMS(arena_linear_params, "rewriter", ARENA_LINEAR_PARAMS_LIST, nullptr);

#undef ARENA_LINEAR_PARAMS_LIST

#define ARENA_SHARING_PARAMS_LIST(UINT_, BOOL_, DOUBLE_, STRING_, SYMBOL_) \
  BOOL_(enabled, "arena", false, "use bounded goal-wide ground BV compression")

Z3_DEFINE_MODULE_PARAMS(arena_sharing_params, "rewriter", ARENA_SHARING_PARAMS_LIST, nullptr);

#undef ARENA_SHARING_PARAMS_LIST
