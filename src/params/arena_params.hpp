/*++
Copyright (c) 2026 Microsoft Corporation

Abstract:

    Parameters for arena rewriting and goal transformations.

--*/
#pragma once

#include "util/params.h"
#include "util/gparams.h"

#define ARENA_PARAMS_LIST(UINT_, BOOL_, DOUBLE_, STRING_, SYMBOL_) \
  BOOL_(certified, "arena_certified", false, "load the certified (verified) theory rewriter plugins") \
  BOOL_(check, "arena_check", false, "independently check arena query reachability and clean current versions") \
  BOOL_(dag_aware, "arena_dag_aware", true, "preserve shared associative children; disable for legacy flattening policy") \
  BOOL_(private_store, "arena_private_store", false, "enable private array-store transformations") \
  BOOL_(factor, "arena_factor", false, "split arithmetic comparisons using syntactic common factors and factor signs") \
  BOOL_(arith_eq_isolate, "arena_arith_eq_isolate", false, "isolate an arithmetic equality term; arith_lhs and eq2ineq take precedence; integer pivots require unit coefficients") \
  UINT_(max_steps, "arena_max_steps", 10000, "maximum committed arena rewrite and substitution steps") \
  UINT_(max_trials, "arena_max_trials", 128, "maximum arena compression candidate trials") \
  BOOL_(no_expand, "arena_no_expand", true, "keep a formula (arena-simplify) or the whole goal (arena-pipeline) unchanged when arena rewriting would enlarge the goal's shared DAG") \
  UINT_(memory_budget, "arena_memory_budget", 75, "under a memory limit (memory_max_size), percent of it that arena rewriting may allocate; arena-simplify then keeps the goal unchanged instead of running out of memory (0 or 100 disables)") \
  BOOL_(lookahead, "arena_lookahead", false, "try bounded result-local arena BV alternatives") \
  UINT_(lookahead_max_candidates, "arena_lookahead_max_candidates", 4, "maximum alternatives per arena node") \
  UINT_(lookahead_max_steps, "arena_lookahead_max_steps", 64, "maximum normalization visits per lookahead trial") \
  UINT_(lookahead_max_nodes, "arena_lookahead_max_nodes", 256, "maximum additional live arena nodes per trial") \
  UINT_(lookahead_max_depth, "arena_lookahead_max_depth", 16, "maximum new-node nesting and rewrite depth per trial") \
  BOOL_(lookahead_arith, "arena_lookahead_arith", false, "price arithmetic in arena lookahead (tier between BV gates and nodes: one price per distinct nonlinear product, division or transcendental shape) and offer arithmetic candidates (ARENA2_PLAN.md 17)") \
  UINT_(lookahead_arith_nl, "arena_lookahead_arith_nl", 64, "arena_lookahead_arith price per extra non-numeral factor of a product (degree - 1), and per extra power of a non-numeral base") \
  UINT_(lookahead_arith_div, "arena_lookahead_arith_div", 16, "arena_lookahead_arith price of an integer div/mod/rem by a nonzero numeral, to_int and is_int") \
  UINT_(lookahead_arith_nldiv, "arena_lookahead_arith_nldiv", 256, "arena_lookahead_arith price of a division by a non-numeral or a power with a non-numeral exponent") \
  UINT_(lookahead_arith_trans, "arena_lookahead_arith_trans", 1024, "arena_lookahead_arith price of a transcendental function or irrational algebraic numeral") \
  BOOL_(query_lookahead, "arena_query_lookahead", false, "enable whole-query result/user chains in arena-pipeline (suppresses local lookahead)") \
  UINT_(query_lookahead_max_trials, "arena_query_lookahead_max_trials", 1024, "maximum whole-query candidate probes per pipeline call") \
  UINT_(query_lookahead_max_depth, "arena_query_lookahead_max_depth", 2, "maximum whole-query candidate chain length (capped at 16)") \
  UINT_(query_lookahead_max_query_nodes, "arena_query_lookahead_max_query_nodes", 4096, "maximum live/retained node entries in whole-query lookahead snapshots") \
  UINT_(query_lookahead_max_ancestors, "arena_query_lookahead_max_ancestors", 8, "a local lookahead trial renormalizes the rows it changed and the direct users of those with at most this many live uses (UINT_MAX: all live ancestors); the committed query is renormalized completely once afterwards") \
  BOOL_(query_lookahead_pareto, "arena_query_lookahead_pareto", true, "local lookahead admits a chain only if it increases neither gates nor live query nodes (otherwise: lexicographically smaller gates, nodes, edges)") \
  BOOL_(query_lookahead_local, "arena_query_lookahead_local", true, "cost whole-query lookahead trials by the query nodes they make live or dead (journal delta) and follow chains only at those nodes and their users; frozen context always uses whole-query snapshots")

Z3_DEFINE_MODULE_PARAMS(arena_params, "rewriter", ARENA_PARAMS_LIST, nullptr);

#undef ARENA_PARAMS_LIST

#define ARENA_SOLVE_EQS_PARAMS_LIST(UINT_, BOOL_, DOUBLE_, STRING_, SYMBOL_) \
  BOOL_(cost, "arena_solve_eqs_cost", true, "choose nontrivial equation orientations by whole-query cost") \
  BOOL_(cost_dropped, "arena_solve_eqs_cost_dropped", true, "price the query after dropping reconstructible definitions") \
  UINT_(max_trials, "arena_solve_eqs_max_trials", 128, "maximum optional equation plans costed per phase") \
  UINT_(cost_budget, "arena_solve_eqs_cost_budget", 4, "work of costed trials (renormalization steps plus measured nodes) per call, as a multiple of the initial query size; once exceeded, remaining choices are selected without costing (0: unlimited)") \
UINT_(max_rejections, "arena_solve_eqs_max_rejections", 32, "stop costing optional equation plans after this many consecutive rejected trials in one solve-eqs call (0: no limit)") \
  UINT_(min_gain, "arena_solve_eqs_min_gain", 1, "minimum lexicographic gate/node/edge improvement") \
  BOOL_(stack_trials, "arena_solve_eqs_stack_trials", true, "cost each optional equation on top of the already accepted plan; equations the plan rewrote wait for the next phase") \
  BOOL_(phase_graph, "arena_solve_eqs_phase_graph", true, "order equation plans and find their cycles with one SCC pass over the plan dependency graph, instead of a leaf-cone walk per plan item") \
  BOOL_(batch, "arena_solve_eqs_batch", true, "commit acyclic equation plans before normalizing") \
  UINT_(max_phases, "arena_solve_eqs_max_phases", 20, "maximum substitution phases per solve-eqs call while no symbol must be eliminated, as the 20 rounds of legacy solve-eqs (0: unlimited)") \
  BOOL_(incremental_phase, "arena_solve_eqs_incremental_phase", true, "renormalize only around a committed phase's edits when the query was a normalization fixpoint before them; with verify_fixpoint, one full normalization closes the call") \
  BOOL_(verify_fixpoint, "arena_solve_eqs_verify_fixpoint", false, "check recorded normalization fixpoints with full normalizations: before costed trials, and after incremental phase commits (phases resume if it rewrites)") \
  UINT_(trial_batch, "arena_solve_eqs_trial_batch", 8, "with stacked trials and at least 4x this many equations in a phase, cost up to this many optional equations (one preferred orientation each) in one trial and accept them together if the query cost improves; a rejected batch falls back to per-equation trials (0 or 1: no batching)") \
UINT_(max_quotient_terms, "arena_solve_eqs_max_quotient_terms", 0, "infer integer quotient solutions (x = t div c, keeping the divisibility equation) only from equations with at most this many monomials; 0 disables them: substituting quotients expanded bit-level circuits") \
BOOL_(linear, "arena_solve_eqs_linear", true, "offer arithmetic and bit-vector equations solved through their linear form, so a variable on both sides (b + 3 = 2b) becomes b = 3") \
BOOL_(drop_defs, "arena_solve_eqs_drop_defs", false, "drop definitions and export model reconstruction equalities") \
  BOOL_(keep_others, "arena_solve_eqs_keep_others", false, "keep constants not explicitly assigned an elimination policy")

Z3_DEFINE_MODULE_PARAMS(arena_solve_eqs_params, "rewriter", ARENA_SOLVE_EQS_PARAMS_LIST, nullptr);

#undef ARENA_SOLVE_EQS_PARAMS_LIST

#define ARENA_LINEAR_PARAMS_LIST(UINT_, BOOL_, DOUBLE_, STRING_, SYMBOL_) \
  BOOL_(enabled, "arena_linear", false, "canonicalize BV linear forms in the shared pipeline under a whole-query circuit guard") \
  UINT_(max_query_nodes, "arena_linear_max_query_nodes", 16384, "maximum live/retained node entries for arena linear planning") \
  UINT_(max_form_entries, "arena_linear_max_form_entries", 65536, "maximum cumulative linear-form entries before abandoning the plan") \
  UINT_(size_guard_max_bits, "arena_linear_size_guard_max_bits", 1000000, "maximum combined word-bit cost of the before/after linear circuit guard") \
BOOL_(exact_guard, "arena_linear_exact_guard", false, "vet linear plans by bit-blasting the whole query (default: analytic AND-gate estimate over effective widths)") \
  BOOL_(legacy_shape, "arena_linear_legacy_shape", false, "build linear forms as bv-canonical-sums does: leaves ordered by node index (or a caller's order of original AST ids) in flat n-ary sums, and one guard decision for the whole goal (default: query traversal order, binary chains, per-root guard switches)")

Z3_DEFINE_MODULE_PARAMS(arena_linear_params, "rewriter", ARENA_LINEAR_PARAMS_LIST, nullptr);

#undef ARENA_LINEAR_PARAMS_LIST

#define ARENA_SHARING_PARAMS_LIST(UINT_, BOOL_, DOUBLE_, STRING_, SYMBOL_) \
  BOOL_(enabled, "arena", false, "use bounded goal-wide ground BV compression")

Z3_DEFINE_MODULE_PARAMS(arena_sharing_params, "rewriter", ARENA_SHARING_PARAMS_LIST, nullptr);

#undef ARENA_SHARING_PARAMS_LIST
