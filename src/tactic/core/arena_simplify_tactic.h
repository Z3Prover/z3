/*++
Copyright (c) 2026 Microsoft Corporation

--*/
#pragma once

#include "tactic/tactic.h"

tactic* mk_arena_simplify_tactic(ast_manager& m, params_ref const& p = params_ref());
tactic* mk_arena_pipeline_tactic(ast_manager& m, params_ref const& p = params_ref());
tactic* mk_solve_eqs_arena_tactic(ast_manager& m, params_ref const& p = params_ref());
tactic* mk_elim_unconstrained_arena_tactic(ast_manager& m, params_ref const& p = params_ref());
tactic* mk_arena_linear_tactic(ast_manager& m, params_ref const& p = params_ref());

Z3_ADD_TACTIC(arena_simplify, "arena-simplify", "simplify using native arena rewriters.", mk_arena_simplify_tactic(m, p));
Z3_ADD_TACTIC(arena_pipeline, "arena-pipeline", "normalize, solve equations and share ground goals in one arena.", mk_arena_pipeline_tactic(m, p));
Z3_ADD_TACTIC(solve_eqs_arena, "solve-eqs-arena", "solve equations using native arena extraction plugins.", mk_solve_eqs_arena_tactic(m, p));
Z3_ADD_TACTIC(elim_unconstrained_arena, "elim-unconstrained-arena", "eliminate unconstrained variables using live arena occurrences.", mk_elim_unconstrained_arena_tactic(m, p));
Z3_ADD_TACTIC(arena_linear, "arena-linear", "canonicalize bit-vector linear sums and equalities in an arena under a gate estimate.", mk_arena_linear_tactic(m, p));
