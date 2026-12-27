/*++
Copyright (c) 2026 Microsoft Corporation

--*/
#pragma once

#include "tactic/tactic.h"

tactic* mk_arena2_simplify_tactic(ast_manager& m, params_ref const& p = params_ref());
tactic* mk_arena2_pipeline_tactic(ast_manager& m, params_ref const& p = params_ref());
tactic* mk_solve_eqs_arena2_tactic(ast_manager& m, params_ref const& p = params_ref());
tactic* mk_elim_unconstrained_arena2_tactic(ast_manager& m, params_ref const& p = params_ref());

Z3_ADD_TACTIC(arena2_simplify, "arena2-simplify", "simplify using native arena rewriters.", mk_arena2_simplify_tactic(m, p));
Z3_ADD_TACTIC(arena2_pipeline, "arena2-pipeline", "normalize, solve equations and share ground goals in one arena.", mk_arena2_pipeline_tactic(m, p));
Z3_ADD_TACTIC(solve_eqs_arena2, "solve-eqs-arena2", "solve equations using native arena extraction plugins.", mk_solve_eqs_arena2_tactic(m, p));
Z3_ADD_TACTIC(elim_unconstrained_arena2, "elim-unconstrained-arena2", "eliminate unconstrained variables using live arena occurrences.", mk_elim_unconstrained_arena2_tactic(m, p));
