/*++
Copyright (c) 2026 Microsoft Corporation

--*/
#pragma once

#include "tactic/tactic.h"

tactic* mk_arena_simplify_tactic(ast_manager& m, params_ref const& p = params_ref());
tactic* mk_arena_pipeline_tactic(ast_manager& m, params_ref const& p = params_ref());

Z3_ADD_TACTIC(arena_simplify, "arena-simplify", "simplify using native arena rewriters.", mk_arena_simplify_tactic(m, p));
Z3_ADD_TACTIC(arena_pipeline, "arena-pipeline", "normalize, solve equations and share ground goals in one arena.", mk_arena_pipeline_tactic(m, p));
