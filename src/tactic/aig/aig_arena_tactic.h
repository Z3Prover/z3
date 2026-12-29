/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    aig_arena_tactic.h

Abstract:

    AIG simplification with cut-based lookahead (see AIG_ARENA.md):
    - aig-arena keeps its own undoable AND-node store (aig_arena.cpp);
    - aig-arena2 represents the AIG as terms of a rewrite_arena and measures
      every trial (aig_arena2.cpp).

    The QF_BV tactic selects among aig, aig-arena and aig-arena2 with
    qfbv.aig_engine (0, 1, 2).

--*/
#pragma once

#include "util/params.h"
#include "tactic/tactic.h"
class tactic;

tactic * mk_aig_arena_tactic(params_ref const & p = params_ref());
tactic * mk_aig_arena2_tactic(params_ref const & p = params_ref());

Z3_ADD_TACTIC(aig_arena, "aig-arena", "simplify Boolean structure using AIGs with cut-based lookahead.", mk_aig_arena_tactic());
Z3_ADD_TACTIC(aig_arena2, "aig-arena2", "simplify Boolean structure using AIGs in a rewrite arena with measured lookahead.", mk_aig_arena2_tactic());
