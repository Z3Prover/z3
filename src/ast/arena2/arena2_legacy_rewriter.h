/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    arena2_legacy_rewriter.h

Abstract:

    ARENA2_PLAN.md 14 (L-family): theory plugins that delegate to the rewriters in
    src/ast/rewriter through their mk_app_core / mk_eq_core entry points, selected by
    the parameter arena2_theory_rewriters.

--*/
#pragma once

#include "ast/arena2/arena2_rewriter_plugin.h"

namespace arena2 {

// A plugin over the src/ast/rewriter rewriter of `family`; nullptr if there is none.
rewriter_plugin* mk_legacy_plugin(rewrite_builder& b, family_id family, params_ref const& params);

// spec is "arena" (no family), "legacy" (every family with a legacy rewriter) or
// "legacy:<family>,<family>,..." with ast_manager family names (basic, arith, bv, ...).
bool use_legacy_rewriter(ast_manager& m, char const* spec, family_id family);

}
