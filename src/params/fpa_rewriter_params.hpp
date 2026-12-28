/*++
Copyright (c) 2024 Microsoft Corporation

Module Name:

    fpa_rewriter_params.hpp

Abstract:

    Parameters for the 'rewriter' module.

--*/
#pragma once

#include "util/params.h"
#include "util/gparams.h"

#define FPA_REWRITER_PARAMS_LIST(UINT_, BOOL_, DOUBLE_, STRING_, SYMBOL_) \
  BOOL_(hi_fp_unspecified,  "hi_fp_unspecified",  false,  "use the 'hardware interpretation' for unspecified values in fp.to_ubv, fp.to_sbv, fp.to_real, and fp.to_ieee_bv") \
  BOOL_(fpa_arena_rules,    "fpa_arena_rules",    false,  "rules from the arena rewriter (ARENA2_PLAN.md 19.4, N6.e): fp.abs is idempotent, fp.eq with a NaN literal is false and fp.lt/fp.gt of a term with itself is false")

Z3_DEFINE_MODULE_PARAMS(fpa_rewriter_params, "rewriter", FPA_REWRITER_PARAMS_LIST, nullptr);

#undef FPA_REWRITER_PARAMS_LIST
