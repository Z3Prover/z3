/*++
Copyright (c) 2024 Microsoft Corporation

Module Name:

    seq_rewriter_params.hpp

Abstract:

    Parameters for the 'rewriter' module.

--*/
#pragma once

#include "util/params.h"
#include "util/gparams.h"

#define SEQ_REWRITER_PARAMS_LIST(UINT_, BOOL_, DOUBLE_, STRING_, SYMBOL_) \
  BOOL_(coalesce_chars,       "coalesce_chars",       true,  "coalesce characters into strings") \
  UINT_(max_power_expansion,  "max_power_expansion",  2,     "maximal exponent of a sequence power that is expanded into a concatenation") \
  BOOL_(seq_arena_rules,      "seq_arena_rules",      false, "rules from the arena rewriter (ARENA2_PLAN.md 19.4, N6.c): repetitions inside a starred union are absorbed, and membership of a string literal is decided by a bounded evaluation that leaves opaque regexes symbolic") \
  BOOL_(char_arena_rules,     "char_arena_rules",     false, "rules from the arena rewriter (ARENA2_PLAN.md 19.4, N6.d): char.<= is reflexive, char.to_bv of a character literal is evaluated and char.from_bv(char.to_bv x) is x") \
  BOOL_(finite_set_arena_rules, "finite_set_arena_rules", false, "rules from the arena rewriter (ARENA2_PLAN.md 19.4, N6.g): equality of two singletons is equality of their elements, a singleton differs from the empty set, and membership in a union, intersection or difference is decomposed")

Z3_DEFINE_MODULE_PARAMS(seq_rewriter_params, "rewriter", SEQ_REWRITER_PARAMS_LIST, nullptr);

#undef SEQ_REWRITER_PARAMS_LIST
