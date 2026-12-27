/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    unconstrained_candidate.h

Abstract:

    Acceptance rule shared by elim-unconstrained and elim-unconstrained-arena.

--*/
#pragma once

#include "ast/ast.h"

// Only uninterpreted monomorphic constants are candidates. An instance of a polymorphic
// constant, such as c<(_ BitVec 8)>, can be constrained by polymorphic axioms that the SMT
// core instantiates lazily, or by a processed prefix: freezing the prefix freezes the
// polymorphic root c, not the instance's declaration.
inline bool is_unconstrained_candidate(func_decl* f) {
    return f->get_arity() == 0 && f->get_family_id() == null_family_id && !f->is_polymorphic();
}

inline bool is_unconstrained_candidate(expr* e) {
    return is_app(e) && is_unconstrained_candidate(to_app(e)->get_decl());
}
