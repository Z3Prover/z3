/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    rewrite_arena_proof.h

Abstract:

    Native Z3 proof extraction from immutable arena rewrite records.

--*/
#pragma once

#include "ast/arena/rewrite_arena.h"

namespace arena {

class rewrite_arena_proof_extractor {
    rewrite_arena const& m_arena;
    struct graph;
    scoped_ptr<graph> build(rewrite_arena::node_id id) const;
public:
    explicit rewrite_arena_proof_extractor(rewrite_arena const& arena): m_arena(arena) {}
    proof_ref extract(rewrite_arena::node_id id) const;
    svector<symbol> justifications(rewrite_arena::node_id id) const;
};

}
