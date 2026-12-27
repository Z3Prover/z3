/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    arena2_proof.h

Abstract:

    Native Z3 proof extraction from arena2 version records (port of rewrite_arena_proof.h).

--*/
#pragma once

#include "ast/arena2/rewrite_arena2.h"

namespace arena2 {

class assertion_proof_provider {
public:
    virtual ~assertion_proof_provider() = default;
    virtual proof_ref assertion_proof(unsigned index, expr* before, expr* after) = 0;
};

class rewrite_arena_proof_extractor {
    rewrite_arena const& m_arena;
    struct graph;
    scoped_ptr<graph> build(unsigned from, unsigned to) const;
public:
    explicit rewrite_arena_proof_extractor(rewrite_arena const& arena): m_arena(arena) {}
    proof_ref extract(rewrite_arena::node_id id) const;
    proof_ref extract(unsigned from, unsigned to, assertion_proof_provider* assertions = nullptr) const;
    unsigned_vector assertions(unsigned from, unsigned to) const;
    svector<symbol> justifications(rewrite_arena::node_id id) const;
};

}
