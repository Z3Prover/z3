/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    rewrite_arena_bridge.h

Abstract:

    Sharing-preserving AST import and representative-aware arena export.

--*/
#pragma once

#include "ast/arena/rewrite_arena.h"
#include "util/obj_hashtable.h"

namespace arena {

// The arena must outlive its bridges; ASTs belong to the arena's manager.
class rewrite_arena_bridge {
    friend struct rewrite_arena::imp;
    rewrite_arena& m_arena;
    ast_manager& m_manager;
    obj_map<expr, rewrite_arena::node_id> m_import;
    expr_ref_vector m_originals;
    vector<rewrite_arena::node_id> m_nodes;

    void discard_removed();
    void remember(expr* e, rewrite_arena::node_id id);

public:
    explicit rewrite_arena_bridge(rewrite_arena& arena);
    ~rewrite_arena_bridge();
    rewrite_arena_bridge(rewrite_arena_bridge const&) = delete;
    rewrite_arena_bridge& operator=(rewrite_arena_bridge const&) = delete;

    rewrite_arena::node_id import_expr(expr* e);
    // Retains the input's creation version even if representatives already changed.
    rewrite_arena::node_id import_original(expr* e);
    expr_ref export_expr(rewrite_arena::node_id id);
    unsigned num_imported() const { return m_nodes.size(); }
    rewrite_arena::node_id imported_node(unsigned i) const { return m_nodes[i]; }
    expr* original(unsigned i) const { return m_originals.get(i); }
};

}
