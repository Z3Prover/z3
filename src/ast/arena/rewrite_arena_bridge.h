/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    rewrite_arena_bridge.h

Abstract:

    Sharing-preserving AST import and representative-aware arena export.

--*/
#pragma once

#include "ast/arena/rewrite_arena.h"
#include "util/map.h"
#include "util/obj_hashtable.h"

namespace arena {

// The arena must outlive its bridges; ASTs belong to the arena's manager.
class rewrite_arena_bridge {
    friend struct rewrite_arena::imp;
    rewrite_arena& m_arena;
    ast_manager& m_manager;
    svector<rewrite_arena::node_id> m_import;
    expr_ref_vector m_originals;
    vector<rewrite_arena::node_id> m_nodes;
    // Position in m_nodes for each imported node, indexed by kind and row;
    // UINT_MAX if not imported.
    static constexpr unsigned num_kinds = 1u << (32 - rewrite_arena::node_id::kind_shift);
    static constexpr unsigned row_mask = (1u << rewrite_arena::node_id::kind_shift) - 1;
    unsigned_vector m_original_indices[num_kinds];
    unsigned_vector& original_indices(rewrite_arena::node_id id) { return m_original_indices[id.index >> rewrite_arena::node_id::kind_shift]; }
    unsigned_vector const& original_indices(rewrite_arena::node_id id) const { return m_original_indices[id.index >> rewrite_arena::node_id::kind_shift]; }

    void discard_removed();
    void remember(expr* e, rewrite_arena::node_id id);
    rewrite_arena::node_id import(expr *e) const {
        return m_import.get(e->get_id(), {});
    }
    bool is_imported(expr *e) const {
        return import(e).valid();
    }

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
    expr* original(rewrite_arena::node_id id) const {
        unsigned i = original_indices(id).get(id.index & row_mask, UINT_MAX);
        return i == UINT_MAX ? nullptr : original(i);
    }
};

}
