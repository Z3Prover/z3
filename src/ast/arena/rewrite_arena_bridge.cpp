/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    rewrite_arena_bridge.cpp

Abstract:

    Iterative AST/arena conversion with rollback-safe import memoization.

--*/
#include "ast/arena/rewrite_arena_bridge.h"
#include "util/buffer.h"
#include "ast/rewriter/rewriter_types.h"
#include "util/map.h"
#include <stdexcept>

namespace arena {

rewrite_arena_bridge::rewrite_arena_bridge(rewrite_arena& arena):
    m_arena(arena), m_manager(arena.manager()), m_originals(m_manager) {
    m_arena.attach(this);
}

rewrite_arena_bridge::~rewrite_arena_bridge() { m_arena.detach(this); }

void rewrite_arena_bridge::discard_removed() {
    // Imports allocate in order, so rollback discards a suffix of each bridge's memo.
    while (!m_nodes.empty() && !m_arena.contains(m_nodes.back())) {
        original_indices(m_nodes.back())[m_nodes.back().index & row_mask] = UINT_MAX;
        m_import.set(m_originals.back()->get_id(), {});
        m_nodes.pop_back();
        m_originals.pop_back();
    }
}

void rewrite_arena_bridge::remember(expr* e, rewrite_arena::node_id id) {
    unsigned size = m_nodes.size();
    try {
        m_originals.push_back(e);
        m_nodes.push_back(id);
        auto& indices = original_indices(id);
        indices.reserve((id.index & row_mask) + 1, UINT_MAX);
        indices[id.index & row_mask] = size;
        m_import.setx(e->get_id(), id, {});
    }
    catch (...) {
        auto& indices = original_indices(id);
        if ((id.index & row_mask) < indices.size()) indices[id.index & row_mask] = UINT_MAX;
        m_nodes.shrink(size);
        m_originals.shrink(size);
        throw;
    }
}

rewrite_arena::node_id rewrite_arena_bridge::import_expr(expr* e) {
    if (!e || !m_manager.contains(e))
        throw std::invalid_argument("invalid rewrite arena import");
    // Batch formulas are imported when the batch registers its roots.
    if (is_imported(e)) return m_arena.find(import(e));
    expr_ref root(e, m_manager);
    auto mark = m_arena.mark();
    ptr_vector<expr> todo;
    sbuffer<rewrite_arena::node_id, 3> args;
    todo.push_back(e);
    try {
        while (!todo.empty()) {
            m_arena.count(&rewrite_arena::statistics::import_visits);
            if (!m_manager.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
            expr* current = todo.back();
            if (is_imported(current)) {
                todo.pop_back();
                continue;
            }
            unsigned count = is_app(current) ? to_app(current)->get_num_args() :
                is_quantifier(current) ? to_quantifier(current)->get_num_children() : 0;
            args.resize(count);
            bool ready = true;
            for (unsigned i = 0; i < count; ++i) {
                expr* child = is_app(current) ? to_app(current)->get_arg(i) : to_quantifier(current)->get_child(i);
                args[i] = m_import.get(child->get_id(), {});
                if (!args[i].valid()) {
                    todo.push_back(child);
                    ready = false;
                }
            }
            if (!ready)
                continue;
            rewrite_arena::node_id id;
            switch (current->get_kind()) {
            case AST_APP: id = m_arena.mk_app(to_app(current)->get_decl(), count, args.data()); break;
            case AST_VAR: id = m_arena.mk_var(to_var(current)->get_idx(), current->get_sort()); break;
            case AST_QUANTIFIER: id = m_arena.mk_quantifier(to_quantifier(current), count, args.data()); break;
            default: throw std::invalid_argument("unsupported rewrite arena import");
            }
            m_arena.remember_import(id, current, args.data());
            remember(current, id);
            todo.pop_back();
        }

        return m_arena.find(import(e));
    }
    catch (...) {
        m_arena.rollback(mark);
        throw;
    }
}

rewrite_arena::node_id rewrite_arena_bridge::import_original(expr* e) {
    import_expr(e);
    return import(e);
}

expr_ref rewrite_arena_bridge::export_expr(rewrite_arena::node_id id) {
    return m_arena.export_term(id);
}

}
