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
        m_import.erase(m_originals.back());
        m_nodes.pop_back();
        m_originals.pop_back();
    }
}

void rewrite_arena_bridge::remember(expr* e, rewrite_arena::node_id id) {
    unsigned size = m_nodes.size();
    try {
        m_originals.push_back(e);
        m_nodes.push_back(id);
        m_import.insert(e, id);
    }
    catch (...) {
        m_nodes.shrink(size);
        m_originals.shrink(size);
        throw;
    }
}

rewrite_arena::node_id rewrite_arena_bridge::import_expr(expr* e) {
    if (!e || !m_manager.contains(e))
        throw std::invalid_argument("invalid rewrite arena import");
    expr_ref root(e, m_manager);
    auto mark = m_arena.mark();
    ptr_vector<expr> todo;
    sbuffer<rewrite_arena::node_id, 3> args;
    todo.push_back(e);
    try {
        while (!todo.empty()) {
            m_arena.count(&rewrite_arena::statistics::import_visits);
            if (!m_manager.limit().inc()) throw rewriter_exception(Z3_CANCELED_MSG);
            expr* current = todo.back();
            if (m_import.contains(current)) {
                todo.pop_back();
                continue;
            }
            unsigned count = is_app(current) ? to_app(current)->get_num_args() : is_quantifier(current) ? 1 : 0;
            args.resize(count);
            bool ready = true;
            for (unsigned i = 0; i < count; ++i) {
                expr* child = is_app(current) ? to_app(current)->get_arg(i) : to_quantifier(current)->get_expr();
                if (!m_import.find(child, args[i])) {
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
            case AST_QUANTIFIER: id = m_arena.mk_quantifier(to_quantifier(current), args[0]); break;
            default: throw std::invalid_argument("unsupported rewrite arena import");
            }
            remember(current, id);
            todo.pop_back();
        }
        return m_arena.find(m_import.find(e));
    }
    catch (...) {
        m_arena.rollback(mark);
        throw;
    }
}

expr_ref rewrite_arena_bridge::export_expr(rewrite_arena::node_id id) {
    id = m_arena.find(id);
    u_map<expr*> memo;
    expr_ref_vector pins(m_manager);
    vector<rewrite_arena::node_id> todo;
    ptr_buffer<expr, 3> args;
    todo.push_back(id);
    while (!todo.empty()) {
        m_arena.count(&rewrite_arena::statistics::export_visits);
        if (!m_manager.limit().inc()) throw rewriter_exception(Z3_CANCELED_MSG);
        auto current = todo.back();
        if (memo.contains(current.index)) {
            todo.pop_back();
            continue;
        }
        unsigned count = m_arena.num_args(current);
        args.resize(count);
        bool ready = true;
        for (unsigned i = 0; i < count; ++i) {
            auto child = m_arena.arg(current, i);
            if (!memo.find(child.index, args[i])) {
                todo.push_back(child);
                ready = false;
            }
        }
        if (!ready)
            continue;
        expr_ref result(m_manager);
        switch (m_arena.get_kind(current)) {
        case AST_APP: result = m_manager.mk_app(m_arena.get_decl(current), count, args.data()); break;
        case AST_VAR: result = m_manager.mk_var(m_arena.get_var_index(current), m_arena.get_sort(current)); break;
        case AST_QUANTIFIER: result = m_manager.update_quantifier(m_arena.get_quantifier_template(current), args[0]); break;
        default: UNREACHABLE();
        }
        pins.push_back(result);
        memo.insert(current.index, result.get());
        todo.pop_back();
    }
    return expr_ref(memo.find(id.index), m_manager);
}

}
