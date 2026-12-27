/*++
Copyright (c) 2026 Microsoft Corporation

--*/
#pragma once

#include "ast/arena2/arena2_rewriter.h"
#include "ast/arena2/rewrite_arena2.h"
#include "ast/arena2/arena2_builder.h"
#include "ast/arena2/arena2_node_set.h"

namespace arena2 {

// Ground, unconditional transformations. The AST facade remains context-sensitive.
class rewrite_session {
    friend class solve_eqs_arena;
    scoped_ptr<rewrite_arena> m_owned_arena;
    rewrite_arena& m_arena;
    rewrite_builder m_builder;
    rewrite_arena_bridge m_bridge;
    expr_ref_vector m_inputs;
    arena_rewriter m_rewriter;
    params_ref m_params;
    arena_params m_arena_params;
    rewrite_arena::statistics m_statistics;
    unsigned m_steps = 0, m_trials = 0, m_skipped_measures = 0;
    void step();
    template<typename Visit> void for_each_postorder(Visit&& visit) const;
    vector<node_id> postorder() const;
    bool private_store(node_id n);
    // Compression-only view over the goal owner's existing roots.
    rewrite_session(rewrite_arena& arena, params_ref const& params);
public:
    enum class compression_status { complete, trial_limit };
    struct cost {
        uint64_t bv_gates = 0, nodes = 0, edges = 0;
        bool operator<(cost const& other) const;
        bool operator==(cost const&) const = default;
    };

    explicit rewrite_session(ast_manager& m, params_ref const& params = params_ref());
    void enable_admission_log() { m_arena.enable_admission_log(); }
    unsigned add_root(expr* term);
    void remove_root(unsigned slot) { m_arena.remove_root(slot); m_rewriter.check_state(); }
    void push() { m_rewriter.check_state(); m_arena.push(); }
    void pop(unsigned n = 1) {
        m_arena.pop(n);
        m_inputs.shrink(m_arena.num_root_slots());
        m_rewriter.check_state();
    }
    void rewrite();
    compression_status compress_bv();
    expr_ref export_root(unsigned slot) { return m_bridge.export_expr(m_arena.root(slot)); }
    proof_ref proof(unsigned slot);
    cost measure() const;
    // Also records each reachable node's structural id (equal ids iff structurally equal).
    cost measure(node_index_map<unsigned>& ids) const;
    rewrite_arena const& arena() const { return m_arena; }
    rewrite_arena::statistics const& statistics() const { return m_statistics; }
    unsigned num_steps() const { return m_steps; }
    unsigned num_trials() const { return m_trials; }
    // Sharing trials decided without measuring the query.
    unsigned num_skipped_measures() const { return m_skipped_measures; }
};

}
