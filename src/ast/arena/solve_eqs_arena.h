/*++
Copyright (c) 2026 Microsoft Corporation

Abstract:

    Arena-only normalization and propagation of asserted equations.

--*/
#pragma once

#include "ast/arena/assertion_bridge.h"
#include "ast/arena/arena_rewriter.h"
#include "ast/arena/rewrite_builder.h"
#include "ast/arena/solve_eqs_plugin.h"
#include "ast/arena/rewrite_session.h"
#include "ast/arena/linear_bv.h"
#include <functional>

namespace arena {

class solve_eqs_arena {
public:
    enum class policy { may, keep, must };
    struct cost {
        uint64_t gates = 0, nodes = 0, edges = 0;
        bool operator<(cost const& other) const;
        bool operator==(cost const&) const = default;
    };
    struct statistics {
        unsigned phases = 0, substitutions = 0, orientations = 0, trials = 0;
        unsigned cycle_breaks = 0, cost_rejected = 0, dropped = 0;
        uint64_t atom_use_visits = 0;
    };
    struct pipeline_result {
        rewrite_session::compression_status sharing_completion = rewrite_session::compression_status::complete;
        unsigned steps = 0, sharing_steps = 0, sharing_trials = 0;
        query_lookahead::result lookahead;
        linear_bv::result linear;
    };
private:
    struct proposal {
        unsigned slot, plugin;
        node_id equation;
        solve_eqs_plugin::candidate candidate;
        vector<node_id> leaves;
        unsigned uses = 0;
        policy tag = policy::may;
    };
    struct definition {
        unsigned slot, assertion, variable, term;
        func_decl* symbol;
        ptr_vector<func_decl> symbols;
    };
    struct policy_entry {
        func_decl_ref symbol;
        policy tag;
    };
    struct scope { unsigned definitions, dropped, policies; };
    struct checkpoint {
        assertion_bridge::checkpoint assertions;
        unsigned definitions, dropped, steps;
    };
    struct trial;
    rewrite_arena m_arena;
    rewrite_builder b;
    assertion_bridge m_assertions;
    arena_rewriter m_rewriter;
    params_ref m_params;
    arena_params m_arena_params;
    scoped_ptr_vector<solve_eqs_plugin> m_plugins;
    vector<definition> m_definitions;
    unsigned_vector m_dropped;
    vector<policy_entry> m_policies;
    svector<scope> m_scopes;
    std::function<cost(solve_eqs_arena const&)> m_cost;
    scoped_ptr<dependent_expr> m_true;
    statistics m_stats;
    unsigned m_steps = 0;
    bool ground(node_id n, bool binders = false) const;
    bool occurs(node_id variable, node_id term) const;
    bool is_variable(node_id n) const;
    policy get_policy(func_decl* symbol) const;
    unsigned uses(node_id n, unsigned except) const;
    void collect_symbols(node_id n, ptr_vector<func_decl>& symbols) const;
    vector<proposal> candidates();
    bool order(vector<proposal> const& candidates, unsigned_vector const& plan,
               unsigned_vector& ordered, unsigned_vector& cycle) const;
    unsigned apply(vector<proposal> const& candidates, unsigned_vector const& ordered, bool speculative);
    bool phase();
    svector<bool> droppable() const;
    void drop_definitions();
    void check_must() const;
    bool dropped(unsigned slot) const;
    cost current_cost() const;
    checkpoint mark() const;
    void rollback(checkpoint const& c);
    void normalize();
    void step();
public:
    explicit solve_eqs_arena(ast_manager& m, params_ref const& p = params_ref());
    // Takes ownership. Plugins must preserve the solved-form equivalence contract.
    void register_plugin(solve_eqs_plugin* plugin) { m_plugins.push_back(plugin); }
    void set_policy(expr* variable, policy tag);
    // Custom whole-query costs are evaluated inside a rolled-back speculation.
    void set_cost(std::function<cost(solve_eqs_arena const&)> cost) { m_cost = std::move(cost); }
    cost measure(bool projected = false) const;
    statistics const& stats() const { return m_stats; }
    static void get_param_descrs(param_descrs& r);
    void push();
    void pop(unsigned n = 1);
    void assert_expr(expr* e, proof* p = nullptr, expr_dependency* d = nullptr) {
        m_assertions.assert_expr(e, p, d);
    }
    void reduce();
    pipeline_result reduce_pipeline(unsigned context = 0);
    // The adapter freezes prefix symbols; these terms supply immutable cost context.
    void assert_context(expr* e, proof* p = nullptr, expr_dependency* d = nullptr) {
        unsigned slot = m_assertions.size();
        m_assertions.assert_expr(e, p, d);
        m_assertions.retain(slot);
    }
    void set_statistics(rewrite_arena::statistics* stats) { m_arena.set_statistics(stats); }
    // With drop-defs enabled, read is a projection; these equalities reconstruct models.
    void get_definitions(vector<dependent_expr>& definitions);
    unsigned num_definitions() const { return m_dropped.size(); }
    dependent_expr const& read(unsigned i);
    unsigned num_assertions() const { return m_assertions.size(); }
    assertion_bridge const& assertions() const { return m_assertions; }
    rewrite_arena const& arena() const { return m_arena; }
};

}
