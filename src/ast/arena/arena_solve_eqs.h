/*++
Copyright (c) 2026 Microsoft Corporation

Abstract:

    Arena-only normalization and propagation of asserted equations.

--*/
#pragma once

#include "ast/arena/arena_assertion_bridge.h"
#include "ast/arena/arena_rewriter.h"
#include "ast/arena/arena_builder.h"
#include "ast/arena/arena_solve_eqs_plugin.h"
#include "ast/arena/arena_session.h"
#include "ast/arena/arena_linear_bv.h"
#include "ast/arena/arena_node_set.h"
#include "util/obj_hashtable.h"
#include "util/hash.h"
#include "util/map.h"
#include <functional>
#include <optional>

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
        unsigned cycle_breaks = 0, cost_rejected = 0, dropped = 0, deferred = 0, trial_substitutions = 0;
        unsigned batches_accepted = 0, batches_rejected = 0, cost_budget_exhausted = 0;
        // declined: invalid solved forms skipped; replay_drift: replays whose cost differed.
        unsigned declined = 0, replay_drift = 0, order_calls = 0, self_cyclic = 0;
        // merged_copies: structurally equal copies of planned variables merged into them.
        unsigned merged_copies = 0;
        // incremental_phases: committed phases renormalized only around their edits.
        unsigned incremental_phases = 0;
        uint64_t atom_use_visits = 0, term_use_visits = 0, ground_visits = 0;
        uint64_t order_visits = 0, occurs_visits = 0, graph_visits = 0;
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
        // Symbols of the (immutable) variable and term versions, computed on first use.
        mutable ptr_vector<func_decl> symbols;
        mutable bool has_symbols = false;
        bool is_dropped = false;
        // Solved term node, and the first of the consecutive root slots holding the arguments
        // of a compound variable (replace() drops the variable's own argument edges).
        node_id term_node;
        unsigned arg_roots = UINT_MAX, num_arg_roots = 0;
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
    u_map<unsigned> m_dropped_slots;  // slot -> number of its dropped definitions
    vector<policy_entry> m_policies;
    svector<scope> m_scopes;
    std::function<cost(solve_eqs_arena const&)> m_cost;
    scoped_ptr<dependent_expr> m_true;
    // Kept definitions exported against their current term (see read_definition).
    u_map<unsigned> m_slot_definitions;
    unsigned m_slot_definitions_size = UINT_MAX;
    scoped_ptr_vector<dependent_expr> m_exports;
    // Renormalizes exported definitions whose compound variable was rebuilt over rewritten
    // arguments; it owns its arena, so exporting leaves m_arena unchanged.
    scoped_ptr<arena_rewriter> m_export_rewriter;
    mutable statistics m_stats;
    // Per-phase occurrence signatures: 256 bits per node over the variable keys (atom symbol,
    // or structural hash of term variables) at or below it. Valid only while the arena has
    // no replacement since candidates(); occurs() skips subtrees whose signature lacks the key.
    struct occurs_index {
        node_vector<unsigned> slot{UINT_MAX};
        svector<uint64_t> words;
        bool terms = false;
        node_index_map<unsigned> hashes;
    };
    mutable occurs_index* m_occurs = nullptr;
    // Consecutive rejected costed trials, counted across the phases of one reduce call.
    unsigned m_rejections = 0;
    // Work spent on costed trials in this call and its budget; once exhausted, choices are
    // selected without costing.
    uint64_t m_cost_work = 0, m_cost_budget = 0;
    bool m_cost_exhausted = false;
    // set_permanent: the owner discards the solver after reduce, which then keeps no undo
    // journal outside trials (open_trials counts the trials that may still roll back).
    bool m_permanent = false;
    unsigned m_open_trials = 0;
    // The query was a normalization fixpoint here (set by nonspeculative normalize); a committed
    // phase then renormalizes only its edits. An incremental commit is closed by a full pass.
    std::optional<rewrite_arena::checkpoint> m_fixpoint;
    bool m_incremental_commit = false;
    bool permanent_now() const { return m_permanent && !m_open_trials && !m_arena.num_scopes(); }
    uint64_t const* signature(node_id n) const;
    unsigned m_steps = 0;
    // closed: nodes already known to have no free variables; extended when n is ground.
    bool ground(node_id n, bool binders = false, node_set* closed = nullptr);
    bool occurs(node_id variable, node_id term) const;
    bool is_variable(node_id n) const;
    policy get_policy(func_decl* symbol) const;
    void collect_symbols(node_id n, ptr_vector<func_decl>& symbols) const;
    // A hash of n's representative that structurally equal nodes (rewrite_builder::equal) share.
    unsigned structural_hash(node_id n, node_index_map<unsigned>& memo) const;
    void collect_symbols(node_id n, ptr_vector<func_decl>& symbols, node_set& seen,
                         obj_hashtable<func_decl>& present) const;
    void count_uses(vector<proposal>& ps, unsigned max_occs);
    bool inconsistent();
    bool required_pending() const;
    bool phase_limit() const;
    vector<proposal> candidates();
    bool order(vector<proposal> const& candidates, unsigned_vector const& plan,
               unsigned_vector& ordered, unsigned_vector& cycle) const;
    // With since, the query was a normalization fixpoint there; only the edits are renormalized.
    unsigned apply(vector<proposal> const& candidates, unsigned_vector const& ordered, bool speculative,
                   rewrite_arena::checkpoint const* since = nullptr);
    bool phase();
    // Uninterpreted constants of the term recorded by a proof version.
    void version_symbols(unsigned version, ptr_vector<func_decl>& symbols, obj_hashtable<func_decl>& present,
                         hashtable<unsigned, u_hash, u_eq>& seen) const;
    ptr_vector<func_decl> const& definition_symbols(unsigned i) const;
    bool is_symbol(func_decl* decl) const;
    svector<bool> droppable() const;
    // Definitions whose symbol is absent from the live symbols of the unretained assertions.
    svector<bool> droppable(obj_hashtable<func_decl> const& live) const;
    void drop_definitions();
    void check_must() const;
    bool dropped(unsigned slot) const;
    void add_dropped(unsigned i);
    void shrink_dropped(unsigned n);
    cost current_cost() const;
    checkpoint mark() const;
    void rollback(checkpoint const& c);
    // A speculative normalization (inside a costed trial) leaves the recorded fixpoint alone.
    void normalize(rewrite_arena::checkpoint const* since = nullptr, bool speculative = false);
    void step();
public:
    explicit solve_eqs_arena(ast_manager& m, params_ref const& p = params_ref());
    // Takes ownership. Plugins must preserve the solved-form equivalence contract.
    void register_plugin(solve_eqs_plugin* plugin) { m_plugins.push_back(plugin); }
    void set_policy(expr* variable, policy tag);
    // Custom whole-query costs are evaluated inside a rolled-back speculation.
    void set_cost(std::function<cost(solve_eqs_arena const&)> cost) { m_cost = std::move(cost); }
    // reduce and reduce_pipeline are no longer transactional: after a failure the solver must
    // be discarded. Requires no open scope.
    void set_permanent(bool f) { m_permanent = f; }
    cost measure(bool projected = false) const;
    statistics const& stats() const { return m_stats; }
    static void get_param_descrs(param_descrs& r);
    void push();
    void pop(unsigned n = 1);
    void assert_expr(expr* e, proof* p = nullptr, expr_dependency* d = nullptr) {
        m_assertions.assert_expr(e, p, d);
        if (permanent_now()) m_arena.forget_undo();
    }
    void reduce();
    pipeline_result reduce_pipeline(unsigned context = 0);
    // The adapter freezes prefix symbols; these terms supply immutable cost context.
    void assert_context(expr* e, proof* p = nullptr, expr_dependency* d = nullptr) {
        unsigned slot = m_assertions.size();
        m_assertions.assert_expr(e, p, d);
        m_assertions.retain(slot);
        if (permanent_now()) m_arena.forget_undo();
    }
    void set_statistics(rewrite_arena::statistics* stats) { m_arena.set_statistics(stats); }
    // With drop-defs enabled, read is a projection; these equalities reconstruct models.
    void get_definitions(vector<dependent_expr>& definitions);
    unsigned num_definitions() const { return m_dropped.size(); }
    dependent_expr const& read(unsigned i);
    dependent_expr const* read_definition(unsigned i, unsigned id);
    unsigned num_assertions() const { return m_assertions.size(); }
    assertion_bridge const& assertions() const { return m_assertions; }
    rewrite_arena const& arena() const { return m_arena; }
};

}
