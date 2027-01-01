/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    rewrite_arena.h

Abstract:

    Undoable rewrite state over arena_table (ARENA2_PLAN.md section 4).

    Nodes are hash-consed expressions; a node_id is the expression's ID. Children are
    the expressions' own arguments and never change. replace(from, to) does not move
    edges: it merges from's replacement class into to's, and the argument view arg(p, i)
    returns the class representative of the raw argument. parents(n) walks the use lists
    of every member of n's class. record_rewrite links a node to its result without
    merging classes, so parents keep the recorded node as their argument.

    Proof versions and the explanation extractor follow rewrite_arena; a node's
    definition version is the stored expression itself, so construction and import never
    build an AST and exporting an unchanged node returns it.

    Semantic differences from arena::rewrite_arena (ARENA2_PLAN.md section 4.4):
    - mk_app returns the existing node for an existing expression, which may already
      be processed or replaced; there are no fresh rows with equal signatures.
    - Non-flat associative applications with more than two arguments are nested by
      ast_manager::mk_app.
    - A rebuilt binder is a quantifier with only its retained declarations, so
      decl_index(n, i) == i.

--*/
#pragma once

#include "ast/arena/arena_table.h"
#include "util/scoped_ptr_vector.h"
#include "util/util.h"
#include "util/vector.h"
#include <cstdint>
#include <initializer_list>
#include <iosfwd>
#include <stdexcept>

namespace arena {

class rewrite_arena_proof_extractor;

class rewrite_arena_bridge;

class rewrite_arena {
    friend class rewrite_arena_bridge;
    friend class rewrite_arena_proof_extractor;
    friend class rewrite_builder;
    friend class arena_rewriter;
    friend class lookahead_rewriter;
    friend class query_lookahead;
    struct imp;
    scoped_ptr<imp> m_imp;
    // Bridges drop their references to removed nodes as soon as a rollback removes them.
    void attach(rewrite_arena_bridge* bridge);
    void detach(rewrite_arena_bridge* bridge);
    // Thrown by node construction once num_nodes() reaches the limit (SIZE_MAX: none).
    struct node_limit {};
    size_t exchange_node_limit(size_t limit);
    // Allocation limit in bytes (SIZE_MAX: none), sampled every 1024 node allocations;
    // exceeding it throws rewriter_exception(Z3_MAX_MEMORY_MSG) (ARENA2_PLAN.md N8.2).
    void set_memory_limit(size_t bytes);

public:
    using node_id = arena::node_id;

    struct proof_record {
        static constexpr unsigned no_premise = ~0u;
        enum class kind { definition, replacement, congruence };
        kind tag;
        node_id node, target;
        expr* before;
        expr* after;
        symbol rule;
        unsigned previous = no_premise;
        unsigned target_version = no_premise;
        unsigned child_begin = 0;
        unsigned child_count = 0;
        unsigned assertion = no_premise;
    };

    class checkpoint {
        friend class rewrite_arena;
        friend struct imp;
        void const* m_owner = nullptr;
        unsigned m_position = 0;
        uint64_t m_serial = 0;
        uint64_t m_scope = 0;
    };

    struct statistics {
        uint64_t allocations = 0, shared_hits = 0, replacements = 0, class_updates = 0;
        uint64_t representative_hops = 0, import_visits = 0, export_visits = 0, materializations = 0;
        uint64_t query_visits = 0, lookup_allocations = 0;
        uint64_t ancestor_visits = 0, child_version_entries = 0, snapshots = 0;
        // Counted by the builder and rewriter, as in arena1.
        uint64_t comparison_pairs = 0, comparison_descents = 0, equality_pairs = 0, comparison_walks = 0, normalization_visits = 0;
        uint64_t ast_cache_hits = 0, normalization_cache_hits = 0, normalization_fast_hits = 0, ast_child_visits = 0;
        uint64_t normalization_request_entries = 0, normalization_revisits = 0, normalization_revisit_cycles = 0;
        uint64_t normalization_guard_cuts = 0, normalization_frames = 0;
        // Plugin reduction outcomes (arena_rewriter::reduce_core): calls that changed nothing and
        // were rolled back, calls whose result is final, and calls whose result is renormalized.
        uint64_t reduce_failed = 0, reduce_done = 0, reduce_rewrite = 0, cross_theory_hits = 0;
        uint64_t peak_nodes = 0, peak_query_nodes = 0, peak_undo_bytes = 0, peak_history_bytes = 0;
    };

    struct use { node_id parent; unsigned index; };

    struct rewrite_record {
        node_id result;
        unsigned proof = proof_record::no_premise;
    };

    class use_iterator {
        friend class rewrite_arena;
        rewrite_arena const* m_arena;
        unsigned m_start;   // class representative
        unsigned m_member;  // class member whose cells are being visited
        unsigned m_cell;
        use_iterator(rewrite_arena const* a, unsigned start, unsigned member, unsigned cell):
            m_arena(a), m_start(start), m_member(member), m_cell(cell) {}
    public:
        use operator*() const;
        use_iterator& operator++();
        bool operator!=(use_iterator const& other) const { return m_cell != other.m_cell; }
    };
    struct use_range {
        use_iterator first, last;
        use_iterator begin() const { return first; }
        use_iterator end() const { return last; }
    };

    explicit rewrite_arena(ast_manager& m);
    ~rewrite_arena();
    rewrite_arena(rewrite_arena const&) = delete;
    rewrite_arena& operator=(rewrite_arena const&) = delete;

    ast_manager& manager() const;
    arena_table const& table() const;

    void push();
    void pop(unsigned num_scopes = 1);
    unsigned num_scopes() const;

    checkpoint mark() const;
    // False once forget_undo, a rollback before it or a scope change invalidated the checkpoint.
    bool is_valid(checkpoint const& mark) const;
    void rollback(checkpoint const& mark);
    void forget_undo();
    // Outside scopes only: while suspended, updates are not journaled (they cannot be rolled
    // back); resuming starts a fresh history, as forget_undo does. For permanent bulk imports.
    void suspend_undo(bool suspend);

    // Inserts e and its uninserted subterms; returns e's node.
    node_id import_expr(expr* e);
    // The stored expression of a node, without following replacements.
    expr* get_expr(node_id id) const;
    // The current term of find(id): unchanged nodes return their stored expression.
    expr_ref export_term(node_id id) const;
    // The node's own current version, without following recorded rewrites: a congruence
    // result can be an existing node that was already rewritten.
    expr_ref export_version(node_id id) const;

    node_id mk_app(func_decl* decl, unsigned num_args, node_id const* args);
    node_id mk_app(func_decl* decl, std::initializer_list<node_id> args) {
        return mk_app(decl, static_cast<unsigned>(args.size()), args.begin());
    }
    node_id mk_app(func_decl* decl, vector<node_id> const& args) {
        return mk_app(decl, args.size(), args.data());
    }
    node_id mk_var(unsigned index, sort* s);
    node_id mk_quantifier(quantifier* q, node_id body);
    node_id mk_quantifier(quantifier* q, unsigned num_args, node_id const* args);
    node_id rebuild_quantifier(node_id source, unsigned num_args, node_id const* args,
                               unsigned num_patterns, unsigned num_decls = ~0u,
                               unsigned const* declarations = nullptr);
    unsigned num_decls(node_id id) const;
    unsigned decl_index(node_id id, unsigned index) const;
    unsigned num_patterns(node_id id) const;
    bool same_binder(node_id x, node_id y) const;

    // Lookup over the supplied arguments; a miss returns null. May build and free a
    // probe expression (counted in lookup_allocations).
    node_id find_app(func_decl* decl, unsigned num_args, node_id const* args) const;
    node_id find_app(func_decl* decl, std::initializer_list<node_id> args) const {
        return find_app(decl, static_cast<unsigned>(args.size()), args.begin());
    }
    node_id find_app(func_decl* decl, vector<node_id> const& args) const {
        return find_app(decl, args.size(), args.data());
    }
    node_id find_var(unsigned index, sort* s) const;
    node_id find_quantifier(quantifier* q, node_id body) const;
    // Hash-consing makes every construction shared.
    node_id mk_shared_app(func_decl* decl, unsigned num_args, node_id const* args) { return mk_app(decl, num_args, args); }
    node_id mk_shared_app(func_decl* decl, std::initializer_list<node_id> args) { return mk_app(decl, args); }
    node_id mk_shared_app(func_decl* decl, vector<node_id> const& args) { return mk_app(decl, args); }
    node_id mk_shared_var(unsigned index, sort* s) { return mk_var(index, s); }
    node_id mk_shared_quantifier(quantifier* q, node_id body) { return mk_quantifier(q, body); }
    node_id mk_current_app(func_decl* decl, unsigned num_args, node_id const* args) { return mk_app(decl, num_args, args); }
    node_id mk_current_var(unsigned index, sort* s) { return mk_var(index, s); }

    bool contains(node_id id) const;
    node_id find(node_id id) const;
    // The node carrying id's root slots and query count: replace() links are followed,
    // record_rewrite() links are not (the recorded node keeps its query state).
    node_id query_anchor(node_id id) const;
    bool is_replaced(node_id id) const;
    // A normal form whose cone reads the expression's own children: no class has ever been
    // moved by replace(), so argument views are the children, and the node's processed
    // children are normal forms themselves. Two distinct such nodes are structurally different.
    bool is_settled(node_id id) const;
    ast_kind get_kind(node_id id) const;
    sort* get_sort(node_id id) const;
    func_decl* get_decl(node_id id) const;
    func_decl* app_decl(node_id id) const;
    unsigned get_var_index(node_id id) const;
    quantifier* get_quantifier_template(node_id id) const;
    unsigned num_args(node_id id) const;
    // Height of the representative's stored term; leaves have depth 0.
    unsigned depth(node_id id) const;
    bool is_ground(node_id id) const;
    bool has_binders(node_id id) const;
    // False while no bound-variable node was ever allocated: every node is then closed.
    bool has_vars() const;
    // The replacement-class representative of the representative's raw argument.
    node_id arg(node_id id, unsigned index) const;
    vector<node_id> parents(node_id id) const;
    bool has_ge_parents(node_id id, unsigned k) const;
    bool has_eq1_parent(node_id id) const { return has_ge_parents(id, 1) && !has_ge_parents(id, 2); }
    bool has_ge2_parent(node_id id) const { return has_ge_parents(id, 2); }
    use_range uses(node_id id) const;

    unsigned add_root(node_id id);
    void remove_root(unsigned slot);
    unsigned num_root_slots() const;
    node_id root(unsigned slot) const;
    node_id root_origin(unsigned slot) const;
    unsigned query_uses(node_id id) const;
    bool is_root(node_id id) const;
    vector<node_id> const& query_nodes() const;
    void query_changes(checkpoint const& since, vector<node_id>& changes) const;
    void query_transitions(checkpoint const& since, vector<node_id>& born, vector<node_id>& died) const;

    void replace(node_id from, node_id to, symbol const& rule = symbol::null);
    void replace_asserted(node_id from, node_id to, unsigned assertion);
    void eliminate(node_id from, node_id to);

    bool is_processed(node_id id) const;
    bool find_rewrite(node_id id, rewrite_record& r) const;
    bool record_rewrite(node_id id, rewrite_record const& r);

    size_t num_nodes() const;
    bool reaches(node_id from, node_id to) const;
    size_t num_undo_records() const;
    unsigned num_proof_records() const;
    size_t num_undo_bytes() const;
    size_t num_history_bytes() const;
    void set_statistics(statistics* stats);
    void count(uint64_t statistics::* field) const;
    // arena1 hash-cons signature lookups; arena uses the manager's table, so both are 0.
    uint64_t signature_finds() const { return 0; }
    uint64_t signature_probes() const { return 0; }
    proof_record get_proof_record(unsigned index) const;
    proof_record proof_metadata(unsigned index) const;
    func_decl* proof_decl(unsigned record) const;
    unsigned proof_child(unsigned record, unsigned index) const;
    unsigned proof_version(node_id id) const;
    unsigned proof_origin(node_id id) const;
    proof_ref extract_proof(node_id id) const;
    svector<symbol> explain(node_id id) const;
    bool check_invariant() const;
    bool check_query_state() const;
    void enable_admission_log();
    void write_admission_log(std::ostream& out) const;
};

// Import/export adapter with arena1's rewrite_arena_bridge interface. Expressions are
// their own nodes; the bridge remembers which terms were imported through it, in post
// order, because the rewriter caches only those originals. It pins them, so their ids
// are not recycled while listed; rollback discards a suffix of the list.
class rewrite_arena_bridge {
    rewrite_arena& m_arena;
    mutable expr_ref_vector m_originals;
    mutable unsigned_vector m_position;   // expr id -> index in m_originals, UINT_MAX if none
    unsigned position(unsigned id) const { return id < m_position.size() ? m_position[id] : UINT_MAX; }
    void discard_removed() const;
public:
    friend class rewrite_arena;
    explicit rewrite_arena_bridge(rewrite_arena& a): m_arena(a), m_originals(a.manager()) { a.attach(this); }
    ~rewrite_arena_bridge() { m_arena.detach(this); }
    rewrite_arena_bridge(rewrite_arena_bridge const&) = delete;
    rewrite_arena_bridge& operator=(rewrite_arena_bridge const&) = delete;
    // Returns the representative of e's node.
    // trusted: e is known to be owned by the manager (e.g. a goal formula), which skips the
    // manager's AST-table membership check (a2t17: tens of thousands of roots per goal).
    rewrite_arena::node_id import_expr(expr* e, bool trusted = false);
    // Returns e's own node, even if it was already replaced.
    rewrite_arena::node_id import_original(expr* e, bool trusted = false);
    expr_ref export_expr(rewrite_arena::node_id id) { return m_arena.export_term(id); }
    expr_ref export_version(rewrite_arena::node_id id) { return m_arena.export_version(id); }
    unsigned num_imported() const { discard_removed(); return m_originals.size(); }
    rewrite_arena::node_id imported_node(unsigned i) const { return {m_originals.get(i)->get_id()}; }
    expr* original(unsigned i) const { return m_originals.get(i); }
    expr* original(rewrite_arena::node_id id) const {
        unsigned i = position(id.index);
        return i < m_originals.size() && m_arena.contains(id) ? m_originals.get(i) : nullptr;
    }
};

}
