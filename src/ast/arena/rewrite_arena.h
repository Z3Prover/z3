/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    rewrite_arena.h

Abstract:

    Undoable, arity-specialized storage for transient rewrite terms.

--*/
#pragma once

#include "ast/ast.h"
#include "util/util.h"
#include "util/vector.h"
#include <cstdint>
#include <initializer_list>
#include <iosfwd>

namespace arena {

class rewrite_arena_bridge;
class rewrite_arena_proof_extractor;
class rewrite_builder;
class arena_rewriter;

class rewrite_arena {
    friend class rewrite_arena_bridge;
    friend class rewrite_arena_proof_extractor;
    friend class rewrite_builder;
    friend class arena_rewriter;
    friend class lookahead_rewriter;
    friend class query_lookahead;
    struct node_limit {};
    size_t exchange_node_limit(size_t limit);
    struct imp;
    scoped_ptr<imp> m_imp;
    ast_manager& manager() const;
    void attach(rewrite_arena_bridge* bridge);
    void detach(rewrite_arena_bridge* bridge);
    static bool same_binder(quantifier* x, quantifier* y);

public:
    enum class node_kind : unsigned { var, quantifier, nullary, unary, binary, ternary, variadic, invalid };

    // Handles are arena-local; discard handles to rolled-back nodes before indices are reused.
    struct node_id {
        static constexpr unsigned null_index = UINT32_MAX;
        static constexpr unsigned kind_shift = 29;
        uint32_t index = null_index;
        node_kind kind() const { return static_cast<node_kind>(index >> kind_shift); }
        bool operator==(node_id const&) const = default;
    };
    static_assert(sizeof(node_id) == sizeof(uint32_t));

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
        uint64_t allocations = 0, shared_hits = 0, replacements = 0, edge_patches = 0;
        uint64_t representative_hops = 0, comparison_pairs = 0;
        uint64_t import_visits = 0, export_visits = 0, materializations = 0;
        uint64_t query_visits = 0, signature_visits = 0;
        uint64_t ancestor_visits = 0, child_version_entries = 0, snapshots = 0;
        uint64_t normalization_visits = 0;
        uint64_t peak_nodes = 0, peak_query_nodes = 0, peak_undo_bytes = 0, peak_history_bytes = 0;
    };

    struct use { node_id parent; unsigned index; };
    class use_iterator {
        friend class rewrite_arena;
        rewrite_arena const* m_arena;
        use m_use;
        use_iterator(rewrite_arena const* a, use u): m_arena(a), m_use(u) {}
    public:
        use operator*() const { return m_use; }
        use_iterator& operator++();
        bool operator!=(use_iterator const& other) const {
            return m_use.parent != other.m_use.parent || m_use.index != other.m_use.index;
        }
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

    void push();
    void pop(unsigned num_scopes = 1);
    unsigned num_scopes() const;

    checkpoint mark() const;
    // Undo a suffix in the checkpoint's scope; crossing a push is disallowed.
    void rollback(checkpoint const& mark);

    node_id mk_app(func_decl* decl, unsigned num_args, node_id const* args);
    node_id mk_app(func_decl* decl, std::initializer_list<node_id> args) {
        return mk_app(decl, static_cast<unsigned>(args.size()), args.begin());
    }
    node_id mk_app(func_decl* decl, vector<node_id> const& args) {
        return mk_app(decl, args.size(), args.data());
    }
    node_id mk_var(unsigned index, sort* s);
    // Arguments are the body, patterns, then no-patterns; metadata stays arena-local.
    node_id mk_quantifier(quantifier* q, node_id body);
    node_id mk_quantifier(quantifier* q, unsigned num_args, node_id const* args);
    // Optional declaration indices select retained declarations in source order.
    node_id rebuild_quantifier(node_id source, unsigned num_args, node_id const* args,
                               unsigned num_patterns, unsigned num_decls = ~0u,
                               unsigned const* declarations = nullptr);
    unsigned num_decls(node_id id) const;
    unsigned decl_index(node_id id, unsigned index) const;
    unsigned num_patterns(node_id id) const;
    bool same_binder(node_id x, node_id y) const;

    // Exact construction signatures with child IDs as supplied, without following roots.
    // Misses return null; matches return the original handle, even after rewriting.
    node_id find_app(func_decl* decl, unsigned num_args, node_id const* args) const;
    node_id find_app(func_decl* decl, std::initializer_list<node_id> args) const {
        return find_app(decl, static_cast<unsigned>(args.size()), args.begin());
    }
    node_id find_app(func_decl* decl, vector<node_id> const& args) const {
        return find_app(decl, args.size(), args.data());
    }
    node_id find_var(unsigned index, sort* s) const;
    node_id find_quantifier(quantifier* q, node_id body) const;
    node_id mk_shared_app(func_decl* decl, unsigned num_args, node_id const* args);
    node_id mk_shared_app(func_decl* decl, std::initializer_list<node_id> args) {
        return mk_shared_app(decl, static_cast<unsigned>(args.size()), args.begin());
    }
    node_id mk_shared_app(func_decl* decl, vector<node_id> const& args) {
        return mk_shared_app(decl, args.size(), args.data());
    }
    node_id mk_shared_var(unsigned index, sort* s);
    node_id mk_shared_quantifier(quantifier* q, node_id body);
    bool contains(node_id id) const;
    node_id find(node_id id) const;
    // Current structure, cached with lazy versions; collisions require comparison.
    uint64_t structural_hash(node_id id) const;
    bool is_replaced(node_id id) const;
    ast_kind get_kind(node_id id) const;
    sort* get_sort(node_id id) const;
    func_decl* get_decl(node_id id) const;
    unsigned get_var_index(node_id id) const;
    // Original immutable template; current declarations/annotations live in the arena.
    quantifier* get_quantifier_template(node_id id) const;
    unsigned num_args(node_id id) const;
    node_id arg(node_id id, unsigned index) const;
    // One entry per argument occurrence, including repeated uses by a parent.
    vector<node_id> parents(node_id id) const;
    // Occurrence iteration does not allocate; any mutation invalidates iterators.
    use_range uses(node_id id) const;

    // Root slots retain their original handle; root() resolves replacements.
    unsigned add_root(node_id id);
    void remove_root(unsigned slot);
    unsigned num_root_slots() const;
    node_id root(unsigned slot) const;
    node_id root_origin(unsigned slot) const;
    // Counts root slots plus edges from reachable parents, excluding dormant rows.
    unsigned query_uses(node_id id) const;
    // Borrowed until the next mutation.
    vector<node_id> const& query_nodes() const;
    // Raw handles whose live use counts changed since the checkpoint; may repeat.
    void query_changes(checkpoint const& since, vector<node_id>& changes) const;

    // Replacements must be valid throughout the arena's rewriting context.
    // Rule labels are recorded now; tagged rewrite proofs are constructed during extraction.
    void replace(node_id from, node_id to, symbol const& rule = symbol::null);
    void replace_asserted(node_id from, node_id to, unsigned assertion);
    // Equisatisfiable elimination in a private, proof-disabled arena.
    // The caller must supply model reconstruction; this is not an equality rule.
    void eliminate(node_id from, node_id to);

    size_t num_nodes() const;
    size_t num_undo_records() const;
    unsigned num_proof_records() const;
    size_t num_undo_bytes() const;
    size_t num_history_bytes() const;
    // Optional non-owning counters, cumulative across rollback.
    void set_statistics(statistics* stats);
    // Materializes snapshots on demand in either proof mode.
    // Expressions are borrowed and remain pinned until their records are rolled back.
    proof_record get_proof_record(unsigned index) const;
    // Immutable version handles; retrieving metadata never materializes ASTs.
    proof_record proof_metadata(unsigned index) const;
    // Inspect an immutable term version without following current replacements.
    func_decl* proof_decl(unsigned record) const;
    unsigned proof_child(unsigned record, unsigned index) const;
    unsigned proof_version(node_id id) const;
    unsigned proof_origin(node_id id) const;
    // Prove the node's term at creation equals its current representative's term.
    // Requires a proof-enabled manager.
    proof_ref extract_proof(node_id id) const;
    // Distinct non-null rule labels reachable in this node's equality explanation.
    svector<symbol> explain(node_id id) const;
    bool check_invariant() const;
    // Independently recount roots and check clean versions without materialization.
    bool check_query_state() const;
    // Enable before construction. The strict external checker admits only its
    // documented finite Bool/BV subset, never unchecked native proof leaves.
    void enable_admission_log();
    void write_admission_log(std::ostream& out) const;

private:
    void remember_import(node_id id, expr* original);
    void replace_core(node_id from, node_id to, symbol const& rule, unsigned assertion);
    void count(uint64_t statistics::* field) const;
    expr_ref export_term(node_id id) const;
};

}
