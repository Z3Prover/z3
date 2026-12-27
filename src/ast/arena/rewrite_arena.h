/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    rewrite_arena.h

Abstract:

    Undoable, arity-specialized storage for transient rewrite terms.

--*/
#pragma once

#include "ast/arena/arena_table.h"
#include "util/util.h"
#include "util/vector.h"
#include <cstdint>
#include <initializer_list>
#include <iosfwd>
#include <stdexcept>

namespace arena {

class rewrite_arena_bridge;
class rewrite_arena_proof_extractor;
class rewrite_builder;
class arena_rewriter;

// Per-row rewrite state. root is null while a node is unprocessed. Normalization sets
// it to the node itself or to its result; replace() sets it to the replacement. A node
// is a representative unless root names another node. replace() redirects every edge
// into the replaced node; record_rewrite does not, so a parent keeps its original child
// until it is itself rewritten (by congruence) or the records are rolled back.
struct rewrite_row_ext {
    node_id root;
    unsigned proof_index = ~0u;
    unsigned query_count = 0;
    unsigned query_index = ~0u;
    // Caller-owned proof of the step to root recorded by record_rewrite.
    unsigned rewrite_proof = ~0u;
    // Root slots resolving to this representative; replace() moves them to the target.
    unsigned root_slots = 0;
    bool dirty = false;
    // root was set by record_rewrite: edges, query counts and root slots stay on this row.
    bool recorded = false;
};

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

public:
    using node_kind = arena::node_kind;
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
        uint64_t allocations = 0, shared_hits = 0, replacements = 0, edge_patches = 0;
        uint64_t representative_hops = 0, comparison_pairs = 0, comparison_walks = 0;
        uint64_t import_visits = 0, export_visits = 0, materializations = 0;
        uint64_t query_visits = 0, signature_visits = 0;
        uint64_t ancestor_visits = 0, child_version_entries = 0, snapshots = 0;
        uint64_t normalization_visits = 0;
        uint64_t ast_cache_hits = 0, normalization_cache_hits = 0, normalization_fast_hits = 0, ast_child_visits = 0;
        uint64_t normalization_request_entries = 0, normalization_revisits = 0, normalization_revisit_cycles = 0;
        uint64_t normalization_guard_cuts = 0;
        uint64_t normalization_frames = 0;
        uint64_t peak_nodes = 0, peak_query_nodes = 0, peak_undo_bytes = 0, peak_history_bytes = 0;
    };

    struct use { node_id parent; unsigned index; };

    // A completed rewrite of a node: its root and the caller-owned proof index of that
    // step. The proof index must outlive the record; rollback removes the record.
    struct rewrite_record {
        node_id result;
        unsigned proof = proof_record::no_premise;
    };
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
    // Drops the undo journal, making the current state permanent: no earlier checkpoint
    // can be rolled back to. Requires no open scope.
    void forget_undo();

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
    // Like mk_shared_*, but reuse a signature match only while it is unreplaced and its
    // current children are exactly the requested arguments; otherwise build a new row
    // and make it the signature's representative.
    node_id mk_current_app(func_decl* decl, unsigned num_args, node_id const* args);
    node_id mk_current_var(unsigned index, sort* s);
    bool contains(node_id id) const;
    // Inline: these are called for every node visit by the rewriters.
    node_id find(node_id id) const {
        if (!m_table->contains(id)) throw std::invalid_argument("invalid rewrite arena node");
        for (;;) {
            node_id next = m_table->extension(id.index).root;
            if (!next.valid() || next == id) return id;
            if (m_stats) ++m_stats->representative_hops;
            id = next;
        }
    }
    bool is_replaced(node_id id) const;
    // find validates the handle; representatives are always valid rows, so the
    // accessors below read them without checking again.
    ast_kind get_kind(node_id id) const {
        switch (find(id).kind()) {
        case node_kind::var: return AST_VAR;
        case node_kind::quantifier: return AST_QUANTIFIER;
        default: return AST_APP;
        }
    }
    sort* get_sort(node_id id) const { return m_table->sort_of(find(id).index); }
    func_decl* get_decl(node_id id) const { return m_table->declaration(find(id).index); }
    // The representative's declaration, or null if it is not an application.
    func_decl* app_decl(node_id id) const { return m_table->app_decl(find(id).index); }
    unsigned get_var_index(node_id id) const;
    // Original immutable template; current declarations/annotations live in the arena.
    quantifier* get_quantifier_template(node_id id) const;
    unsigned num_args(node_id id) const { return m_table->arity(find(id).index); }
    // Height of the representative's row when it was created; redirection does not update it.
    unsigned depth(node_id id) const { return m_table->depth(find(id).index); }
    node_id arg(node_id id, unsigned index) const {
        id = find(id);
        if (index >= m_table->arity(id.index)) throw std::out_of_range("rewrite arena argument index");
        return m_table->slot({id.index, index}).child;
    }
    // Current parents: one entry per argument occurrence of the representative of id,
    // excluding replaced parents. Replacement redirects edges to the new representative.
    vector<node_id> parents(node_id id) const;
    // Whether id has at least k parent occurrences (as counted by parents()); visits at most k
    // occurrences, so testing a fanout bound does not list a shared node's whole fanout.
    bool has_ge_parents(node_id id, unsigned k) const;
    bool has_eq1_parent(node_id id) const { return has_ge_parents(id, 1) && !has_ge_parents(id, 2); }
    bool has_ge2_parent(node_id id) const { return has_ge_parents(id, 2); }
    // Occurrence iteration does not allocate; any mutation invalidates iterators.
    use_range uses(node_id id) const;

    // Root slots retain their original handle; root() resolves replacements.
    unsigned add_root(node_id id);
    void remove_root(unsigned slot);
    unsigned num_root_slots() const;
    node_id root(unsigned slot) const;
    node_id root_origin(unsigned slot) const;
    // Counts root slots plus edges from reachable parents, excluding dormant rows, of find(id).
    // Counts move with replace() only; record_rewrite leaves them on the recorded row, so for a
    // recorded node this reports its result's count.
    unsigned query_uses(node_id id) const;
    // Whether a root slot resolves to find(id) through replacements; like query_uses it
    // reads the representative's state, not the record_rewrite source's. Constant time.
    bool is_root(node_id id) const;
    // Borrowed until the next mutation.
    vector<node_id> const& query_nodes() const;
    // Raw handles whose live use counts changed since the checkpoint; may repeat.
    void query_changes(checkpoint const& since, vector<node_id>& changes) const;
    // Rows whose live use count went from zero to positive (born) or positive to zero (died)
    // since the checkpoint, each once, in journal order. Linear in the journal suffix.
    void query_transitions(checkpoint const& since, vector<node_id>& born, vector<node_id>& died) const;

    // Replacements must be valid throughout the arena's rewriting context.
    // Rule labels are recorded now; tagged rewrite proofs are constructed during extraction.
    void replace(node_id from, node_id to, symbol const& rule = symbol::null);
    void replace_asserted(node_id from, node_id to, unsigned assertion);
    // Equisatisfiable elimination in a private, proof-disabled arena.
    // The caller must supply model reconstruction; this is not an equality rule.
    void eliminate(node_id from, node_id to);

    // A node is processed once its root is set, by record_rewrite or replace().
    bool is_processed(node_id id) const;
    // The node's root and recorded proof; false if it is unprocessed.
    bool find_rewrite(node_id id, rewrite_record& r) const;
    // Marks an unprocessed node as processed. A result other than the node itself
    // becomes its root, so find() follows it, but edges are not redirected: parents
    // keep the original node as their argument and must be rewritten by congruence.
    // Returns false, changing nothing, if the node is already processed or the result is
    // replaced. Rewrites are well formed: the result must not contain the node, which is
    // checked only in debug builds.
    bool record_rewrite(node_id id, rewrite_record const& r);

    size_t num_nodes() const;
    // Signature-index lookups and the slots they inspected; their ratio exposes clustering.
    uint64_t signature_finds() const { return m_table->signature_finds(); }
    uint64_t signature_probes() const { return m_table->signature_probes(); }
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
    // Typed view of m_imp's row table and its statistics, for the inline accessors.
    arena_table<rewrite_row_ext>* m_table = nullptr;
    statistics* m_stats = nullptr;
    // args are the arguments supplied when id was constructed.
    void remember_import(node_id id, expr* original, node_id const* args);
    void replace_core(node_id from, node_id to, symbol const& rule, unsigned assertion);
    void count(uint64_t statistics::* field) const;
    expr_ref export_term(node_id id) const;
};

}
