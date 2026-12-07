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
    };

    class checkpoint {
        friend class rewrite_arena;
        friend struct imp;
        void const* m_owner = nullptr;
        unsigned m_position = 0;
        uint64_t m_serial = 0;
        uint64_t m_scope = 0;
    };

    struct rewrite_context {
        uint64_t identity = 0;
        uint64_t rule_epoch = 0;
        unsigned coverage = 0;
        bool operator==(rewrite_context const&) const = default;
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
    node_id mk_app(func_decl* decl, vector<node_id> const& args) {
        return mk_app(decl, args.size(), args.data());
    }
    node_id mk_var(unsigned index, sort* s);
    // The template pins binder metadata and annotations; the sole argument is the body.
    node_id mk_quantifier(quantifier* q, node_id body);

    // Exact construction signatures with child IDs as supplied, without following roots.
    // Misses return null; matches return the original handle, even after rewriting.
    node_id find_app(func_decl* decl, unsigned num_args, node_id const* args) const;
    node_id find_app(func_decl* decl, vector<node_id> const& args) const {
        return find_app(decl, args.size(), args.data());
    }
    node_id find_var(unsigned index, sort* s) const;
    node_id find_quantifier(quantifier* q, node_id body) const;
    node_id mk_shared_app(func_decl* decl, unsigned num_args, node_id const* args);
    node_id mk_shared_app(func_decl* decl, vector<node_id> const& args) {
        return mk_shared_app(decl, args.size(), args.data());
    }
    node_id mk_shared_var(unsigned index, sort* s);
    node_id mk_shared_quantifier(quantifier* q, node_id body);
    bool contains(node_id id) const;
    node_id find(node_id id) const;
    bool is_replaced(node_id id) const;
    ast_kind get_kind(node_id id) const;
    sort* get_sort(node_id id) const;
    func_decl* get_decl(node_id id) const;
    unsigned get_var_index(node_id id) const;
    quantifier* get_quantifier_template(node_id id) const;
    unsigned num_args(node_id id) const;
    node_id arg(node_id id, unsigned index) const;
    // One entry per argument occurrence, including repeated uses by a parent.
    vector<node_id> parents(node_id id) const;

    // Replacements must be valid throughout the arena's rewriting context.
    // Rule labels are recorded now; tagged rewrite proofs are constructed during extraction.
    void replace(node_id from, node_id to, symbol const& rule = symbol::null);
    void mark_complete(node_id id, rewrite_context const& context);
    bool is_complete(node_id id, rewrite_context const& context) const;
    uint64_t revision(node_id id) const;

    size_t num_nodes() const;
    size_t num_undo_records() const;
    unsigned num_proof_records() const;
    // Snapshot expressions are borrowed and remain pinned until their records are rolled back.
    proof_record get_proof_record(unsigned index) const;
    // Prove the node's term at creation equals its current representative's term.
    // Requires a proof-enabled manager.
    proof_ref extract_proof(node_id id) const;
    // Distinct non-null rule labels reachable in this node's equality explanation.
    svector<symbol> explain(node_id id) const;
    bool check_invariant() const;

private:
    unsigned proof_version(node_id id) const;
    unsigned proof_origin(node_id id) const;
    unsigned proof_child(unsigned record, unsigned index) const;
};

}
