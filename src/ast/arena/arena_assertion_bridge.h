/*++
Copyright (c) 2026 Microsoft Corporation

Abstract:

    Scoped, versioned assertions shared by arena reducers and simplifiers.

--*/
#pragma once

#include "ast/arena/rewrite_arena.h"
#include "ast/arena/arena_proof.h"
#include "ast/simplifiers/dependent_expr.h"
#include "util/scoped_ptr_vector.h"

namespace arena {

class assertion_bridge : public assertion_proof_provider {
public:
    static constexpr unsigned none = ~0u;
    struct version {
        rewrite_arena::node_id node;
        unsigned recipe, root, previous = none, projection = none;
        // A projection of (not (or ...)): the negated disjunct, by not-or elimination.
        bool negated = false;
        bool retained = false, active = true;
        scoped_ptr<dependent_expr> seed, cached;
        version(rewrite_arena::node_id n, unsigned p, unsigned r): node(n), recipe(p), root(r) {}
    };
private:
    ast_manager& m;
    rewrite_arena& a;
    rewrite_arena_bridge m_bridge;
    scoped_ptr_vector<version> m_log;
    unsigned_vector m_current;
    struct update { unsigned slot, previous; };
    svector<update> m_undo;
    unsigned_vector m_scopes;
    // Seeds with a proof or a dependency; without them (and proofs off) a version's
    // justification is empty, so reads skip computing its premises.
    unsigned m_justified_seeds = 0;
    mutable unsigned m_premise_queries = 0;
    unsigned append(unsigned slot, version* v);
    void undo(unsigned limit);
    unsigned_vector premises(unsigned id) const;
public:
    struct checkpoint { unsigned undo; rewrite_arena::checkpoint arena; };
    assertion_bridge(ast_manager& m, rewrite_arena& a): m(m), a(a), m_bridge(a) {}
    void push();
    void pop(unsigned n = 1);
    checkpoint mark() const { return {m_undo.size(), a.mark()}; }
    void rollback(checkpoint const& c) { undo(c.undo); a.rollback(c.arena); }
    unsigned assert_expr(expr* e, proof* p, expr_dependency* d);
    unsigned assert_node(rewrite_arena::node_id node, proof* p, expr_dependency* d);
    unsigned size() const { return m_current.size(); }
    unsigned current(unsigned i) const;
    unsigned log_size() const { return m_log.size(); }
    unsigned num_premise_queries() const { return m_premise_queries; }
    version const& at(unsigned id) const;
    void refresh();
    void refresh(unsigned i);
    // Splits conjunctions and negated disjunctions into their conjuncts; returns true if it
    // built new (not a) nodes, which are not yet normalized.
    bool flatten();
    unsigned retain(unsigned i);
    dependent_expr const& read(unsigned i) { return read_version(current(i)); }
    dependent_expr const& read_version(unsigned id);
    proof_ref assertion_proof(unsigned id, expr* before, expr* after) override;
    // Justifies the arena rewrite between two proof versions: its equality proof when
    // proofs are enabled, and the dependencies of the assertions the rewrite uses.
    // Returns false when a used assertion was refreshed to false and cannot justify its step.
    bool rewrite_justification(unsigned from, unsigned to, proof_ref& pr, expr_dependency_ref& dep);
};

}
