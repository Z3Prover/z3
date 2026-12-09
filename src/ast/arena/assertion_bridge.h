/*++
Copyright (c) 2026 Microsoft Corporation

Abstract:

    Scoped, versioned assertions shared by arena reducers and simplifiers.

--*/
#pragma once

#include "ast/arena/rewrite_arena_bridge.h"
#include "ast/arena/rewrite_arena_proof.h"
#include "ast/simplifiers/dependent_expr.h"
#include "util/scoped_ptr_vector.h"

namespace arena {

class assertion_bridge : public assertion_proof_provider {
public:
    static constexpr unsigned none = ~0u;
    struct version {
        rewrite_arena::node_id node;
        unsigned recipe, root, previous = none, projection = none;
        bool retained = false, active = true, available = true;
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
    struct scope { unsigned undo, log; };
    svector<scope> m_scopes;
    unsigned append(unsigned slot, version* v);
    void undo(unsigned limit, unsigned log);
    unsigned_vector premises(unsigned id) const;
public:
    struct checkpoint { unsigned undo, log; rewrite_arena::checkpoint arena; };
    assertion_bridge(ast_manager& m, rewrite_arena& a): m(m), a(a), m_bridge(a) {}
    void push();
    void pop(unsigned n = 1);
    checkpoint mark() const { return {m_undo.size(), m_log.size(), a.mark()}; }
    void rollback(checkpoint const& c) { undo(c.undo, c.log); a.rollback(c.arena); }
    unsigned assert_expr(expr* e, proof* p, expr_dependency* d);
    unsigned size() const { return m_current.size(); }
    unsigned current(unsigned i) const;
    unsigned log_size() const { return m_log.size(); }
    version const& at(unsigned id) const;
    void refresh();
    void refresh(unsigned i);
    void flatten();
    unsigned retain(unsigned i);
    dependent_expr const& read(unsigned i) { return read_version(current(i)); }
    dependent_expr const& read_version(unsigned id);
    proof_ref assertion_proof(unsigned id, expr* before, expr* after) override;
};

}
