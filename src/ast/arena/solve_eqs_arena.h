/*++
Copyright (c) 2026 Microsoft Corporation

Abstract:

    Arena-only normalization and propagation of asserted equations.

--*/
#pragma once

#include "ast/arena/assertion_bridge.h"
#include "ast/arena/arena_rewriter.h"
#include "ast/arena/rewrite_builder.h"

namespace arena {

class solve_eqs_arena {
    rewrite_arena m_arena;
    rewrite_builder b;
    assertion_bridge m_assertions;
    arena_rewriter m_rewriter;
    params_ref m_params;
    unsigned m_steps = 0;
    bool ground(node_id n) const;
    bool occurs(node_id variable, node_id term) const;
    bool candidate(node_id n, node_id& variable, node_id& term);
    void normalize();
    void step();
public:
    explicit solve_eqs_arena(ast_manager& m, params_ref const& p = params_ref());
    void push() { m_assertions.push(); }
    void pop(unsigned n = 1) { m_assertions.pop(n); }
    void assert_expr(expr* e, proof* p = nullptr, expr_dependency* d = nullptr) {
        m_assertions.assert_expr(e, p, d);
    }
    void reduce();
    dependent_expr const& read(unsigned i) { return m_assertions.read(i); }
    unsigned num_assertions() const { return m_assertions.size(); }
    assertion_bridge const& assertions() const { return m_assertions; }
    rewrite_arena const& arena() const { return m_arena; }
};

}
