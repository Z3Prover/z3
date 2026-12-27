/*++
Copyright (c) 2026 Microsoft Corporation
--*/
#pragma once

#include "ast/arena2/arena2_context_solver.h"
#include "ast/simplifiers/dependent_expr_state.h"

class solve_context_eqs_arena2 : public dependent_expr_simplifier {
    params_ref m_params;
    arena2::context_solver::statistics m_stats;
    unsigned m_skipped = 0;
public:
    solve_context_eqs_arena2(ast_manager& m, params_ref const& p, dependent_expr_state& s):
        dependent_expr_simplifier(m, s), m_params(p) {}
    char const* name() const override { return "solve-context-eqs-arena2"; }
    bool supports_proofs() const override { return true; }
    void reduce() override;
    void updt_params(params_ref const& p) override { m_params.append(p); }
    void collect_param_descrs(param_descrs& r) override { arena2::context_solver::get_param_descrs(r); }
    void collect_statistics(statistics& st) const override;
    void reset_statistics() override { m_stats = {}; m_skipped = 0; }
};

Z3_ADD_SIMPLIFIER(solve_context_eqs_arena2, "solve-context-eqs-arena2",
    "solve contextual equations using arena dominators and a non-growth cost gate.",
    alloc(solve_context_eqs_arena2, m, p, s));
