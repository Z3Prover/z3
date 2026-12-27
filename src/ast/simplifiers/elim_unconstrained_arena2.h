/*++
Copyright (c) 2026 Microsoft Corporation
--*/
#pragma once

#include "ast/simplifiers/dependent_expr_state.h"

class elim_unconstrained_arena2 : public dependent_expr_simplifier {
    params_ref m_params;
    unsigned m_eliminated = 0, m_orphaned = 0, m_candidates = 0, m_nonground = 0;
public:
    elim_unconstrained_arena2(ast_manager& m, params_ref const& p, dependent_expr_state& s):
        dependent_expr_simplifier(m, s), m_params(p) {}
    char const* name() const override { return "elim-unconstrained-arena2"; }
    void reduce() override;
    void updt_params(params_ref const& p) override { m_params.append(p); }
    void collect_param_descrs(param_descrs& r) override;
    void collect_statistics(statistics& st) const override;
    void reset_statistics() override { m_eliminated = m_orphaned = m_candidates = m_nonground = 0; }
    // Elimination has no proof rule: in proof mode the pass leaves formulas unchanged.
    bool supports_proofs() const override { return false; }
};

Z3_ADD_SIMPLIFIER(elim_unconstrained_arena2, "elim-unconstrained-arena2",
    "eliminate unconstrained variables using live arena occurrences.",
    alloc(elim_unconstrained_arena2, m, p, s));
