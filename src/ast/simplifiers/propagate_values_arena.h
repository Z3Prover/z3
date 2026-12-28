/*++
Copyright (c) 2026 Microsoft Corporation
--*/
#pragma once

#include "ast/arena/arena_value_propagator.h"
#include "ast/simplifiers/dependent_expr_state.h"

class propagate_values_arena : public dependent_expr_simplifier {
    params_ref m_params;
    arena::value_propagator::statistics m_stats;
    unsigned m_skipped = 0;
public:
    propagate_values_arena(ast_manager& m, params_ref const& p, dependent_expr_state& s):
        dependent_expr_simplifier(m, s), m_params(p) {}
    char const* name() const override { return "propagate-values-arena"; }
    bool supports_proofs() const override { return true; }
    void reduce() override;
    void updt_params(params_ref const& p) override { m_params.append(p); }
    void collect_param_descrs(param_descrs& r) override { arena::arena_rewriter::get_param_descrs(r); }
    void collect_statistics(statistics& st) const override;
    void reset_statistics() override { m_stats = {}; m_skipped = 0; }
};

Z3_ADD_SIMPLIFIER(propagate_values_arena, "propagate-values-arena",
    "propagate values using live arena users (ground, quantifier-free goals).",
    alloc(propagate_values_arena, m, p, s));
