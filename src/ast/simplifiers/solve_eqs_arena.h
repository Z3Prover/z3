/*++
Copyright (c) 2026 Microsoft Corporation
--*/
#pragma once

#include "ast/arena/solve_eqs_arena.h"
#include "ast/simplifiers/dependent_expr_state.h"

class solve_eqs_arena_simplifier : public dependent_expr_simplifier {
    params_ref m_params;
public:
    solve_eqs_arena_simplifier(ast_manager& m, params_ref const& p, dependent_expr_state& s):
        dependent_expr_simplifier(m, s), m_params(p) {}
    char const* name() const override { return "solve-eqs-arena"; }
    bool supports_proofs() const override { return true; }
    void updt_params(params_ref const& p) override { m_params.append(p); }
    void collect_param_descrs(param_descrs& r) override { arena::arena_rewriter::get_param_descrs(r); }
    void reduce() override {
        arena::solve_eqs_arena solver(m, m_params);
        unsigned first = qhead(), end = qtail();
        for (unsigned i = first; i < end; ++i) {
            auto const& d = m_fmls[i];
            solver.assert_expr(d.fml(), d.pr(), d.dep());
        }
        solver.reduce();
        for (unsigned i = 0; i < solver.num_assertions(); ++i) {
            auto const& d = solver.read(i);
            if (first + i < end) m_fmls.update(first + i, d);
            else m_fmls.add(d);
        }
    }
};

Z3_ADD_SIMPLIFIER(solve_eqs_arena, "solve-eqs-arena", "propagate asserted equations using arena nodes.",
                  alloc(solve_eqs_arena_simplifier, m, p, s));
