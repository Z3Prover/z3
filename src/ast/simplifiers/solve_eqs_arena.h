/*++
Copyright (c) 2026 Microsoft Corporation
--*/
#pragma once

#include "ast/arena/solve_eqs_arena.h"
#include "ast/simplifiers/dependent_expr_state.h"
#include "ast/for_each_expr.h"

class solve_eqs_arena_simplifier : public dependent_expr_simplifier {
    params_ref m_params;
    arena::solve_eqs_arena::statistics m_stats;
public:
    solve_eqs_arena_simplifier(ast_manager& m, params_ref const& p, dependent_expr_state& s):
        dependent_expr_simplifier(m, s), m_params(p) {
        if (!p.contains("arena_solve_eqs_drop_defs")) m_params.set_bool("arena_solve_eqs_drop_defs", true);
    }
    char const* name() const override { return "solve-eqs-arena"; }
    bool supports_proofs() const override { return true; }
    void collect_statistics(statistics& st) const override {
        st.update("arena-solve-eqs-phases", m_stats.phases);
        st.update("arena-solve-eqs-substitutions", m_stats.substitutions);
        st.update("arena-solve-eqs-orientations", m_stats.orientations);
        st.update("arena-solve-eqs-trials", m_stats.trials);
        st.update("arena-solve-eqs-cycle-breaks", m_stats.cycle_breaks);
        st.update("arena-solve-eqs-cost-rejected", m_stats.cost_rejected);
        st.update("arena-solve-eqs-dropped", m_stats.dropped);
    }
    void reset_statistics() override { m_stats = {}; }
    void updt_params(params_ref const& p) override { m_params.append(p); }
    void collect_param_descrs(param_descrs& r) override {
        arena::solve_eqs_arena::get_param_descrs(r);
        r.erase("arena_solve_eqs_drop_defs");
        r.insert("arena_solve_eqs_drop_defs", CPK_BOOL, "drop definitions using the model reconstruction trail", "true");
    }
    void reduce() override {
        m_fmls.freeze_suffix();
        arena::solve_eqs_arena solver(m, m_params);
        unsigned first = qhead(), end = qtail();
        expr_mark seen;
        for (unsigned i = first; i < end; ++i) {
            auto const& d = m_fmls[i];
            for (expr* e : subterms::all(expr_ref(d.fml(), m)))
                if (is_uninterp_const(e) && !to_app(e)->get_decl()->is_polymorphic() &&
                    !seen.is_marked(e) && m_fmls.frozen(e)) {
                    seen.mark(e, true);
                    solver.set_policy(e, arena::solve_eqs_arena::policy::keep);
                }
            solver.assert_expr(d.fml(), d.pr(), d.dep());
        }
        solver.reduce();
        vector<dependent_expr> output, definitions;
        for (unsigned i = 0; i < solver.num_assertions(); ++i) {
            output.push_back(solver.read(i));
        }
        solver.get_definitions(definitions);
        for (auto const& d : definitions) {
            expr *variable, *term;
            VERIFY(m.is_eq(d.fml(), variable, term));
            auto* subst = alloc(expr_substitution, m, true, proofs_enabled());
            subst->insert(variable, term, d.pr(), d.dep());
            m_fmls.model_trail().push(subst, {}, false);
        }
        for (unsigned i = 0; i < output.size(); ++i)
            if (first + i < end) m_fmls.update(first + i, output[i]);
            else m_fmls.add(output[i]);
        auto const& stats = solver.stats();
        m_stats.phases += stats.phases;
        m_stats.substitutions += stats.substitutions;
        m_stats.orientations += stats.orientations;
        m_stats.trials += stats.trials;
        m_stats.cycle_breaks += stats.cycle_breaks;
        m_stats.cost_rejected += stats.cost_rejected;
        m_stats.dropped += stats.dropped;
    }
};

Z3_ADD_SIMPLIFIER(solve_eqs_arena, "solve-eqs-arena", "propagate asserted equations using arena nodes.",
                  alloc(solve_eqs_arena_simplifier, m, p, s));
