/*++
Copyright (c) 2026 Microsoft Corporation
--*/
#include "ast/simplifiers/solve_context_eqs_arena2.h"
#include "ast/for_each_expr.h"
#include "util/statistics.h"

void solve_context_eqs_arena2::collect_statistics(statistics& st) const {
    st.update("arena-context-accepted", m_stats.accepted);
    st.update("arena-context-rejected", m_stats.rejected);
    st.update("arena-context-limited", m_stats.limited);
    st.update("arena-context-skipped", m_skipped);
    st.update("arena-context-scopes", m_stats.contexts);
    st.update("arena-context-equations", m_stats.equations);
    st.update("arena-context-visits", static_cast<double>(m_stats.visits));
    st.update("arena-context-gates-before", static_cast<double>(m_stats.before.gates));
    st.update("arena-context-gates-after", static_cast<double>(m_stats.after.gates));
    st.update("arena-context-nodes-before", static_cast<double>(m_stats.before.nodes));
    st.update("arena-context-nodes-after", static_cast<double>(m_stats.after.nodes));
    st.update("arena-context-edges-before", static_cast<double>(m_stats.before.edges));
    st.update("arena-context-edges-after", static_cast<double>(m_stats.after.edges));
}

void solve_context_eqs_arena2::reduce() {
    unsigned first = qhead(), end = qtail();
    if (first == end) return;
    for (unsigned i = 0; i < end; ++i) {
        if (!m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
        if (!is_ground(m_fmls[i].fml()) || has_quantifiers(m_fmls[i].fml())) { ++m_skipped; return; }
    }
    arena2::rewrite_arena a(m);
    arena2::assertion_bridge assertions(m, a);
    arena2::arena_rewriter rewriter(a, m_params);
    rewriter.set_flat_and_or(false);
    for (unsigned i = 0; i < end; ++i) {
        auto const& d = m_fmls[i];
        assertions.assert_expr(d.fml(), d.pr(), d.dep());
    }
    arena2::context_solver::run(a, assertions, rewriter, first, m_params, m_stats);
    vector<dependent_expr> output;
    for (unsigned i = first; i < end; ++i) {
        assertions.refresh(i);
        output.push_back(assertions.read(i));
    }
    if (!m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
    for (unsigned i = first; i < end; ++i)
        if (output[i - first].fml() != m_fmls[i].fml())
            m_fmls.update(i, output[i - first]);
}
