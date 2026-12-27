/*++
Copyright (c) 2026 Microsoft Corporation
--*/
#include "ast/simplifiers/propagate_values_arena2.h"
#include "ast/for_each_expr.h"
#include "util/statistics.h"

void propagate_values_arena2::collect_statistics(statistics& st) const {
    st.update("arena-propagate-values-substitutions", m_stats.substitutions);
    st.update("arena-propagate-values-rewrites", m_stats.rewrites);
    st.update("arena-propagate-values-facts", m_stats.facts);
    st.update("arena-propagate-values-visits", static_cast<double>(m_stats.visits));
    st.update("arena-propagate-values-user-visits", static_cast<double>(m_stats.user_visits));
    st.update("arena-propagate-values-skipped", m_skipped);
}

void propagate_values_arena2::reduce() {
    unsigned first = qhead(), end = qtail();
    if (first == end) return;
    for (unsigned i = 0; i < end; ++i) {
        if (!m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
        expr* f = m_fmls[i].fml();
        if (!is_ground(f) || has_quantifiers(f)) { ++m_skipped; return; }
    }
    arena2::rewrite_arena a(m);
    arena2::assertion_bridge assertions(m, a);
    arena2::arena_rewriter rewriter(a, m_params);
    rewriter.set_flat_and_or(false);
    for (unsigned i = 0; i < end; ++i) {
        auto const& d = m_fmls[i];
        assertions.assert_expr(d.fml(), d.pr(), d.dep());
    }
    unsigned contradiction = arena2::value_propagator::run(a, assertions, rewriter, m_params, m_stats);
    vector<dependent_expr> output;
    for (unsigned i = first; i < end; ++i) {
        assertions.refresh(i);
        output.push_back(assertions.read(i));
    }
    if (contradiction != arena2::assertion_bridge::none && (contradiction < first || contradiction >= end)) {
        assertions.refresh(contradiction);
        output.push_back(assertions.read(contradiction));
    }
    if (!m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
    for (unsigned i = first; i < end; ++i)
        if (output[i - first].fml() != m_fmls[i].fml())
            m_fmls.update(i, output[i - first]);
    if (output.size() > end - first) m_fmls.add(output.back());
}
