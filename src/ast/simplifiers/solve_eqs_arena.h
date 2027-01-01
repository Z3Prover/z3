/*++
Copyright (c) 2026 Microsoft Corporation
--*/
#pragma once

#include "ast/arena/arena_solve_eqs.h"
#include "ast/simplifiers/dependent_expr_state.h"
#include "ast/for_each_expr.h"
#include "params/arena_params.hpp"
#include "util/memory_manager.h"
#include <cstring>

class solve_eqs_arena_simplifier : public dependent_expr_simplifier {
    params_ref m_params;
    arena::solve_eqs_arena::statistics m_stats;
    bool m_pipeline;
    arena::rewrite_arena::statistics m_arena_stats;
    unsigned m_imports = 0, m_exports = 0, m_steps = 0, m_sharing_steps = 0, m_sharing_trials = 0;
    unsigned m_completed = 0, m_trial_limit = 0, m_skipped = 0, m_memory_declines = 0;
    arena::query_lookahead::result m_lookahead;
    unsigned m_lookahead_completed = 0, m_lookahead_limited = 0;
    unsigned m_lookahead_prefix_skipped = 0;
    unsigned m_linear_accepted = 0, m_linear_rejected = 0, m_linear_capped = 0, m_linear_limited = 0;
    unsigned m_linear_prefix_skipped = 0, m_linear_sums = 0, m_linear_equalities = 0;
    uint64_t m_linear_before = 0, m_linear_after = 0, m_linear_entries = 0, m_linear_bits = 0;
    unsigned m_linear_roots_kept = 0, m_linear_roots_gated = 0;
public:
    solve_eqs_arena_simplifier(ast_manager& m, params_ref const& p, dependent_expr_state& s, bool pipeline = false):
        dependent_expr_simplifier(m, s), m_params(p), m_pipeline(pipeline) {
        if (!p.contains("arena_solve_eqs_drop_defs")) m_params.set_default_bool("arena_solve_eqs_drop_defs", true);
        // Steps grow with the goal (one per normalized node), so a fixed budget fails large
        // goals outright; like legacy solve-eqs, the simplifier is bounded by resource limits.
        if (!p.contains("arena_max_steps")) m_params.set_uint("arena_max_steps", UINT_MAX);
    }
    char const* name() const override { return m_pipeline ? "arena-pipeline" : "solve-eqs-arena"; }
    bool supports_proofs() const override { return true; }
    void collect_statistics(statistics& st) const override {
        st.update("arena-solve-eqs-phases", m_stats.phases);
        st.update("arena-solve-eqs-substitutions", m_stats.substitutions);
        st.update("arena-solve-eqs-orientations", m_stats.orientations);
        st.update("arena-solve-eqs-trials", m_stats.trials);
        st.update("arena-solve-eqs-cycle-breaks", m_stats.cycle_breaks);
        st.update("arena-solve-eqs-cost-rejected", m_stats.cost_rejected);
        st.update("arena-solve-eqs-deferred", m_stats.deferred);
        st.update("arena-solve-eqs-batches-accepted", m_stats.batches_accepted);
        st.update("arena-solve-eqs-batches-rejected", m_stats.batches_rejected);
        st.update("arena-solve-eqs-cost-budget-exhausted", m_stats.cost_budget_exhausted);
        st.update("arena-solve-eqs-declined", m_stats.declined);
        st.update("arena-solve-eqs-replay-drift", m_stats.replay_drift);
        st.update("arena-solve-eqs-merged-copies", m_stats.merged_copies);
        st.update("arena-solve-eqs-incremental-phases", m_stats.incremental_phases);
        st.update("arena-solve-eqs-order-calls", m_stats.order_calls);
        st.update("arena-solve-eqs-order-visits", static_cast<double>(m_stats.order_visits));
        st.update("arena-solve-eqs-occurs-visits", static_cast<double>(m_stats.occurs_visits));
        st.update("arena-solve-eqs-self-cyclic", m_stats.self_cyclic);
        st.update("arena-solve-eqs-graph-visits", static_cast<double>(m_stats.graph_visits));
        st.update("arena-solve-eqs-dropped", m_stats.dropped);
        st.update("arena-solve-eqs-atom-use-visits", static_cast<double>(m_stats.atom_use_visits));
        st.update("arena-solve-eqs-term-use-visits", static_cast<double>(m_stats.term_use_visits));
        st.update("arena-solve-eqs-ground-visits", static_cast<double>(m_stats.ground_visits));
        if (m_pipeline) {
            st.update("arena-pipeline.imports", m_imports);
            st.update("arena-pipeline.exports", m_exports);
            st.update("arena-pipeline.steps", m_steps);
            st.update("arena-pipeline.sharing-steps", m_sharing_steps);
            st.update("arena-pipeline.sharing-trials", m_sharing_trials);
            st.update("arena-pipeline.sharing-completed", m_completed);
            st.update("arena-pipeline.sharing-trial-limit", m_trial_limit);
            st.update("arena-pipeline.skipped", m_skipped);
            auto add = [&](char const* key, uint64_t value) { st.update(key, static_cast<double>(value)); };
            add("arena-pipeline.import-visits", m_arena_stats.import_visits);
            add("arena-pipeline.export-visits", m_arena_stats.export_visits);
            add("arena-pipeline.materializations", m_arena_stats.materializations);
            add("arena-pipeline.peak-nodes", m_arena_stats.peak_nodes);
            add("arena-pipeline.peak-query-nodes", m_arena_stats.peak_query_nodes);
            add("arena-pipeline.peak-undo-bytes", m_arena_stats.peak_undo_bytes);
            add("arena-pipeline.peak-history-bytes", m_arena_stats.peak_history_bytes);
            st.update("arena-pipeline.lookahead-trials", m_lookahead.trials);
            st.update("arena-pipeline.lookahead-accepted", m_lookahead.accepted);
            st.update("arena-pipeline.lookahead-actions", m_lookahead.actions);
            st.update("arena-pipeline.lookahead-joint", m_lookahead.joint);
            st.update("arena-pipeline.lookahead-rejected", m_lookahead.rejected);
            st.update("arena-pipeline.lookahead-over-budget", m_lookahead.over_budget);
            st.update("arena-pipeline.lookahead-watch-rebuilds", m_lookahead.watch_rebuilds);
            st.update("arena-pipeline.lookahead-fallback", m_lookahead.fallback);
            st.update("arena-pipeline.lookahead-sweeps", m_lookahead.sweeps);
            st.update("arena-pipeline.lookahead-waiting", m_lookahead.waiting);
            st.update("arena-pipeline.lookahead-fanout", m_lookahead.fanout);
            st.update("arena-pipeline.memory-declines", m_memory_declines);
            st.update("arena-pipeline.lookahead-completed", m_lookahead_completed);
            st.update("arena-pipeline.lookahead-trial-limit", m_lookahead_limited);
            st.update("arena-pipeline.lookahead-prefix-skipped", m_lookahead_prefix_skipped);
            add("arena-pipeline.lookahead-gates-before", m_lookahead.gates_before);
            add("arena-pipeline.lookahead-gates-after", m_lookahead.gates_after);
            add("arena-pipeline.lookahead-freed", m_lookahead.freed);
            add("arena-pipeline.lookahead-created", m_lookahead.created);
            st.update("arena-pipeline.linear-accepted", m_linear_accepted);
            st.update("arena-pipeline.linear-rejected", m_linear_rejected);
            st.update("arena-pipeline.linear-over-cap", m_linear_capped);
            st.update("arena-pipeline.linear-guard-limit", m_linear_limited);
            st.update("arena-pipeline.linear-prefix-skipped", m_linear_prefix_skipped);
            st.update("arena-pipeline.linear-sums", m_linear_sums);
            st.update("arena-pipeline.linear-equalities", m_linear_equalities);
            add("arena-pipeline.linear-gates-before", m_linear_before);
            add("arena-pipeline.linear-gates-after", m_linear_after);
            add("arena-pipeline.linear-form-entries", m_linear_entries);
            add("arena-pipeline.linear-guard-bits", m_linear_bits);
        st.update("arena-pipeline.linear-roots-kept", m_linear_roots_kept);
        st.update("arena-pipeline.linear-roots-gated", m_linear_roots_gated);
        }
    }
    void reset_statistics() override {
        m_stats = {};
        m_arena_stats = {};
        m_imports = m_exports = m_steps = m_sharing_steps = m_sharing_trials = 0;
        m_completed = m_trial_limit = m_skipped = m_memory_declines = 0;
        m_lookahead = {};
        m_lookahead_completed = m_lookahead_limited = 0;
        m_lookahead_prefix_skipped = 0;
        m_linear_accepted = m_linear_rejected = m_linear_capped = m_linear_limited = 0;
        m_linear_prefix_skipped = m_linear_sums = m_linear_equalities = 0;
        m_linear_before = m_linear_after = m_linear_entries = m_linear_bits = 0;
        m_linear_roots_kept = m_linear_roots_gated = 0;
    }
    void updt_params(params_ref const& p) override { m_params.append(p); }
    void collect_param_descrs(param_descrs& r) override {
        arena::solve_eqs_arena::get_param_descrs(r);
        r.erase("arena_solve_eqs_drop_defs");
        r.insert("arena_solve_eqs_drop_defs", CPK_BOOL, "drop definitions using the model reconstruction trail", "true");
        r.erase("arena_max_steps");
        if (m_pipeline) {
            arena::linear_bv::get_param_descrs(r);
            r.erase("arena_max_steps");
            r.insert("arena_max_steps", CPK_UINT, "maximum committed normalization, equation, query lookahead, linear and sharing steps in one arena pipeline", "4294967295");
        }
        else
            r.insert("arena_max_steps", CPK_UINT, "maximum committed arena normalization and substitution steps", "4294967295");
    }
    void reduce() override {
        unsigned first = qhead(), end = qtail();
        bool query = arena_params(m_params).query_lookahead();
        bool linear = arena_linear_params(m_params).enabled();
        if (m_pipeline && (query || linear) && first == end) return;
        if (m_pipeline)
            for (unsigned i = first; i < end; ++i) {
                if (!m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
                if (!is_ground(m_fmls[i].fml()) || has_quantifiers(m_fmls[i].fml())) {
                    ++m_skipped;
                    return;
                }
            }
        m_fmls.freeze_suffix();
        params_ref params(m_params);
        unsigned context = 0;
        bool skip_prefix = false;
        if (m_pipeline && (query || linear)) {
            for (unsigned i = 0; i < first; ++i) {
                if (!m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
                skip_prefix |= !is_ground(m_fmls[i].fml()) || has_quantifiers(m_fmls[i].fml());
            }
            if (skip_prefix) {
                params.set_bool("arena_query_lookahead", false);
                params.set_bool("arena_lookahead", false);
                params.set_bool("arena_linear", false);
            }
            else context = first;
        }
        // ARENA2_PLAN.md N8.2: under a memory limit, keep the formulas unchanged when the arena
        // would exceed arena_memory_budget percent of it; nothing is published before
        // reduce succeeds. The import estimate uses arena-simplify's bytes per node.
        size_t budget = SIZE_MAX;
        unsigned percent = arena_params(params).memory_budget();
        if (size_t limit = memory::get_max_size(); limit && percent > 0 && percent < 100)
            budget = limit / 100 * percent;
        if (budget != SIZE_MAX) {
            expr_ref_vector roots(m);
            for (unsigned i = 0; i < end; ++i)
                if (i >= first || i < context) roots.push_back(m_fmls[i].fml());
            size_t nodes = 0;
            for (expr* e : subterms::all(roots)) { (void)e; ++nodes; }
            if (memory::get_allocation_size() + 320 * nodes > budget) {
                ++m_memory_declines;
                return;
            }
        }
        arena::solve_eqs_arena solver(m, params);
        // The solver is local and read only after reduce succeeds: it needs no undo journal.
        solver.set_permanent(true);
        if (m_pipeline) solver.set_statistics(&m_arena_stats);
        for (unsigned i = 0; i < context; ++i) {
            auto const& d = m_fmls[i];
            solver.assert_context(d.fml(), d.pr(), d.dep());
        }
        expr_ref_vector fmls(m);
        for (unsigned i = first; i < end; ++i) {
            auto const& d = m_fmls[i];
            fmls.push_back(d.fml());
            solver.assert_expr(d.fml(), d.pr(), d.dep());
        }
        for (expr* e : subterms::all(fmls))
            if (is_uninterp_const(e) && !to_app(e)->get_decl()->is_polymorphic() && m_fmls.frozen(e))
                solver.set_policy(e, arena::solve_eqs_arena::policy::keep);
        arena::solve_eqs_arena::pipeline_result pipeline;
        try {
            if (m_pipeline) pipeline = solver.reduce_pipeline(context);
            else solver.reduce();
        }
        catch (rewriter_exception& ex) {
            if (budget == SIZE_MAX || std::strcmp(ex.what(), Z3_MAX_MEMORY_MSG) != 0) throw;
            ++m_memory_declines;
            return;
        }
        vector<dependent_expr> output, definitions;
        for (unsigned i = context; i < solver.num_assertions(); ++i) {
            output.push_back(solver.read(i));
        }
        solver.get_definitions(definitions);
        // As a solve-eqs replacement, a call that solved nothing leaves the formulas as they
        // were, like legacy solve-eqs: publishing the arena normal form here re-normalizes
        // goals that later (legacy) steps decide more easily in their own form (Sage2 QF_BV).
        if (!m_pipeline && definitions.empty() && solver.stats().substitutions == 0 &&
            output.size() == end - first &&
            all_of(output, [&](dependent_expr const& d) { return !m.is_false(d.fml()); }))
            return;
        // Prepare all reconstruction entries before publishing any result.
        scoped_ptr_vector<expr_substitution> substitutions;
        for (unsigned i = definitions.size(); i-- > 0;) {
            auto const& d = definitions[i];
            expr *variable, *term;
            VERIFY(m.is_eq(d.fml(), variable, term));
            scoped_ptr<expr_substitution> subst(alloc(expr_substitution, m, true, proofs_enabled()));
            subst->insert(variable, term, d.pr(), d.dep());
            substitutions.push_back(subst.get());
            subst.detach();
        }
        if (m_pipeline && !m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
        while (!substitutions.empty()) {
            auto* subst = substitutions.detach_back();
            substitutions.pop_back();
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
        m_stats.deferred += stats.deferred;
        m_stats.batches_accepted += stats.batches_accepted;
        m_stats.batches_rejected += stats.batches_rejected;
        m_stats.cost_budget_exhausted += stats.cost_budget_exhausted;
        m_stats.declined += stats.declined;
        m_stats.replay_drift += stats.replay_drift;
        m_stats.merged_copies += stats.merged_copies;
        m_stats.incremental_phases += stats.incremental_phases;
        m_stats.order_calls += stats.order_calls;
        m_stats.order_visits += stats.order_visits;
        m_stats.occurs_visits += stats.occurs_visits;
        m_stats.graph_visits += stats.graph_visits;
        m_stats.self_cyclic += stats.self_cyclic;
        m_stats.dropped += stats.dropped;
        m_stats.atom_use_visits += stats.atom_use_visits;
        m_stats.term_use_visits += stats.term_use_visits;
        m_stats.ground_visits += stats.ground_visits;
        if (m_pipeline) {
            m_imports += end - first + context;
            m_exports += output.size() + definitions.size();
            m_steps += pipeline.steps;
            m_sharing_steps += pipeline.sharing_steps;
            m_sharing_trials += pipeline.sharing_trials;
            if (pipeline.sharing_completion == arena::rewrite_session::compression_status::complete) ++m_completed;
            else ++m_trial_limit;
            auto const& l = pipeline.lookahead;
            if (l.status == arena::query_lookahead::completion::complete) ++m_lookahead_completed;
            if (l.status == arena::query_lookahead::completion::trial_limit) ++m_lookahead_limited;
            if (skip_prefix && query) ++m_lookahead_prefix_skipped;
            if (skip_prefix && linear) ++m_linear_prefix_skipped;
            m_lookahead.status = l.status;
            m_lookahead.trials += l.trials; m_lookahead.accepted += l.accepted;
            m_lookahead.actions += l.actions;
            m_lookahead.joint += l.joint; m_lookahead.rejected += l.rejected;
            m_lookahead.over_budget += l.over_budget; m_lookahead.watch_rebuilds += l.watch_rebuilds;
            m_lookahead.fallback += l.fallback; m_lookahead.sweeps += l.sweeps; m_lookahead.waiting += l.waiting;
            m_lookahead.fanout += l.fanout;
            m_lookahead.gates_before = arena::query_cost::add(m_lookahead.gates_before, l.gates_before);
            m_lookahead.gates_after = arena::query_cost::add(m_lookahead.gates_after, l.gates_after);
            m_lookahead.freed = arena::query_cost::add(m_lookahead.freed, l.freed);
            m_lookahead.created = arena::query_cost::add(m_lookahead.created, l.created);
            auto const& lin = pipeline.linear;
            using ls = arena::linear_bv::status;
            m_linear_accepted += lin.completion == ls::accepted;
            m_linear_rejected += lin.completion == ls::rejected;
            m_linear_capped += lin.completion == ls::over_cap;
            m_linear_limited += lin.completion == ls::guard_limit;
            if (lin.completion == ls::accepted) {
                m_linear_sums += lin.sums;
                m_linear_equalities += lin.equalities;
            }
            m_linear_before = arena::query_cost::add(m_linear_before, lin.gates_before);
            m_linear_after = arena::query_cost::add(m_linear_after, lin.gates_after);
            m_linear_entries = arena::query_cost::add(m_linear_entries, lin.form_entries);
            m_linear_bits = arena::query_cost::add(m_linear_bits, lin.bits);
        m_linear_roots_kept += lin.roots_kept;
        m_linear_roots_gated += lin.roots_gated;
        }
    }
};

inline dependent_expr_simplifier* mk_arena_pipeline_simplifier(ast_manager& m, params_ref const& p, dependent_expr_state& s) {
    return alloc(solve_eqs_arena_simplifier, m, p, s, true);
}

Z3_ADD_SIMPLIFIER(solve_eqs_arena, "solve-eqs-arena", "propagate asserted equations using arena nodes.",
                  alloc(solve_eqs_arena_simplifier, m, p, s));
Z3_ADD_SIMPLIFIER(arena_pipeline, "arena-pipeline", "normalize, solve equations and share ground goals in one arena.",
                  mk_arena_pipeline_simplifier(m, p, s));
