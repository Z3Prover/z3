/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    arena_linear_simplifier.h

Abstract:

    Standalone arena linear canonicalization of bit-vector sums and equalities
    (arena::linear_bv) outside the arena pipeline, a counterpart of bv-canonical-sums.
    Each ground, quantifier-free formula is a root of one arena, planned in a private
    manager; by default the rewrite is kept for the whole goal only if the bit-blasted
    circuit shrinks, as in bv-canonical-sums. The rewrite is an equivalence over the
    formulas' own symbols: no model conversion is needed.

--*/
#pragma once

#include "ast/arena/arena_linear_bv.h"
#include "ast/arena/arena_builder.h"
#include "ast/arena/rewrite_arena.h"
#include "ast/simplifiers/dependent_expr_state.h"
#include "ast/ast_translation.h"
#include "ast/for_each_expr.h"
#include "params/arena_params.hpp"

class arena_linear_simplifier : public dependent_expr_simplifier {
    params_ref m_params;
    unsigned m_accepted = 0, m_rejected = 0, m_capped = 0, m_limited = 0, m_unchanged = 0;
    unsigned m_sums = 0, m_equalities = 0, m_updated = 0, m_roots_kept = 0, m_roots_gated = 0;
    uint64_t m_before = 0, m_after = 0, m_entries = 0;
public:
    arena_linear_simplifier(ast_manager& m, params_ref const& p, dependent_expr_state& s):
        dependent_expr_simplifier(m, s), m_params(p) {
        // The step is arena linear canonicalization: it is on unless disabled locally.
        if (!p.contains("arena_linear")) m_params.set_bool("arena_linear", true);
        // Defaults (set_default_*: user values, local or global, replace them) that make the
        // step a counterpart of bv-canonical-sums. Leaves in AST-id order and flat n-ary sums:
        // max-bv-sharing associates them later, while query-order binary chains lose Sage2
        // goals. The guard bit-blasts before and after for the whole goal, bounded only by
        // its bits: the analytic estimate accepts rewrites the blasted circuit rejects.
        m_params.set_default_bool("arena_linear_legacy_shape", true);
        m_params.set_default_bool("arena_linear_exact_guard", true);
        m_params.set_default_uint("arena_linear_max_query_nodes", UINT_MAX / 16);
        m_params.set_default_uint("arena_linear_max_form_entries", UINT_MAX / 16);
    }
    char const* name() const override { return "arena-linear"; }
    void updt_params(params_ref const& p) override { m_params.append(p); }
    void collect_param_descrs(param_descrs& r) override { arena::linear_bv::get_param_descrs(r); }
    void collect_statistics(statistics& st) const override {
        st.update("arena-linear.accepted", m_accepted);
        st.update("arena-linear.rejected", m_rejected);
        st.update("arena-linear.over-cap", m_capped);
        st.update("arena-linear.guard-limit", m_limited);
        st.update("arena-linear.unchanged", m_unchanged);
        st.update("arena-linear.sums", m_sums);
        st.update("arena-linear.equalities", m_equalities);
        st.update("arena-linear.updated", m_updated);
        st.update("arena-linear.roots-kept", m_roots_kept);
        st.update("arena-linear.roots-gated", m_roots_gated);
        st.update("arena-linear.gates-before", static_cast<double>(m_before));
        st.update("arena-linear.gates-after", static_cast<double>(m_after));
        st.update("arena-linear.form-entries", static_cast<double>(m_entries));
    }
    void reset_statistics() override {
        m_accepted = m_rejected = m_capped = m_limited = m_unchanged = 0;
        m_sums = m_equalities = m_updated = m_roots_kept = m_roots_gated = 0;
        m_before = m_after = m_entries = 0;
    }
    void reduce() override {
        if (proofs_enabled() || qhead() == qtail() || !arena_linear_params(m_params).enabled()) return;
        unsigned_vector indices;
        for (unsigned i = qhead(); i < qtail(); ++i) {
            if (!m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
            expr* f = m_fmls[i].fml();
            if (is_ground(f) && !has_quantifiers(f)) indices.push_back(i);
        }
        if (indices.empty()) return;
        // Sums (is_sum: linear and arithmetic) come only from bvadd and bvsub, and linear
        // equalities need a sum: without them the translation below is skipped.
        {
            bv_util bv(m);
            expr_fast_mark1 visited;
            ptr_buffer<expr> todo;
            bool found = false;
            for (unsigned i : indices) todo.push_back(m_fmls[i].fml());
            while (!todo.empty() && !found) {
                expr* e = todo.back();
                todo.pop_back();
                if (visited.is_marked(e) || !is_app(e)) continue;
                visited.mark(e);
                if ((bv.is_bv_add(e) || bv.is_bv_sub(e)) && bv.get_bv_size(e) > 1) found = true;
                for (expr* arg : *to_app(e)) todo.push_back(arg);
            }
            if (!found) { ++m_unchanged; return; }
        }
        // As bv-canonical-sums: plan in a private manager, since arena nodes are terms and
        // later steps order by term ids. The goal's manager creates only the accepted result,
        // in the order of translation, and leaves keep the order of their original ids.
        reslimit& lim = m.limit();
        expr_ref_vector output(m);
        arena::linear_bv::result r;
        try {
            ast_manager m2;
            m2.copy_families_plugins(m);
            m2.update_fresh_id(m);
            struct scoped_child {
                reslimit& parent;
                reslimit& child;
                scoped_child(reslimit& p, reslimit& c): parent(p), child(c) { parent.push_child(&child); }
                ~scoped_child() { child.reset_count(); parent.pop_child(&child); }
            } _child(lim, m2.limit());
            ast_translation to(m, m2, false);
            expr_ref_vector fmls2(m2);
            unsigned_vector order;
            ptr_vector<expr> todo_s, todo_t;
            ast_mark visited;
            for (unsigned i : indices) {
                expr* f = m_fmls[i].fml();
                expr* t = to(f);
                fmls2.push_back(t);
                todo_s.push_back(f);
                todo_t.push_back(t);
                while (!todo_s.empty()) {
                    expr* a = todo_s.back(), *c = todo_t.back();
                    todo_s.pop_back();
                    todo_t.pop_back();
                    if (visited.is_marked(a)) continue;
                    visited.mark(a, true);
                    order.reserve(c->get_id() + 1, UINT_MAX);
                    order[c->get_id()] = a->get_id();
                    if (!is_app(a)) continue;
                    for (unsigned k = 0; k < to_app(a)->get_num_args(); ++k) {
                        todo_s.push_back(to_app(a)->get_arg(k));
                        todo_t.push_back(to_app(c)->get_arg(k));
                    }
                }
            }
            arena::rewrite_arena a(m2);
            arena::rewrite_arena_bridge bridge(a);
            unsigned_vector roots;
            for (expr* t : fmls2) roots.push_back(a.add_root(bridge.import_expr(t)));
            arena::rewrite_builder b(a, m_params);
            r = arena::linear_bv::run(b, m_params, [] {}, {}, &order);
            if (r.completion == arena::linear_bv::status::accepted) {
                expr_ref_vector result2(m2);
                for (unsigned root : roots) result2.push_back(bridge.export_expr(a.root(root)));
                ast_translation back(m2, m, false);
                for (expr* e : result2) output.push_back(back(e));
            }
        }
        catch (z3_exception&) {
            if (!m.inc()) throw;
            ++m_limited;
            return;
        }
        using ls = arena::linear_bv::status;
        m_accepted += r.completion == ls::accepted;
        m_rejected += r.completion == ls::rejected;
        m_capped += r.completion == ls::over_cap;
        m_limited += r.completion == ls::guard_limit;
        m_unchanged += r.completion == ls::unchanged;
        m_before += r.gates_before;
        m_after += r.gates_after;
        m_entries += r.form_entries;
        m_roots_kept += r.roots_kept;
        m_roots_gated += r.roots_gated;
        if (r.completion != ls::accepted) return;
        m_sums += r.sums;
        m_equalities += r.equalities;
        if (!m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
        for (unsigned j = 0; j < indices.size(); ++j) {
            auto const& old = m_fmls[indices[j]];
            if (output.get(j) == old.fml()) continue;
            ++m_updated;
            m_fmls.update(indices[j], dependent_expr(m, output.get(j), nullptr, old.dep()));
        }
    }
};

Z3_ADD_SIMPLIFIER(arena_linear, "arena-linear", "canonicalize bit-vector linear sums and equalities in an arena under a gate estimate.",
                  alloc(arena_linear_simplifier, m, p, s));
