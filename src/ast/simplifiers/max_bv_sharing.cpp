/*++
Copyright (c) 2011 Microsoft Corporation

Module Name:

    max_bv_sharing.cpp

Abstract:

    Rewriter for "maximing" the number of shared terms.
    The idea is to rewrite AC terms to maximize sharing.
    This rewriter is particularly useful for reducing
    the number of Adders and Multipliers before "bit-blasting".

Author

    Leonardo de Moura (leonardo) 2011-12-29.

Revision History:

--*/

#include "ast/rewriter/maximize_ac_sharing.h"
#include "ast/simplifiers/dependent_expr_state.h"
#include "ast/rewriter/rewriter_def.h"
#include "ast/arena/rewrite_session.h"
#include "ast/ast_util.h"

class max_bv_sharing : public dependent_expr_simplifier {

    maximize_bv_sharing_rw m_rewriter;    
    unsigned               m_num_steps = 0;
    unsigned               m_arena_completed = 0, m_arena_trial_limit = 0, m_arena_trials = 0;
    params_ref             m_params;
    bool                   m_use_arena = false;

    void reduce_arena() {
        arena::rewrite_session session(m, m_params);
        unsigned_vector indices, roots;
        for (unsigned idx : this->indices()) {
            expr* f = m_fmls[idx].fml();
            if (!is_ground(f) || has_quantifiers(f)) continue;
            indices.push_back(idx);
            roots.push_back(session.add_root(f));
        }
        auto status = session.compress_bv();
        vector<dependent_expr> results;
        for (unsigned i = 0; i < roots.size(); ++i) {
            if (!m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
            auto [curr, p, d] = m_fmls[indices[i]]();
            expr_ref next = session.export_root(roots[i]);
            proof_ref equality(m);
            if (m.proofs_enabled() && curr != next) equality = session.proof(roots[i]);
            results.push_back(dependent_expr(m, next, curr == next ? p : mp(p, equality), d));
        }
        for (unsigned i = 0; i < roots.size(); ++i)
            if (m_fmls[indices[i]].fml() != results[i].fml()) m_fmls.update(indices[i], results[i]);
        m_num_steps += session.num_steps();
        m_arena_trials += session.num_trials();
        if (status == arena::rewrite_session::compression_status::complete) ++m_arena_completed;
        else ++m_arena_trial_limit;
    }
        
public:
    max_bv_sharing(ast_manager & m, params_ref const & p, dependent_expr_state& fmls):
        dependent_expr_simplifier(m, fmls),
        m_rewriter(m), m_params(p), m_use_arena(p.get_bool("arena", false)) {
    }       

    void reset_statistics() override {
        m_num_steps = 0;
        m_arena_completed = m_arena_trial_limit = m_arena_trials = 0;
    }

    void collect_statistics(statistics& st) const override {
        st.update("max-sharing-steps", m_num_steps);
        st.update("max-sharing-arena-completed", m_arena_completed);
        st.update("max-sharing-arena-trial-limit", m_arena_trial_limit);
        st.update("max-sharing-arena-trials", m_arena_trials);
    }

    char const* name() const override { return "max-bv-sharing"; }
    bool supports_proofs() const override { return m_use_arena; }
    void updt_params(params_ref const& p) override {
        m_params.append(p);
        m_use_arena = m_params.get_bool("arena", false);
    }
    void collect_param_descrs(param_descrs& r) override {
        r.insert("arena", CPK_BOOL, "use bounded goal-wide ground BV compression", "false");
        r.insert("arena_check", CPK_BOOL, "independently check arena query reachability and clean current versions", "false");
        r.insert("arena_max_steps", CPK_UINT, "maximum committed arena rewrite groups", "10000");
        r.insert("arena_max_trials", CPK_UINT, "maximum arena compression candidate trials", "128");
    }

    void reduce() override {
        if (m_use_arena) { reduce_arena(); return; }
        expr_ref   new_curr(m);
        proof_ref  new_pr(m);
        for (unsigned idx : indices()) {
            auto [curr, p, d] = m_fmls[idx]();
            m_rewriter(curr, new_curr, new_pr);
            if (new_curr != curr) {
                m_num_steps += m_rewriter.get_num_steps();
                m_fmls.update(idx, dependent_expr(m, new_curr, mp(p, new_pr), d));
            }
        }
    }

    void push() override { dependent_expr_simplifier::push(); m_rewriter.push_scope(); }

    void pop(unsigned n) override { dependent_expr_simplifier::pop(n); m_rewriter.pop_scope(n); }

    void translate(dependent_expr_simplifier const& src, ast_translation& tr) override {
        auto const& source = dynamic_cast<max_bv_sharing const&>(src);
        m_params.reset();
        m_params.append(source.m_params);
        m_use_arena = source.m_use_arena;
        m_rewriter.translate(source.m_rewriter, tr);
    }
    
};

dependent_expr_simplifier * mk_max_bv_sharing(ast_manager & m, params_ref const & p, dependent_expr_state& fmls) {
    return alloc(max_bv_sharing, m, p, fmls);    
}
