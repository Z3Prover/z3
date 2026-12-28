/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    arena2_bv_sharing.cpp

Abstract:

    Moved from src/ast/rewriter/maximize_ac_sharing.cpp (ARENA2_PLAN.md 19.6, N7).

--*/
#include "ast/arena2/arena2_bv_sharing.h"
#include "ast/rewriter/rewriter_types.h"

maximize_bv_sharing_rw::maximize_bv_sharing_rw(ast_manager& m):
    m_cfg(m),
    m_rewriter(m, [this](app* source, expr_ref& result, proof_ref& pr) {
        return m_cfg.reduce_app(source->get_decl(), source->get_num_args(), source->get_args(), result, pr) == BR_DONE;
    }),
    m_unchanged(m), m_unchanged_proofs(m) {}

void maximize_bv_sharing_rw::operator()(expr* term, expr_ref& result, proof_ref& pr) {
    pr = nullptr;
    m_steps = 0;
    expr_ref input(term, m());
    try {
        expr_mark seen;
        ptr_buffer<expr> todo, shared;
        todo.push_back(input);
        while (!todo.empty() && m().inc()) {
            auto* e = todo.back();
            todo.pop_back();
            if (seen.is_marked(e)) continue;
            seen.mark(e);
            if (e != input.get() && m_unchanged.find(e)) {
                if (m().proofs_enabled()) m_unchanged_proofs.find(e);
                continue;
            }
            if (is_quantifier(e) || (is_app(e) && m_cfg.is_target(to_app(e)))) {
                m_rewriter(input, result, pr);
                m_steps = m_rewriter.get_num_steps();
                return;
            }
            if (is_app(e)) {
                if (e != input.get() && to_app(e)->get_num_args() && e->get_ref_count() > 1)
                    shared.push_back(e);
                for (auto* arg : *to_app(e)) todo.push_back(arg);
            }
        }
        if (!todo.empty()) throw rewriter_exception(m().limit().get_cancel_msg());
        for (unsigned i = shared.size(); i-- > 0;) {
            m_unchanged.insert(shared[i], shared[i]);
            if (m().proofs_enabled()) m_unchanged_proofs.insert(shared[i], nullptr);
        }
        result = input;
        if (m().proofs_enabled()) pr = m().mk_reflexivity(input);
    }
    catch (...) {
        if (m().limit().is_canceled()) {
            m_cfg.reset();
            m_rewriter.reset();
            m_unchanged.reset();
            m_unchanged_proofs.reset();
        }
        throw;
    }
}
