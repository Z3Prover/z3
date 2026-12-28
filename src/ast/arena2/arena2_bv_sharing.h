/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    arena2_bv_sharing.h

Abstract:

    Bit-vector sharing maximization over the arena2 app traversal (ARENA2_PLAN.md 19.6, N7).
    The maximize_bv_sharing rules stay in src/ast/rewriter; the traversal is arena2's, so the
    driver lives here (src/ast/rewriter cannot depend on arena2, which uses the legacy rewriters).

--*/
#pragma once

#include "ast/act_cache.h"
#include "ast/arena2/arena2_app_rewriter.h"
#include "ast/rewriter/maximize_ac_sharing.h"

class maximize_bv_sharing_rw {
    maximize_bv_sharing m_cfg;
    arena2::app_rewriter m_rewriter;
    act_cache m_unchanged, m_unchanged_proofs;
    unsigned m_steps = 0;
public:
    explicit maximize_bv_sharing_rw(ast_manager& m);
    ast_manager& m() const { return m_rewriter.m(); }
    void operator()(expr* term, expr_ref& result, proof_ref& pr);
    void operator()(expr* term, expr_ref& result) { proof_ref pr(m()); operator()(term, result, pr); }
    unsigned get_num_steps() const { return m_steps; }
    void push_scope() { m_cfg.push_scope(); }
    void pop_scope(unsigned n) { m_cfg.pop_scope(n); }
    void reset() { m_cfg.reset(); }
    void translate(maximize_bv_sharing_rw const& src, ast_translation& tr) { m_cfg.translate(src.m_cfg, tr); }
};
