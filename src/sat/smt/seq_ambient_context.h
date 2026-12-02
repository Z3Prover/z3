/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    seq_ambient_context.h

Abstract:

    Sequence facet ambient context backed by the EUF/SAT solver.

Author:

    Nikolaj Bjorner (nbjorner) 2026

--*/
#pragma once

#include "ast/seq/seq_ambient_context.h"
#include "ast/seq/seq_eq_facet.h"
#include "sat/smt/seq_solver.h"
#include "sat/smt/euf_solver.h"
#include "sat/sat_solver.h"

namespace seq {

    class solver_ambient_context : public ambient_context_i<eq_tree::dep_tracker> {
        seq::solver& m_th;
    public:
        explicit solver_ambient_context(seq::solver& th)
            : ambient_context_i<eq_tree::dep_tracker>(th.m, th.m_seq), m_th(th) {}

        bool lower_bound(expr* e, rational& lo, eq_tree::dep_tracker& dep, bool track = true) override {
            dep = nullptr;
            if (!m_th.lower_bound(e, lo))
                return false;
            if (!track)
                return true;
            expr_ref value(m_th.m_autil.mk_int(lo), m);
            expr_ref bound(m_th.m_autil.mk_ge(e, value), m);
            if (m.proofs_enabled() && !m_th.m_proof_context.contains(bound))
                m_th.m_proof_context.push_back(bound);
            if (m.proofs_enabled())
                m_th.m_tree.dep_mgr().add_premise(m.mk_hypothesis(bound));
            dep = add_conditional_dep(bound, true);
            return true;
        }

        bool upper_bound(expr* e, rational& hi, eq_tree::dep_tracker& dep, bool track = true) override {
            dep = nullptr;
            if (!m_th.upper_bound(e, hi))
                return false;
            if (!track)
                return true;
            expr_ref value(m_th.m_autil.mk_int(hi), m);
            expr_ref bound(m_th.m_autil.mk_le(e, value), m);
            if (m.proofs_enabled() && !m_th.m_proof_context.contains(bound))
                m_th.m_proof_context.push_back(bound);
            if (m.proofs_enabled())
                m_th.m_tree.dep_mgr().add_premise(m.mk_hypothesis(bound));
            dep = add_conditional_dep(bound, true);
            return true;
        }

        bool current_value(expr* e, rational& v) override {
            return m_th.get_num_value(e, v);
        }

        theory_seq_params const& fparams() const override { return m_th.m_fparams; }

        eq_tree::dep_tracker literal_if_false(expr* e) override {
            if (!m_th.has_literal(e))
                return nullptr;
            sat::literal lit = m_th.ctx.expr2literal(e);
            if (m_th.ctx.s().value(lit) != l_false)
                return nullptr;
            return add_conditional_dep(m.mk_not(e), true);
        }

        void add_diseq_axiom(expr*, expr*) override {
            // No-op: no standalone axiom-injection entry point distinct from
            // theory_nseq's ordinary disequality propagation.
        }

        // Reuse seq_axioms' ordinary clause-to-theory-axiom path.
        void add_axiom(expr_ref_vector const& clause, proof* pr = nullptr) override {
            m_th.add_axiom_clause(clause, pr);
        }

        trail_stack& trail() override { return m_th.m_tree.trail(); }

    protected:
        eq_tree::dep_tracker mk_leaf_dep(unsigned idx) const override {
            return m_th.m_tree.dep_mgr().mk_leaf(idx);
        }
    };

} // namespace seq
