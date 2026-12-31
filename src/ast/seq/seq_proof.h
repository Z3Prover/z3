/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    seq_proof.h

Abstract:

    Domain proof DAG for sequence search. Refutations are conditional on
    fact-level derivations with scoped branch closure.

    append_facts()/collect_proofs() (seq_proof.cpp) are the one place
    that has to know, per concrete facet kind, what its active
    constraints mean as a fact and where their justification proofs
    live - facet_i itself stays facet-agnostic (see stx_search_tree.h),
    so this cannot be a virtual method on it without pulling
    proof-specific knowledge into every facet. Adding a new facet kind
    to the search means adding a case to both.

--*/
#pragma once

#include "ast/seq/seq_eq_facet.h"
#include "util/obj_hashtable.h"
#include <functional>
#include <memory>
#include <vector>

namespace seq {

    class mem_facet;
    struct view;

    class proof_tracker : public eq_tree::proof_tracker_i {
        struct frame {
            expr_ref m_initial;
            proof_ref_vector m_premises;
            // External premises in first-seen order, and a hypothesis for
            // each. m_context_set holds the same facts.
            expr_ref_vector m_context;
            obj_hashtable<expr> m_context_set;
            proof_ref_vector m_hypotheses;
            // External facts whose hypotheses the frame's steps cite.
            expr_ref_vector m_cited;
            symbol m_incoming;
            bool m_complete = true;
            // Core closures (see project()). The choices of the split step
            // that created the frame, with their dependencies; the steps
            // that derive false at the frame; and the refutations of its
            // children. A child that refutes the frame without its own
            // choices is the frame's refutation, without a split.
            proof_ref_vector m_choices;
            svector<eq_tree::dep_tracker> m_choice_deps;
            proof_ref_vector m_false_steps;
            proof_ref_vector m_branches;
            proof_ref_vector m_refutation;
            bool m_refuted = false;
            // A step of the frame or of an ancestor lists every source, or
            // a child has a full closure: the frame needs a full closure.
            bool m_full = false;

            frame(ast_manager& m, expr* state, char const* rule) :
                m_initial(state, m), m_premises(m), m_context(m), m_hypotheses(m), m_cited(m),
                m_incoming(rule ? symbol(rule) : symbol::null), m_choices(m), m_false_steps(m),
                m_branches(m), m_refutation(m) {}
        };

    public:
        struct stats {
            // Closures over the full state and over a dependency core.
            unsigned m_full_frames = 0;
            unsigned m_projected_frames = 0;
            // Searches whose root closure is over a dependency core.
            unsigned m_core_closures = 0;
            // Frames refuted by a child that needs none of its choices.
            unsigned m_direct_refutations = 0;
            // Choices that a core closure leaves out.
            unsigned m_pruned_choices = 0;
            // Branches whose choices conflict before the branch begins.
            unsigned m_aborted_branches = 0;
        };

    private:

        ast_manager& m;
        seq_util u;
        proof_manager& m_dm;
        proof_ref m_proof;
        // Built from m_root_state and m_context when read; see get_fact().
        mutable expr_ref m_fact;
        mutable bool m_fact_stale = false;
        expr_ref m_root_state;
        std::function<void(expr_ref_vector&)> m_context_facts;
        // External premises of the whole search; m_context_set holds the
        // same facts.
        expr_ref_vector m_context;
        obj_hashtable<expr> m_context_set;
        std::vector<std::unique_ptr<frame>> m_stack;
        proof_ref_vector m_pending;
        svector<proof_manager::step_info> m_pending_info;
        expr_ref_vector m_pending_cited;
        proof_ref_vector m_inputs;
        // Cited external facts that no closure discharged; see close_cited().
        unsigned m_cited_outside = 0;
        // The fact of a leaf of a dependency, nullptr for an internal leaf;
        // see set_leaf_facts().
        std::function<expr*(unsigned)> m_leaf_facts;
        // The root closure is over a dependency core; see get_fact().
        bool m_core = false;
        // The step in progress is a split step.
        bool m_branch_step = false;
        stats m_stats;

        expr_ref snapshot(eq_tree::node const& n);
        expr_ref conditional_state(expr* state, expr_ref_vector const& context) const;
        void refresh_fact() const;
        void collect_context(eq_tree::node const& n, frame& f);
        void add_context(expr* fact, frame& f);
        void collect_proofs(eq_tree::node const& n, proof_ref_vector& proofs);
        void add_sources(eq_tree::node const& n);
        void close_cited(frame& f, bool root);
        bool project(eq_tree::node const& n, frame& f, bool root);
        void append_facts(stx::facet_i const& f, expr_ref_vector& facts);
        void append_equality(expr_ref_vector const& lhs, expr_ref_vector const& rhs,
                             bool equality, expr_ref_vector& facts);
        sort* side_sort(expr_ref_vector const& lhs, expr_ref_vector const& rhs);

    public:
        proof_tracker(ast_manager& m, proof_manager& dm);
        // Called at each begin(), after each reported propagation, and at
        // each end(), with a fresh empty output vector. May return a delta
        // or cumulative facts: AST-identical facts are deduplicated. Output
        // must include the external premises needed by the preceding step,
        // including newly discovered ambient dependencies. Each fact must
        // be eligible as an enclosing-context theorem premise, NOT a
        // branch-only guard, fresh branch definition, or backend assumption
        // literal. The caller must discharge the final get_fact(), including
        // these external premises. Branch guards/definitions stay in facets
        // and are discharged only by named split closures.
        // An ambient context requires an explicit callback; an empty output
        // is valid if the step needs no additional external premises.
        // Configure outside an active search. reset() retains the callback
        // but clears all captured facts, proofs, and frames.
        void set_context_facts(std::function<void(expr_ref_vector&)> callback) {
            m_context_facts = std::move(callback);
        }
        // Maps a leaf value of a dependency to the external fact that the
        // leaf stands for, and to nullptr for a leaf without one. With this
        // callback a refuted frame whose steps track their dependencies
        // closes over the facts of its conflict dependency and the choices
        // that it covers, not over the full state. Configure outside an
        // active search; reset() retains it.
        void set_leaf_facts(std::function<expr*(unsigned)> callback) {
            m_leaf_facts = std::move(callback);
        }
        void reset() override;
        void begin(eq_tree::node const& n, char const* rule) override;
        void start_step(eq_tree::node const& n, char const* rule, bool branch) override;
        void finish_step(eq_tree::node const& n, char const* rule, bool committed) override;
        void propagate(eq_tree::node const& n, char const* rule) override;
        void end(eq_tree::node const& n, stx::search_result result) override;

        // Borrowed pointers. The proof survives until reset()/root begin();
        // the fact can change at the next callback, so retain an expr_ref
        // when keeping an earlier version across callbacks.
        // get_fact() is root facet state AND the union of external premises
        // observed so far; it can grow at each callback. For unsat, get_proof()
        // concludes get_fact() => false. No proof is published for sat,
        // unknown, or depth cutoff; their captured facts last until reset().
        // When core_mode() holds after an unsat search, get_fact() is instead
        // the conjunction of the facts of the leaves of the root's conflict
        // dependency (see set_leaf_facts()), and get_proof() needs no input
        // proofs.
        proof* get_proof() const { return m_proof.get(); }
        expr* get_fact() const { refresh_fact(); return m_fact.get(); }
        bool core_mode() const { return m_core; }
        void append_input_proofs(proof_ref_vector& proofs) const;
        // External facts that steps cite but that neither a closure nor
        // the root fact discharges, summed over all searches. Each is an
        // open hypothesis of a search proof.
        unsigned num_cited_outside() const { return m_cited_outside; }
        // Summed over all searches.
        stats const& get_stats() const { return m_stats; }
    };

}
