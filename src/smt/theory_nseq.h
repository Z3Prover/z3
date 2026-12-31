/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    theory_nseq.h

Abstract:

    Theory plugin for string and sequence constraints driven by the
    modular `stx::search_tree` engine and the facets under `ast/seq`.

Author:

    Nikolaj Bjorner (nbjorner) 2026
    Clemens Eisenhofer 2026
    Margus Veanes 2026

--*/
#pragma once

#include "ast/seq_decl_plugin.h"
#include "ast/arith_decl_plugin.h"
#include "ast/rewriter/seq_rewriter.h"
#include "ast/rewriter/th_rewriter.h"
#include "ast/expr_substitution.h"
#include "ast/seq/seq_eq_facet.h"
#include "ast/seq/seq_power_facet.h"
#include "ast/seq/seq_mem_facet.h"
#include "ast/seq/seq_monadic.h"
#include "ast/seq/seq_ncontains_facet.h"
#include "ast/seq/seq_replace_all_facet.h"
#include "ast/seq/seq_req_facet.h"
#include "ast/seq/seq_lex_facet.h"
#include "ast/seq/seq_stoi_facet.h"
#include "ast/seq/seq_ho_facet.h"
#include "ast/seq/seq_proof.h"
#include "ast/seq/seq_regex_live.h"
#include "smt/smt_theory.h"
#include "smt/smt_arith_value.h"
#include "smt/seq_solver_facet.h"
#include "smt/seq_axioms.h"
#include "model/seq_factory.h"
#include "util/trail.h"

namespace seq {
    class theory_nseq_ambient_context;
}

namespace smt {

    /**
     * `smt::theory` subclass driving `seq::eq_tree`.
     *
     * The search tree is rebuilt at each `final_check_eh` from the
     * current SMT assignment. Tree dependencies are stored as `unsigned`
     * leaves and mapped back through `m_assumptions` when a tree-level
     * conflict is reported to the SMT core.
     */
    class theory_nseq : public theory {
        friend class seq::theory_nseq_ambient_context;
        class seq_model_value_proc;

        // One SMT-level justification backing a single dependency leaf.
        // Equality and disequality assumptions are represented by enodes;
        // the corresponding equality literal is internalized lazily only
        // if it is needed in a conflict clause.
        struct assumption {
            enode* n1 = nullptr, *n2 = nullptr;
            bool is_diseq = false;
            literal lit = null_literal;
            assumption() = default;
            assumption(enode* n1, enode* n2, bool is_diseq = false) : n1(n1), n2(n2), is_diseq(is_diseq) {}
            assumption(literal lit) : lit(lit) {}
        };

        seq_util           m_seq;
        arith_util          m_autil;
        seq_rewriter        m_rewriter;
        th_rewriter         m_th_rewriter; // normalize arithmetic terms before querying m_arith_value
        arith_value         m_arith_value;
        expr_ref_vector     m_pin; // owns fresh helper terms built while adding constraints

        // Axiomatization of string operations reduced to simpler
        // constraints. The queue is drained eagerly via
        // can_propagate/propagate.
        smt::seq_axioms     m_ax;
        seq::skolem         m_sk; // recognizes internal equality atoms
        expr_ref_vector     m_axioms;      // queue of terms awaiting axiomatization
        obj_hashtable<expr> m_axiom_set;   // dedup guard for m_axioms enqueues
        // The reduction guards (see is_reduction_guard) among the terms that
        // the negative containments at the root negate. Filled by
        // search_equal_lengths for the time of its search.
        obj_hashtable<expr> m_reduction_guards;
        // Search nodes that search_equal_lengths and the searches under a
        // length guard have used so far. The other node budgets do not count them.
        unsigned            m_num_equal_search_nodes = 0;
        unsigned            m_axioms_head = 0; // index of first axiom still to add
        ptr_vector<enode>   m_nth_u;           // seq.nth_u terms that E-matching may need
        unsigned            m_nth_u_head = 0;  // index of the first one that propagate() has not marked yet
        bool                m_word_dirty = false;
        expr_ref_vector     m_ubv_strings;     // relevant ubv2s terms
        obj_hashtable<expr> m_ubv_done;        // ubv2s terms with added axioms
        obj_hashtable<expr> m_fixed_length_guards;
        obj_hashtable<expr> m_itos_guards;

        // Index of the first assigned literal not yet forwarded to
        // flush_assigned_literals(). Trailed so backtracking rewinds it.
        unsigned            m_lits_qhead = 0;

        seq::eq_tree                     m_tree;
        seq::proof_tracker               m_proofs;
        expr_ref_vector                  m_proof_context;
        seq::eq_tree::node*              m_root = nullptr;
        seq::sub_solver             m_solver;
        scoped_ptr<seq::theory_nseq_ambient_context> m_ambient;
        // Non-owning handle used to reset per-solve mem_leaf state.
        seq::mem_leaf_split*             m_mem_leaf = nullptr;
        // Non-owning; null until a search needs it (see search_equal_lengths).
        seq::ncontains_equal_split*      m_ncontains_equal = nullptr;
        seq_factory*                     m_factory = nullptr; // owned by the model's plugin_manager once registered
        obj_map<expr, expr*>             m_model_subst;
        // Keeps witness terms referenced by m_model_subst alive.
        expr_ref_vector                  m_model_pin;

        // Counter for distinct marker characters used in fresh model values.
        unsigned                         m_next_fresh_len_marker = 0;

        // Facet ids live in m_ambient; plugins are owned by m_tree.

        // Constraints are fed into facets as soon as the SMT core reports
        // them. Facet state and m_assumptions are trailed with the shared
        // SMT trail stack.
        vector<assumption> m_assumptions;
        // With proofs, the fact of each assumption, as the proof context
        // states it; trailed with m_assumptions.
        expr_ref_vector m_assumption_facts;

        // Assumptions required by the current SAT snapshot but not yet
        // assigned true in the ambient context.
        literal_vector m_pending_assumptions;

        // Proposal of the lengths of a leaf that value() does not have:
        // - It is made when the leaf is about to be accepted, a term is open
        //   (mk_value has to choose its value) and arithmetic has another
        //   length for one of the terms. At most 8 proposals per check. It also
        //   has the lengths on which they agree, so that these stay.
        // - Its bounds hang on a guard, a fresh atom that occurs nowhere else.
        //   The names are counted over all checks, because clauses with old
        //   guards can live on, and a refuted one would refute the proposal.
        //   They are created when the guard is assigned true, one scope above
        //   the assignment for which the leaf was found.
        // - Every bound contains m_length_zero, a fresh constant of this
        //   proposal that is 0 under the guard. A fact from somewhere else
        //   never has the same atom, so ignoring the bounds of a withdrawn
        //   proposal cannot hide one from the search.
        // - Under the guard a search has 256 nodes, and there are at most 4.
        //   If they find no leaf that arithmetic agrees with, the proposal is
        //   withdrawn: a clause refutes the guard and goes back to the
        //   assignment before it.
        // - Without the guard the first leaf is accepted as it was, if the
        //   facts and obligations that it was found for still cover the
        //   present ones. Otherwise it is dropped and the search goes on.
        expr_ref m_length_guard{m};
        expr_ref_vector m_proposed_bounds{m};
        expr_ref m_length_zero{m};
        bool m_leaf_is_kept = false;
        scoped_ptr<seq::eq_tree::node> m_kept_leaf; // the first leaf; null while m_tree still has it
        obj_hashtable<expr> m_leaf_facts;
        unsigned m_num_leaf_obligations = 0;
        expr_ref_vector m_leaf_fact_refs{m};
        unsigned m_num_guarded_searches = 0;   // since the last proposal
        unsigned m_num_length_guards = 0;    // for fresh names
        unsigned m_num_length_proposals = 0; // in the current search

        unsigned m_num_conflicts = 0;
        unsigned m_num_final_checks = 0;
        unsigned m_num_letter_refuted = 0;
        unsigned m_num_unhandled = 0;
        unsigned m_num_index_suffix_axioms = 0;
        unsigned m_num_fixed_length_axioms = 0;
        unsigned m_num_stoi_digit_axioms = 0;
        unsigned m_num_stoi_digit_guesses = 0;
        unsigned m_num_equal_searches = 0;
        unsigned m_stoi_sat_head_start = 0;

        // required virtual methods
        bool internalize_atom(app* atom, bool gate_ctx) override;
        bool internalize_term(app* term) override;
        void apply_sort_cnstr(enode* n, sort* s) override;
        theory_var mk_var(enode* n) override;
        void new_eq_eh(theory_var v1, theory_var v2) override;
        void new_diseq_eh(theory_var v1, theory_var v2) override;
        theory* mk_fresh(context* new_ctx) override;
        void display(std::ostream& out) const override;

        // optional overrides
        void init() override;
        void init_search_eh() override;
        void assign_eh(bool_var v, bool is_true) override;
        void relevant_eh(expr* n) override;
        bool can_propagate() override;
        void propagate() override;
        final_check_status final_check_eh(unsigned) override;
        void push_scope_eh() override;
        void pop_scope_eh(unsigned num_scopes) override;
        void collect_statistics(::statistics& st) const override;
        bool is_shared(theory_var v) const override;
        bool is_beta_redex(enode* parent, enode* argument) const override;
        void init_model(model_generator& mg) override;
        void finalize_model(model_generator& mg) override;
        model_value_proc* mk_value(enode* n, model_generator& mg) override;
        bool include_func_interp(func_decl* f) override { return m_seq.str.is_nth_u(f); }

        // Build models from the SAT snapshot left by the search tree.
        bool build_models() const override { return true; }

        char const* get_name() const override { return "nseq"; }

        // helpers
        void report_conflict(seq::eq_tree::dep_tracker dep, proof* pr = nullptr);
        unsigned mk_dep(assumption const& a);
        expr_ref assumption_fact(assumption const& a);
        void pin(expr* e) { m_pin.push_back(e); ctx.push_trail(push_back_vector(m_pin)); }
        void enqueue_axiom(expr* e);
        void dequeue_axiom(expr* e);
        // True if the str.contains term `atom` states the case "the pattern
        // does not occur" of a str.replace, str.indexof or seq.last_indexof
        // term that the context has now. The answer depends on the terms
        // and equalities of the context, not on the order in which it got
        // them.
        bool is_reduction_guard(expr* atom);
        void mark_word_dirty();

        // Forward relevant assigned literals into solver_facet's backend,
        // skipping quantified formulas and sequence-theory atoms handled by assign_eh.
        // The cursor is trailed so backtracking replays literals in sync
        // with solver_facet's backend scopes.
        void flush_assigned_literals();
        // Give one assigned literal to solver_facet's backend at the root.
        // True if the backend got a new constraint.
        bool add_root_literal(literal lit);
        // `lit` is an assumption of a leaf that the context has assigned
        // false. Give its negation to the root if it is a single literal
        // for the backend.
        void add_rejected_assumption(literal lit);
        final_check_status accept_leaf();
        void get_open_terms(expr_ref_vector& lengths, ptr_vector<enode>& classes);
        bool is_defined_length(expr* len) const;
        bool propose_leaf_lengths();
        bool is_length_guard(expr* e) const;
        bool is_withdrawn_bound(expr* atom);
        void add_common_lengths(vector<std::pair<expr*, rational>>& proposal);
        bool has_length_guard();
        void withdraw_leaf_lengths();
        void assign_proposed_bounds(literal guard);
        unsigned num_obligations();
        void keep_leaf();
        bool accept_kept_leaf();
        expr_ref leaf_fact(assumption const& a);
        bool assume_shared_equalities();
        // With `used`, the proofs of the substitutions applied are added to it.
        expr_ref_vector tokenize(seq::eq_tree::dep_tracker& dep, expr* e, proof_ref_vector* used = nullptr);
        // Without `used`, the proof cites the input alone.
        proof_ref mk_facet_proof(expr* input, expr* fact, char const* rule, proof_ref_vector const* used = nullptr);

        // Propagate e1 = e2 into the SMT core, justified by `lit`.
        bool propagate_eq(literal lit, expr* e1, expr* e2);

        bool get_num_value(expr* e, rational& val);
        bool lower_bound(expr* e, rational& lo);
        bool upper_bound(expr* e, rational& hi);

        // Ask stoi_facet to instantiate any newly enabled coherence axioms.
        bool check_stoi_coherence();
        bool check_itos_coherence();
        bool branch_stoi_digit(bool stalled = false);
        bool check_fixed_length(expr* e, bool instantiate);
        bool check_fixed_lengths(bool instantiate = true);

        // After a search of `first_search_nodes` nodes that answered
        // unknown: search again with the completion step that compares the
        // lengths in retained negative containments, and put the result in
        // `res`. False, without a search, if no retained containment
        // qualifies for that step.
        bool search_equal_lengths(stx::search_result& res, unsigned first_search_nodes);
        // The context decides a bound of a term against a numeral with the
        // phase that a leaf requests. It decides a comparison of two terms,
        // and the negation of a bound, through such a bound, which has the
        // phase of the arithmetic model. Returns the bound for an integer
        // comparison `e`, and `e` otherwise.
        expr_ref mk_decidable_bound(expr* e);
        bool add_index_suffix_axiom(expr* e);
        void add_ubv_string(expr* e);
        bool check_ubv_strings();
        bool add_ho_eq(expr* lhs, expr* rhs, expr* premise, proof* pr);
        bool find_ho_elaboration(expr* term, expr*& elaboration) const;
        bool is_ho_input(expr* term) const;
        bool propagate_ho_witness(expr* term);
        void ensure_length_var(expr* e);
        void ensure_length_var_single(expr* e);
        void enforce_length_coherence(expr* lhs, expr* rhs);

    public:
        theory_nseq(context& ctx);
        ~theory_nseq() override = default;
    };

}
