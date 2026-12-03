/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    seq_solver.h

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
#include "sat/smt/sat_th.h"
#include "sat/smt/arith_value.h"
#include "smt/seq_solver_facet.h"
#include "ast/seq/seq_axioms.h"
#include "model/seq_factory.h"
#include "util/trail.h"

namespace seq {
    class solver_ambient_context;
    using euf::enode;
    using euf::theory_var;
    using sat::literal;
    using sat::literal_vector;
    using sat::bool_var;
    using sat::null_literal;

    /**
     * EUF/SAT adapter driving the same facets as smt::theory_nseq.
     *
     * The search tree is rebuilt at each `check` from the
     * current SAT assignment. Tree dependencies are stored as `unsigned`
     * leaves and mapped back through `m_assumptions` when a tree-level
     * conflict is reported to the SAT core.
     */
    class solver : public euf::th_euf_solver {
        friend class seq::solver_ambient_context;
        class seq_model_value_proc;

        // One outer-context justification backing a single dependency leaf.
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
        arith::arith_value  m_arith_value;
        theory_seq_params m_fparams;
        expr_ref_vector     m_pin; // owns fresh helper terms built while adding constraints

        // Axiomatization of string operations reduced to simpler
        // constraints. The queue is drained eagerly via
        // can_propagate/propagate.
        seq::axioms     m_ax;
        bool m_digits_initialized = false;
        seq::skolem         m_sk; // recognizes internal equality atoms
        expr_ref_vector     m_axioms;      // queue of terms awaiting axiomatization
        obj_hashtable<expr> m_axiom_set;   // dedup guard for m_axioms enqueues
        unsigned            m_axioms_head = 0; // index of first axiom still to add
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
        scoped_ptr<seq::solver_ambient_context> m_ambient;
        // Non-owning handle used to reset per-solve mem_leaf state.
        seq::mem_leaf_split*             m_mem_leaf = nullptr;
        scoped_ptr<seq_factory>           m_factory;
        model_ref m_factory_model;
        obj_map<enode, seq_model_value_proc*> m_model_procs;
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

        // Assumptions required by the current SAT snapshot but not yet
        // assigned true in the ambient context.
        literal_vector m_pending_assumptions;
        literal_vector m_preferred;

        unsigned m_num_conflicts = 0;
        unsigned m_num_final_checks = 0;
        unsigned m_num_letter_refuted = 0;
        unsigned m_num_unhandled = 0;
        unsigned m_num_index_suffix_axioms = 0;
        unsigned m_num_fixed_length_axioms = 0;
        unsigned m_num_stoi_digit_axioms = 0;
        unsigned m_num_stoi_digit_guesses = 0;
        unsigned m_stoi_sat_head_start = 0;

    public:
        solver(euf::solver& ctx);
        ~solver() override;
        bool is_external(bool_var) override { return false; }
        void get_antecedents(literal, sat::ext_justification_idx, literal_vector&, bool) override;
        void asserted(literal lit) override;
        sat::check_result check() override;
        bool unit_propagate() override;
        bool can_propagate() override;
        bool get_case_split(bool_var& var, lbool& phase) override;
        void init_search() override;
        euf::th_solver* clone(euf::solver& ctx) override;
        literal internalize(expr* e, bool sign, bool root) override;
        void internalize(expr* e) override;
        void apply_sort_cnstr(enode* n, sort*) override;
        theory_var mk_var(enode* n) override;
        bool use_diseqs() const override { return true; }
        void new_eq_eh(euf::th_eq const& eq) override;
        void new_diseq_eh(euf::th_eq const& eq) override;
        void relevant_eh(enode* n) override;
        bool is_shared(theory_var v) const override;
        bool is_beta_redex(enode* p, enode* n) const override;
        void init_model() override;
        void finalize_model(model&) override;
        bool add_dep(enode* n, top_sort<enode>& deps) override;
        void add_value(enode* n, model& mdl, expr_ref_vector& values) override;
        bool include_func_interp(func_decl* f) const override { return m_seq.str.is_nth_u(f); }
        std::ostream& display(std::ostream& out) const override;
        std::ostream& display_justification(std::ostream& out, sat::ext_justification_idx idx) const override;
        std::ostream& display_constraint(std::ostream& out, sat::ext_constraint_idx idx) const override;
        void collect_statistics(::statistics& st) const override;
        bool enable_self_propagate() const override { return true; }
    private:
        void push_core() override;
        void pop_core(unsigned n) override;
        bool visit(expr* e) override;
        bool visited(expr* e) override;
        bool post_visit(expr* e, bool sign, bool root) override;
        void assign_literal(bool_var v, bool is_true);
        void register_term(expr* e);
        void new_equality(theory_var v1, theory_var v2);
        void new_disequality(theory_var v1, theory_var v2);
        seq_model_value_proc* mk_model_proc(enode* n);
        void clear_model();
        enode* ensure_enode(expr* e) { return e_internalize(e); }
        enode* get_enode(theory_var v) const { return var2enode(v); }
        expr* get_expr(theory_var v) const { return var2expr(v); }
        literal mk_eq(expr* a, expr* b, bool) {
            // Conflict premises must retain their SAT atoms, even for distinct values.
            expr_ref eq(m.mk_eq(a, b), m);
            return mk_literal(eq);
        }
        void add_axiom_clause(expr_ref_vector const& clause, proof* pr = nullptr);
        void add_axiom_clause(expr_ref_vector const& clause, symbol const&);
        void add_axiom_clause(unsigned n, literal const* clause, proof* pr);
        bool has_literal(expr* e) const;
        void prefer(literal lit);
        void ensure_digits();
        bool check_characters();
        bool bound(expr* e, rational& value, bool lower);

        // helpers
        void report_conflict(seq::eq_tree::dep_tracker dep, proof* pr = nullptr);
        unsigned mk_dep(assumption const& a);
        void pin(expr* e);
        void propagate();
        void enqueue_axiom(expr* e);
        void dequeue_axiom(expr* e);

        // Forward relevant assigned literals into solver_facet's backend,
        // skipping quantified formulas and sequence-theory atoms handled by assign_eh.
        // The cursor is trailed so backtracking replays literals in sync
        // with solver_facet's backend scopes.
        void flush_assigned_literals();
        bool assume_shared_equalities();
        expr_ref_vector tokenize(seq::eq_tree::dep_tracker& dep, expr* e);
        proof_ref mk_facet_proof(expr* input, expr* fact, char const* rule);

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

    };

}
