/*++
Copyright (c) 2011 Microsoft Corporation

Module Name:

    seq_axioms.h

Abstract:

    Axiomatize string operations that can be reduced to 
    more basic operations.

Author:

    Nikolaj Bjorner (nbjorner) 2020-4-16

Revision History:

--*/
#pragma once

#include "ast/seq_decl_plugin.h"
#include "ast/arith_decl_plugin.h"
#include "ast/rewriter/th_rewriter.h"
#include "ast/seq/seq_skolem.h"
#include "ast/seq/seq_axioms.h"
#include "smt/smt_theory.h"
#include "util/util.h"

namespace smt {

    class seq_axioms {
        theory&        th;
        th_rewriter&   m_rewrite;
        ast_manager&   m;
        arith_util     a;
        seq_util       seq;
        seq::skolem    m_sk;
        seq::axioms    m_ax;
        bool           m_digits_initialized;
        symbol         m_clause_rule;

        context& ctx() { return th.get_context(); }
        literal mk_eq(expr* a, expr* b);
        literal mk_literal(expr* e);
        void add_axiom(literal l1, literal l2 = null_literal, literal l3 = null_literal, 
                       literal l4 = null_literal, literal l5 = null_literal) { add_axiom5(l1, l2, l3, l4, l5); }

        void ensure_digit_axiom();
        void add_clause(expr_ref_vector const& lits, proof* pr = nullptr);
        void set_phase(expr* e);

    public:

        seq_axioms(theory& th, th_rewriter& r);

        // we rely on client to supply the following functions:
        std::function<void(literal l1, literal l2, literal l3, literal l4, literal l5)> add_axiom5;

        void add_suffix_axiom(expr* n) {
            flet<symbol> rule(m_clause_rule, symbol("seq-suffix"));
            m_ax.suffix_axiom(n);
        }
        void add_prefix_axiom(expr* n) {
            flet<symbol> rule(m_clause_rule, symbol("seq-prefix"));
            m_ax.prefix_axiom(n);
        }
        void add_extract_axiom(expr* n) {
            flet<symbol> rule(m_clause_rule, symbol("seq-extract"));
            m_ax.extract_axiom(n);
        }
        void add_indexof_axiom(expr* n) {
            flet<symbol> rule(m_clause_rule, symbol("seq-indexof"));
            m_ax.indexof_axiom(n);
        }
        void add_last_indexof_axiom(expr* n) {
            flet<symbol> rule(m_clause_rule, symbol("seq-last-indexof"));
            m_ax.last_indexof_axiom(n);
        }
        void add_replace_axiom(expr* n) {
            flet<symbol> rule(m_clause_rule, symbol("seq-replace"));
            m_ax.replace_axiom(n);
        }
        void add_at_axiom(expr* n) {
            flet<symbol> rule(m_clause_rule, symbol("seq-at"));
            m_ax.at_axiom(n);
        }
        void add_nth_axiom(expr* n) {
            flet<symbol> rule(m_clause_rule, symbol("seq-nth"));
            m_ax.nth_axiom(n);
        }
        void add_itos_axiom(expr* n) {
            flet<symbol> rule(m_clause_rule, symbol("seq-itos"));
            m_ax.itos_axiom(n);
        }
        proof_ref mk_itos_coherence_clause(expr* e, rational const& value, expr_ref_vector& clause);
        void add_ho_predicate_axiom(expr* term) {
            flet<symbol> rule(m_clause_rule, symbol("seq-ho-predicate"));
            m_ax.ho_predicate_axiom(term);
        }
        void add_stoi_axiom_re(expr* n) {
            flet<symbol> rule(m_clause_rule, symbol("seq-stoi-language"));
            m_ax.stoi_axiom_re(n);
        }
        void add_stoi_axiom(expr* e, unsigned k) {
            flet<symbol> rule(m_clause_rule, symbol("seq-stoi-unfold"));
            m_ax.stoi_axiom(e, k);
        }
        void add_itos_axiom(expr* s, unsigned k) {
            flet<symbol> rule(m_clause_rule, symbol("seq-itos-unfold"));
            m_ax.itos_axiom(s, k);
        }
        void add_ubv2s_axiom(expr* b, unsigned k) {
            flet<symbol> rule(m_clause_rule, symbol("seq-ubv2s"));
            m_ax.ubv2s_axiom(b, k);
        }
        void add_ubv2s_len_axiom(expr* b, unsigned k) {
            flet<symbol> rule(m_clause_rule, symbol("seq-ubv2s-length"));
            m_ax.ubv2s_len_axiom(b, k);
        }
        void add_ubv2s_len_axiom(expr* b) {
            flet<symbol> rule(m_clause_rule, symbol("seq-ubv2s-length"));
            m_ax.ubv2s_len_axiom(b);
        }
        void add_ubv2ch_axioms(sort* s) {
            flet<symbol> rule(m_clause_rule, symbol("seq-ubv2ch"));
            m_ax.ubv2ch_axiom(s);
        }
        void add_is_digit_axiom(expr* n) {
            flet<symbol> rule(m_clause_rule, symbol("seq-is-digit"));
            m_ax.is_digit_axiom(n);
        }
        void add_str_to_code_axiom(expr* n) {
            flet<symbol> rule(m_clause_rule, symbol("seq-to-code"));
            m_ax.str_to_code_axiom(n);
        }
        void add_str_from_code_axiom(expr* n) {
            flet<symbol> rule(m_clause_rule, symbol("seq-from-code"));
            m_ax.str_from_code_axiom(n);
        }
        void add_unit_axiom(expr* n) {
            flet<symbol> rule(m_clause_rule, symbol("seq-unit"));
            m_ax.unit_axiom(n);
        }
        void add_length_axiom(expr* n) {
            flet<symbol> rule(m_clause_rule, symbol("seq-length"));
            m_ax.length_axiom(n);
        }

        // Publish clauses while retaining their source proof when available.
        void add_axiom_clause(expr_ref_vector const& clause, proof* pr = nullptr) { add_clause(clause, pr); }
        void add_axiom_clause(expr_ref_vector const& clause, symbol const& name) {
            flet<symbol> rule(m_clause_rule, name);
            add_clause(clause);
        }
        void add_axiom_clause(unsigned num_lits, literal* lits, proof* pr = nullptr);

    };

}
