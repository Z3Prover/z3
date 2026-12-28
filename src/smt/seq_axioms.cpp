/*++
Copyright (c) 2011 Microsoft Corporation

Module Name:

    seq_axioms.cpp

Abstract:

    Axiomatize string operations that can be reduced to 
    more basic operations. These axioms are kept outside
    of a particular solver: they are mainly solver independent.

Author:

    Nikolaj Bjorner (nbjorner) 2020-4-16

Revision History:

--*/

#include "ast/ast_pp.h"
#include "ast/ast_util.h"
#include "ast/ast_ll_pp.h"
#include "smt/seq_axioms.h"
#include "smt/smt_context.h"

using namespace smt;

seq_axioms::seq_axioms(theory& th, th_rewriter& r):
    th(th),
    m_rewrite(r),
    m(r.m()),
    a(m),
    seq(m),
    m_sk(m, r),
    m_ax(r),
    m_digits_initialized(false)
{
    std::function<void(expr_ref_vector const&)> _add_clause = [&](expr_ref_vector const& c) { add_clause(c); };
    std::function<void(expr*)> _set_phase = [&](expr* e) { set_phase(e); };
    std::function<void(void)> _ensure_digits = [&]() { ensure_digit_axiom(); };
    m_ax.set_add_clause(_add_clause);
    m_ax.set_phase(_set_phase);
    m_ax.set_ensure_digits(_ensure_digits);
}

literal seq_axioms::mk_eq(expr* a, expr* b) {
    return th.mk_eq(a, b, false);
}

literal seq_axioms::mk_literal(expr* _e) {
    expr_ref e(_e, m);
    if (m.is_not(_e, _e)) 
        return ~mk_literal(_e);
    if (m.is_eq(e))
        return mk_eq(to_app(e)->get_arg(0), to_app(e)->get_arg(1));
    if (a.is_arith_expr(e)) 
        m_rewrite(e);
    th.ensure_enode(e);
    return ctx().get_literal(e);
}

void seq_axioms::set_phase(expr* e) {
    literal lit = mk_literal(e);
    ctx().force_phase(lit);
}


void seq_axioms::add_clause(expr_ref_vector const& clause, proof* pr) {
    // Rewriting and internalizing a published axiom must finish together.
    scoped_suspend_rlimit suspend(m.limit());
    proof_ref source(pr, m);
    if (m.proofs_enabled() && !source && m_clause_rule != symbol::null) {
        expr_ref fact(mk_or(clause), m);
        source = seq.mk_proof(m_clause_rule, 0, nullptr, fact);
    }
    // Internalization may recursively generate axioms from a different rule.
    flet<symbol> rule(m_clause_rule, symbol::null);
    expr* a = nullptr, *b = nullptr;
    if (false && clause.size() == 1 && m.is_eq(clause[0], a, b)) {
        enode* n1 = th.ensure_enode(a);
        enode* n2 = th.ensure_enode(b);
        justification* js =
            ctx().mk_justification(
                ext_theory_eq_propagation_justification(
                    th.get_id(), ctx(), 0, nullptr, 0, nullptr, n1, n2));
        ctx().assign_eq(n1, n2, eq_justification(js));
        return;
    }
    literal lits[5] = { null_literal, null_literal, null_literal, null_literal, null_literal };
    unsigned idx = 0;
    for (expr* e : clause) {
        literal lit = mk_literal(e);
        if (lit == true_literal)
            return;
        if (lit != false_literal)
            lits[idx++] = mk_literal(e);
        SASSERT(idx <= 5);
    }
    if (m.proofs_enabled() && source) {
        for (unsigned i = 0; i < idx; ++i)
            if (ctx().get_assignment(lits[i]) == l_true && ctx().get_assign_level(lits[i]) == 0)
                return;
        for (unsigned i = 0; i < idx; ++i)
            ctx().mark_as_relevant(lits[i]);
        add_axiom_clause(idx, lits, source);
    }
    else
        add_axiom(lits[0], lits[1], lits[2], lits[3], lits[4]);
}

proof_ref seq_axioms::mk_itos_coherence_clause(expr* e, rational const& value, expr_ref_vector& clause) {
    m_ax.mk_itos_coherence_clause(e, value, clause);
    proof_ref pr(m);
    if (m.proofs_enabled()) {
        expr_ref fact(mk_or(clause), m);
        pr = seq.mk_proof(symbol("seq-itos-coherence"), 0, nullptr, fact);
    }
    return pr;
}

void seq_axioms::add_axiom_clause(unsigned num_lits, literal* lits, proof* pr) {
    if (m.proofs_enabled() && pr) {
        proof_ref source(pr, m);
        // ctx().mk_clause drops repeated literals, so the normalized fact
        // lists each literal once.
        expr_ref_vector disjuncts(m);
        for (unsigned i = 0; i < num_lits; ++i) {
            if (std::find(lits, lits + i, lits[i]) != lits + i)
                continue;
            expr* atom = ctx().bool_var2expr(lits[i].var());
            disjuncts.push_back(lits[i].sign() ? m.mk_not(atom) : atom);
        }
        expr_ref fact(mk_or(disjuncts), m);
        if (m.get_fact(source) != fact) {
            proof* parents[] = {source.get()};
            source = seq.mk_proof(symbol("seq-axiom-normalize"), 1, parents, fact);
        }
        ctx().mk_clause(num_lits, lits, ctx().mk_justification(justification_proof_wrapper(ctx(), source)), CLS_TH_AXIOM);
    }
    else
        ctx().mk_th_axiom(th.get_id(), num_lits, lits);
}


/**
   Bridge character digits to integers.
*/

void seq_axioms::ensure_digit_axiom() {
    if (!m_digits_initialized) {
        for (unsigned i = 0; i < 10; ++i) {
            expr_ref cnst(seq.mk_char('0'+i), m);
            expr_ref digit(m_sk.mk_digit2int(cnst), m);
            expr_ref value(a.mk_int(i), m);
            if (m.proofs_enabled()) {
                expr_ref_vector clause(m);
                clause.push_back(m.mk_eq(digit, value));
                flet<symbol> rule(m_clause_rule, symbol("seq-digit-to-int"));
                add_clause(clause);
            }
            else
                add_axiom(mk_eq(digit, value));
        }
        ctx().push_trail(value_trail<bool>(m_digits_initialized));
        m_digits_initialized = true;
    }
}


