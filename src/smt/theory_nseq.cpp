/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    theory_nseq.cpp

Abstract:

    Implementation of theory_nseq: see theory_nseq.h.

Author:

    Nikolaj Bjorner (nbjorner) 2026
    Clemens Eisenhofer 2026
    Margus Veanes 2026

--*/
#include "smt/theory_nseq.h"
#include "smt/seq_nseq_ambient_context.h"
#include "smt/smt_context.h"
#include "smt/smt_justification.h"
#include "ast/expr_substitution.h"
#include "ast/bv_decl_plugin.h"
#include "smt/smt_model_generator.h"
#include "util/trail.h"
#include "ast/ast_ll_pp.h"
#include <functional>
#include <fstream>

namespace smt {

    // Model-value builder for a seq-sorted enode. Non-literal tokens are
    // recorded as dependencies and spliced back in once their values are
    // available, so shared subterms keep their actual model values.
    class theory_nseq::seq_model_value_proc : public model_value_proc {
        theory_nseq&       th;
        sort*              m_sort;
        // Each slot is either a final literal token or a dependency slot.
        struct slot {
            expr* m_literal = nullptr; // non-null: use this token as-is
            bool  m_is_unit = false;   // true: dependency's value must be wrapped via str.mk_unit
            expr* m_exponent = nullptr;
            bool  m_end_power = false;
        };
        vector<slot>                      m_slots;
        ptr_vector<enode>                 m_dep_enodes;
        svector<bool>                     m_dep_is_unit;
        // Keeps literal tokens alive until mk_value() runs.
        expr_ref_vector                   m_pin;
    public:
        seq_model_value_proc(theory_nseq& th, sort* s) : th(th), m_sort(s), m_pin(th.m) {}

        // Append a token already known to be final.
        void add_literal(expr* t) {
            slot sl;
            sl.m_literal = t;
            m_slots.push_back(sl);
            m_pin.push_back(t);
        }

        // Append a token whose value will be provided later.
        void add_dependency(enode* n, bool is_unit) {
            slot sl;
            sl.m_is_unit = is_unit;
            m_slots.push_back(sl);
            m_dep_enodes.push_back(n);
            m_dep_is_unit.push_back(is_unit);
        }

        void begin_power(expr* exponent) {
            slot sl;
            sl.m_exponent = exponent;
            m_slots.push_back(sl);
            m_pin.push_back(exponent);
        }

        void end_power() {
            slot sl;
            sl.m_end_power = true;
            m_slots.push_back(sl);
        }

        void get_dependencies(buffer<model_value_dependency>& result) override {
            for (enode* n : m_dep_enodes)
                result.push_back(model_value_dependency(n));
        }

        app* mk_value(model_generator& mg, expr_ref_vector const& values) override {
            SASSERT(values.size() == m_dep_enodes.size());
            ast_manager& m = th.m;
            expr_ref_vector final_toks(m);
            // Merge runs of constant tokens into one string literal.
            svector<unsigned> chars;
            auto flush = [&]() {
                if (!chars.empty())
                    final_toks.push_back(th.m_seq.str.mk_string(zstring(chars.size(), chars.data())));
                chars.reset();
            };
            auto add = [&](expr* t) {
                expr_ref_vector units(m);
                th.m_seq.str.get_concat_units(t, units); // flattens concats, splits string literals into units
                for (expr* u : units) {
                    expr* ch = nullptr;
                    unsigned code;
                    if (th.m_seq.str.is_unit(u, ch) && th.m_seq.is_const_char(ch, code))
                        chars.push_back(code);
                    else {
                        flush();
                        final_toks.push_back(u);
                    }
                }
            };
            unsigned j = 0;
            unsigned_vector starts;
            expr_ref_vector exponents(m);
            for (slot const& sl : m_slots) {
                if (sl.m_exponent) {
                    flush();
                    starts.push_back(final_toks.size());
                    exponents.push_back(sl.m_exponent);
                    continue;
                }
                if (sl.m_end_power) {
                    flush();
                    unsigned start = starts.back();
                    expr_ref base(th.m_seq.str.mk_concat(final_toks.size() - start,
                                                        final_toks.data() + start, m_sort), m);
                    expr_ref power(th.m_seq.str.mk_power(base, exponents.back()), m);
                    th.m_th_rewriter(power);
                    final_toks.shrink(start);
                    starts.pop_back();
                    exponents.pop_back();
                    add(power);
                    continue;
                }
                if (sl.m_literal) {
                    add(sl.m_literal);
                    continue;
                }
                expr* v = values.get(j++);
                add(sl.m_is_unit ? th.m_seq.str.mk_unit(v) : v);
            }
            flush();
            expr_ref result(m);
            result = final_toks.empty() ? th.m_seq.str.mk_empty(m_sort)
                                        : th.m_seq.str.mk_concat(final_toks.size(), final_toks.data(), m_sort);
            th.m_factory->add_trail(result);
            return to_app(result);
        }
    };

    theory_nseq::theory_nseq(context& ctx) :
        theory(ctx, ctx.get_manager().mk_family_id("seq")),
        m_seq(m),
        m_autil(m),
        m_rewriter(m),
        m_th_rewriter(m),
        m_arith_value(m),
        m_pin(m),
        m_ax(*this, m_th_rewriter),
        m_sk(m, m_th_rewriter),
        m_axioms(m),
        m_ubv_strings(m),
        m_tree(ctx.get_trail_stack(), m.limit()),
        m_proofs(m, m_tree.dep_mgr()),
        m_proof_context(m),
        m_root(m_tree.mk_root()),
        m_solver(m, m_autil, m_tree.dep_mgr()),
        m_model_pin(m),
        m_assumption_facts(m)
    {
        m_ambient = alloc(seq::theory_nseq_ambient_context, *this);
        m_tree.set_ambient_context(m_ambient.get());
        if (m.proofs_enabled()) {
            m_tree.set_proof_tracker(&m_proofs);
            m_proofs.set_context_facts([this](expr_ref_vector& facts) {
                SASSERT(m_assumption_facts.size() == m_assumptions.size());
                facts.append(m_proof_context);
                facts.append(m_assumption_facts);
            });
            // The facts of the leaves report_conflict turns into literals.
            m_proofs.set_leaf_facts([this](unsigned v) -> expr* {
                if (v & 1)
                    return v / 2 < m_assumption_facts.size() ? m_assumption_facts.get(v / 2) : nullptr;
                return m_ambient->external_conditional_dep_expr(v / 2);
            });
        }

        m_tree.register_facet_bound<seq::eq_facet>(*m_root, [&](stx::facet_id id) { m_ambient->set_eq_id(id); }, m, m_seq, m_tree.dep_mgr());
        m_tree.register_facet_bound<seq::deq_facet>(*m_root, [&](stx::facet_id id) { m_ambient->set_deq_id(id); }, m, m_seq, m_tree.dep_mgr());
        m_tree.register_facet_bound<seq::solver_facet>(*m_root, [&](stx::facet_id id) { m_ambient->set_arith_id(id); }, m, m_seq, m_solver);
        m_tree.register_facet_bound<seq::power_facet>(*m_root, [&](stx::facet_id id) { m_ambient->set_pow_id(id); }, m, m_seq, m_autil, m_tree.dep_mgr());
        m_tree.register_facet_bound<seq::mem_facet>(*m_root, [&](stx::facet_id id) { m_ambient->set_mem_id(id); }, m, m_seq, m_tree.dep_mgr(), m_rewriter, *m_ambient);
        m_tree.register_facet_bound<seq::ncontains_facet>(*m_root, [&](stx::facet_id id) { m_ambient->set_ncontains_id(id); }, m, m_seq, m_tree.dep_mgr());
        m_tree.register_facet_bound<seq::replace_all_facet>(*m_root, [&](stx::facet_id id) { m_ambient->set_replace_all_id(id); }, m, m_tree.dep_mgr());
        m_tree.register_facet_bound<seq::assumption_facet>(*m_root, [&](stx::facet_id id) { m_ambient->set_assumption_id(id); }, m, &m_tree.dep_mgr());
        m_tree.register_facet_bound<seq::req_facet>(*m_root, [&](stx::facet_id id) { m_ambient->set_req_id(id); }, m, m_seq, m_tree.dep_mgr());
        m_tree.register_facet_bound<seq::lex_facet>(*m_root, [&](stx::facet_id id) { m_ambient->set_lex_id(id); }, m, m_seq, m_tree.dep_mgr());
        m_tree.register_facet_bound<seq::stoi_facet>(*m_root, [&](stx::facet_id id) { m_ambient->set_stoi_id(id); }, m, m_seq, m_autil);
        m_tree.register_facet_bound<seq::ho_facet>(
            *m_root,
            [&](stx::facet_id id) { m_ambient->set_ho_id(id); },
            m,
            m_seq,
            m_rewriter,
            [this](expr* lhs, expr* rhs, expr* premise, proof* pr) { return add_ho_eq(lhs, rhs, premise, pr); },
            [this](expr* term, expr*& elaboration) { return find_ho_elaboration(term, elaboration); });
        m_ambient->stoi_facet(*m_root).set_instantiate([this](expr* e, unsigned k) { m_ax.add_stoi_axiom(e, k); });

        // Propagation plugins are owned by m_tree.
        m_tree.add_propagation_plugin(alloc(seq::eq_propagation, m, m_seq));
        m_tree.add_propagation_plugin(alloc(seq::deq_propagation, m, m_seq));
        m_tree.add_propagation_plugin(alloc(seq::arith_propagation, m, m_seq));
        m_tree.add_propagation_plugin(alloc(seq::ho_propagation));
        m_tree.add_propagation_plugin(alloc(seq::power_propagation, m, m_seq, m_autil));
        // Forward proven bounds before membership search can refute a guessed length.
        m_tree.add_propagation_plugin(alloc(seq::mem_var_bounds_propagation, m, m_seq, m_autil, *m_ambient));
        m_tree.add_propagation_plugin(alloc(seq::word_template_propagation, m, m_seq, m_autil));
        m_tree.add_propagation_plugin(alloc(seq::mem_propagation, m, m_seq, m_rewriter, false));
        m_tree.add_propagation_plugin(alloc(seq::ncontains_propagation, m, m_seq, m_autil));
        m_tree.add_propagation_plugin(alloc(seq::replace_all_propagation, m, m_seq));
        m_tree.add_propagation_plugin(alloc(seq::req_propagation, m, m_seq, m_rewriter));
        m_tree.add_propagation_plugin(alloc(seq::lex_propagation, m, m_seq));

        // Split plugins are owned by m_tree. extend_node() dispatches them
        // by iterative deepening on `cost` (try cost 0 across every
        // registered plugin, then cost 1, ...; see split_plugin_i's class
        // comment in stx_search_tree.h for the full contract). Within one
        // cost level, registration order below is the tie-break - and in
        // practice it is often the *only* thing that matters, since most
        // plugins below never consult their own `cost` argument and simply
        // offer a split whenever one is structurally available (only
        // mem_leaf_split and the cost-sorted power family actually vary
        // their answer with `cost`). So, informally, this list is read
        // top-to-bottom as a priority order, grouped by concern:

        // -- Power/exponent splitting --
        m_tree.add_split_plugin(alloc(seq::power_fixed_exp, m, m_seq, m_autil));
        m_tree.add_split_plugin(alloc(seq::eq_approx_split, m, m_seq, m_rewriter));

        // -- Regex-membership splitting (tried before word-equation
        // splitting below). Cheapest/most-conclusive first, narrowest
        // structural special case before the general fallback:
        //   1. mem_parikh_split: cheap length/Parikh refutation-only gate,
        //      never branches.
        //   2. mem_leaf_split: optional (on by default, smt.seq.monadic_leaf),
        //      heavier whole-conjunction decision - tries to settle or
        //      witness *every* active plain membership in one shot via its
        //      own seq::monadic instance, which (3)/(4) below also build on
        //      but drive one membership/one character at a time instead.
        //   3. mem_char_split: cheap, narrow structural case - a known
        //      literal prefix followed by exactly one symbolic character.
        //   4. mem_monadic_split: general fallback, decomposes any one
        //      remaining non-single-variable membership.
        m_tree.add_split_plugin(alloc(seq::mem_parikh_split, m, m_seq));
        m_mem_leaf = alloc(seq::mem_leaf_split, m, m_seq, m_rewriter, *m_ambient);
        m_tree.add_split_plugin(m_mem_leaf);
        m_tree.add_split_plugin(alloc(seq::mem_char_split, m, m_seq, m_rewriter));
        m_tree.add_split_plugin(alloc(seq::mem_monadic_split, m, m_seq, m_rewriter, *m_ambient));

        // -- More power/exponent splitting --
        m_tree.add_split_plugin(alloc(seq::power_split_elim, m, m_seq, m_autil));
        m_tree.add_split_plugin(alloc(seq::power_trichotomy, m, m_seq, m_autil));
        m_tree.add_split_plugin(alloc(seq::power_var_decompose, m, m_seq, m_autil));
        m_tree.add_split_plugin(alloc(seq::power_peel, m, m_seq, m_autil));

        // -- Word-equation splitting (interleaved with more power/regex
        // splitting below, since those can themselves spawn new word
        // equations that this family should then get a chance to simplify
        // before the next heavier regex split is tried) --
        m_tree.add_split_plugin(alloc(seq::eq_split, m, m_seq));
        m_tree.add_split_plugin(alloc(seq::power_gpower_intro, m, m_seq, m_autil));
        m_tree.add_split_plugin(alloc(seq::word_eq_split, m, m_seq));
        m_tree.add_split_plugin(alloc(seq::power_split, m, m_seq, m_autil));
        m_tree.add_split_plugin(alloc(seq::power_peel_mem, m, m_seq, m_autil));

        // -- Other facets: replace_all / ncontains / lex / model
        // completion / disequality splitting --
        m_tree.add_split_plugin(alloc(seq::replace_all_split, m, m_seq));
        m_tree.add_split_plugin(alloc(seq::ncontains_split, m, m_seq));
        m_tree.add_split_plugin(alloc(seq::lex_split, m, m_seq));
        m_tree.add_split_plugin(alloc(seq::model_completion_split, m, m_seq, true));
        m_tree.add_split_plugin(alloc(seq::deq_split, m, m_seq));
        m_tree.add_completion_plugin(alloc(seq::mem_witness_split, m, m_seq, m_rewriter));
        m_tree.add_completion_plugin(alloc(seq::model_completion_split, m, m_seq));

        m_tree.set_max_search_depth(100);

#if 0
        // NSEQ_UNSAT_CACHE=0 disables the UNSAT-node cache; =1 enables it.
        if (const char* cache_flag = getenv("NSEQ_UNSAT_CACHE"))
            m_tree.set_unsat_cache_enabled(atoi(cache_flag) != 0);

        // NSEQ_DOT_FILE=<path> enables a live-updated dot trace.
        if (const char* dot_path = getenv("NSEQ_DOT_FILE")) {
            m_tree.enable_dot_trace(true);
            m_tree.set_dot_live_file(dot_path);
            if (const char* max_nodes = getenv("NSEQ_DOT_MAX_NODES"))
                m_tree.set_max_dot_nodes(static_cast<unsigned>(atoi(max_nodes)));
        }
#endif
    }

    void theory_nseq::init() {
        m_arith_value.init(&get_context());
        std::function<void(literal, literal, literal, literal, literal)> add_ax =
            [&](literal l1, literal l2, literal l3, literal l4, literal l5) {
                literal_vector lits;
                if (l1 == true_literal || l2 == true_literal || l3 == true_literal ||
                    l4 == true_literal || l5 == true_literal)
                    return;
                if (l1 != null_literal && l1 != false_literal) lits.push_back(l1);
                if (l2 != null_literal && l2 != false_literal) lits.push_back(l2);
                if (l3 != null_literal && l3 != false_literal) lits.push_back(l3);
                if (l4 != null_literal && l4 != false_literal) lits.push_back(l4);
                if (l5 != null_literal && l5 != false_literal) lits.push_back(l5);
                for (literal lit : lits)
                    if (ctx.get_assignment(lit) == l_true && ctx.get_assign_level(lit) == 0)
                        return;
                for (literal lit : lits)
                    ctx.mark_as_relevant(lit);
                ctx.mk_th_axiom(get_id(), lits.size(), lits.data());
            };
        m_ax.add_axiom5 = add_ax;
    }

    // -----------------------------------------------------------------------
    // Internalization
    // -----------------------------------------------------------------------

    bool theory_nseq::internalize_atom(app* atom, bool /*gate_ctx*/) {
        if (m_seq.str.is_in_re(atom)) {
            expr* str_arg = atom->get_arg(0);
            mk_var(ensure_enode(str_arg));
            if (!ctx.b_internalized(atom)) {
                bool_var bv = ctx.mk_bool_var(atom);
                ctx.set_var_theory(bv, get_id());
                ctx.mark_as_relevant(bv);
            }
            return true;
        }
        return internalize_term(atom);
    }

    theory_var theory_nseq::mk_var(enode* n) {
        expr* o = n->get_expr();
        if (!m_seq.is_seq(o) && !m_seq.is_re(o))
            return null_theory_var;
        if (is_attached_to_var(n))
            return n->get_th_var(get_id());
        theory_var v = theory::mk_var(n);
        get_context().attach_th_var(n, this, v);
        get_context().mark_as_relevant(n);
        return v;
    }

    bool theory_nseq::internalize_term(app* term) {
        for (auto arg : *term)
            mk_var(ensure_enode(arg));

        if (ctx.e_internalized(term)) {
            mk_var(ctx.get_enode(term));
            return true;
        }

        if (m.is_bool(term)) {
            bool_var bv = ctx.mk_bool_var(term);
            ctx.set_var_theory(bv, get_id());
            ctx.mark_as_relevant(bv);
        }

        enode* en = ctx.e_internalized(term) ? ctx.get_enode(term) : ctx.mk_enode(term, false, m.is_bool(term), true);
        mk_var(en);
        // seq.nth(s, i) is rewritten to ite(0 <= i < len(s), nth_i(s, i), nth_u(s, i)).
        // The nth_u branch is not relevant while i is within bounds, but it can
        // be the only term that an inferred pattern mentions. E-matching ignores
        // terms that are not relevant, so propagate() marks nth_u if there are quantifiers.
        // It is too early here: the theory of the elements has no variable for the term yet.
        if (m_seq.str.is_nth_u(term)) {
            m_nth_u.push_back(en);
            ctx.push_trail(push_back_vector(m_nth_u));
        }
        // If we disable relevancy propagation we do not axoimatize anything since we miss the callback
        if (!ctx.relevancy())
            relevant_eh(term);
        return true;
    }

    void theory_nseq::apply_sort_cnstr(enode* n, sort* /*s*/) {
        mk_var(n);
    }

    // -----------------------------------------------------------------------
    // Equality / disequality notifications
    // -----------------------------------------------------------------------

    // Root substitutions also apply to constraints that arrive after them.
    expr_ref_vector theory_nseq::tokenize(seq::eq_tree::dep_tracker& dep, expr* e, proof_ref_vector* used) {
        expr_ref_vector out(m);
        m_ambient->eq_facet(*m_root).eliminate(m_ambient->tokenize(e), out, &dep, used);
        return out;
    }

    proof_ref theory_nseq::mk_facet_proof(expr* input, expr* fact, char const* rule, proof_ref_vector const* used) {
        proof_ref result(m);
        if (!m.proofs_enabled())
            return result;
        proof_ref_vector premises(m);
        if (input)
            premises.push_back(m.mk_hypothesis(input));
        if (used)
            for (proof* pr : *used)
                if (!premises.contains(pr))
                    premises.push_back(pr);
        result = m_seq.mk_proof(symbol(rule), premises, fact);
        return result;
    }

    void theory_nseq::new_eq_eh(theory_var v1, theory_var v2) {
        // Equalities can invalidate a witness without a Boolean assignment notification.
        m_pending_assumptions.reset();
        enode* n1 = get_enode(v1);
        enode* n2 = get_enode(v2);
        expr* e1 = n1->get_expr();
        expr* e2 = n2->get_expr();
        unsigned idx = mk_dep(assumption(n1, n2));
        seq::eq_tree::dep_tracker dep = m_tree.dep_mgr().mk_leaf(idx);
        if (m_seq.is_re(e1)) {
            proof_ref pr(m);
            if (m.proofs_enabled()) {
                expr_ref fact(m.mk_eq(e1, e2), m);
                pr = mk_facet_proof(fact, fact, "seq-regex-input");
            }
            m_ambient->req_facet(*m_root).add_req(e1, e2, true, dep, pr);
        }
        if (m_seq.is_seq(e1)) {
            proof_ref_vector used(m);
            expr_ref_vector lhs = tokenize(dep, e1, &used);
            expr_ref_vector rhs = tokenize(dep, e2, &used);
            proof_ref pr(m);
            if (m.proofs_enabled()) {
                expr_ref input(m.mk_eq(e1, e2), m);
                expr_ref fact = seq::equation_fact(m_seq, lhs, rhs);
                pr = mk_facet_proof(input, fact, "seq-eq-tokenize", &used);
            }
            m_ambient->eq_facet(*m_root).add_equation(lhs, rhs, dep, pr);
            mark_word_dirty();
            enforce_length_coherence(e1, e2);
        }
    }

    void theory_nseq::new_diseq_eh(theory_var v1, theory_var v2) {
        m_pending_assumptions.reset();
        enode *n1 = get_enode(v1);
        enode *n2 = get_enode(v2);
        expr *e1 = n1->get_expr();
        expr *e2 = n2->get_expr();
        unsigned idx = mk_dep(assumption(n1, n2, true));
        seq::eq_tree::dep_tracker dep = m_tree.dep_mgr().mk_leaf(idx);
        if (m_seq.is_re(e1)) {
            proof_ref pr(m);
            if (m.proofs_enabled()) {
                expr_ref fact(m.mk_not(m.mk_eq(e1, e2)), m);
                pr = mk_facet_proof(fact, fact, "seq-regex-input");
            }
            m_ambient->req_facet(*m_root).add_req(e1, e2, false, dep, pr);
        }
        if (m_seq.is_seq(e1)) {
            expr* other = nullptr;
            if (m_seq.str.is_empty(e1))
                other = e2;
            else if (m_seq.str.is_empty(e2))
                other = e1;
            if (other) {
                expr_ref len(m_seq.str.mk_length(other), m);
                expr_ref zero(m_autil.mk_int(0), m);
                expr_ref positive_length(m_autil.mk_gt(len, zero), m);
                proof_ref pr(m);
                expr_ref input(m);
                if (m.proofs_enabled()) {
                    input = m.mk_not(m.mk_eq(e1, e2));
                    pr = mk_facet_proof(input, positive_length, "seq-deq-nonempty");
                }
                m_ambient->solver_facet(*m_root).add_constraint(positive_length, dep, pr);
                if (m_seq.is_string(other->get_sort())) {
                    // Exclude empty string witnesses without adding outer arithmetic decisions.
                    expr_ref full_char(m_seq.re.mk_full_char(m_seq.re.mk_re(other->get_sort())), m);
                    expr_ref nonempty(m_seq.re.mk_plus(full_char), m);
                    proof_ref_vector used(m);
                    expr_ref_vector tokens = tokenize(dep, other, &used);
                    seq::str_mem obligation(m, tokens, seq::view::membership(nonempty, m), dep);
                    if (m.proofs_enabled())
                        pr = mk_facet_proof(input, obligation.fact(m_seq), "seq-deq-nonempty-language", &used);
                    obligation.m_proof = pr;
                    m_ambient->mem_facet(*m_root).add(obligation);
                }
                return;
            }
            proof_ref_vector used(m);
            expr_ref_vector lhs = tokenize(dep, e1, &used);
            expr_ref_vector rhs = tokenize(dep, e2, &used);
            proof_ref pr(m);
            if (m.proofs_enabled()) {
                expr_ref input(m.mk_not(m.mk_eq(e1, e2)), m);
                expr_ref fact = seq::equation_fact(m_seq, lhs, rhs, false);
                pr = mk_facet_proof(input, fact, "seq-deq-tokenize", &used);
            }
            m_ambient->deq_facet(*m_root).add_disequation(lhs, rhs, dep, pr);
            mark_word_dirty();
        }
    }

    // -----------------------------------------------------------------------
    // Boolean assignment notification: str.in_re, prefix/suffix/contains
    // -----------------------------------------------------------------------

    void theory_nseq::assign_eh(bool_var v, bool is_true) {
        expr* e = ctx.bool_var2expr(v);
        literal lit(v, !is_true);
        expr* e1 = nullptr, *e2 = nullptr;
        expr_ref assigned(m);
        if (m.proofs_enabled())
            assigned = is_true ? e : m.mk_not(e);
        auto equation_proof = [&](expr_ref_vector const& lhs, expr_ref_vector const& rhs, char const* rule,
                                  proof_ref_vector const& used) {
            proof_ref pr(m);
            if (m.proofs_enabled()) {
                expr_ref fact = seq::equation_fact(m_seq, lhs, rhs);
                pr = mk_facet_proof(assigned, fact, rule, &used);
            }
            return pr;
        };

        if (is_length_guard(e)) {
            if (is_true && e == m_length_guard)
                assign_proposed_bounds(lit);
            return;
        }

        // Any unrelated assignment invalidates the pending SAT snapshot.
        if (!any_of(m_pending_assumptions, [&](literal l) { return l.var() == v; }))
            m_pending_assumptions.reset();
        if (m_seq.str.is_in_re(e, e1, e2)) {
            ensure_enode(e1);
            // Membership facets interpret predicate lambdas without activating array theory.
            unsigned idx = mk_dep(assumption(lit));
            seq::eq_tree::dep_tracker dep = m_tree.dep_mgr().mk_leaf(idx);
            expr* re = is_true ? e2 : m_seq.re.mk_complement(e2);
            seq::view mv = seq::view::membership(re, m);
            proof_ref_vector used(m);
            expr_ref_vector ts = tokenize(dep, e1, &used);
            // str_mem keeps the complemented regex alive.
            seq::str_mem obligation(m, ts, mv, dep);
            proof_ref pr(m);
            if (m.proofs_enabled())
                pr = mk_facet_proof(assigned, obligation.fact(m_seq), is_true ? "seq-mem-tokenize" : "seq-mem-complement", &used);
            obligation.m_proof = pr;
            m_ambient->mem_facet(*m_root).add(obligation);
            return;
        }

        if (m_seq.str.is_prefix(e, e1, e2)) {
            if (!is_true)
                m_ax.add_ho_predicate_axiom(e);
            // True prefix constraints become e2 = e1 ++ f; false ones are
            // handled by the standard prefix axiom.
            if (is_true) {
                unsigned idx = mk_dep(assumption(lit));
                seq::eq_tree::dep_tracker dep = m_tree.dep_mgr().mk_leaf(idx);
                expr* f = m_ambient->mk_fresh_var("prefix", e2->get_sort(), { e });
                proof_ref_vector used(m);
                expr_ref_vector lhs = tokenize(dep, e2, &used);
                expr_ref_vector rhs = tokenize(dep, e1, &used);
                rhs.push_back(f); // fresh existential
                proof_ref pr = equation_proof(lhs, rhs, "seq-prefix-witness", used);
                m_ambient->eq_facet(*m_root).add_equation(lhs, rhs, dep, pr);
                mark_word_dirty();
                if (ctx.has_quantifiers() || is_ho_input(e2)) {
                    // E-matching and HO rewriting need the decomposition outside the private facet.
                    expr_ref concat(m_seq.str.mk_concat(e1, f), m);
                    propagate_eq(lit, e2, concat);
                }
            }
            else
                m_ax.add_prefix_axiom(e);
            return;
        }

        if (m_seq.str.is_suffix(e, e1, e2)) {
            if (!is_true)
                m_ax.add_ho_predicate_axiom(e);
            // True suffix constraints become e2 = f ++ e1; false ones are
            // handled by the standard suffix axiom.
            if (is_true) {
                unsigned idx = mk_dep(assumption(lit));
                seq::eq_tree::dep_tracker dep = m_tree.dep_mgr().mk_leaf(idx);
                expr* f = m_ambient->mk_fresh_var("suffix", e2->get_sort(), { e });
                proof_ref_vector used(m);
                expr_ref_vector lhs = tokenize(dep, e2, &used);
                expr_ref_vector rhs(m);
                rhs.push_back(f); // fresh existential
                rhs.append(tokenize(dep, e1, &used));
                proof_ref pr = equation_proof(lhs, rhs, "seq-suffix-witness", used);
                m_ambient->eq_facet(*m_root).add_equation(lhs, rhs, dep, pr);
                mark_word_dirty();
                if (ctx.has_quantifiers() || is_ho_input(e2)) {
                    expr_ref concat(m_seq.str.mk_concat(f, e1), m);
                    propagate_eq(lit, e2, concat);
                }
            }
            else
                m_ax.add_suffix_axiom(e);
            return;
        }

        if (m_seq.str.is_contains(e, e1, e2)) {
            if (!is_true)
                m_ax.add_ho_predicate_axiom(e);
            unsigned idx = mk_dep(assumption(lit));
            seq::eq_tree::dep_tracker dep = m_tree.dep_mgr().mk_leaf(idx);
            if (is_true) {
                // contains(e1,e2) => e1 = x ++ e2 ++ y
                expr_ref index(m);
                if (is_uninterp_const(e1)) {
                    expr_ref zero(m_autil.mk_int(0), m);
                    index = m_seq.str.mk_index(e1, e2, zero);
                }
                bool share = index && ctx.e_internalized(index);
                if (share) {
                    // Preserve the order of parallel same-needle searches on independent sources.
                    for (enode* parent : ctx.get_enode(e2)->get_root()->get_parents()) {
                        expr* source = nullptr, *needle = nullptr, *offset = nullptr;
                        if (m_seq.str.is_index(parent->get_expr(), source, needle, offset) &&
                            source != e1 && is_uninterp_const(source) &&
                            needle == e2 && m_autil.is_zero(offset)) {
                            share = false;
                            break;
                        }
                    }
                }
                expr_ref x(m), y(m);
                if (share) {
                    x = m_sk.mk_indexof_left(e1, e2);
                    y = m_sk.mk_indexof_right(e1, e2);
                }
                else {
                    x = m_ambient->mk_fresh_var("contains-left", e1->get_sort(), { e });
                    y = m_ambient->mk_fresh_var("contains-right", e1->get_sort(), { e });
                }
                proof_ref_vector used(m);
                expr_ref_vector lhs = tokenize(dep, e1, &used);
                expr_ref_vector rhs(m);
                rhs.push_back(x);
                rhs.append(tokenize(dep, e2, &used));
                rhs.push_back(y);
                proof_ref pr = equation_proof(lhs, rhs, "seq-contains-witness", used);
                m_ambient->eq_facet(*m_root).add_equation(lhs, rhs, dep, pr);
                mark_word_dirty();
                if (ctx.has_quantifiers() || is_ho_input(e1)) {
                    // Quantified concatenations use the right-associated form.
                    expr_ref suffix(m_seq.str.mk_concat(e2, y), m);
                    expr_ref concat(m_seq.str.mk_concat(x, suffix), m);
                    propagate_eq(lit, e1, concat);
                }
            }
            else {
                // not contains(e1,e2) is tracked by ncontains_facet.
                proof_ref_vector used(m);
                expr_ref_vector haystack = tokenize(dep, e1, &used);
                expr_ref_vector needle = tokenize(dep, e2, &used);
                proof_ref pr(m);
                if (m.proofs_enabled()) {
                    expr_ref h(m_seq.str.mk_concat(haystack, e1->get_sort()), m);
                    expr_ref n(m_seq.str.mk_concat(needle, e2->get_sort()), m);
                    expr_ref fact(m.mk_not(m_seq.str.mk_contains(h, n)), m);
                    pr = mk_facet_proof(assigned, fact, "seq-ncontains-tokenize", &used);
                }
                m_ambient->ncontains_facet(*m_root).add_ncontains(haystack, needle, dep, pr, symbol("seq-ncontains-add"), e);
            }
            return;
        }

        if (m_seq.str.is_lt(e, e1, e2) || m_seq.str.is_le(e, e1, e2)) {
            // Route lexicographic comparisons into lex_facet. Negation
            // flips both the operator and the operand order.
            bool strict = m_seq.str.is_lt(e);
            unsigned idx = mk_dep(assumption(lit));
            seq::eq_tree::dep_tracker dep = m_tree.dep_mgr().mk_leaf(idx);
            proof_ref_vector used(m);
            expr_ref_vector lhs = tokenize(dep, is_true ? e1 : e2, &used);
            expr_ref_vector rhs = tokenize(dep, is_true ? e2 : e1, &used);
            proof_ref pr(m);
            if (m.proofs_enabled()) {
                expr_ref l(m_seq.str.mk_concat(lhs, e1->get_sort()), m);
                expr_ref r(m_seq.str.mk_concat(rhs, e2->get_sort()), m);
                expr_ref fact((is_true ? strict : !strict) ? m_seq.str.mk_lex_lt(l, r) : m_seq.str.mk_lex_le(l, r), m);
                pr = mk_facet_proof(assigned, fact, "seq-lex-input", &used);
            }
            m_ambient->lex_facet(*m_root).add_lex(lhs, rhs, is_true ? strict : !strict, dep, pr);
            return;
        }

        if (m_sk.is_eq(e, e1, e2)) {
            // Internal equality skolem used by sequence axioms. Feed the
            // equality directly to eq_facet as well as ctx.assign_eq:
            // self-propagated equalities do not come back through
            // new_eq_eh.
            if (is_true) {
                unsigned idx = mk_dep(assumption(lit));
                seq::eq_tree::dep_tracker dep = m_tree.dep_mgr().mk_leaf(idx);
                proof_ref_vector used(m);
                expr_ref_vector lhs = tokenize(dep, e1, &used);
                expr_ref_vector rhs = tokenize(dep, e2, &used);
                proof_ref pr = equation_proof(lhs, rhs, "seq-skolem-equality", used);
                m_ambient->eq_facet(*m_root).add_equation(lhs, rhs, dep, pr);
                mark_word_dirty();
                propagate_eq(lit, e1, e2);
            }
            return;
        }

        // Log unhandled atoms instead of silently ignoring them.
        TRACE(seq, tout << "unhandled assign_eh: " << (is_true ? "" : "not ") << mk_bounded_pp(e, m) << "\n";);
    }

    // -----------------------------------------------------------------------
    // Axiomatization queue for string operations reduced to simpler
    // arithmetic and sequence constraints. The queue is drained eagerly
    // via can_propagate/propagate.
    // -----------------------------------------------------------------------

    void theory_nseq::relevant_eh(expr* n) {
        seq::ho_facet& hf = m_ambient->ho_facet(*m_root);
        expr* s = nullptr;
        if (hf.is_ho_term(n, s)) {
            hf.add_term(n);
            ensure_length_var(s);
            if (m_seq.str.is_map(n) || m_seq.str.is_mapi(n))
                ensure_length_var(n);
        }
        // Register the power obligation with exponent clamped at 0.
        expr* pow_base = nullptr, *k = nullptr;
        if (m_seq.str.is_power(n, pow_base, k)) {
            expr* k0 = m_autil.is_numeral(k) ? k : m.mk_ite(m_autil.mk_ge(k, m_autil.mk_int(0)), k, m_autil.mk_int(0));
            proof_ref pr(m);
            if (m.proofs_enabled()) {
                expr_ref power(m_seq.str.mk_power(pow_base, k0), m);
                expr_ref fact(m.mk_eq(n, power), m);
                pr = mk_facet_proof(nullptr, fact, "seq-power-definition");
            }
            m_ambient->power_facet(*m_root).add_power(n, pow_base, k0, nullptr, pr);
        }
        if (m_seq.str.is_length(n)      ||
            m_seq.str.is_index(n)       ||
            m_seq.str.is_last_index(n)  ||
            m_seq.str.is_replace(n)     ||
            m_seq.str.is_extract(n)     ||
            m_seq.str.is_at(n)          ||
            m_seq.str.is_nth_i(n)       ||
            m_seq.str.is_itos(n)        ||
            m_seq.str.is_stoi(n)        ||
            m_seq.str.is_unit(n)        ||
            m_seq.str.is_is_digit(n)    ||
            m_seq.str.is_from_code(n)   ||
            m_seq.str.is_to_code(n))
            enqueue_axiom(n);
        if (m_seq.str.is_ubv2s(n))
            add_ubv_string(n);
        expr* ra_in = nullptr, *ra_pat = nullptr, *ra_repl = nullptr;
        zstring ra_str;
        if (m_seq.str.is_replace_all(n, ra_in, ra_pat, ra_repl) && m_seq.str.is_string(ra_pat, ra_str) && ra_str.length() > 0) {
            seq::eq_tree::dep_tracker dep = nullptr;
            proof_ref_vector used(m);
            expr_ref_vector result = tokenize(dep, n, &used);
            expr_ref_vector input = tokenize(dep, ra_in, &used);
            expr_ref_vector repl = tokenize(dep, ra_repl, &used);
            proof_ref pr(m);
            if (m.proofs_enabled()) {
                expr_ref r(m_seq.str.mk_concat(result, n->get_sort()), m);
                expr_ref i(m_seq.str.mk_concat(input, ra_in->get_sort()), m);
                expr_ref t(m_seq.str.mk_concat(repl, ra_repl->get_sort()), m);
                expr_ref replacement(m.mk_app(m_seq.get_family_id(), OP_SEQ_REPLACE_ALL, i, ra_pat, t), m);
                expr_ref fact(m.mk_eq(r, replacement), m);
                pr = mk_facet_proof(nullptr, fact, "seq-replace-all-definition", &used);
            }
            m_ambient->replace_all_facet(*m_root).add(result, input, ra_pat, repl, dep, pr);
            // Untokenized: the root substitution would make the axiom conditional.
            expr_ref_vector units(m);
            m_seq.str.get_concat_units(ra_repl, units);
            expr_ref rel = seq::replace_all_length_relation(m_seq, m_autil, n, ra_in, ra_pat, units);
            if (rel) {
                expr_ref_vector clause(m);
                clause.push_back(rel);
                m_ax.add_axiom_clause(clause, symbol("seq-replace-all-length"));
            }
        }
        else if (m_seq.str.is_replace_all(n) || m_seq.str.is_replace_re(n) || m_seq.str.is_replace_re_all(n)) {
            ctx.push_trail(value_trail<unsigned>(m_num_unhandled));
            ++m_num_unhandled;
        }
    }

    void theory_nseq::enqueue_axiom(expr* e) {
        if (!m_axiom_set.contains(e)) {
            m_axioms.push_back(e);
            m_axiom_set.insert(e);
            ctx.push_trail(push_back_vector(m_axioms));
            ctx.push_trail(insert_obj_trail<expr>(m_axiom_set, e));
        }
    }

    void theory_nseq::dequeue_axiom(expr* n) {
        if (m_seq.str.is_length(n))
            m_ax.add_length_axiom(n);
        else if (m_seq.str.is_index(n))
            m_ax.add_indexof_axiom(n);
        else if (m_seq.str.is_last_index(n))
            m_ax.add_last_indexof_axiom(n);
        else if (m_seq.str.is_replace(n))
            m_ax.add_replace_axiom(n);
        else if (m_seq.str.is_extract(n)) {
            if (!add_index_suffix_axiom(n))
                m_ax.add_extract_axiom(n);
        }
        else if (m_seq.str.is_at(n))
            m_ax.add_at_axiom(n);
        else if (m_seq.str.is_nth_i(n))
            m_ax.add_nth_axiom(n);
        else if (m_seq.str.is_itos(n)) {
            m_ax.add_itos_axiom(n);
            m_ax.add_itos_axiom(n, 0);
        }
        else if (m_seq.str.is_stoi(n)) {
            ensure_length_var(to_app(n)->get_arg(0));
            m_ax.add_stoi_axiom_re(n);
            m_ambient->stoi_facet(*m_root).add_term(n);
        }
        else if (m_seq.str.is_unit(n))
            m_ax.add_unit_axiom(n);
        else if (m_seq.str.is_is_digit(n))
            m_ax.add_is_digit_axiom(n);
        else if (m_seq.str.is_from_code(n))
            m_ax.add_str_from_code_axiom(n);
        else if (m_seq.str.is_to_code(n))
            m_ax.add_str_to_code_axiom(n);
    }

    bool theory_nseq::add_index_suffix_axiom(expr* e) {
        expr* s = nullptr, *i = nullptr, *l = nullptr;
        VERIFY(m_seq.str.is_extract(e, s, i, l));
        if (!m_autil.is_add(i) || to_app(i)->get_num_args() != 2)
            return false;
        expr* one = to_app(i)->get_arg(0);
        expr* index = to_app(i)->get_arg(1);
        rational r;
        if (!m_autil.is_numeral(one, r) || !r.is_one())
            std::swap(one, index);
        if (!m_autil.is_numeral(one, r) || !r.is_one())
            return false;
        expr* source = nullptr, *needle = nullptr, *offset = nullptr;
        if ((!m_seq.str.is_index(index, source, needle, offset) &&
             !m_seq.str.is_index(index, source, needle)) || source != s || !is_uninterp_const(s))
            return false;
        zstring str;
        if (!m_seq.str.is_string(needle, str) || str.length() != 1 ||
            (offset && (!m_autil.is_numeral(offset, r) || !r.is_zero())))
            return false;
        // Keep selector paths, including those through concatenation, unchanged.
        ptr_vector<enode> pending;
        obj_hashtable<enode> visited;
        pending.push_back(ctx.get_enode(e)->get_root());
        bool word_use = false;
        for (unsigned j = 0; j < pending.size(); ++j) {
            enode* n = pending[j];
            if (!visited.insert_if_not_there(n))
                continue;
            for (enode* p : n->get_parents()) {
                expr* parent = p->get_expr(), *x = nullptr, *y = nullptr;
                if (m_seq.str.is_concat(parent)) {
                    word_use = true;
                    pending.push_back(p->get_root());
                }
                else if (m_seq.str.is_contains(parent) || m_sk.is_eq(parent, x, y) || m.is_eq(parent))
                    word_use = true;
                else if (to_app(parent)->get_family_id() == m_seq.get_family_id() &&
                         !m_seq.str.is_length(parent))
                    return false;
            }
        }
        if (!word_use)
            return false;
        expr_ref end(m_autil.mk_add(i, l), m);
        m_th_rewriter(end);
        if (!m_seq.str.is_length(end, source) || source != s)
            return false;

        // A missing one-character needle makes start = -1 + 1 = 0.
        expr_ref right = m_sk.mk_indexof_right(s, needle);
        expr_ref found(m_seq.str.mk_contains(s, needle), m);
        expr_ref found_eq = m_sk.mk_eq(e, right);
        expr_ref absent_eq = m_sk.mk_eq(e, s);
        expr_ref_vector clause(m);
        clause.push_back(m.mk_not(found));
        clause.push_back(found_eq);
        m_ax.add_axiom_clause(clause, symbol("seq-index-suffix"));
        clause.reset();
        clause.push_back(found);
        clause.push_back(absent_eq);
        m_ax.add_axiom_clause(clause, symbol("seq-index-suffix"));
        ++m_num_index_suffix_axioms;
        return true;
    }

    void theory_nseq::mark_word_dirty() {
        if (!m_word_dirty) {
            ctx.push_trail(value_trail<bool>(m_word_dirty));
            m_word_dirty = true;
        }
    }

    bool theory_nseq::can_propagate() {
        return m_axioms_head < m_axioms.size() ||
               (m_nth_u_head < m_nth_u.size() && ctx.has_quantifiers()) ||
               (m_word_dirty && ctx.has_quantifiers() && !m.proofs_enabled() &&
                m_pending_assumptions.empty());
    }

    void theory_nseq::propagate() {
        while (m_axioms_head < m_axioms.size() && !ctx.inconsistent()) {
            expr* e = m_axioms.get(m_axioms_head);
            dequeue_axiom(e);
            ctx.push_trail(value_trail<unsigned>(m_axioms_head));
            ++m_axioms_head;
        }
        if (m_nth_u_head < m_nth_u.size() && ctx.has_quantifiers()) {
            ctx.push_trail(value_trail<unsigned>(m_nth_u_head));
            while (m_nth_u_head < m_nth_u.size())
                ctx.mark_as_relevant(m_nth_u[m_nth_u_head++]);
        }
        if (m_word_dirty && ctx.has_quantifiers() && !m.proofs_enabled() &&
            m_pending_assumptions.empty() && !ctx.inconsistent()) {
            ctx.push_trail(value_trail<bool>(m_word_dirty));
            m_word_dirty = false;
            auto& eq = m_ambient->eq_facet(*m_root);
            auto& deq = m_ambient->deq_facet(*m_root);
            // Refute small word constraints before E-matching produces more
            // instances, without invoking the arithmetic-backed tree search.
            if (eq.equations().size() + deq.disequations().size() <= 64 && !deq.is_satisfied()) {
                bool conflict = false;
                seq::eq_tree::dep_tracker dep = nullptr;
                eq.simplify(*m_root, *m_ambient, conflict, dep);
                if (!conflict)
                    deq.simplify(conflict, dep);
                if (conflict && dep)
                    report_conflict(dep);
            }
        }
    }

    unsigned theory_nseq::mk_dep(assumption const& a) {
        unsigned j = m_assumptions.size();
        m_assumptions.push_back(a);
        ctx.push_trail(push_back_vector(m_assumptions));
        if (m.proofs_enabled()) {
            m_assumption_facts.push_back(assumption_fact(a));
            ctx.push_trail(push_back_vector(m_assumption_facts));
        }
        return 2 * j + 1;
    }

    expr_ref theory_nseq::assumption_fact(assumption const& a) {
        if (a.lit != null_literal) {
            expr* atom = ctx.bool_var2expr(a.lit.var());
            return expr_ref(a.lit.sign() ? m.mk_not(atom) : atom, m);
        }
        expr_ref eq(m.mk_eq(a.n1->get_expr(), a.n2->get_expr()), m);
        return a.is_diseq ? expr_ref(m.mk_not(eq), m) : eq;
    }

    // Sequence-theory atoms are handled by their dedicated facets, not by
    // solver_facet's sequence-free backend.
    static bool is_seq_theory_atom(seq_util& seq, seq::skolem const& sk, expr* atom) {
        expr* e1 = nullptr, *e2 = nullptr;
        return seq.str.is_in_re(atom, e1, e2) || seq.str.is_prefix(atom, e1, e2) ||
               seq.str.is_suffix(atom, e1, e2) || seq.str.is_contains(atom, e1, e2) ||
               seq.str.is_lt(atom, e1, e2) || seq.str.is_le(atom, e1, e2) ||
               sk.is_eq(atom, e1, e2);
    }

    bool theory_nseq::add_root_literal(literal lit) {
        SASSERT(ctx.get_assignment(lit) == l_true);
        expr* atom = ctx.bool_var2expr(lit.var());
        // The outer context instantiates quantifiers; this backend only needs ground facts.
        if (has_quantifiers(atom) || is_seq_theory_atom(m_seq, m_sk, atom) || is_length_guard(atom) ||
            is_withdrawn_bound(atom))
            return false;
        expr_ref e(lit.sign() ? m.mk_not(atom) : atom, m);
        unsigned idx = mk_dep(assumption(lit));
        seq::eq_tree::dep_tracker dep = m_tree.dep_mgr().mk_leaf(idx);
        proof_ref pr(m.proofs_enabled() ? m.mk_hypothesis(e) : nullptr, m);
        return m_ambient->solver_facet(*m_root).add_constraint(e, dep, pr, symbol("seq-arith-input"));
    }

    void theory_nseq::flush_assigned_literals() {
        literal_vector const& lits = ctx.assigned_literals();
        ctx.push_trail(value_trail<unsigned>(m_lits_qhead));
        for (; m_lits_qhead < lits.size(); ++m_lits_qhead) {
            literal lit = lits[m_lits_qhead];
            if (!ctx.is_relevant(lit))
                continue;
            // Pending assumptions already hold in the snapshot; other new
            // arithmetic facts require a fresh sequence search.
            if (add_root_literal(lit) &&
                !any_of(m_pending_assumptions, [&](literal pending) { return pending.var() == lit.var(); }))
                m_pending_assumptions.reset();
        }
    }

    void theory_nseq::add_rejected_assumption(literal lit) {
        SASSERT(ctx.get_assignment(lit) == l_false);
        // A fact that is one literal for the backend costs it no case split.
        // The negation of a Boolean combination is a formula that the
        // backend has to split on in every later check, so a rejected
        // combination is left alone. The search can return its leaf again.
        expr_ref atom(ctx.bool_var2expr(lit.var()), m);
        m_th_rewriter(atom);
        expr* t = atom, *x = nullptr, *y = nullptr;
        while (m.is_not(t, t))
            ;
        if (!is_app(t))
            return;
        if (m.is_eq(t, x, y) ? m.is_bool(x) : to_app(t)->get_family_id() == m.get_basic_family_id())
            return;
        add_root_literal(~lit);
    }

    static char const* const length_guard = "seq.length.guard";
    static char const* const length_zero = "seq.length.zero";

    bool theory_nseq::is_length_guard(expr* e) const {
        return m_seq.is_skolem(e) && m_sk.is_skolem(symbol(length_guard), e);
    }

    // Every bound of a proposal contains the constant of this proposal. No
    // other atom does, so this never holds for a fact from somewhere else.
    bool theory_nseq::is_withdrawn_bound(expr* atom) {
        if (m_num_length_guards == 0)
            return false;
        for (expr* t : subterms::ground(expr_ref(atom, m)))
            if (m_seq.is_skolem(t) && m_sk.is_skolem(symbol(length_zero), t))
                return t != m_length_zero || !has_length_guard();
        return false;
    }

    bool theory_nseq::has_length_guard() {
        return m_length_guard && ctx.b_internalized(m_length_guard) &&
               ctx.get_assignment(ctx.get_literal(m_length_guard)) == l_true;
    }

    // The proposal fails. Go back to the assignment before the guard, for
    // which the kept leaf was found. The clause holds because the guard occurs
    // nowhere else.
    void theory_nseq::withdraw_leaf_lengths() {
        m_pending_assumptions.reset();
        literal guard = ctx.get_literal(m_length_guard);
        unsigned lvl = ctx.get_assign_level(guard);
        literal_vector clause;
        clause.push_back(~guard);
        if (lvl > ctx.get_base_level() + 1)
            clause.push_back(~ctx.assigned_literals()[ctx.get_decision_literal_pos(lvl - 1)]);
        ctx.mk_th_axiom(get_id(), clause.size(), clause.data());
    }

    // The atoms for the bounds are created only now, so that they are gone
    // again without the guard.
    void theory_nseq::assign_proposed_bounds(literal guard) {
        ctx.push_trail(restore_vector<literal_vector>(m_pending_assumptions, 0));
        for (expr* b : m_proposed_bounds) {
            literal lit = mk_literal(b);
            ctx.mark_as_relevant(lit);
            literal clause[] = { ~guard, lit };
            ctx.mk_th_axiom(get_id(), 2, clause);
            m_pending_assumptions.push_back(lit);
        }
    }

    expr_ref theory_nseq::leaf_fact(assumption const& a) {
        if (a.lit != null_literal) {
            expr* atom = ctx.bool_var2expr(a.lit.var());
            return expr_ref(a.lit.sign() ? m.mk_not(atom) : atom, m);
        }
        expr_ref eq(m.mk_eq(a.n1->get_expr(), a.n2->get_expr()), m);
        return a.is_diseq ? expr_ref(m.mk_not(eq), m) : eq;
    }

    // What the search has to respect besides the facts in m_assumptions.
    unsigned theory_nseq::num_obligations() {
        return m_ambient->power_facet(*m_root).powers().size() + m_ambient->replace_all_facet(*m_root).obligations().size() +
               m_ambient->stoi_facet(*m_root).terms().size() + m_ambient->ho_facet(*m_root).terms().size();
    }

    void theory_nseq::keep_leaf() {
        m_leaf_is_kept = true;
        m_num_leaf_obligations = num_obligations();
        m_kept_leaf = nullptr;
        m_leaf_facts.reset();
        m_leaf_fact_refs.reset();
        for (assumption const& a : m_assumptions) {
            expr_ref fact = leaf_fact(a);
            m_leaf_facts.insert(fact);
            m_leaf_fact_refs.push_back(fact);
        }
    }

    // A leaf for more facts is also one for the present ones.
    bool theory_nseq::accept_kept_leaf() {
        SASSERT(m_leaf_is_kept && !has_length_guard());
        if (num_obligations() > m_num_leaf_obligations ||
            !all_of(m_assumptions, [&](assumption const& a) { return m_leaf_facts.contains(leaf_fact(a)); })) {
            m_leaf_is_kept = false;
            m_kept_leaf = nullptr;
            return false;
        }
        if (m_kept_leaf)
            m_tree.set_sat_snapshot(m_kept_leaf.detach());
        m_ambient->solver_facet(const_cast<seq::eq_tree::node&>(*m_tree.sat_snapshot())).reset_set_lengths();
        return true;
    }

    // The terms that mk_value has to give a value of their own, without a
    // length from the leaf.
    void theory_nseq::get_open_terms(expr_ref_vector& lengths, ptr_vector<enode>& classes) {
        auto& node = const_cast<seq::eq_tree::node&>(*m_tree.sat_snapshot());
        expr_ref_vector tokens(m);
        rational len;
        for (unsigned v = 0; v < get_num_vars(); ++v) {
            enode* n = get_enode(v)->get_root();
            expr* e = get_expr(v);
            if (!m_seq.is_seq(e) || n->get_th_var(get_id()) != static_cast<theory_var>(v) || !ctx.is_relevant(n))
                continue;
            tokens.reset();
            m_ambient->eq_facet(node).eliminate(e, tokens);
            for (expr* t : tokens) {
                if (m.is_value(t) || m_seq.str.is_unit(t) || !ctx.e_internalized(t) || ctx.get_enode(t)->get_root() != n)
                    continue;
                expr_ref len_t(m_seq.str.mk_length(t), m);
                m_th_rewriter(len_t);
                if (!m_ambient->solver_facet(node).value(len_t, len)) {
                    lengths.push_back(len_t);
                    classes.push_back(n);
                }
            }
        }
    }

    // The lengths that the leaf and arithmetic have in common. A proposal
    // contains them, too, or arithmetic could move them when it takes others.
    void theory_nseq::add_common_lengths(vector<std::pair<expr*, rational>>& proposal) {
        auto& node = const_cast<seq::eq_tree::node&>(*m_tree.sat_snapshot());
        auto& sf = m_ambient->solver_facet(node);
        expr_ref_vector tokens(m);
        for (unsigned v = 0; v < get_num_vars(); ++v) {
            enode* n = get_enode(v)->get_root();
            expr* e = get_expr(v);
            if (!m_seq.is_seq(e) || m.is_value(e) || n->get_th_var(get_id()) != static_cast<theory_var>(v) || !ctx.is_relevant(n))
                continue;
            expr_ref len_e(m_seq.str.mk_length(e), m);
            rational arith_len, leaf_len, len;
            if (!ctx.e_internalized(len_e) || !get_num_value(len_e, arith_len))
                continue;
            tokens.reset();
            m_ambient->eq_facet(node).eliminate(e, tokens);
            bool known = true;
            for (expr* t : tokens) {
                expr_ref len_t(m_seq.str.mk_length(t), m);
                m_th_rewriter(len_t);
                known = known && (sf.value(len_t, len) || sf.leaf_lengths()->find(len_t, len));
                leaf_len += len;
            }
            if (known && leaf_len == arith_len)
                proposal.push_back({ ctx.get_enode(len_e)->get_expr(), arith_len });
        }
    }

    // The axioms of str.substr and str.at define the length from other values.
    bool theory_nseq::is_defined_length(expr* len) const {
        expr* s = nullptr;
        return m_seq.str.is_length(len, s) && (m_seq.str.is_extract(s) || m_seq.str.is_at(s));
    }

    // The leaf can depend on lengths that value() does not have, such as the
    // length of a datatype field (|x| < |y| for x != y). If arithmetic has
    // the same lengths, the model can use them. Otherwise propose them.
    // Terms of the sequence theory are not proposed: their axioms relate the
    // length to other values, which the leaf does not know.
    bool theory_nseq::propose_leaf_lengths() {
        unsigned const max_proposals = 8;
        // The lengths of a leaf would pull arithmetic back from the value that
        // it has found for an objective.
        if (!m_tree.sat_snapshot() || m.proofs_enabled() || ctx.clause_proof_active() || ctx.get_fparams().m_has_objective)
            return false;
        auto& sf = m_ambient->solver_facet(const_cast<seq::eq_tree::node&>(*m_tree.sat_snapshot()));
        auto const* lengths = sf.leaf_lengths();
        if (!lengths || lengths->empty())
            return false;
        bool agree = true;
        vector<std::pair<expr*, rational>> proposal;
        rational val;
        for (auto const& [t, len] : *lengths) {
            app* s = to_app(to_app(t)->get_arg(0));
            if (s->get_family_id() == m_seq.get_family_id() || !ctx.e_internalized(t) || !ctx.is_relevant(s))
                continue;
            agree &= get_num_value(t, val) && val == len;
            proposal.push_back({ t, len });
        }
        // Folds and maps are unfolded for the lengths that arithmetic has.
        if (!agree && (m_num_length_proposals >= max_proposals || !m_ambient->ho_facet(*m_root).terms().empty()))
            return false;
        expr_ref_vector open(m);
        ptr_vector<enode> classes;
        get_open_terms(open, classes);
        if (open.empty())
            return false;
        if (agree) {
            // Any other open term keeps a fresh value, which differs from all others.
            rational leaf_len, lo, hi;
            for (unsigned i = 0; i < open.size(); ++i) {
                if (!get_num_value(open.get(i), val)) {
                    if (lengths->find(open.get(i), leaf_len))
                        sf.set_length(open.get(i), leaf_len);
                    continue;
                }
                if (val.is_neg())
                    continue;
                if (lower_bound(open.get(i), lo) && upper_bound(open.get(i), hi) && lo == hi) {
                    sf.set_length(open.get(i), val);
                    continue;
                }
                for (enode* s : *classes[i]) {
                    expr_ref len_s(m_seq.str.mk_length(s->get_expr()), m);
                    if ((lengths->find(len_s, leaf_len) && leaf_len == val) ||
                        (ctx.is_relevant(s) && is_defined_length(len_s))) {
                        sf.set_length(open.get(i), val);
                        break;
                    }
                }
            }
            return false;
        }
        if (has_length_guard()) {
            withdraw_leaf_lengths();
            return true;
        }
        ++m_num_length_proposals;
        m_num_guarded_searches = 0;
        add_common_lengths(proposal);
        keep_leaf();
        expr_ref id(m_autil.mk_int(m_num_length_guards++), m);
        m_length_guard = m_sk.mk(symbol(length_guard), id, nullptr, nullptr, nullptr, m.mk_bool_sort());
        m_length_zero = m_sk.mk(symbol(length_zero), id, nullptr, nullptr, nullptr, m_autil.mk_int());
        m_proposed_bounds.reset();
        auto propose = [&](expr* t, rational const& v) {
            m_proposed_bounds.push_back(m_autil.mk_le(t, m_autil.mk_int(v)));
            m_proposed_bounds.push_back(m_autil.mk_ge(t, m_autil.mk_int(v)));
        };
        propose(m_length_zero, rational::zero());
        for (auto const& [t, len] : proposal)
            propose(m_autil.mk_add(t, m_length_zero), len);
        literal guard = mk_literal(m_length_guard);
        ctx.mark_as_relevant(guard);
        ctx.force_phase(guard);
        ctx.set_true_first_flag(guard.var());
        m_pending_assumptions.reset();
        m_pending_assumptions.push_back(guard);
        ctx.push_trail(restore_vector<literal_vector>(m_pending_assumptions, 0));
        return true;
    }

    final_check_status theory_nseq::accept_leaf() {
        if (m_num_unhandled || !m_ambient->ho_facet(*m_root).is_satisfied())
            return FC_GIVEUP;
        return propose_leaf_lengths() ? FC_CONTINUE : FC_DONE;
    }

    bool theory_nseq::is_shared(theory_var v) const {
        // Distinct nth_u choices can require distinct sequence arguments.
        for (enode* p : get_enode(v)->get_root()->get_parents())
            if (m_seq.str.is_nth_u(p->get_expr()))
                return true;
        return false;
    }

    bool theory_nseq::is_beta_redex(enode* parent, enode* argument) const {
        expr* input = nullptr;
        auto& hf = m_ambient->ho_facet(*m_root);
        return hf.is_ho_term(parent->get_expr(), input) &&
               parent->get_arg(0)->get_root() == argument->get_root();
    }

    bool theory_nseq::assume_shared_equalities() {
        ptr_vector<enode> shared;
        for (unsigned v = 0, sz = get_num_vars(); v < sz; ++v) {
            enode* n = get_enode(v)->get_root();
            if (!is_relevant_and_shared(n) || shared.contains(n))
                continue;
            for (enode* other : shared)
                if (n->get_expr()->get_sort() == other->get_expr()->get_sort() &&
                    !ctx.is_diseq(n, other) && assume_eq(n, other))
                    return true;
            shared.push_back(n);
        }
        return false;
    }

    // Mirrors theory_seq::propagate_eq: assign e1 = e2 directly into the
    // SMT core, justified by lit (already true - the caller is the
    // m_sk.is_eq branch of assign_eh, called only when is_true holds).
    bool theory_nseq::propagate_eq(literal lit, expr* e1, expr* e2) {
        enode* n1 = ensure_enode(e1);
        enode* n2 = ensure_enode(e2);
        if (n1->get_root() == n2->get_root())
            return false;
        ctx.mark_as_relevant(n1);
        ctx.mark_as_relevant(n2);
        justification* js =
            ctx.mk_justification(
                ext_theory_eq_propagation_justification(
                    get_id(), ctx, 1, &lit, 0, nullptr, n1, n2));
        ctx.assign_eq(n1, n2, eq_justification(js));
        if (m_seq.is_seq(e1))
            enforce_length_coherence(e1, e2);
        return true;
    }

    void theory_nseq::report_conflict(seq::eq_tree::dep_tracker dep, proof* pr) {
        vector<unsigned, false> idxs;
        m_tree.dep_mgr().linearize(dep, idxs);
        // A core closure assumes just the facts of the leaves of dep. A
        // state proof retains all input facts, not just a dependency
        // projection. Keep their SMT premises when publishing its clause.
        bool core = pr && m_proofs.core_mode();
        if (pr && !core)
            for (unsigned i = 0; i < m_assumptions.size(); ++i)
                if (!idxs.contains(2 * i + 1))
                    idxs.push_back(2 * i + 1);
        // Different premises can give the same literal, e.g. an assumption
        // and a fact of m_proof_context. ctx.mk_clause drops repeats from
        // the clause, but the seq-conflict fact below would keep them.
        literal_vector clause;
        uint_set in_clause;
        auto add_literal = [&](literal lit) {
            if (!in_clause.contains(lit.index())) {
                in_clause.insert(lit.index());
                clause.push_back(lit);
            }
        };
        for (unsigned idx : idxs) {
            if ((idx & 1) == 0) {
                // Exhausted splits discharge their local choices.
                if (expr* e = m_ambient->external_conditional_dep_expr(idx / 2))
                    add_literal(~mk_literal(e));
                continue;
            }
            assumption const& a = m_assumptions[idx / 2];
            if (a.lit != null_literal) {
                SASSERT(ctx.get_assignment(a.lit) == l_true);
                add_literal(~a.lit);
            }
            else if (a.is_diseq) {
                // Lazily create the equality literal only if needed here.
                SASSERT(a.n1->get_root() != a.n2->get_root());
                add_literal(mk_eq(a.n1->get_expr(), a.n2->get_expr(), false));
            }
            else {
                SASSERT(a.n1->get_root() == a.n2->get_root());
                add_literal(~mk_eq(a.n1->get_expr(), a.n2->get_expr(), false));
            }
        }
        if (pr && !core)
            for (expr* e : m_proof_context)
                add_literal(~mk_literal(e));
        for (literal lit : clause)
            ctx.mark_as_relevant(lit);
        if (pr) {
            expr_ref_vector disjuncts(m), antecedents(m);
            for (literal lit : clause) {
                expr_ref atom(ctx.bool_var2expr(lit.var()), m);
                disjuncts.push_back(lit.sign() ? m.mk_not(atom) : atom.get());
                antecedents.push_back(lit.sign() ? atom.get() : m.mk_not(atom));
            }
            expr_ref input(mk_and(antecedents), m);
            expr_ref fact(mk_or(disjuncts), m);
            expr_ref bridge(m.mk_implies(input, m_proofs.get_fact()), m);
            // The facts a core closure assumes are the antecedents, up to
            // the orientation of equalities: its bridge needs no premises.
            proof_ref_vector inputs(m);
            if (!core)
                m_proofs.append_input_proofs(inputs);
            proof_ref_vector premises(m);
            premises.push_back(m_seq.mk_proof(symbol("seq-input"), inputs, bridge));
            premises.push_back(pr);
            proof_ref lemma(m_seq.mk_proof(symbol("seq-conflict"), premises, fact), m);
            ctx.mk_clause(clause.size(), clause.data(),
                          ctx.mk_justification(justification_proof_wrapper(ctx, lemma)), CLS_TH_AXIOM);
        }
        else
            ctx.mk_th_axiom(get_id(), clause.size(), clause.data());
        ++m_num_conflicts;
    }

    void theory_nseq::init_model(model_generator& mg) {
        m_factory = alloc(seq_factory, get_manager(), get_family_id(), mg.get_model());
        mg.register_factory(m_factory);
        for (enode* n : ctx.enodes()) {
            expr* e = n->get_expr();
            if (m_seq.is_seq(e) && m.is_value(e))
                m_factory->register_value(e);
        }
        seq::eq_tree::node const* snap = m_tree.sat_snapshot();
        if (!snap)
            return;
        auto& mf = m_ambient->mem_facet(const_cast<seq::eq_tree::node&>(*snap));
        mf.get_witness_model(m_model_subst, m_model_pin);
    }

    void theory_nseq::finalize_model(model_generator&) {
        m_factory = nullptr; // owned by the model's plugin_manager; do not delete here
        m_model_subst.reset();
        m_model_pin.reset();
        m_next_fresh_len_marker = 0;
    }

    model_value_proc* theory_nseq::mk_value(enode* n, model_generator&) {
        // The e-graph root can be an ITE with no entry in the facet's substitutions.
        expr* e = get_expr(n->get_th_var(get_id()));
        if (m_seq.is_re(e))
            return alloc(expr_wrapper_proc, to_app(e));
        SASSERT (m_seq.is_seq(e));
        seq::eq_tree::node const* snap = m_tree.sat_snapshot();
        expr_ref_vector resolved(m);
        if (snap)
            m_ambient->eq_facet(const_cast<seq::eq_tree::node&>(*snap)).eliminate(e, resolved);
        else
            m_seq.str.get_concat_units(e, resolved);

        seq_model_value_proc* proc = alloc(seq_model_value_proc, *this, e->get_sort());
        seq::solver_facet_i const* sf = snap ? &m_ambient->solver_facet(const_cast<seq::eq_tree::node&>(*snap)) : nullptr;

        // Respect any arithmetic length fixed for an otherwise
        // unconstrained sequence variable.
        auto mk_length_correct_fresh_value = [&](expr* t) -> expr* {
            expr* fallback = m_factory->get_fresh_value(t->get_sort());
            // May not be referenced yet; evaluating the length of t below can
            // create and release terms that share it.
            m_factory->add_trail(fallback);
            if (!sf)
                return fallback;
            rational len;
            expr_ref len_t(m_seq.str.mk_length(t), m);
            m_th_rewriter(len_t);
            if (!sf->value(len_t, len) || !len.is_int() || len.is_neg())
                return fallback;
            if (len.is_zero())
                return m_seq.str.mk_empty(t->get_sort());
            if (!m_seq.is_string(t->get_sort())) {
                expr_ref_vector units(m);
                m_seq.str.get_concat_units(fallback, units);
                SASSERT(!units.empty());
                if (len <= rational(units.size()))
                    units.shrink(len.get_unsigned());
                else {
                    expr_ref exponent(m_autil.mk_int(len - rational(units.size())), m);
                    units.push_back(m_seq.str.mk_power(units.back(), exponent));
                }
                expr* result = m_seq.str.mk_concat(units, t->get_sort());
                m_factory->add_trail(result);
                return result;
            }
            zstring s;
            if (m_seq.str.is_string(fallback, s) && rational(s.length()) == len)
                return fallback;
            expr_ref marker(m_seq.str.mk_string(zstring(m_seq.max_char() - m_next_fresh_len_marker++)), m);
            expr_ref filler(m_seq.str.mk_string(zstring("a")), m);
            expr_ref exponent(m_autil.mk_int(len - rational(1)), m);
            expr_ref repeated(m_seq.str.mk_power(filler, exponent), m);
            expr* result = m_seq.str.mk_concat(marker, repeated);
            m_factory->add_trail(result);
            return result;
        };

        // Append token `t`, either as a literal or as a dependency whose
        // model value will be spliced in later.
        std::function<void(expr*)> add_token = [&](expr* t) {
            expr* sub = nullptr, *s = nullptr, *k = nullptr;
            rational count;
            if (m_model_subst.find(t, sub)) {
                expr_ref_vector toks(m);
                m_seq.str.get_concat_units(sub, toks);
                for (expr* t2 : toks)
                    add_token(t2);
                return;
            }
            expr* ch = nullptr;
            if (m_seq.str.is_unit(t, ch)) {
                if (m.is_value(ch) || !ctx.e_internalized(ch))
                    proc->add_literal(t);
                else {
                    enode* en = ctx.get_enode(ch);
                    // Non-relevant enodes have no model_value_proc.
                    if (ctx.is_relevant(en))
                        proc->add_dependency(en, true);
                    else
                        proc->add_literal(m_seq.str.mk_unit(m_seq.str.mk_char(0)));
                }
            }
            else if (m_seq.str.is_power(t, s, k) &&
                     (m_autil.is_numeral(k, count) || (sf && sf->value(k, count))) && count.is_int()) {
                if (!count.is_pos())
                    proc->add_literal(m_seq.str.mk_empty(t->get_sort()));
                else {
                    expr_ref exponent(m_autil.mk_int(count), m);
                    // The base may be a variable bound by the leaf's substitutions.
                    expr_ref_vector base_toks(m);
                    if (snap)
                        m_ambient->eq_facet(const_cast<seq::eq_tree::node&>(*snap)).eliminate(s, base_toks);
                    else
                        m_seq.str.get_concat_units(s, base_toks);
                    proc->begin_power(exponent);
                    for (expr* b : base_toks) {
                        add_token(b);
                    }
                    proc->end_power();
                }
            }
            else if (!ctx.e_internalized(t) && is_uninterp_const(t) && m_seq.is_seq(t)) {
                expr* v = mk_length_correct_fresh_value(t);
                m_model_subst.insert(t, v);
                m_model_pin.push_back(v);
                proc->add_literal(v);
            }
            else if (m.is_value(t) || !ctx.e_internalized(t)) {
                proc->add_literal(t);
            }
            else {
                enode* en = ctx.get_enode(t);
                // Avoid a self-dependency on the very enode being built.
                if (en->get_root() == n) {
                    proc->add_literal(to_app(mk_length_correct_fresh_value(t)));
                    return;
                }
                // Non-relevant subterms have no model_value_proc.
                if (ctx.is_relevant(en))
                    proc->add_dependency(en, false);
                else
                    proc->add_literal(m_seq.str.mk_empty(t->get_sort()));
            }
        };
        for (expr* t : resolved)
            add_token(t);
        return proc;
    }

    bool theory_nseq::check_fixed_length(expr* e, bool instantiate) {
        expr_ref len(m_seq.str.mk_length(e), m), guard(m);
        rational lo(0), hi;
        lower_bound(len, lo);
        if (!lo.is_unsigned() || lo > rational(20))
            return false;
        unsigned end = 20;
        if (upper_bound(len, hi) && hi.is_unsigned() && hi < rational(end))
            end = hi.get_unsigned();
        unsigned length = lo.get_unsigned();
        for (; length <= end; ++length) {
            guard = m.mk_eq(len, m_autil.mk_int(length));
            if (!m_fixed_length_guards.contains(guard) &&
                (!ctx.b_internalized(guard) || ctx.get_assignment(ctx.get_literal(guard)) != l_false))
                break;
        }
        if (length > end)
            return false;
        if (!instantiate)
            return true;
        expr_ref seq(e, m), head(m), tail(m);
        expr_ref_vector units(m);
        for (unsigned i = 0; i < length; ++i) {
            m_sk.decompose(seq, head, tail);
            units.push_back(head);
            seq = tail;
        }
        seq = m_seq.str.mk_concat(units.size(), units.data(), e->get_sort());
        expr_ref eq(m.mk_eq(e, seq), m);
        if (!ctx.b_internalized(eq))
            ctx.internalize(eq, true);
        // A short length is a guarded choice, never an unconditional equality.
        expr_ref value(m_autil.mk_int(length), m);
        expr_ref lower(m_autil.mk_ge(len, value), m), upper(m_autil.mk_le(len, value), m);
        // Use bounds, as in SAT-snapshot reconciliation, to avoid equality re-internalization loops.
        literal lo_lit = mk_literal(lower), hi_lit = mk_literal(upper);
        literal clause[] = { ~lo_lit, ~hi_lit, mk_literal(eq) };
        ctx.mk_th_axiom(get_id(), 3, clause);
        ctx.mark_as_relevant(lo_lit);
        ctx.mark_as_relevant(hi_lit);
        ctx.force_phase(lo_lit);
        ctx.force_phase(hi_lit);
        pin(guard);
        m_fixed_length_guards.insert(guard);
        ctx.push_trail(insert_obj_trail<expr>(m_fixed_length_guards, guard));
        ++m_num_fixed_length_axioms;
        return true;
    }

    bool theory_nseq::check_fixed_lengths(bool instantiate) {
        for (unsigned v = 0; v < get_num_vars() && m.inc(); ++v) {
            expr* e = get_expr(v);
            if ((!is_uninterp_const(e) && !m_seq.str.is_extract(e) && !m_seq.str.is_at(e)) ||
                !m_seq.is_string(e->get_sort()) ||
                !ctx.is_relevant(get_enode(v)))
                continue;
            if (is_uninterp_const(e)) {
                bool selected = false;
                for (enode* p : get_enode(v)->get_root()->get_parents()) {
                    app* t = to_app(p->get_expr());
                    if (ctx.is_relevant(p) &&
                        (((m_seq.str.is_at(t) || m_seq.str.is_extract(t) || m_seq.str.is_index(t)) &&
                          ctx.get_enode(t->get_arg(0))->get_root() == get_enode(v)->get_root()) ||
                         (m_seq.str.is_replace(t) &&
                          (ctx.get_enode(t->get_arg(0))->get_root() == get_enode(v)->get_root() ||
                           ctx.get_enode(t->get_arg(1))->get_root() == get_enode(v)->get_root())))) {
                        selected = true;
                        break;
                    }
                }
                if (!selected)
                    continue;
            }
            if (check_fixed_length(e, instantiate))
                return true;
        }
        return false;
    }

    final_check_status theory_nseq::final_check_eh(unsigned) {
        ++m_num_final_checks;
        auto& hf = m_ambient->ho_facet(*m_root);

        // Registration alone must not replay unrelated theories into the
        // arithmetic backend. Later sequence terms can still activate nseq.
        if (get_num_vars() == 0 && m_num_unhandled == 0 && hf.is_satisfied())
            return FC_DONE;

        for (app* term : hf.terms()) {
            if (!m_seq.str.is_map(term) && !m_seq.str.is_mapi(term))
                continue;
            expr* input = nullptr, *shape = nullptr;
            VERIFY(hf.is_ho_term(term, input));
            if (!find_ho_elaboration(input, shape) && propagate_ho_witness(input))
                return FC_CONTINUE;
            expr_ref length(m_seq.str.mk_length(input), m);
            rational lo, hi;
            if (!hf.is_unfolded(term) && !find_ho_elaboration(input, shape) &&
                lower_bound(length, lo) && upper_bound(length, hi) && lo == hi &&
                check_fixed_length(input, true))
                return FC_CONTINUE;
        }

        flush_assigned_literals();
        if (hf.propagate_lengths())
            return FC_CONTINUE;

        if (hf.propagate_model(m_ambient->solver_facet(*m_root)))
            return FC_CONTINUE;

        if (hf.propagate())
            return FC_CONTINUE;

        // Unfold HO definitions before arranging their sequence arguments.
        if (assume_shared_equalities())
            return FC_CONTINUE;

        if (check_ubv_strings())
            return FC_CONTINUE;

        if (!check_itos_coherence())
            return FC_CONTINUE;

        if (!m_pending_assumptions.empty()) {

            if (all_of(m_pending_assumptions, [&](literal lit) { return ctx.get_assignment(lit) == l_true; })) {
                if (check_stoi_coherence()) {
                    if (branch_stoi_digit())
                        return FC_CONTINUE;
                    return accept_leaf();
                }
                m_pending_assumptions.reset();
                return FC_CONTINUE;
            }

            SASSERT(all_of(m_pending_assumptions, [&](literal lit) { return ctx.get_assignment(lit) != l_undef; }));

            // A required hypothesis turned false; discard the snapshot.
            m_pending_assumptions.reset();
        }

        flush_assigned_literals();
        if (m_leaf_is_kept) {
            if (has_length_guard()) {
                if (!m_kept_leaf)
                    m_kept_leaf = m_tree.detach_sat_snapshot();
            }
            else if (accept_kept_leaf()) {
                if (!check_stoi_coherence() || branch_stoi_digit())
                    return FC_CONTINUE;
                return m_num_unhandled || !hf.is_satisfied() ? FC_GIVEUP : FC_DONE;
            }
        }
        seq::eq_tree::dep_tracker letter_dep = nullptr;
        if (!m.proofs_enabled() && m_ambient->mem_facet(*m_root).check_letter_conflict(m_ambient->eq_facet(*m_root), letter_dep)) {
            ++m_num_letter_refuted;
            report_conflict(letter_dep);
            return FC_CONTINUE;
        }
        bool root_asked = false;
        if (!m.proofs_enabled() && m_mem_leaf &&
            m_ambient->fparams().m_seq_monadic_leaf &&
            m_ambient->fparams().m_seq_monadic_leaf_root) {
            seq::eq_tree::dep_tracker dep = nullptr;
            if (m_mem_leaf->root_refute(m_ambient->mem_facet(*m_root), dep, root_asked) == l_false) {
                report_conflict(dep);
                return FC_CONTINUE;
            }
        }
        if (m_mem_leaf)
            m_mem_leaf->reset_root_ask(root_asked);
        if (!m_ambient->stoi_facet(*m_root).check_stoi_coherence(*m_ambient, true))
            return FC_CONTINUE;
        bool conversions = !m_ambient->stoi_facet(*m_root).terms().empty();
        unsigned fixed_length_head_start = 2048 + 128;
        if (!conversions) {
            for (unsigned v = 0; v < get_num_vars() && m.inc(); ++v) {
                expr* e = get_expr(v);
                if (!m_seq.str.is_replace(e) || !ctx.is_relevant(get_enode(v)))
                    continue;
                expr_ref result_length(m_seq.str.mk_length(e), m);
                expr_ref source_length(m_seq.str.mk_length(to_app(e)->get_arg(0)), m);
                rational lo, hi;
                if (upper_bound(result_length, hi) && hi.is_unsigned() && hi <= rational(20) &&
                    lower_bound(source_length, lo) && lo > hi) {
                    // A short shrinking replacement benefits from length witnesses before word search.
                    fixed_length_head_start = 32;
                    break;
                }
            }
        }
        // Keep the head start cumulative across final checks; conversion coherence takes precedence.
        unsigned const search_start = m_tree.get_stats().m_num_dfs_nodes;
        bool guarded = has_length_guard();
        if (!guarded && !conversions && search_start - m_num_equal_search_nodes >= fixed_length_head_start && check_fixed_lengths())
            return FC_CONTINUE;
        // Skip depth bounds that cannot cover the freshly flushed work.
        m_tree.set_min_search_depth(m_lits_qhead);
        bool fixed_lengths = !conversions && check_fixed_lengths(false);
        if (guarded) {
            conversions = fixed_lengths = false;
            if (++m_num_guarded_searches > 4) {
                withdraw_leaf_lengths();
                return FC_CONTINUE;
            }
        }
        stx::search_result res;
        m_proof_context.reset();
        try {
            if (conversions || fixed_lengths)
                m_tree.set_max_nodes(conversions || !m_fixed_length_guards.empty() ?
                                     m_tree.get_stats().m_num_dfs_nodes + 128 :
                                     fixed_length_head_start + m_num_equal_search_nodes);
            else if (guarded)
                // Lengths that the leaf only happened to have make some words
                // hard to find. Do not spend much on them.
                m_tree.set_max_nodes(search_start + 256);
            res = m_tree.solve();
            m_tree.set_max_nodes(0);
            if (fixed_lengths &&
                (res == stx::search_result::unknown || res == stx::search_result::depth_cutoff) &&
                check_fixed_lengths())
                return FC_CONTINUE;
            if (conversions &&
                (res == stx::search_result::unknown || res == stx::search_result::depth_cutoff)) {
                // Refute cheap word constraints first, but do not strand numeric conversions behind search.
                if (!check_stoi_coherence())
                    return FC_CONTINUE;
                res = m_tree.solve();
            }
            else if (fixed_lengths &&
                     (res == stx::search_result::unknown || res == stx::search_result::depth_cutoff))
                res = m_tree.solve();
        }
        catch (const std::exception&) {
            m_tree.set_max_nodes(0);
#if 0
            // Preserve any partial dot trace on cancellation.
            if (m_tree.dot_trace_enabled()) {
                if (char const* path = getenv("NSEQ_DOT_FILE")) {
                    std::ofstream dot(path);
                    if (dot)
                        m_tree.to_dot(dot);
                }
            }
#endif
            throw;
        }
#if 0
        if (m_tree.dot_trace_enabled()) {
            if (char const* path = getenv("NSEQ_DOT_FILE")) {
                std::ofstream dot(path);
                if (dot)
                    m_tree.to_dot(dot);
            }
        }
#endif
        if (guarded) {
            m_num_equal_search_nodes += m_tree.get_stats().m_num_dfs_nodes - search_start;
            if (res != stx::search_result::sat && !m.limit().is_canceled()) {
                withdraw_leaf_lengths();
                return FC_CONTINUE;
            }
        }
        bool second_search = false;
        if (res != stx::search_result::sat && res != stx::search_result::unsat) {
            // Reconcile digits only after word search stalls, not at its preliminary node budget.
            if (conversions && branch_stoi_digit(true))
                return FC_CONTINUE;
            // The search is stuck. Only now compare the lengths in the
            // negative containments that it retained: every answer of the
            // first search stands as it is.
            if (res == stx::search_result::unknown && !m.limit().is_canceled())
                second_search = search_equal_lengths(res, m_tree.get_stats().m_num_dfs_nodes - search_start);
        }
        switch (res) {
        case stx::search_result::sat: {
            if (m_tree.get_stats().m_num_sat >= m_stoi_sat_head_start + 64) {
                if (!check_stoi_coherence() || branch_stoi_digit())
                    return FC_CONTINUE;
            }
            seq::eq_tree::node const* snap = m_tree.sat_snapshot();
            if (snap) {
                auto& node = const_cast<seq::eq_tree::node&>(*snap);
                expr_ref_vector assumptions(m);
                for (auto const& assumption : m_ambient->assumption_facet(node).assumptions())
                    assumptions.push_back(assumption.first);
                // Record exponent equalities from the leaf's arithmetic model.
                rational v;
                for (auto const& p : m_ambient->power_facet(node).powers())
                    if (m_ambient->solver_facet(node).value(p.m_n, v))
                        assumptions.push_back(m.mk_eq(p.m_n, m_autil.mk_numeral(v, true)));
                // The outer arithmetic model must use the lengths chosen
                // by the leaf that supplies the sequence model values.
                for (unsigned var = 0; var < get_num_vars(); ++var) {
                    expr* e = get_expr(var);
                    if (!m_seq.is_seq(e) || m.is_value(e) || !ctx.is_relevant(get_enode(var)))
                        continue;
                    expr_ref len(m_seq.str.mk_length(e), m);
                    m_th_rewriter(len);
                    if (m_ambient->solver_facet(node).value(len, v))
                        assumptions.push_back(m.mk_eq(len, m_autil.mk_numeral(v, true)));
                }
                // Assume t = k using t <= s && t >= s.
                // Otw. it internalise those atoms internally over and over again and 
                // propagates t = s false => Nothing leared. Will loop
                // not a general solution or protection against other solvers rewriting stuff
                if (ctx.get_theory(m_autil.get_family_id())) {
                    for (unsigned i = 0, sz = assumptions.size(); i < sz; ++i) {
                        expr* x = nullptr, *y = nullptr;
                        if (m.is_eq(assumptions.get(i), x, y) && m_autil.is_int(x) && m_autil.is_numeral(y)) {
                            assumptions.push_back(m_autil.mk_ge(x, y));
                            assumptions.set(i, m_autil.mk_le(x, y));
                        }
                    }
                }
                for (expr* a0 : assumptions) {
                    // A leaf of the first search is proposed as it always was.
                    expr_ref a = second_search ? mk_decidable_bound(a0) : expr_ref(a0, m);
                    literal lit = mk_literal(a);
                    bool_var bv = lit.var();
                    if (ctx.get_var_theory(bv) == null_theory_var)
                        ctx.set_var_theory(bv, get_id());
                    auto r = ctx.get_assignment(lit);
                    if (r == l_true)
                        continue;
                    if (r == l_false) {
                        // The context rejects the leaf. The search needs the
                        // literal, or it returns the same leaf again.
                        // flush_assigned_literals skips a literal that is not
                        // relevant when it passes it, and does not come back
                        // to it; mk_literal has only now made this one
                        // relevant.
                        add_rejected_assumption(lit);
                        m_pending_assumptions.reset();
                        return FC_CONTINUE;
                    }
                    if (r == l_undef) {
                        ctx.force_phase(lit);
                        // Arithmetic's model-based phase overrides the saved phase.
                        if (!lit.sign())
                            ctx.set_true_first_flag(bv);
                    }
                    m_pending_assumptions.push_back(lit);
                }
                if (!m_pending_assumptions.empty()) {
                    ctx.push_trail(restore_vector<literal_vector>(m_pending_assumptions, 0));
                    return FC_CONTINUE;
                }
            }
            // Refute word/regex constraints before unfolding numeric conversions.
            if (!check_stoi_coherence())
                return FC_CONTINUE;
            return accept_leaf();
        }

        case stx::search_result::unsat: {
            seq::eq_tree::dep_tracker dep = m_root->conflict_dep();
            if (dep || m_proofs.get_proof()) {
                report_conflict(dep, m_proofs.get_proof());
                return FC_CONTINUE;
            }
            return FC_GIVEUP;
        }
        default:
#if 0
            if (getenv("NSEQ_DUMP_UNKNOWN")) {
                std::cerr << "theory_nseq: giving up (" << (res == stx::search_result::unknown ? "unknown" : "depth_cutoff") << ")\n";
                for (unsigned id = 0; id < m_root->num_facets(); ++id)
                    if (m_root->has_facet(id))
                        m_root->facet(id).display(std::cerr) << "\n";
            }
#endif
            return FC_GIVEUP;
        }
    }

    expr_ref theory_nseq::mk_decidable_bound(expr* e) {
        expr* atom = e, *x = nullptr, *y = nullptr;
        bool sign = false;
        while (m.is_not(atom, atom))
            sign = !sign;
        bool is_le = m_autil.is_le(atom, x, y);
        if ((!is_le && !m_autil.is_ge(atom, x, y)) || !m_autil.is_int(x))
            return expr_ref(e, m);
        // not (x <= y) is x >= y + 1, and not (x >= y) is x <= y - 1.
        rational k(0), r;
        if (sign) {
            is_le = !is_le;
            k = rational(is_le ? -1 : 1);
        }
        expr_ref term(m);
        if (m_autil.is_numeral(y, r)) {
            term = x;
            k += r;
        }
        else if (m_autil.is_numeral(x, r)) {
            term = y;
            k = r - k;
            is_le = !is_le;
        }
        else
            term = m_autil.mk_sub(x, y);
        expr_ref bound(m_autil.mk_int(k), m);
        return expr_ref(is_le ? m_autil.mk_le(term, bound) : m_autil.mk_ge(term, bound), m);
    }

    bool theory_nseq::is_reduction_guard(expr* atom) {
        expr* h = nullptr, *n = nullptr;
        if (!m_seq.str.is_contains(atom, h, n))
            return false;
        // The first (last) occurrence of a pattern: the pattern does not
        // occur in a haystack with the word before (after) that occurrence.
        expr_ref_vector tokens(m);
        m_seq.str.get_concat(h, tokens);
        if (any_of(tokens, [&](expr* t) { return m_sk.is_indexof_left(t) || m_sk.is_last_indexof_right(t); }))
            return true;
        // A term over the haystack and the needle, up to equality.
        if (!ctx.e_internalized(h) || !ctx.e_internalized(n))
            return false;
        enode* hr = ctx.get_enode(h)->get_root();
        enode* nr = ctx.get_enode(n)->get_root();
        for (enode* p : hr->get_parents()) {
            expr* e = p->get_expr();
            if ((m_seq.str.is_replace(e) || m_seq.str.is_index(e) || m_seq.str.is_last_index(e)) &&
                p->get_arg(0)->get_root() == hr && p->get_arg(1)->get_root() == nr)
                return true;
        }
        return false;
    }

    bool theory_nseq::search_equal_lengths(stx::search_result& res, unsigned first_search_nodes) {
        SASSERT(m_reduction_guards.empty());
        on_scope_exit reset_guards([&]() { m_reduction_guards.reset(); });
        bool has_candidate = false;
        for (auto const& nc : m_ambient->ncontains_facet(*m_root).ncontains()) {
            if (!nc.active())
                continue;
            if (nc.m_origin && is_reduction_guard(nc.m_origin))
                m_reduction_guards.insert(nc.m_origin);
            else
                has_candidate = true;
        }
        if (!has_candidate)
            return false;
        if (!m_ncontains_equal) {
            // Registered on first use and as the last completion plugin. Until
            // then, and while it is off, a search visits the nodes it visits
            // without this step.
            m_ncontains_equal = alloc(seq::ncontains_equal_split, m, m_seq,
                                      [this](expr* atom) { return m_reduction_guards.contains(atom); });
            m_tree.add_completion_plugin(m_ncontains_equal);
        }
        // The lengths of k containments have up to 3^k cases. This search
        // visits the nodes of the search before it again and has a fixed
        // number of nodes for the cases. 256 is an empirical value: it is
        // the smallest power of two that keeps every answer that the
        // inputs of #12040 get from this search.
        unsigned const num_case_nodes = 256;
        unsigned const start = m_tree.get_stats().m_num_dfs_nodes;
        m_tree.set_max_nodes(start + first_search_nodes + num_case_nodes);
        m_ncontains_equal->set_enabled(true);
        on_scope_exit restore([&]() {
            m_ncontains_equal->set_enabled(false);
            m_tree.set_max_nodes(0);
            m_num_equal_search_nodes += m_tree.get_stats().m_num_dfs_nodes - start;
        });
        ++m_num_equal_searches;
        res = m_tree.solve();
        return true;
    }

    void theory_nseq::init_search_eh() {
        m_stoi_sat_head_start = m_tree.get_stats().m_num_sat;
        m_num_length_proposals = 0;
        m_leaf_is_kept = false;
        m_kept_leaf = nullptr;
    }

    void theory_nseq::push_scope_eh() {
        theory::push_scope_eh();
        m_tree.push_facets();
    }

    void theory_nseq::pop_scope_eh(unsigned num_scopes) {
        for (unsigned i = 0; i < num_scopes; ++i)
            m_tree.pop_facets();
        theory::pop_scope_eh(num_scopes);
    }

    theory* theory_nseq::mk_fresh(context* new_ctx) {
        auto* th = alloc(theory_nseq, *new_ctx);
        th->m_num_length_guards = m_num_length_guards; // a copy can have clauses with the old guards
        return th;
    }

    void theory_nseq::display(std::ostream& out) const {
        out << "theory_nseq: " << m_num_final_checks << " final checks, " << m_num_conflicts << " conflicts\n";
        out << "  ho terms: " << m_ambient->ho_facet(*m_root).terms().size() << "\n";
        m_tree.display(out);
    }

    void theory_nseq::collect_statistics(::statistics& st) const {
        st.update("nseq final checks", m_num_final_checks);
        st.update("nseq index suffix axioms", m_num_index_suffix_axioms);
        st.update("nseq fixed length axioms", m_num_fixed_length_axioms);
        st.update("nseq stoi digit axioms", m_num_stoi_digit_axioms);
        st.update("nseq stoi digit guesses", m_num_stoi_digit_guesses);
        st.update("nseq equal length searches", m_num_equal_searches);
        st.update("nseq conflicts", m_num_conflicts);
        st.update("nseq root letter-count refutations", m_num_letter_refuted);
        seq::ho_facet const& hf = m_ambient->ho_facet(*m_root);
        st.update("nseq length axioms", hf.num_length_axioms());
        st.update("nseq ho unfolds", hf.num_ho_unfolds());
        if (m.proofs_enabled()) {
            auto const& ps = m_tree.dep_mgr().get_stats();
            st.update("nseq proof steps projected", ps.m_projected);
            st.update("nseq proof premises projected", ps.m_projected_premises);
            st.update("nseq proof leaf hypotheses", ps.m_leaf_hypotheses);
            st.update("nseq proof sources skipped", ps.m_skipped_sources);
            st.update("nseq proof steps full", ps.m_unprojected);
            st.update("nseq proof premises full", ps.m_unprojected_premises);
            st.update("nseq proof cited outside context", m_proofs.num_cited_outside());
            auto const& ts = m_proofs.get_stats();
            st.update("nseq proof frames full", ts.m_full_frames);
            st.update("nseq proof frames projected", ts.m_projected_frames);
            st.update("nseq proof core closures", ts.m_core_closures);
            st.update("nseq proof direct refutations", ts.m_direct_refutations);
            st.update("nseq proof choices pruned", ts.m_pruned_choices);
            st.update("nseq proof aborted branches", ts.m_aborted_branches);
        }
        m_tree.collect_statistics(st);
    }

    void theory_nseq::ensure_length_var(expr* e) {
        SASSERT(e && m_seq.is_seq(e));
        if (!ctx.e_internalized(e))
            ctx.internalize(e, false);
        enode* first = ctx.get_enode(e);
        enode* curr = first;
        do {
            // Expose constructor lengths on every member of the class.
            expr_ref len(m_seq.str.mk_length(curr->get_expr()), m);
            if (!ctx.e_internalized(len))
                ctx.internalize(len, false);
            enqueue_axiom(len);
            curr = curr->get_next();
        }
        while (curr != first);
    }

    void theory_nseq::ensure_length_var_single(expr* e) {
        SASSERT(e && m_seq.is_seq(e));
        expr_ref len(m_seq.str.mk_length(e), m);
        if (!ctx.e_internalized(len))
            ctx.internalize(len, false);
        enqueue_axiom(len);
    }

    void theory_nseq::enforce_length_coherence(expr* lhs, expr* rhs) {
        if (m_seq.str.is_concat(lhs) && m_seq.str.is_concat(rhs))
            return;
        expr_ref len_lhs(m_seq.str.mk_length(lhs), m);
        expr_ref len_rhs(m_seq.str.mk_length(rhs), m);
        bool has_lhs = ctx.e_internalized(len_lhs);
        bool has_rhs = ctx.e_internalized(len_rhs);
        // String-sorted sequences already get thorough length exposure via
        // the mem/eq facets' own word-level reasoning; walking the full
        // equivalence class here as well is redundant there and has shown
        // to perturb unrelated string search (e.g. 3999.smt2). Non-string
        // element sorts (as used by map/fold accumulators) have no such
        // separate word-level length tracking and rely on this coherence
        // call to expose lengths across the whole class.
        bool walk_class = !m_seq.is_string(lhs->get_sort());
        if (has_lhs && !has_rhs)
            walk_class ? ensure_length_var(rhs) : ensure_length_var_single(rhs);
        else if (has_rhs && !has_lhs)
            walk_class ? ensure_length_var(lhs) : ensure_length_var_single(lhs);
    }

    bool theory_nseq::add_ho_eq(expr* lhs, expr* rhs, expr* premise, proof* pr) {
        expr_ref normalized(rhs, m);
        m_th_rewriter(normalized);
        rhs = normalized;
        if (!ctx.e_internalized(lhs))
            ctx.internalize(lhs, false);
        if (!ctx.e_internalized(rhs))
            ctx.internalize(rhs, false);
        if (ctx.get_enode(lhs)->get_root() == ctx.get_enode(rhs)->get_root())
            return false;

        expr_ref eq(m.mk_eq(lhs, rhs), m);
        if (!ctx.b_internalized(eq))
            ctx.internalize(eq, true);
        literal lit = ctx.get_literal(eq);
        ctx.mark_as_relevant(lit);
        if (ctx.get_assignment(lit) == l_true)
            return false;
        if (premise) {
            ctx.force_phase(lit);
            if (!lit.sign())
                ctx.set_true_first_flag(lit.var());
            literal guard = mk_literal(premise);
            if (m.is_and(premise))
                for (expr* e : *to_app(premise)) {
                    literal bound = mk_literal(e);
                    ctx.force_phase(bound);
                    if (!bound.sign())
                        ctx.set_true_first_flag(bound.var());
                }
            if (ctx.get_assignment(guard) == l_undef) {
                ctx.force_phase(guard);
                if (!guard.sign())
                    ctx.set_true_first_flag(guard.var());
            }
            literal clause[] = {~guard, lit};
            m_ax.add_axiom_clause(2, clause, pr);
        }
        else
            m_ax.add_axiom_clause(1, &lit, pr);
        TRACE(seq, tout << "nseq ho equality: "
                        << mk_bounded_pp(lhs, m, 3) << " = "
                        << mk_bounded_pp(rhs, m, 3) << "\n";);
        return true;
    }

    bool theory_nseq::is_ho_input(expr* term) const {
        if (!ctx.e_internalized(term))
            return false;
        enode* root = ctx.get_enode(term)->get_root();
        auto& hf = m_ambient->ho_facet(*m_root);
        for (enode* parent : root->get_parents()) {
            expr* input = nullptr;
            if (ctx.is_relevant(parent) && hf.is_ho_term(parent->get_expr(), input) &&
                ctx.get_enode(input)->get_root() == root)
                return true;
        }
        return false;
    }

    bool theory_nseq::propagate_ho_witness(expr* term) {
        if (!ctx.e_internalized(term))
            return false;
        enode* root = ctx.get_enode(term)->get_root();
        expr_ref_vector predicates(m);
        for (enode* parent : root->get_parents()) {
            expr* p = parent->get_expr(), *needle = nullptr, *source = nullptr;
            if ((m_seq.str.is_prefix(p, needle, source) || m_seq.str.is_suffix(p, needle, source) ||
                 m_seq.str.is_contains(p, source, needle)) &&
                ctx.get_enode(source)->get_root() == root && ctx.is_relevant(parent) &&
                ctx.b_internalized(p) && ctx.get_assignment(ctx.get_literal(p)) == l_true)
                predicates.push_back(p);
        }
        for (expr* p : predicates) {
            if (m_seq.str.is_contains(p)) {
                expr* source = to_app(p)->get_arg(0), *needle = to_app(p)->get_arg(1);
                expr_ref left(m_ambient->mk_fresh_var("contains-left", source->get_sort(), {p}), m);
                expr_ref right(m_ambient->mk_fresh_var("contains-right", source->get_sort(), {p}), m);
                expr_ref suffix(m_seq.str.mk_concat(needle, right), m);
                expr_ref concat(m_seq.str.mk_concat(left, suffix), m);
                if (propagate_eq(ctx.get_literal(p), source, concat))
                    return true;
                continue;
            }
            expr* needle = to_app(p)->get_arg(0), *source = to_app(p)->get_arg(1);
            bool prefix = m_seq.str.is_prefix(p);
            expr_ref tail(m_ambient->mk_fresh_var(prefix ? "prefix" : "suffix", source->get_sort(), {p}), m);
            expr_ref concat(prefix ? m_seq.str.mk_concat(needle, tail) : m_seq.str.mk_concat(tail, needle), m);
            if (propagate_eq(ctx.get_literal(p), source, concat))
                return true;
        }
        return false;
    }

    bool theory_nseq::find_ho_elaboration(expr* term, expr*& elaboration) const {
        elaboration = nullptr;
        if (!ctx.e_internalized(term))
            return false;
        enode* root = ctx.get_enode(term)->get_root();
        enode* curr = root;
        expr* concat = nullptr;
        do {
            expr* e = curr->get_expr();
            expr* a1 = nullptr, *a2 = nullptr;
            if (m_seq.str.is_empty(e) ||
                m_seq.str.is_unit(e, a1)) {
                elaboration = e;
                return true;
            }
            if (!concat && m_seq.str.is_concat(e, a1, a2) &&
                (!ctx.e_internalized(a1) || ctx.get_enode(a1)->get_root() != root) &&
                (!ctx.e_internalized(a2) || ctx.get_enode(a2)->get_root() != root))
                concat = e;
            curr = curr->get_next();
        }
        while (curr != root);
        elaboration = concat;
        return elaboration != nullptr;
    }

    bool theory_nseq::get_num_value(expr* e, rational& val) {
        expr_ref e2(m);
        m_th_rewriter(e, e2);
        return m_arith_value.get_value_equiv(e2, val) && val.is_int();
    }

    bool theory_nseq::lower_bound(expr* e, rational& lo) {
        if (!m_autil.is_int(e))
            return false;
        expr_ref e2(m);
        m_th_rewriter(e, e2);
        bool is_strict = true;
        return m_arith_value.get_lo_equiv(e2, lo, is_strict) && !is_strict && lo.is_int();
    }

    bool theory_nseq::upper_bound(expr* e, rational& hi) {
        if (!m_autil.is_int(e))
            return false;
        expr_ref e2(m);
        m_th_rewriter(e, e2);
        bool is_strict = true;
        return m_arith_value.get_up_equiv(e2, hi, is_strict) && !is_strict && hi.is_int();
    }

    // Same trick as in seq
    void theory_nseq::add_ubv_string(expr* e) {
        expr* b = to_app(e)->get_arg(0);
        if (!any_of(m_ubv_strings, [&](expr* e2) { return to_app(e2)->get_arg(0)->get_sort() == b->get_sort(); }))
            m_ax.add_ubv2ch_axioms(b->get_sort());
        m_ax.add_ubv2s_len_axiom(b);
        m_ubv_strings.push_back(e);
        ctx.push_trail(push_back_vector<expr_ref_vector>(m_ubv_strings));
    }

    // instantiate the ubv axioms lazily (as expensive)
    bool theory_nseq::check_ubv_strings() {
        bv_util bv(m);
        bool change = false;
        for (expr* e : m_ubv_strings) {
            if (m_ubv_done.contains(e))
                continue;
            change = true;
            expr* b = to_app(e)->get_arg(0);
            rational len;
            if (get_num_value(m_seq.str.mk_length(e), len) && len.is_unsigned())
                m_ax.add_ubv2s_len_axiom(b, len.get_unsigned());
            rational value(0);
            bool all_bits_assigned = true;
            for (unsigned i = 0; i < bv.get_bv_size(b); ++i) {
                expr_ref bit(bv.mk_bit2bool(b, i), m);
                literal lit = mk_literal(bit);
                if (ctx.get_assignment(lit) == l_undef) {
                    ctx.mark_as_relevant(lit);
                    all_bits_assigned = false;
                }
                else if (ctx.get_assignment(lit) == l_true)
                    value += rational::power_of_two(i);
            }
            if (!all_bits_assigned)
                continue;
            unsigned k = 0;
            for (; value >= 10; ++k)
                value = div(value, rational(10));
            m_ax.add_ubv2s_axiom(b, k);
            m_ubv_done.insert(e);
            ctx.push_trail(insert_obj_trail<expr>(m_ubv_done, e));
        }
        return change;
    }

    // Forward to stoi_facet, which owns the coherence-checking logic.
    bool theory_nseq::check_stoi_coherence() {
        return m_ambient->stoi_facet(*m_root).check_stoi_coherence(*m_ambient);
    }

    bool theory_nseq::check_itos_coherence() {
        if (m_ambient->stoi_facet(*m_root).terms().empty())
            return true;
        for (unsigned v = 0; v < get_num_vars() && m.inc(); ++v) {
            expr* e = get_expr(v);
            expr* n = nullptr;
            rational lo, hi;
            if (!m_seq.str.is_itos(e, n) || !ctx.is_relevant(get_enode(v)))
                continue;
            if (!lower_bound(n, lo) || !upper_bound(n, hi) || lo != hi)
                continue;
            expr_ref value(m_autil.mk_numeral(lo, true), m);
            expr_ref guard(m.mk_eq(n, value), m);
            if (m_itos_guards.contains(guard))
                continue;
            expr_ref_vector expressions(m);
            proof_ref pr = m_ax.mk_itos_coherence_clause(e, lo, expressions);
            literal result = mk_literal(expressions.get(2));
            if (ctx.get_assignment(result) == l_true)
                continue;
            literal lo_lit = mk_literal(expressions.get(0)), hi_lit = mk_literal(expressions.get(1));
            literal clause[] = {lo_lit, hi_lit, result};
            m_ax.add_axiom_clause(3, clause, pr);
            ctx.mark_as_relevant(result);
            pin(guard);
            m_itos_guards.insert(guard);
            ctx.push_trail(insert_obj_trail<expr>(m_itos_guards, guard));
            m_pending_assumptions.reset();
            return false;
        }
        return true;
    }

    bool theory_nseq::branch_stoi_digit(bool stalled) {
        // Give ordinary snapshot/coherence reconciliation a query-local head start.
        if (!stalled && m_tree.get_stats().m_num_sat < m_stoi_sat_head_start + 64)
            return false;
        for (auto const& term : m_ambient->stoi_facet(*m_root).terms()) {
            expr* e = term.first;
            expr* arg = to_app(e)->get_arg(0);
            if (m_seq.str.max_length(arg) != 1 ||
                (!m_seq.str.is_at(arg) && !m_seq.str.is_extract(arg)))
                continue;
            rational value;
            if (!get_num_value(e, value))
                continue;
            if (!value.is_unsigned() || value.get_unsigned() > 9)
                continue;
            char digit[] = {static_cast<char>('0' + value.get_unsigned()), 0};
            expr_ref word(m_seq.str.mk_string(digit), m);
            expr_ref word_eq(m.mk_eq(arg, word), m);
            literal b = mk_literal(word_eq);
            if (ctx.get_assignment(b) == l_true)
                continue;
            if (ctx.get_assignment(b) == l_undef) {
                ctx.force_phase(b);
                ctx.mark_as_relevant(b);
                m_pending_assumptions.reset();
                ++m_num_stoi_digit_guesses;
                return true;
            }
            expr_ref numeral(m_autil.mk_numeral(value, true), m);
            expr_ref value_eq(m.mk_eq(e, numeral), m);
            literal a = mk_literal(value_eq);
            if (ctx.get_assignment(a) == l_false)
                continue;
            ctx.mark_as_relevant(a);
            ctx.mark_as_relevant(b);
            literal clause[] = {~a, b};
            ctx.mk_th_axiom(get_id(), 2, clause);
            m_pending_assumptions.reset();
            ++m_num_stoi_digit_axioms;
            // A cutoff guess is not a validated SAT snapshot assumption.
            return true;
        }
        return false;
    }

}
