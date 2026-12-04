/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    seq_solver.cpp

Abstract:

    Native EUF/SAT sequence solver using the theory_nseq facet engine.

Author:

    Nikolaj Bjorner (nbjorner) 2026
    Clemens Eisenhofer 2026
    Margus Veanes 2026

--*/
#include "sat/smt/seq_solver.h"
#include "sat/smt/seq_ambient_context.h"
#include "sat/smt/euf_solver.h"
#include "sat/smt/arith_solver.h"
#include "sat/sat_solver.h"
#include "ast/expr_substitution.h"
#include "ast/bv_decl_plugin.h"
#include "util/trail.h"
#include "ast/ast_ll_pp.h"
#include <functional>
#include <fstream>
#include <map>

namespace seq {
    using euf::null_theory_var;

    // Model-value builder for a seq-sorted enode. Non-literal tokens are
    // recorded as dependencies and spliced back in once their values are
    // available, so shared subterms keep their actual model values.
    class solver::seq_model_value_proc {
        solver&       th;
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
        seq_model_value_proc(solver& th, sort* s) : th(th), m_sort(s), m_pin(th.m) {}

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

        void add_dependencies(enode* n, top_sort<enode>& deps) {
            deps.insert(n, nullptr);
            for (enode* d : m_dep_enodes)
                deps.add(n, d);
        }

        expr_ref_vector dependency_values(expr_ref_vector const& values) {
            expr_ref_vector result(th.m);
            for (enode* n : m_dep_enodes)
                result.push_back(values.get(n->get_root_id()));
            return result;
        }

        app* mk_value(expr_ref_vector const& values) {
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

    solver::solver(euf::solver& ctx) :
        th_euf_solver(ctx, symbol("seq"), ctx.get_manager().mk_family_id("seq")),
        m_seq(m),
        m_autil(m),
        m_rewriter(m),
        m_th_rewriter(m),
        m_arith_value(ctx),
        m_pin(m),
        m_ax(m_th_rewriter),
        m_sk(m, m_th_rewriter),
        m_axioms(m),
        m_ubv_strings(m),
        m_tree(ctx.get_trail_stack(), m.limit()),
        m_proofs(m, m_tree.dep_mgr()),
        m_proof_context(m),
        m_root(m_tree.mk_root()),
        m_solver(m, m_autil, m_tree.dep_mgr()),
        m_model_pin(m)
    {
        m_fparams = ctx.get_config();
        std::function<void(expr_ref_vector const&)> clauses = [this](expr_ref_vector const& c) { add_axiom_clause(c); };
        std::function<void(expr*)> phase = [this](expr* e) { prefer(mk_literal(e)); };
        std::function<void()> digits = [this]() { ensure_digits(); };
        m_ax.set_add_clause(clauses);
        m_ax.set_phase(phase);
        m_ax.set_ensure_digits(digits);
        m_ambient = alloc(seq::solver_ambient_context, *this);
        m_tree.set_ambient_context(m_ambient.get());
        if (m.proofs_enabled()) {
            m_tree.set_proof_tracker(&m_proofs);
            m_proofs.set_context_facts([this](expr_ref_vector& facts) {
                facts.append(m_proof_context);
                for (auto const& a : m_assumptions) {
                    if (a.lit != null_literal) {
                        expr_ref atom(this->ctx.bool_var2expr(a.lit.var()), m);
                        facts.push_back(a.lit.sign() ? m.mk_not(atom) : atom.get());
                    }
                    else {
                        expr_ref eq(m.mk_eq(a.n1->get_expr(), a.n2->get_expr()), m);
                        facts.push_back(a.is_diseq ? m.mk_not(eq) : eq.get());
                    }
                }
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
        m_ambient->stoi_facet(*m_root).set_instantiate([this](expr* e, unsigned k) { m_ax.stoi_axiom(e, k); });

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
        //   2. mem_leaf_split: optional (off by default, smt.nseq.monadic_leaf),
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
    }



    // -----------------------------------------------------------------------
    // Internalization
    // -----------------------------------------------------------------------

    literal solver::internalize(expr* e, bool sign, bool root) {
        visit_rec(m, e, sign, root);
        return m.is_bool(e) ? literal(ctx.get_enode(e)->bool_var(), sign) : null_literal;
    }

    void solver::internalize(expr* e) { visit_rec(m, e, false, false); }

    bool solver::visit(expr* e) {
        if (visited(e)) return true;
        if (!is_app(e) || (to_app(e)->get_family_id() != get_id() &&
                          to_app(e)->get_family_id() != m_seq.get_char_family_id())) {
            ctx.internalize(e);
            return true;
        }
        m_stack.push_back(sat::eframe(e));
        return false;
    }

    bool solver::visited(expr* e) {
        return ctx.get_enode(e) != nullptr;
    }

    bool solver::post_visit(expr* e, bool, bool) {
        enode* n = ctx.get_enode(e);
        if (!n) n = mk_enode(e);
        mk_var(n);
        register_term(e);
        return true;
    }

    theory_var solver::mk_var(enode* n) {
        expr* e = n->get_expr();
        if (!m_seq.is_seq(e) && !m_seq.is_re(e) && !m_seq.is_char(e) &&
            !m_seq.str.is_foldl(e) && !m_seq.str.is_foldli(e) &&
            !(m.is_bool(e) && is_app(e) &&
              (to_app(e)->get_family_id() == get_id() || to_app(e)->get_family_id() == m_seq.get_char_family_id())))
            return null_theory_var;
        if (is_attached_to_var(n)) return n->get_th_var(get_id());
        theory_var v = th_euf_solver::mk_var(n);
        ctx.attach_th_var(n, this, v);
        if (m_seq.is_char(e)) enqueue_axiom(e);
        return v;
    }

    void solver::apply_sort_cnstr(enode* n, sort*) { mk_var(n); }

    void solver::relevant_eh(enode*) {}

    void solver::new_eq_eh(euf::th_eq const& eq) { force_push(); new_equality(eq.v1(), eq.v2()); }
    void solver::new_diseq_eh(euf::th_eq const& eq) { force_push(); new_disequality(eq.v1(), eq.v2()); }
    void solver::asserted(literal lit) { force_push(); assign_literal(lit.var(), !lit.sign()); }

    // -----------------------------------------------------------------------
    // Equality / disequality notifications
    // -----------------------------------------------------------------------

    // Root substitutions also apply to constraints that arrive after them.
    expr_ref_vector solver::tokenize(seq::eq_tree::dep_tracker& dep, expr* e) {
        expr_ref_vector out(m);
        m_ambient->eq_facet(*m_root).eliminate(m_ambient->tokenize(e), out, &dep);
        return out;
    }

    proof_ref solver::mk_facet_proof(expr* input, expr* fact, char const* rule) {
        proof_ref result(m);
        if (!m.proofs_enabled())
            return result;
        proof_ref_vector premises(m);
        if (input)
            premises.push_back(m.mk_hypothesis(input));
        for (auto const& s : m_ambient->eq_facet(*m_root).substitutions())
            if (s.m_proof && !premises.contains(s.m_proof))
                premises.push_back(s.m_proof);
        result = m_seq.mk_proof(symbol(rule), premises, fact);
        return result;
    }

    void solver::new_equality(theory_var v1, theory_var v2) {
        // Equalities can invalidate a witness without a Boolean assignment notification.
        m_pending_assumptions.reset();
        enode* n1 = get_enode(v1);
        enode* n2 = get_enode(v2);
        expr* e1 = n1->get_expr();
        expr* e2 = n2->get_expr();
        unsigned idx = mk_dep(assumption(n1, n2));
        seq::eq_tree::dep_tracker dep = m_tree.dep_mgr().mk_leaf(idx);
        if (m_seq.is_char(e1)) {
            expr_ref equality(m.mk_eq(e1, e2), m);
            m_ambient->solver_facet(*m_root).add_constraint(equality, dep);
        }
        if (m_seq.is_re(e1)) {
            proof_ref pr(m);
            if (m.proofs_enabled()) {
                expr_ref fact(m.mk_eq(e1, e2), m);
                pr = mk_facet_proof(fact, fact, "seq-regex-input");
            }
            m_ambient->req_facet(*m_root).add_req(e1, e2, true, dep, pr);
        }
        if (m_seq.is_seq(e1)) {
            expr_ref_vector lhs = tokenize(dep, e1);
            expr_ref_vector rhs = tokenize(dep, e2);
            proof_ref pr(m);
            if (m.proofs_enabled()) {
                expr_ref input(m.mk_eq(e1, e2), m);
                expr_ref fact = seq::equation_fact(m_seq, lhs, rhs);
                pr = mk_facet_proof(input, fact, "seq-eq-tokenize");
            }
            m_ambient->eq_facet(*m_root).add_equation(lhs, rhs, dep, pr);
            enforce_length_coherence(e1, e2);
        }
    }

    void solver::new_disequality(theory_var v1, theory_var v2) {
        m_pending_assumptions.reset();
        enode *n1 = get_enode(v1);
        enode *n2 = get_enode(v2);
        expr *e1 = n1->get_expr();
        expr *e2 = n2->get_expr();
        unsigned idx = mk_dep(assumption(n1, n2, true));
        seq::eq_tree::dep_tracker dep = m_tree.dep_mgr().mk_leaf(idx);
        if (m_seq.is_char(e1)) {
            expr_ref disequality(m.mk_not(m.mk_eq(e1, e2)), m);
            m_ambient->solver_facet(*m_root).add_constraint(disequality, dep);
        }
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
                    expr_ref_vector tokens = tokenize(dep, other);
                    seq::str_mem obligation(m, tokens, seq::view::membership(nonempty, m), dep);
                    if (m.proofs_enabled())
                        pr = mk_facet_proof(input, obligation.fact(m_seq), "seq-deq-nonempty-language");
                    obligation.m_proof = pr;
                    m_ambient->mem_facet(*m_root).add(obligation);
                }
                return;
            }
            expr_ref_vector lhs = tokenize(dep, e1);
            expr_ref_vector rhs = tokenize(dep, e2);
            proof_ref pr(m);
            if (m.proofs_enabled()) {
                expr_ref input(m.mk_not(m.mk_eq(e1, e2)), m);
                expr_ref fact = seq::equation_fact(m_seq, lhs, rhs, false);
                pr = mk_facet_proof(input, fact, "seq-deq-tokenize");
            }
            m_ambient->deq_facet(*m_root).add_disequation(lhs, rhs, dep, pr);
        }
    }

    // -----------------------------------------------------------------------
    // Boolean assignment notification: str.in_re, prefix/suffix/contains
    // -----------------------------------------------------------------------

    void solver::assign_literal(bool_var v, bool is_true) {
        expr* e = ctx.bool_var2expr(v);
        literal lit(v, !is_true);
        expr* e1 = nullptr, *e2 = nullptr;
        expr_ref assigned(m);
        if (m.proofs_enabled())
            assigned = is_true ? e : m.mk_not(e);
        auto equation_proof = [&](expr_ref_vector const& lhs, expr_ref_vector const& rhs, char const* rule) {
            proof_ref pr(m);
            if (m.proofs_enabled()) {
                expr_ref fact = seq::equation_fact(m_seq, lhs, rhs);
                pr = mk_facet_proof(assigned, fact, rule);
            }
            return pr;
        };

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
            expr_ref_vector ts = tokenize(dep, e1);
            // str_mem keeps the complemented regex alive.
            seq::str_mem obligation(m, ts, mv, dep);
            proof_ref pr(m);
            if (m.proofs_enabled())
                pr = mk_facet_proof(assigned, obligation.fact(m_seq), is_true ? "seq-mem-tokenize" : "seq-mem-complement");
            obligation.m_proof = pr;
            m_ambient->mem_facet(*m_root).add(obligation);
            return;
        }

        if (m_seq.str.is_prefix(e, e1, e2)) {
            if (!is_true)
                m_ax.ho_predicate_axiom(e);
            // True prefix constraints become e2 = e1 ++ f; false ones are
            // handled by the standard prefix axiom.
            if (is_true) {
                unsigned idx = mk_dep(assumption(lit));
                seq::eq_tree::dep_tracker dep = m_tree.dep_mgr().mk_leaf(idx);
                expr* f = m_ambient->mk_fresh_var("prefix", e2->get_sort(), { e });
                expr_ref_vector lhs = tokenize(dep, e2);
                expr_ref_vector rhs = tokenize(dep, e1);
                rhs.push_back(f); // fresh existential
                proof_ref pr = equation_proof(lhs, rhs, "seq-prefix-witness");
                m_ambient->eq_facet(*m_root).add_equation(lhs, rhs, dep, pr);
                if (ctx.fid2solver(m.mk_family_id("quant")) != nullptr || is_ho_input(e2)) {
                    // E-matching and HO rewriting need the decomposition outside the private facet.
                    expr_ref concat(m_seq.str.mk_concat(e1, f), m);
                    propagate_eq(lit, e2, concat);
                }
            }
            else
                m_ax.prefix_axiom(e);
            return;
        }

        if (m_seq.str.is_suffix(e, e1, e2)) {
            if (!is_true)
                m_ax.ho_predicate_axiom(e);
            // True suffix constraints become e2 = f ++ e1; false ones are
            // handled by the standard suffix axiom.
            if (is_true) {
                unsigned idx = mk_dep(assumption(lit));
                seq::eq_tree::dep_tracker dep = m_tree.dep_mgr().mk_leaf(idx);
                expr* f = m_ambient->mk_fresh_var("suffix", e2->get_sort(), { e });
                expr_ref_vector lhs = tokenize(dep, e2);
                expr_ref_vector rhs(m);
                rhs.push_back(f); // fresh existential
                rhs.append(tokenize(dep, e1));
                proof_ref pr = equation_proof(lhs, rhs, "seq-suffix-witness");
                m_ambient->eq_facet(*m_root).add_equation(lhs, rhs, dep, pr);
                if (ctx.fid2solver(m.mk_family_id("quant")) != nullptr || is_ho_input(e2)) {
                    expr_ref concat(m_seq.str.mk_concat(f, e1), m);
                    propagate_eq(lit, e2, concat);
                }
            }
            else
                m_ax.suffix_axiom(e);
            return;
        }

        if (m_seq.str.is_contains(e, e1, e2)) {
            if (!is_true)
                m_ax.ho_predicate_axiom(e);
            unsigned idx = mk_dep(assumption(lit));
            seq::eq_tree::dep_tracker dep = m_tree.dep_mgr().mk_leaf(idx);
            if (is_true) {
                // contains(e1,e2) => e1 = x ++ e2 ++ y
                expr_ref index(m);
                if (is_uninterp_const(e1)) {
                    expr_ref zero(m_autil.mk_int(0), m);
                    index = m_seq.str.mk_index(e1, e2, zero);
                }
                bool share = index && ctx.get_enode(index);
                if (share) {
                    // Preserve the order of parallel same-needle searches on independent sources.
                    for (enode* parent : euf::enode_parents(ctx.get_enode(e2)->get_root())) {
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
                expr_ref_vector lhs = tokenize(dep, e1);
                expr_ref_vector rhs(m);
                rhs.push_back(x);
                rhs.append(tokenize(dep, e2));
                rhs.push_back(y);
                proof_ref pr = equation_proof(lhs, rhs, "seq-contains-witness");
                m_ambient->eq_facet(*m_root).add_equation(lhs, rhs, dep, pr);
                if (ctx.fid2solver(m.mk_family_id("quant")) != nullptr || is_ho_input(e1)) {
                    // Quantified concatenations use the right-associated form.
                    expr_ref suffix(m_seq.str.mk_concat(e2, y), m);
                    expr_ref concat(m_seq.str.mk_concat(x, suffix), m);
                    propagate_eq(lit, e1, concat);
                }
            }
            else {
                // not contains(e1,e2) is tracked by ncontains_facet.
                expr_ref_vector haystack = tokenize(dep, e1);
                expr_ref_vector needle = tokenize(dep, e2);
                proof_ref pr(m);
                if (m.proofs_enabled()) {
                    expr_ref h(m_seq.str.mk_concat(haystack, e1->get_sort()), m);
                    expr_ref n(m_seq.str.mk_concat(needle, e2->get_sort()), m);
                    expr_ref fact(m.mk_not(m_seq.str.mk_contains(h, n)), m);
                    pr = mk_facet_proof(assigned, fact, "seq-ncontains-tokenize");
                }
                m_ambient->ncontains_facet(*m_root).add_ncontains(haystack, needle, dep, pr);
            }
            return;
        }

        if (m_seq.str.is_lt(e, e1, e2) || m_seq.str.is_le(e, e1, e2)) {
            // Route lexicographic comparisons into lex_facet. Negation
            // flips both the operator and the operand order.
            bool strict = m_seq.str.is_lt(e);
            unsigned idx = mk_dep(assumption(lit));
            seq::eq_tree::dep_tracker dep = m_tree.dep_mgr().mk_leaf(idx);
            expr_ref_vector lhs = tokenize(dep, is_true ? e1 : e2);
            expr_ref_vector rhs = tokenize(dep, is_true ? e2 : e1);
            proof_ref pr(m);
            if (m.proofs_enabled()) {
                expr_ref l(m_seq.str.mk_concat(lhs, e1->get_sort()), m);
                expr_ref r(m_seq.str.mk_concat(rhs, e2->get_sort()), m);
                expr_ref fact((is_true ? strict : !strict) ? m_seq.str.mk_lex_lt(l, r) : m_seq.str.mk_lex_le(l, r), m);
                pr = mk_facet_proof(assigned, fact, "seq-lex-input");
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
                expr_ref_vector lhs = tokenize(dep, e1);
                expr_ref_vector rhs = tokenize(dep, e2);
                proof_ref pr = equation_proof(lhs, rhs, "seq-skolem-equality");
                m_ambient->eq_facet(*m_root).add_equation(lhs, rhs, dep, pr);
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

    void solver::register_term(expr* n) {
        force_push();
        if (is_app(n) && to_app(n)->get_family_id() == m_seq.get_char_family_id())
            enqueue_axiom(n);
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
            expr_ref_vector result = tokenize(dep, n);
            expr_ref_vector input = tokenize(dep, ra_in);
            expr_ref_vector repl = tokenize(dep, ra_repl);
            proof_ref pr(m);
            if (m.proofs_enabled()) {
                expr_ref r(m_seq.str.mk_concat(result, n->get_sort()), m);
                expr_ref i(m_seq.str.mk_concat(input, ra_in->get_sort()), m);
                expr_ref t(m_seq.str.mk_concat(repl, ra_repl->get_sort()), m);
                expr_ref replacement(m.mk_app(m_seq.get_family_id(), OP_SEQ_REPLACE_ALL, i, ra_pat, t), m);
                expr_ref fact(m.mk_eq(r, replacement), m);
                pr = mk_facet_proof(nullptr, fact, "seq-replace-all-definition");
            }
            m_ambient->replace_all_facet(*m_root).add(result, input, ra_pat, repl, dep, pr);
            // Untokenized: the root substitution would make the axiom conditional.
            expr_ref_vector units(m);
            m_seq.str.get_concat_units(ra_repl, units);
            expr_ref rel = seq::replace_all_length_relation(m_seq, m_autil, n, ra_in, ra_pat, units);
            if (rel) {
                expr_ref_vector clause(m);
                clause.push_back(rel);
                add_axiom_clause(clause, symbol("seq-replace-all-length"));
            }
        }
        else if (m_seq.str.is_replace_all(n) || m_seq.str.is_replace_re(n) || m_seq.str.is_replace_re_all(n)) {
            ctx.push(value_trail<unsigned>(m_num_unhandled));
            ++m_num_unhandled;
        }
    }

    void solver::enqueue_axiom(expr* e) {
        if (!m_axiom_set.contains(e)) {
            m_axioms.push_back(e);
            m_axiom_set.insert(e);
            ctx.push(push_back_vector(m_axioms));
            ctx.push(insert_obj_trail<expr>(m_axiom_set, e));
        }
    }

    void solver::dequeue_axiom(expr* n) {
        expr* x = nullptr, *y = nullptr;
        if (m_seq.is_char(n)) {
            expr_ref code(m_seq.mk_char2int(n), m);
            expr_ref zero(m_autil.mk_int(0), m), max(m_autil.mk_int(m_seq.max_char()), m);
            expr_ref lower(m_autil.mk_ge(code, zero), m), upper(m_autil.mk_le(code, max), m);
            add_unit(mk_literal(lower));
            add_unit(mk_literal(upper));
            unsigned c;
            if (m_seq.is_const_char(n, c)) {
                expr_ref value(m_autil.mk_int(c), m);
                expr_ref equality(m.mk_eq(code, value), m);
                add_unit(mk_literal(equality));
            }
        }
        if (m_seq.is_char_le(n, x, y)) {
            expr_ref cx(m_seq.mk_char2int(x), m), cy(m_seq.mk_char2int(y), m);
            expr_ref cmp(m_autil.mk_le(cx, cy), m);
            add_equiv(mk_literal(n), mk_literal(cmp));
        }
        else if (m_seq.is_char_is_digit(n, x)) {
            expr_ref code(m_seq.mk_char2int(x), m);
            expr_ref lo(m_autil.mk_int('0'), m), hi(m_autil.mk_int('9'), m);
            expr_ref lower(m_autil.mk_ge(code, lo), m), upper(m_autil.mk_le(code, hi), m);
            expr_ref digit(m.mk_and(lower, upper), m);
            add_equiv(mk_literal(n), mk_literal(digit));
        }
        else if (m_seq.is_char2bv(n, x)) {
            bv_util bv(m);
            expr_ref code(m_seq.mk_char2int(x), m);
            expr_ref bits(bv.mk_int2bv(m_seq.num_bits(), code), m);
            expr_ref equality(m.mk_eq(n, bits), m);
            add_unit(mk_literal(equality));
        }
        else if (m_seq.is_bv2char(n, x)) {
            bv_util bv(m);
            expr_ref code(m_seq.mk_char2int(n), m), value(bv.mk_ubv2int(x), m);
            expr_ref equality(m.mk_eq(code, value), m);
            add_unit(mk_literal(equality));
        }
        else if (m_seq.str.is_length(n))
            m_ax.length_axiom(n);
        else if (m_seq.str.is_index(n))
            m_ax.indexof_axiom(n);
        else if (m_seq.str.is_last_index(n))
            m_ax.last_indexof_axiom(n);
        else if (m_seq.str.is_replace(n))
            m_ax.replace_axiom(n);
        else if (m_seq.str.is_extract(n)) {
            if (!add_index_suffix_axiom(n))
                m_ax.extract_axiom(n);
        }
        else if (m_seq.str.is_at(n))
            m_ax.at_axiom(n);
        else if (m_seq.str.is_nth_i(n))
            m_ax.nth_axiom(n);
        else if (m_seq.str.is_itos(n)) {
            m_ax.itos_axiom(n);
            m_ax.itos_axiom(n, 0);
            expr_ref zero(m_autil.mk_int(0), m), one(m_autil.mk_int(1), m);
            expr_ref length(m_seq.str.mk_length(n), m), single(m.mk_eq(length, one), m);
            expr_ref first(m_seq.str.mk_nth_i(n, zero), m), code(m_seq.mk_char2int(first), m);
            expr_ref offset(m_autil.mk_int('0'), m), digit(m_autil.mk_sub(code, offset), m);
            expr_ref value(m.mk_eq(to_app(n)->get_arg(0), digit), m);
            literal clause[] = {~mk_literal(single), mk_literal(value)};
            add_axiom_clause(2, clause, nullptr);
        }
        else if (m_seq.str.is_stoi(n)) {
            ensure_length_var(to_app(n)->get_arg(0));
            m_ax.stoi_axiom_re(n);
            m_ambient->stoi_facet(*m_root).add_term(n);
        }
        else if (m_seq.str.is_unit(n))
            m_ax.unit_axiom(n);
        else if (m_seq.str.is_is_digit(n))
            m_ax.is_digit_axiom(n);
        else if (m_seq.str.is_from_code(n))
            m_ax.str_from_code_axiom(n);
        else if (m_seq.str.is_to_code(n))
            m_ax.str_to_code_axiom(n);
    }

    bool solver::add_index_suffix_axiom(expr* e) {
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
            for (enode* p : euf::enode_parents(n)) {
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
        add_axiom_clause(clause, symbol("seq-index-suffix"));
        clause.reset();
        clause.push_back(found);
        clause.push_back(absent_eq);
        add_axiom_clause(clause, symbol("seq-index-suffix"));
        ++m_num_index_suffix_axioms;
        return true;
    }

    bool solver::can_propagate() {
        return m_axioms_head < m_axioms.size();
    }

    void solver::propagate() {
        force_push();
        while (m_axioms_head < m_axioms.size() && !ctx.inconsistent()) {
            expr* e = m_axioms.get(m_axioms_head);
            dequeue_axiom(e);
            ctx.push(value_trail<unsigned>(m_axioms_head));
            ++m_axioms_head;
        }
    }

    unsigned solver::mk_dep(assumption const& a) {
        unsigned j = m_assumptions.size();
        m_assumptions.push_back(a);
        ctx.push(push_back_vector(m_assumptions));
        return 2 * j + 1;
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

    void solver::flush_assigned_literals() {
        seq::solver_facet_i& sf = m_ambient->solver_facet(*m_root);
        ctx.push(value_trail<unsigned>(m_lits_qhead));
        for (; m_lits_qhead < ctx.s().trail_size(); ++m_lits_qhead) {
            literal lit = ctx.s().trail_literal(m_lits_qhead);
            if (!ctx.is_relevant(lit))
                continue;
            expr* atom = ctx.bool_var2expr(lit.var());
            // The outer context instantiates quantifiers; this backend only needs ground facts.
            if (!atom || has_quantifiers(atom) || is_seq_theory_atom(m_seq, m_sk, atom))
                continue;
            expr_ref e(lit.sign() ? m.mk_not(atom) : atom, m);
            unsigned idx = mk_dep(assumption(lit));
            seq::eq_tree::dep_tracker dep = m_tree.dep_mgr().mk_leaf(idx);
            proof_ref pr(m.proofs_enabled() ? m.mk_hypothesis(e) : nullptr, m);
            sf.add_constraint(e, dep, pr, symbol("seq-arith-input"));
        }
    }

    bool solver::is_shared(theory_var v) const {
        // Distinct nth_u choices can require distinct sequence arguments.
        for (enode* p : euf::enode_parents(get_enode(v)->get_root()))
            if (m_seq.str.is_nth_u(p->get_expr()))
                return true;
        return false;
    }

    bool solver::is_beta_redex(enode* parent, enode* argument) const {
        expr* input = nullptr;
        auto& hf = m_ambient->ho_facet(*m_root);
        return hf.is_ho_term(parent->get_expr(), input) &&
               parent->get_arg(0)->get_root() == argument->get_root();
    }

    bool solver::assume_shared_equalities() {
        ptr_vector<enode> shared;
        for (unsigned v = 0; v < get_num_vars(); ++v) {
            enode* n = get_enode(v)->get_root();
            if (!ctx.is_relevant(n) || !ctx.is_shared(n) || shared.contains(n)) continue;
            for (enode* other : shared) {
                if (n->get_sort() != other->get_sort()) continue;
                literal eq = eq_internalize(n, other);
                if (ctx.s().value(eq) == l_undef) { prefer(eq); return true; }
            }
            shared.push_back(n);
        }
        return false;
    }

    // Mirrors theory_seq::propagate_eq: assign e1 = e2 directly into the
    // SMT core, justified by lit (already true - the caller is the
    // m_sk.is_eq branch of assign_eh, called only when is_true holds).
    bool solver::propagate_eq(literal lit, expr* e1, expr* e2) {
        enode* n1 = ensure_enode(e1), *n2 = ensure_enode(e2);
        if (n1->get_root() == n2->get_root()) return false;
        literal_vector lits;
        lits.push_back(lit);
        ctx.propagate(n1, n2, euf::th_explain::propagate(*this, lits, euf::enode_pair_vector(), n1, n2));
        if (m_seq.is_seq(e1)) enforce_length_coherence(e1, e2);
        return true;
    }

    void solver::report_conflict(seq::eq_tree::dep_tracker dep, proof* pr) {
        vector<unsigned, false> idxs;
        m_tree.dep_mgr().linearize(dep, idxs);
        // The state proof retains all input facts, not just a dependency
        // projection. Keep their SMT premises when publishing its clause.
        if (pr)
            for (unsigned i = 0; i < m_assumptions.size(); ++i)
                if (!idxs.contains(2 * i + 1))
                    idxs.push_back(2 * i + 1);
        literal_vector clause;
        for (unsigned idx : idxs) {
            if ((idx & 1) == 0) {
                // Exhausted splits discharge their local choices.
                if (expr* e = m_ambient->external_conditional_dep_expr(idx / 2))
                    clause.push_back(~mk_literal(e));
                continue;
            }
            assumption const& a = m_assumptions[idx / 2];
            if (a.lit != null_literal) {
                SASSERT(ctx.s().value(a.lit) == l_true);
                clause.push_back(~a.lit);
            }
            else if (a.is_diseq) {
                // Lazily create the equality literal only if needed here.
                SASSERT(a.n1->get_root() != a.n2->get_root());
                clause.push_back(mk_eq(a.n1->get_expr(), a.n2->get_expr(), false));
            }
            else {
                SASSERT(a.n1->get_root() == a.n2->get_root());
                clause.push_back(~mk_eq(a.n1->get_expr(), a.n2->get_expr(), false));
            }
        }
        if (pr)
            for (expr* e : m_proof_context)
                clause.push_back(~mk_literal(e));
        for (literal lit : clause)
            ctx.mark_relevant(lit);
        add_axiom_clause(clause.size(), clause.data(), pr);
        ++m_num_conflicts;
    }

    void solver::clear_model() {
        for (auto const& kv : m_model_procs) dealloc(kv.m_value);
        m_model_procs.reset();
        m_factory = nullptr;
        m_factory_model = nullptr;
        m_model_subst.reset();
        m_model_pin.reset();
        m_next_fresh_len_marker = 0;
    }

    void solver::init_model() {
        clear_model();
        m_factory_model = alloc(model, m);
        m_factory = alloc(seq_factory, m, get_id(), *m_factory_model);
        for (enode* n : ctx.get_egraph().nodes())
            if (m_seq.is_seq(n->get_expr()) && m.is_value(n->get_expr()))
                m_factory->register_value(n->get_expr());
        auto* snap = m_tree.sat_snapshot();
        if (snap) m_ambient->mem_facet(const_cast<seq::eq_tree::node&>(*snap)).get_witness_model(m_model_subst, m_model_pin);
    }

    void solver::finalize_model(model&) { clear_model(); }

    bool solver::add_dep(enode* n, top_sort<enode>& deps) {
        if (m_seq.is_char(n->get_sort())) {
            expr_ref code(m_seq.mk_char2int(n->get_expr()), m);
            deps.insert(n, nullptr);
            deps.add(n, ctx.get_enode(code)->get_root());
            return true;
        }
        if (m_seq.is_re(n->get_sort())) { deps.insert(n, nullptr); return true; }
        seq_model_value_proc* proc = mk_model_proc(n);
        m_model_procs.insert(n, proc);
        proc->add_dependencies(n, deps);
        return true;
    }

    void solver::add_value(enode* n, model&, expr_ref_vector& values) {
        if (m_seq.is_char(n->get_sort())) {
            expr_ref code(m_seq.mk_char2int(n->get_expr()), m);
            rational value;
            VERIFY(m_autil.is_numeral(values.get(ctx.get_enode(code)->get_root_id()), value));
            values.set(n->get_root_id(), m_seq.mk_char(value.get_unsigned()));
            return;
        }
        if (m_seq.is_re(n->get_sort())) { values.set(n->get_root_id(), n->get_expr()); return; }
        seq_model_value_proc* proc = nullptr;
        VERIFY(m_model_procs.find(n, proc));
        expr_ref_vector args = proc->dependency_values(values);
        values.set(n->get_root_id(), proc->mk_value(args));
    }

    solver::seq_model_value_proc* solver::mk_model_proc(enode* n) {
        // The e-graph root can be an ITE with no entry in the facet's substitutions.
        expr* e = get_expr(n->get_th_var(get_id()));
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
                if (m.is_value(ch) || !ctx.get_enode(ch))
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
            else if (!ctx.get_enode(t) && is_uninterp_const(t) && m_seq.is_seq(t)) {
                expr* v = mk_length_correct_fresh_value(t);
                m_model_subst.insert(t, v);
                m_model_pin.push_back(v);
                proc->add_literal(v);
            }
            else if (m.is_value(t) || !ctx.get_enode(t)) {
                proc->add_literal(t);
            }
            else {
                enode* en = ctx.get_enode(t);
                // Avoid a self-dependency on the very enode being built.
                if (en->get_root() == n->get_root()) {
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

    bool solver::check_fixed_length(expr* e, bool instantiate) {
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
                (!has_literal(guard) || ctx.s().value(ctx.expr2literal(guard)) != l_false))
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
        if (!has_literal(eq))
            ctx.internalize(eq);
        // A short length is a guarded choice, never an unconditional equality.
        expr_ref value(m_autil.mk_int(length), m);
        expr_ref lower(m_autil.mk_ge(len, value), m), upper(m_autil.mk_le(len, value), m);
        // Use bounds, as in SAT-snapshot reconciliation, to avoid equality re-internalization loops.
        literal lo_lit = mk_literal(lower), hi_lit = mk_literal(upper);
        literal clause[] = { ~lo_lit, ~hi_lit, mk_literal(eq) };
        add_axiom_clause(3, clause, nullptr);
        ctx.mark_relevant(lo_lit);
        ctx.mark_relevant(hi_lit);
        prefer(lo_lit);
        prefer(hi_lit);
        pin(guard);
        m_fixed_length_guards.insert(guard);
        ctx.push(insert_obj_trail<expr>(m_fixed_length_guards, guard));
        ++m_num_fixed_length_axioms;
        return true;
    }

    bool solver::check_fixed_lengths(bool instantiate) {
        for (unsigned v = 0; v < get_num_vars() && m.inc(); ++v) {
            expr* e = get_expr(v);
            if ((!is_uninterp_const(e) && !m_seq.str.is_extract(e) && !m_seq.str.is_at(e)) ||
                !m_seq.is_string(e->get_sort()) ||
                !ctx.is_relevant(get_enode(v)))
                continue;
            if (is_uninterp_const(e)) {
                bool selected = false;
                for (enode* p : euf::enode_parents(get_enode(v)->get_root())) {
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

    sat::check_result solver::check() {
        force_push();
        ++m_num_final_checks;
        if (check_characters())
            return sat::check_result::CR_CONTINUE;
        auto& hf = m_ambient->ho_facet(*m_root);

        // Registration alone must not replay unrelated theories into the
        // arithmetic backend. Later sequence terms can still activate nseq.
        if (get_num_vars() == 0 && m_num_unhandled == 0 && hf.is_satisfied())
            return sat::check_result::CR_DONE;

        for (app* term : hf.terms()) {
            if (!m_seq.str.is_map(term) && !m_seq.str.is_mapi(term))
                continue;
            expr* input = nullptr, *shape = nullptr;
            VERIFY(hf.is_ho_term(term, input));
            if (!find_ho_elaboration(input, shape) && propagate_ho_witness(input))
                return sat::check_result::CR_CONTINUE;
            expr_ref length(m_seq.str.mk_length(input), m);
            rational lo, hi;
            if (!hf.is_unfolded(term) && !find_ho_elaboration(input, shape) &&
                lower_bound(length, lo) && upper_bound(length, hi) && lo == hi &&
                check_fixed_length(input, true))
                return sat::check_result::CR_CONTINUE;
        }

        flush_assigned_literals();
        if (hf.propagate_lengths())
            return sat::check_result::CR_CONTINUE;

        if (hf.propagate())
            return sat::check_result::CR_CONTINUE;

        if (hf.propagate_model(m_ambient->solver_facet(*m_root)))
            return sat::check_result::CR_CONTINUE;


        // Unfold HO definitions before arranging their sequence arguments.
        if (assume_shared_equalities())
            return sat::check_result::CR_CONTINUE;

        if (check_ubv_strings())
            return sat::check_result::CR_CONTINUE;

        if (!check_itos_coherence())
            return sat::check_result::CR_CONTINUE;

        if (!m_pending_assumptions.empty()) {
            SASSERT(all_of(m_pending_assumptions, [&](literal lit) { return ctx.s().value(lit) != l_undef; }));
            // Adopting hypotheses can expose new arithmetic facts and sequence axioms.
            // Recompute the word witness even when every hypothesis became true.
            m_pending_assumptions.reset();
        }

        flush_assigned_literals();
        seq::eq_tree::dep_tracker letter_dep = nullptr;
        if (!m.proofs_enabled() && m_ambient->mem_facet(*m_root).check_letter_conflict(m_ambient->eq_facet(*m_root), letter_dep)) {
            ++m_num_letter_refuted;
            report_conflict(letter_dep);
            return sat::check_result::CR_CONTINUE;
        }
        bool root_asked = false;
        if (!m.proofs_enabled() && m_mem_leaf &&
            m_ambient->fparams().m_seq_monadic_leaf &&
            m_ambient->fparams().m_seq_monadic_leaf_root) {
            seq::eq_tree::dep_tracker dep = nullptr;
            if (m_mem_leaf->root_refute(m_ambient->mem_facet(*m_root), dep, root_asked) == l_false) {
                report_conflict(dep);
                return sat::check_result::CR_CONTINUE;
            }
        }
        if (m_mem_leaf)
            m_mem_leaf->reset_root_ask(root_asked);
        if (!m_ambient->stoi_facet(*m_root).check_stoi_coherence(*m_ambient, true))
            return sat::check_result::CR_CONTINUE;
        bool conversions = !m_ambient->stoi_facet(*m_root).terms().empty();
        unsigned const fixed_length_head_start = 2048 + 128;
        // Keep the head start cumulative across final checks; conversion coherence takes precedence.
        if (!conversions && m_tree.get_stats().m_num_dfs_nodes >= fixed_length_head_start && check_fixed_lengths())
            return sat::check_result::CR_CONTINUE;
        // Skip depth bounds that cannot cover the freshly flushed work.
        m_tree.set_min_search_depth(m_lits_qhead);
        bool fixed_lengths = !conversions && check_fixed_lengths(false);
        stx::search_result res;
        m_proof_context.reset();
        try {
            if (conversions || fixed_lengths)
                m_tree.set_max_nodes(conversions || !m_fixed_length_guards.empty() ?
                                     m_tree.get_stats().m_num_dfs_nodes + 128 : fixed_length_head_start);
            res = m_tree.solve();
            m_tree.set_max_nodes(0);
            if (fixed_lengths &&
                (res == stx::search_result::unknown || res == stx::search_result::depth_cutoff) &&
                check_fixed_lengths())
                return sat::check_result::CR_CONTINUE;
            if (conversions &&
                (res == stx::search_result::unknown || res == stx::search_result::depth_cutoff)) {
                // Refute cheap word constraints first, but do not strand numeric conversions behind search.
                if (!check_stoi_coherence())
                    return sat::check_result::CR_CONTINUE;
                res = m_tree.solve();
            }
            else if (fixed_lengths &&
                     (res == stx::search_result::unknown || res == stx::search_result::depth_cutoff))
                res = m_tree.solve();
        }
        catch (const std::exception&) {
            m_tree.set_max_nodes(0);
            // Preserve any partial dot trace on cancellation.
            if (m_tree.dot_trace_enabled()) {
                if (char const* path = getenv("NSEQ_DOT_FILE")) {
                    std::ofstream dot(path);
                    if (dot)
                        m_tree.to_dot(dot);
                }
            }
            throw;
        }
        if (m_tree.dot_trace_enabled()) {
            if (char const* path = getenv("NSEQ_DOT_FILE")) {
                std::ofstream dot(path);
                if (dot)
                    m_tree.to_dot(dot);
            }
        }
        switch (res) {
        case stx::search_result::sat: {
            if (m_tree.get_stats().m_num_sat >= m_stoi_sat_head_start + 64) {
                if (!check_stoi_coherence() || branch_stoi_digit())
                    return sat::check_result::CR_CONTINUE;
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
                for (enode* en : ctx.get_egraph().nodes()) {
                    expr* e = en->get_expr();
                    expr* arg = nullptr;
                    if (m_seq.str.is_itos(e, arg)) {
                        if (!ctx.is_relevant(en))
                            continue;
                        expr_ref_vector word(m);
                        m_ambient->eq_facet(node).eliminate(e, word);
                        if (word.size() != 1 || word.get(0) != e) {
                            expr_ref value(m_seq.str.mk_concat(word, e->get_sort()), m);
                            assumptions.push_back(m.mk_eq(e, value));
                            expr* ch = nullptr;
                            if (word.size() == 1 && m_seq.str.is_unit(word.get(0), ch)) {
                                expr_ref code(m_seq.mk_char2int(ch), m), zero(m_autil.mk_int('0'), m);
                                expr_ref digit(m_autil.mk_sub(code, zero), m);
                                assumptions.push_back(m.mk_eq(arg, digit));
                            }
                            continue;
                        }
                        if (get_num_value(arg, v) || m_ambient->solver_facet(node).value(arg, v))
                            assumptions.push_back(m.mk_eq(arg, m_autil.mk_int(v)));
                        continue;
                    }
                    if (!m_seq.str.is_stoi(e) && !m_seq.str.is_to_code(e) && !m_seq.str.is_length(e))
                        continue;
                    expr_ref normalized(e, m);
                    m_th_rewriter(normalized);
                    if (m_autil.is_numeral(normalized, v) || m_ambient->solver_facet(node).value(normalized, v))
                        assumptions.push_back(m.mk_eq(e, m_autil.mk_int(v)));
                }
                // Bounds avoid repeated equality internalization by arithmetic.
                if (ctx.fid2solver(m_autil.get_family_id())) {
                    for (unsigned i = 0, sz = assumptions.size(); i < sz; ++i) {
                        expr* x = nullptr, *y = nullptr;
                        if (m.is_eq(assumptions.get(i), x, y) && m_autil.is_int(x) && m_autil.is_numeral(y)) {
                            assumptions.push_back(m_autil.mk_ge(x, y));
                            assumptions.set(i, m_autil.mk_le(x, y));
                        }
                    }
                }
                bool newly_relevant = false;
                for (expr* a : assumptions) {
                    literal lit = mk_literal(a);
                    newly_relevant |= !ctx.is_relevant(lit);
                    ctx.mark_relevant(lit);
                    auto r = ctx.s().value(lit);
                    if (r == l_true)
                        continue;
                    if (r == l_false) {
                        expr_ref refinement(m.mk_not(a), m);
                        unsigned idx = mk_dep(assumption(~lit));
                        auto dep = m_tree.dep_mgr().mk_leaf(idx);
                        m_ambient->solver_facet(*m_root).add_constraint(refinement, dep);
                        m_pending_assumptions.reset();
                        return sat::check_result::CR_CONTINUE;
                    }
                    if (r == l_undef) {
                        prefer(lit);
                    }
                    m_pending_assumptions.push_back(lit);
                }
                if (!m_pending_assumptions.empty()) {
                    ctx.push(restore_vector<literal_vector>(m_pending_assumptions, 0));
                    return sat::check_result::CR_CONTINUE;
                }
                if (newly_relevant)
                    return sat::check_result::CR_CONTINUE;
            }
            // Refute word/regex constraints before unfolding numeric conversions.
            if (!check_stoi_coherence())
                return sat::check_result::CR_CONTINUE;
            return m_num_unhandled || !hf.is_satisfied() ? sat::check_result::CR_GIVEUP : sat::check_result::CR_DONE;
        }

        case stx::search_result::unsat: {
            seq::eq_tree::dep_tracker dep = m_root->conflict_dep();
            if (dep || m_proofs.get_proof()) {
                report_conflict(dep, m_proofs.get_proof());
                return sat::check_result::CR_CONTINUE;
            }
            return sat::check_result::CR_GIVEUP;
        }
        default:
            // Reconcile digits only after word search stalls, not at its preliminary node budget.
            if (conversions && branch_stoi_digit(true))
                return sat::check_result::CR_CONTINUE;
            if (getenv("NSEQ_DUMP_UNKNOWN")) {
                std::cerr << "solver: giving up (" << (res == stx::search_result::unknown ? "unknown" : "depth_cutoff") << ")\n";
                for (unsigned id = 0; id < m_root->num_facets(); ++id)
                    if (m_root->has_facet(id))
                        m_root->facet(id).display(std::cerr) << "\n";
            }
            return sat::check_result::CR_GIVEUP;
        }
    }

    void solver::init_search() {
        m_stoi_sat_head_start = m_tree.get_stats().m_num_sat;
    }

    void solver::push_core() {
        th_euf_solver::push_core();
        m_tree.push_facets();
    }

    void solver::pop_core(unsigned n) {
        for (unsigned i = 0; i < n; ++i) m_tree.pop_facets();
        th_euf_solver::pop_core(n);
        m_pending_assumptions.reset();
    }

    euf::th_solver* solver::clone(euf::solver&) {
        throw default_exception("cloning the native sequence solver is not supported");
    }

    std::ostream& solver::display(std::ostream& out) const {
        out << "solver: " << m_num_final_checks << " final checks, " << m_num_conflicts << " conflicts\n";
        out << "  ho terms: " << m_ambient->ho_facet(*m_root).terms().size() << "\n";
        m_tree.display(out);
        return out;
    }

    void solver::collect_statistics(::statistics& st) const {
        st.update("nseq final checks", m_num_final_checks);
        st.update("nseq index suffix axioms", m_num_index_suffix_axioms);
        st.update("nseq fixed length axioms", m_num_fixed_length_axioms);
        st.update("nseq stoi digit axioms", m_num_stoi_digit_axioms);
        st.update("nseq stoi digit guesses", m_num_stoi_digit_guesses);
        st.update("nseq conflicts", m_num_conflicts);
        st.update("nseq root letter-count refutations", m_num_letter_refuted);
        seq::ho_facet const& hf = m_ambient->ho_facet(*m_root);
        st.update("nseq length axioms", hf.num_length_axioms());
        st.update("nseq ho unfolds", hf.num_ho_unfolds());
        m_tree.collect_statistics(st);
    }

    void solver::ensure_length_var(expr* e) {
        SASSERT(e && m_seq.is_seq(e));
        if (!ctx.get_enode(e))
            ctx.internalize(e);
        enode* first = ctx.get_enode(e);
        enode* curr = first;
        do {
            // Expose constructor lengths on every member of the class.
            expr_ref len(m_seq.str.mk_length(curr->get_expr()), m);
            if (!ctx.get_enode(len))
                ctx.internalize(len);
            enqueue_axiom(len);
            curr = curr->get_next();
        }
        while (curr != first);
    }

    void solver::ensure_length_var_single(expr* e) {
        SASSERT(e && m_seq.is_seq(e));
        expr_ref len(m_seq.str.mk_length(e), m);
        if (!ctx.get_enode(len))
            ctx.internalize(len);
        enqueue_axiom(len);
    }

    void solver::enforce_length_coherence(expr* lhs, expr* rhs) {
        if (m_seq.str.is_concat(lhs) && m_seq.str.is_concat(rhs))
            return;
        expr_ref len_lhs(m_seq.str.mk_length(lhs), m);
        expr_ref len_rhs(m_seq.str.mk_length(rhs), m);
        bool has_lhs = ctx.get_enode(len_lhs) != nullptr;
        bool has_rhs = ctx.get_enode(len_rhs) != nullptr;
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

    bool solver::add_ho_eq(expr* lhs, expr* rhs, expr* premise, proof* pr) {
        expr_ref normalized(rhs, m);
        m_th_rewriter(normalized);
        rhs = normalized;
        if (!ctx.get_enode(lhs))
            ctx.internalize(lhs);
        if (!ctx.get_enode(rhs))
            ctx.internalize(rhs);
        if (ctx.get_enode(lhs)->get_root() == ctx.get_enode(rhs)->get_root())
            return false;

        expr_ref eq(m.mk_eq(lhs, rhs), m);
        if (!has_literal(eq))
            ctx.internalize(eq);
        literal lit = ctx.expr2literal(eq);
        ctx.mark_relevant(lit);
        if (ctx.s().value(lit) == l_true)
            return false;
        if (premise) {
            prefer(lit);
            literal guard = mk_literal(premise);
            if (m.is_and(premise))
                for (expr* e : *to_app(premise)) {
                    literal bound = mk_literal(e);
                    prefer(bound);
                }
            if (ctx.s().value(guard) == l_undef) {
                prefer(guard);
            }
            literal clause[] = {~guard, lit};
            add_axiom_clause(2, clause, pr);
        }
        else
            add_axiom_clause(1, &lit, pr);
        TRACE(seq, tout << "nseq ho equality: "
                        << mk_bounded_pp(lhs, m, 3) << " = "
                        << mk_bounded_pp(rhs, m, 3) << "\n";);
        return true;
    }

    bool solver::is_ho_input(expr* term) const {
        if (!ctx.get_enode(term))
            return false;
        enode* root = ctx.get_enode(term)->get_root();
        auto& hf = m_ambient->ho_facet(*m_root);
        for (enode* parent : euf::enode_parents(root)) {
            expr* input = nullptr;
            if (ctx.is_relevant(parent) && hf.is_ho_term(parent->get_expr(), input) &&
                ctx.get_enode(input)->get_root() == root)
                return true;
        }
        return false;
    }

    bool solver::propagate_ho_witness(expr* term) {
        if (!ctx.get_enode(term))
            return false;
        enode* root = ctx.get_enode(term)->get_root();
        expr_ref_vector predicates(m);
        for (enode* parent : euf::enode_parents(root)) {
            expr* p = parent->get_expr(), *needle = nullptr, *source = nullptr;
            if ((m_seq.str.is_prefix(p, needle, source) || m_seq.str.is_suffix(p, needle, source) ||
                 m_seq.str.is_contains(p, source, needle)) &&
                ctx.get_enode(source)->get_root() == root && ctx.is_relevant(parent) &&
                has_literal(p) && ctx.s().value(ctx.expr2literal(p)) == l_true)
                predicates.push_back(p);
        }
        for (expr* p : predicates) {
            if (m_seq.str.is_contains(p)) {
                expr* source = to_app(p)->get_arg(0), *needle = to_app(p)->get_arg(1);
                expr_ref left(m_ambient->mk_fresh_var("contains-left", source->get_sort(), {p}), m);
                expr_ref right(m_ambient->mk_fresh_var("contains-right", source->get_sort(), {p}), m);
                expr_ref suffix(m_seq.str.mk_concat(needle, right), m);
                expr_ref concat(m_seq.str.mk_concat(left, suffix), m);
                if (propagate_eq(ctx.expr2literal(p), source, concat))
                    return true;
                continue;
            }
            expr* needle = to_app(p)->get_arg(0), *source = to_app(p)->get_arg(1);
            bool prefix = m_seq.str.is_prefix(p);
            expr_ref tail(m_ambient->mk_fresh_var(prefix ? "prefix" : "suffix", source->get_sort(), {p}), m);
            expr_ref concat(prefix ? m_seq.str.mk_concat(needle, tail) : m_seq.str.mk_concat(tail, needle), m);
            if (propagate_eq(ctx.expr2literal(p), source, concat))
                return true;
        }
        return false;
    }

    bool solver::find_ho_elaboration(expr* term, expr*& elaboration) const {
        elaboration = nullptr;
        if (!ctx.get_enode(term))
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
            if (m_seq.str.is_concat(e, a1, a2) &&
                (!ctx.get_enode(a1) || ctx.get_enode(a1)->get_root() != root) &&
                (!ctx.get_enode(a2) || ctx.get_enode(a2)->get_root() != root)) {
                expr_ref_vector units(m);
                m_seq.str.get_concat_units(e, units);
                if (all_of(units, [&](expr* t) { return m_seq.str.is_unit(t) || m_seq.str.is_string(t); })) {
                    elaboration = e;
                    return true;
                }
                if (!concat) concat = e;
            }
            curr = curr->get_next();
        }
        while (curr != root);
        elaboration = concat;
        return elaboration != nullptr;
    }

    bool solver::check_characters() {
        std::map<rational, enode*> representatives;
        for (unsigned v = 0; v < get_num_vars(); ++v) {
            enode* n = get_enode(v);
            if (!m_seq.is_char(n->get_sort()) || !ctx.is_relevant(n))
                continue;
            expr_ref code(m_seq.mk_char2int(n->get_expr()), m);
            rational value;
            if (!get_num_value(code, value))
                continue;
            auto [it, inserted] = representatives.emplace(value, n);
            if (inserted || it->second->get_root() == n->get_root())
                continue;
            expr_ref other(m_seq.mk_char2int(it->second->get_expr()), m);
            expr_ref codes(m.mk_eq(code, other), m), chars(m.mk_eq(n->get_expr(), it->second->get_expr()), m);
            literal clause[] = {~mk_literal(codes), mk_literal(chars)};
            add_axiom_clause(2, clause, nullptr);
            return true;
        }
        return false;
    }

    bool solver::get_num_value(expr* e, rational& val) {
        expr_ref e2(m);
        m_th_rewriter(e, e2);
        if (m_autil.is_numeral(e2, val)) return val.is_int();
        auto* arith = dynamic_cast<arith::solver*>(ctx.fid2solver(m_autil.get_family_id()));
        if (!arith || arith->lp().has_changed_columns() || !arith->lp().is_feasible()) return false;
        return m_arith_value.get_value(e2, val) && val.is_int();
    }

    solver::~solver() { clear_model(); }

    void solver::pin(expr* e) {
        m_pin.push_back(e);
        ctx.push(push_back_vector(m_pin));
    }

    bool solver::has_literal(expr* e) const {
        enode* n = ctx.get_enode(e);
        return n && n->bool_var() != sat::null_bool_var;
    }

    void solver::prefer(literal lit) {
        ctx.mark_relevant(lit);
        ctx.s().set_phase(lit);
        if (ctx.s().value(lit) == l_undef && !m_preferred.contains(lit)) {
            m_preferred.push_back(lit);
            ctx.push(push_back_vector(m_preferred));
        }
    }

    bool solver::get_case_split(bool_var& var, lbool& phase) {
        // Snapshot choices take precedence over another theory's model-based phase.
        for (unsigned i = m_preferred.size(); i-- > 0;) {
            literal lit = m_preferred[i];
            if (ctx.s().value(lit) != l_undef)
                continue;
            var = lit.var();
            phase = lit.sign() ? l_false : l_true;
            return true;
        }
        return false;
    }

    void solver::ensure_digits() {
        if (m_digits_initialized) return;
        ctx.push(value_trail<bool>(m_digits_initialized));
        m_digits_initialized = true;
        for (unsigned i = 0; i < 10; ++i) {
            expr_ref ch(m_seq.mk_char('0' + i), m);
            expr_ref digit(m_sk.mk_digit2int(ch), m);
            expr_ref numeral(m_autil.mk_int(i), m);
            add_unit(eq_internalize(digit, numeral));
        }
    }

    void solver::add_axiom_clause(expr_ref_vector const& clause, proof*) {
        literal_vector lits;
        for (expr* e : clause) lits.push_back(mk_literal(e));
        add_clause(lits);
    }

    void solver::add_axiom_clause(expr_ref_vector const& clause, symbol const&) {
        add_axiom_clause(clause);
    }

    void solver::add_axiom_clause(unsigned n, literal const* clause, proof*) {
        literal_vector lits(n, clause);
        add_clause(lits);
    }

    bool solver::unit_propagate() {
        bool progress = can_propagate();
        propagate();
        return progress;
    }

    void solver::get_antecedents(literal lit, sat::ext_justification_idx idx, literal_vector& result, bool probing) {
        ctx.get_th_antecedents(lit, euf::th_explain::from_index(idx), result, probing);
    }

    std::ostream& solver::display_justification(std::ostream& out, sat::ext_justification_idx idx) const {
        return euf::th_explain::from_index(idx).display(out);
    }

    std::ostream& solver::display_constraint(std::ostream& out, sat::ext_constraint_idx idx) const {
        return display_justification(out, idx);
    }

    bool solver::bound(expr* e, rational& value, bool lower) {
        expr_ref normalized(e, m);
        m_th_rewriter(normalized);
        if (m_autil.is_numeral(normalized, value)) return value.is_int();
        if (!m_autil.is_int(normalized)) return false;
        bool strict = false;
        bool found = m_arith_value.get_bound(normalized, value, strict, lower);
        if (found) {
            if (strict && value.is_int())
                value += lower ? rational(1) : rational(-1);
            value = lower ? ceil(value) : floor(value);
        }
        for (unsigned i = 0; i < ctx.s().trail_size(); ++i) {
            literal lit = ctx.s().trail_literal(i);
            expr* atom = ctx.bool_var2expr(lit.var());
            expr* lhs = nullptr, *rhs = nullptr;
            if (!atom || (!m_autil.is_le(atom, lhs, rhs) && !m_autil.is_ge(atom, lhs, rhs) && !m.is_eq(atom, lhs, rhs)))
                continue;
            bool is_eq = m.is_eq(atom);
            if (is_eq && lit.sign()) continue;
            bool is_lower = m_autil.is_ge(atom);
            rational candidate;
            if (lhs == normalized && m_autil.is_numeral(rhs, candidate)) {}
            else if (rhs == normalized && m_autil.is_numeral(lhs, candidate)) is_lower = !is_lower;
            else continue;
            if (lit.sign()) {
                is_lower = !is_lower;
                candidate += is_lower ? rational(1) : rational(-1);
            }
            if ((!is_eq && lower != is_lower) || !candidate.is_int()) continue;
            if (!found || (lower ? candidate > value : candidate < value)) value = candidate;
            found = true;
        }
        return found;
    }

    bool solver::lower_bound(expr* e, rational& lo) { return bound(e, lo, true); }

    bool solver::upper_bound(expr* e, rational& hi) { return bound(e, hi, false); }

    // Same trick as in seq
    void solver::add_ubv_string(expr* e) {
        expr* b = to_app(e)->get_arg(0);
        if (!any_of(m_ubv_strings, [&](expr* e2) { return to_app(e2)->get_arg(0)->get_sort() == b->get_sort(); }))
            m_ax.ubv2ch_axiom(b->get_sort());
        m_ax.ubv2s_len_axiom(b);
        m_ubv_strings.push_back(e);
        ctx.push(push_back_vector<expr_ref_vector>(m_ubv_strings));
    }

    // instantiate the ubv axioms lazily (as expensive)
    bool solver::check_ubv_strings() {
        bv_util bv(m);
        bool change = false;
        for (expr* e : m_ubv_strings) {
            if (m_ubv_done.contains(e))
                continue;
            change = true;
            expr* b = to_app(e)->get_arg(0);
            rational len;
            if (get_num_value(m_seq.str.mk_length(e), len) && len.is_unsigned())
                m_ax.ubv2s_len_axiom(b, len.get_unsigned());
            rational value(0);
            bool all_bits_assigned = true;
            for (unsigned i = 0; i < bv.get_bv_size(b); ++i) {
                expr_ref bit(bv.mk_bit2bool(b, i), m);
                literal lit = mk_literal(bit);
                if (ctx.s().value(lit) == l_undef) {
                    ctx.mark_relevant(lit);
                    all_bits_assigned = false;
                }
                else if (ctx.s().value(lit) == l_true)
                    value += rational::power_of_two(i);
            }
            if (!all_bits_assigned)
                continue;
            unsigned k = 0;
            for (; value >= 10; ++k)
                value = div(value, rational(10));
            m_ax.ubv2s_axiom(b, k);
            m_ubv_done.insert(e);
            ctx.push(insert_obj_trail<expr>(m_ubv_done, e));
        }
        return change;
    }

    // Forward to stoi_facet, which owns the coherence-checking logic.
    bool solver::check_stoi_coherence() {
        return m_ambient->stoi_facet(*m_root).check_stoi_coherence(*m_ambient);
    }

    bool solver::check_itos_coherence() {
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
            m_ax.mk_itos_coherence_clause(e, lo, expressions);
            proof_ref pr(m);
            literal result = mk_literal(expressions.get(2));
            if (ctx.s().value(result) == l_true) {
                expr* left = nullptr, *right = nullptr;
                VERIFY(m_sk.is_eq(expressions.get(2), left, right));
                unsigned idx = mk_dep(assumption(result));
                seq::eq_tree::dep_tracker dep = m_tree.dep_mgr().mk_leaf(idx);
                expr_ref_vector rhs = tokenize(dep, right);
                expr_ref fact = seq::substitution_fact(m_seq, left, rhs);
                pr = mk_facet_proof(expressions.get(2), fact, "seq-skolem-equality");
                // Generic equality reduction turns itos(n) = word back into n = value.
                // Preserve the concrete word in every facet used to build the model.
                seq::broadcast_subst(*m_root, left, rhs, dep, pr, symbol("seq-itos-coherence"));
                pin(guard);
                m_itos_guards.insert(guard);
                ctx.push(insert_obj_trail<expr>(m_itos_guards, guard));
                m_pending_assumptions.reset();
                continue;
            }
            literal lo_lit = mk_literal(expressions.get(0)), hi_lit = mk_literal(expressions.get(1));
            literal clause[] = {lo_lit, hi_lit, result};
            add_axiom_clause(3, clause, pr);
            ctx.mark_relevant(result);
            m_pending_assumptions.reset();
            return false;
        }
        return true;
    }

    bool solver::branch_stoi_digit(bool stalled) {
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
            if (ctx.s().value(b) == l_true)
                continue;
            if (ctx.s().value(b) == l_undef) {
                prefer(b);
                ctx.mark_relevant(b);
                m_pending_assumptions.reset();
                ++m_num_stoi_digit_guesses;
                return true;
            }
            expr_ref numeral(m_autil.mk_numeral(value, true), m);
            expr_ref value_eq(m.mk_eq(e, numeral), m);
            literal a = mk_literal(value_eq);
            if (ctx.s().value(a) == l_false)
                continue;
            ctx.mark_relevant(a);
            ctx.mark_relevant(b);
            literal clause[] = {~a, b};
            add_axiom_clause(2, clause, nullptr);
            m_pending_assumptions.reset();
            ++m_num_stoi_digit_axioms;
            // A cutoff guess is not a validated SAT snapshot assumption.
            return true;
        }
        return false;
    }

}
