/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    seq_solver_facet.cpp

Abstract:

    See seq_solver_facet.h.

Author:

    Nikolaj Bjorner (nbjorner) 2026
    Clemens Eisenhofer 2026
    Margus Veanes 2026

--*/
#include "smt/seq_solver_facet.h"
#include "smt/smt_solver.h"
#include "params/smt_params.h"
#include "solver/solver.h"
#include "ast/ast_pp.h"
#include "ast/for_each_expr.h"
#include "ast/scoped_proof.h"
#include "ast/rewriter/expr_safe_replace.h"
#include "ast/rewriter/th_rewriter.h"
#include "ast/recfun_decl_plugin.h"
#include "ast/array_decl_plugin.h"

namespace seq {

    // -- sub_solver --
    //
    // The backend runs without proofs, also when the outer manager has them
    // on: nseq reads only its unsat cores (over assumption literals), never
    // a proof object, and a core is sound in both modes. A context built
    // without proofs must never run with them on, so construction,
    // destruction and every call that runs m_solver disable them.

    sub_solver::sub_solver(ast_manager& m, arith_util&, eq_tree::dep_manager_t& core_dep_mgr) :
        m(m), m_assump_lits(m), m_core_dep_mgr(core_dep_mgr) {
        scoped_no_proof _np(m);
        core_dep_mgr.set_manager(m);
        params_ref p;
        // Sequence facets enforce the definitions of higher-order applications.
        p.set_sym("string_solver", symbol("none"));
        p.set_bool("seq.regular", false);
        // Leave hard arithmetic subproblems unresolved instead of stalling the search.
        p.set_uint("max_conflicts", 100);
        // smt.threads is for the outer solver: with it, every worker would
        // start its own threads for each of these small checks.
        p.set_uint("threads", 1);
        // smt.case_split is set for the outer solver. This backend is
        // configured automatically, where a context replaces relevancy-based
        // case splits by activity-based ones and warns about it. Select the
        // replacement here instead of repeating the warning for a solver the
        // user never sees.
        smt_params fp(p);
        if (fp.m_auto_config &&
            (fp.m_case_split_strategy == CS_RELEVANCY ||
             fp.m_case_split_strategy == CS_RELEVANCY_ACTIVITY ||
             fp.m_case_split_strategy == CS_RELEVANCY_GOAL))
            p.set_uint("case_split", CS_ACTIVITY);
        // No "fake" array support: context::is_beta_redex recognizes
        // seq.map/mapi/foldl/foldli applications structurally (see
        // smt_context.cpp), so the array theory can tell a higher-order
        // function array's only use is its own defining application without
        // needing theory_nseq registered in this backend. Faking array
        // completeness here previously let genuinely unrelated array
        // content (e.g. a plain `(Array Int String)` modeling a Java
        // String[]) go unchecked, producing internally inconsistent models.
        m_solver = mk_smt_solver(m, p, symbol("ALL"), false);
    }

    sub_solver::~sub_solver() {
        scoped_no_proof _np(m);
        dealloc(m_solver);
    }

    void sub_solver::assert_expr(expr* e, eq_tree::dep_tracker dep) {
        scoped_no_proof _np(m);
        m_dirty = true;
        if (!dep) {
            m_solver->assert_expr(e);
            return;
        }
        expr* l;
        if (m_assump_lits.size() <= m_deps.size()) {
            SASSERT(m_assump_lits.size() == m_deps.size());
            l = m.mk_fresh_const("_arith_a", m.mk_bool_sort());
            m_assump_lit2id.insert(l, m_assump_lits.size());
            m_assump_lits.push_back(l);
        }
        else
            l = m_assump_lits.get(m_deps.size());
        m_solver->assert_expr(m.mk_or(m.mk_not(l), e));
        m_deps.push_back(dep);
    }

    void sub_solver::push() {
        scoped_no_proof _np(m);
        m_dirty = true;
        m_solver->push();
        m_frame_bounds.push_back(m_deps.size());
    }

    void sub_solver::pop(unsigned n) {
        scoped_no_proof _np(m);
        m_dirty = true;
        SASSERT(n <= m_frame_bounds.size());
        unsigned target = m_frame_bounds[m_frame_bounds.size() - n];
        m_deps.shrink(target);
        for (unsigned i = 0; i < n; i++)
            m_frame_bounds.pop_back();
        m_solver->pop(n);
    }

    unsigned sub_solver::get_scope_level() const {
        return m_solver->get_scope_level();
    }

    lbool sub_solver::check() {
        // The returned dep tree may outlive this call, so its arena is
        // reset by the owner, not here.
        if (!m_dirty)
            return m_last_result;
        scoped_no_proof _np(m);
        m_last_core = nullptr;
        lbool r;
        if (m_deps.empty()) {
            r = m_solver->check_sat(0, nullptr);
        }
        else {
            // Only the active assumption literals correspond to live deps.
            r = m_solver->check_sat(m_deps.size(), m_assump_lits.data());
            if (r == l_false) {
                expr_ref_vector core(m);
                m_solver->get_unsat_core(core);
                for (expr* ce : core) {
                    unsigned id = 0;
                    if (!m_assump_lit2id.find(ce, id))
                        continue; // not one of our assumption literals
                    SASSERT(id < m_deps.size());
                    m_last_core = m_core_dep_mgr.mk_join(m_last_core, m_deps[id]);
                }
            }
        }
        m_dirty = false;
        m_last_result = r;
        m_model = nullptr;
        return r;
    }

    // -- solver_facet --

    bool solver_facet::add_constraint(expr* c0, eq_tree::dep_tracker dep, proof* premise, symbol const& rule) {
        expr_ref c(c0, m); // keep fresh terms alive until m_own retains them
        for (auto const& e : m_own)
            if (e.m_fact == c.get())
                return false;
        if (m_trail.get_num_scopes() != m_pushed_at_scope) {
            unsigned cur_scope = m_trail.get_num_scopes();
            m_trail.push(scope_trail(m_solver, m_pushed_at_scope));
            m_pushed_at_scope = cur_scope;
        }
        proof_ref pr(m);
        if (m.proofs_enabled())
            pr = m_dm ? (premise ? m_dm->mk_proof(rule, c, dep, {premise}) : m_dm->mk_proof(rule, c, dep, {})) : m.mk_hypothesis(c);
        m_own.push_back(constraint(m, c, dep, pr));
        m_trail.push(push_back_vector(m_own));
        m_solver.assert_expr(c, dep);
        return true;
    }

    bool solver_facet::add_length_constraint(expr_ref_vector const& lhs, expr_ref_vector const& rhs,
                                             eq_tree::dep_tracker dep, proof* premise) {
        // Raw char tokens contribute no sequence length; only unit(...)
        // tokens count as length 1.
        auto tok_len = [&](expr* t) -> expr* {
            if (u.str.is_unit(t))
                return a.mk_int(1);
            if (u.is_seq(t->get_sort()))
                return u.str.mk_length(t);
            return nullptr;
        };
        expr_ref lsum(a.mk_int(0), m);
        expr_ref rsum(a.mk_int(0), m);
        for (expr* t : lhs)
            if (expr* len = tok_len(t))
                lsum = a.mk_add(lsum, len);
        for (expr* t : rhs)
            if (expr* len = tok_len(t))
                rsum = a.mk_add(rsum, len);
        bool changed = add_constraint(m.mk_eq(lsum, rsum), dep, premise, symbol("seq-length-equality"));
        // len(v) >= 0 is unconditional.
        for (expr* t : lhs)
            if (!u.str.is_unit(t) && u.is_seq(t->get_sort())) {
                expr_ref len(u.str.mk_length(t), m), zero(a.mk_int(0), m);
                expr_ref nonnegative(a.mk_ge(len, zero), m);
                proof_ref pr(m);
                if (m.proofs_enabled()) pr = u.mk_proof(symbol("seq-length-nonnegative"), 0, nullptr, nonnegative);
                changed = add_constraint(nonnegative, nullptr, pr, symbol("seq-length-nonnegative")) || changed;
            }
        for (expr* t : rhs)
            if (!u.str.is_unit(t) && u.is_seq(t->get_sort())) {
                expr_ref len(u.str.mk_length(t), m), zero(a.mk_int(0), m);
                expr_ref nonnegative(a.mk_ge(len, zero), m);
                proof_ref pr(m);
                if (m.proofs_enabled()) pr = u.mk_proof(symbol("seq-length-nonnegative"), 0, nullptr, nonnegative);
                changed = add_constraint(nonnegative, nullptr, pr, symbol("seq-length-nonnegative")) || changed;
            }
        return changed;
    }

    bool sub_solver::get_model(model_ref& md) {
        if (check() != l_true)
            return false;
        scoped_no_proof _np(m);
        if (!m_model)
            m_solver->get_model(m_model);
        md = m_model;
        return md.get() != nullptr;
    }

    bool sub_solver::get_value(expr* e, expr_ref& value) {
        if (check() != l_true)
            return false;
        scoped_no_proof _np(m);
        return smt_solver_get_value(m_solver, e, value);
    }

    bool solver_facet::value(expr* e, rational& v) const {
        if (a.is_numeral(e, v) || m_set_lengths.find(e, v))
            return true;
        expr_ref direct(m);
        if (!m_model && m_solver.get_value(e, direct) && a.is_numeral(direct, v))
            return true;
        expr_ref query(e, m);
        recfun::util rec(m);
        array_util arrays(m);
        // Executing a restored step definition on an abstract sequence can diverge
        // (e.g. seq.tail/seq.pre of a known sequence at a still-symbolic offset
        // unfolds without terminating). Check before rewriting, since the
        // divergence happens inside th_rewriter itself, not only in a later
        // consumer of its output.
        auto diverges = [&](expr_ref const& t) {
            for (expr* sub : subterms_postorder::ground(t))
                if (rec.is_defined(sub) ||
                    (arrays.is_as_array(sub) && rec.is_defined(arrays.get_as_array_func_decl(to_app(sub)))))
                    return true;
            return false;
        };
        if (diverges(query))
            return false;
        th_rewriter rw(m);
        rw(query);
        if (a.is_numeral(query, v))
            return true;
        // Rewriting can also expose a recursive definition that was not a
        // ground subterm of the original query (e.g. behind a let-bound or
        // partially-evaluated wrapper); re-check the simplified form too.
        if (diverges(query))
            return false;
        e = query;
        model_ref md = m_model;
        if (!md && !m_solver.get_model(md))
            return false;
        // The arithmetic backend interprets sequence operations as functions.
        // Consult their graphs before rewriting: substr(s, i, 1) can otherwise
        // become an unassigned str.at on an abstract string model value.
        expr_ref input(e, m);
        expr_safe_replace values(m);
        for (expr* t : subterms_postorder::ground(input)) {
            if (!is_app(t) || m.is_value(t))
                continue;
            expr_ref term(t, m), value(m);
            values(term);
            app* app_term = to_app(term);
            func_decl* f = app_term->get_decl();
            if (app_term->get_num_args() == 0)
                value = md->get_const_interp(f);
            else if (func_interp* fi = md->get_func_interp(f)) {
                if (func_entry* entry = fi->get_entry(app_term->get_args()))
                    value = entry->get_result();
                else if (all_of(*app_term, [&](expr* arg) { return m.is_value(arg); }))
                    fi->eval_else(app_term->get_args(), value);
            }
            // `select` has no func_interp of its own in this backend; the
            // array's content lives in whatever function its `as-array`
            // value wraps. If the array argument (already resolved, by
            // the postorder walk, to `(_ as-array g)` when known) wraps a
            // function, look up g's interpretation directly and apply it
            // to the remaining (index) arguments - this is a bounded
            // lookup, not a re-derivation, so it carries none of the
            // divergence risk the skolem guard below exists to avoid.
            func_decl* arr_f = nullptr;
            if (!value && arrays.is_select(app_term) && arrays.is_as_array(app_term->get_arg(0), arr_f)) {
                if (func_interp* arr_fi = md->get_func_interp(arr_f)) {
                    expr* const* idx_args = app_term->get_args() + 1;
                    unsigned num_idx = app_term->get_num_args() - 1;
                    if (func_entry* entry = arr_fi->get_entry(idx_args))
                        value = entry->get_result();
                    else {
                        bool idx_all_values = true;
                        for (unsigned i = 0; i < num_idx && idx_all_values; ++i)
                            idx_all_values = m.is_value(idx_args[i]);
                        if (idx_all_values)
                            arr_fi->eval_else(idx_args, value);
                    }
                }
            }
            // A sequence-sorted application with no func_interp is a foreign
            // skolem (e.g. seq.tail/seq.pre/seq.at) this arithmetic-only
            // backend (string_solver=none) never asserted anything about.
            // The generic model evaluator has no sound, bounded way to
            // interpret it and can spend unbounded time trying; stop here
            // instead of calling it on a sort the backend cannot reason about.
            if (!value && u.is_seq(app_term->get_sort()))
                return false;
            if (!value)
                value = (*md)(term);
            values.insert(t, value);
        }
        values(input);
        expr_safe_replace sub(m);
        expr* x, *y;
        for (expr* t : subterms::all(input))
            if (m.is_eq(t, x, y) && x != y && m.is_value(x) && m.is_value(y) && (m.is_model_value(x) || m.is_model_value(y)))
                sub.insert(t, m.mk_false());
        sub(input);
        return a.is_numeral((*md)(input), v);
    }

    bool solver_facet::value(expr* e, expr_ref& v) const {
        if (a.is_int(e)) {
            rational number;
            if (!value(e, number))
                return false;
            v = a.mk_numeral(number, true);
            return true;
        }
        model_ref md = m_model;
        if (!md && !m_solver.get_model(md))
            return false;
        v = (*md)(e);
        return v.get() != nullptr;
    }

    lbool solver_facet::implies(expr* c, eq_tree::dep_tracker* core) const {
        expr_ref pin(c, m);
        m_solver.push();
        // The check throws when it is stopped by a resource limit. The
        // scope with the negated query must not stay in the backend.
        on_scope_exit pop_query([&]() { m_solver.pop(1); });
        m_solver.assert_expr(m.mk_not(c));
        lbool r = m_solver.check();
        if (core)
            *core = r == l_false ? m_solver.unsat_core() : nullptr;
        if (r == l_false)
            ++m_num_hidden_entailments;
        // If `not c` is UNSAT then `c` is implied; otherwise report unknown.
        return r == l_false ? l_true : l_undef;
    }

    stx::facet_i* solver_facet::clone(trail_stack& trail) const {
        solver_facet* f = alloc(solver_facet, trail, m, u, m_solver);
        m_solver.get_model(f->m_model); // the leaf's arithmetic model, for exponent values
        expr_ref_vector facts(m);
        append_proof_facts(facts);
        expr* s = nullptr;
        expr_ref val(m);
        rational len;
        for (expr* t : subterms::ground(facts)) {
            val = nullptr; // release the numeral first, so that no other term gets another id
            if (u.str.is_length(t, s) && !is_uninterp_const(s) && m_solver.get_value(t, val) && a.is_numeral(val, len)) {
                f->m_lengths.insert(t, len);
                f->m_length_terms.push_back(t);
            }
        }
        // Snapshot clones do not own any new backend assertions.
        return f;
    }

    std::ostream& solver_facet::display(std::ostream& out) const {
        out << "solver_facet: " << m_own.size() << " own constraint(s)\n";
        for (auto const& c : m_own)
            out << "  " << mk_pp(c.m_fact, m) << "\n";
        return out;
    }

    // -- arith_propagation --

    stx::simplify_result arith_propagation::propagate(eq_tree::node& n) {
        auto ac = get_ambient(n);
        auto& ef = ac.eq_facet_ref();
        auto& sf = ac.solver_facet_ref();
        m_stats.m_num_propagate++;
        bool changed = false;
        for (auto const& eq : ef.equations()) {
            if (!eq.active())
                continue;
            changed = sf.add_length_constraint(eq.m_lhs, eq.m_rhs, eq.m_dep, eq.m_proof) || changed;
        }
        if (sf.has_conflict()) {
            n.set_conflict(stx::br_plugin_base, sf.conflict_dep());
            return stx::simplify_result::conflict;
        }
        return changed ? stx::simplify_result::proceed : stx::simplify_result::noop;
    }

} // namespace seq
