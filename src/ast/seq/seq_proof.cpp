/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    seq_proof.cpp

Abstract:

    Collect fact-level derivations stored by facets and close their
    conditional branch refutations independently of the search trail.

--*/

#include "ast/seq/seq_proof.h"
#include "ast/ast_util.h"
#include "ast/seq/seq_ho_facet.h"
#include "ast/seq/seq_lex_facet.h"
#include "ast/seq/seq_mem_facet.h"
#include "ast/seq/seq_ncontains_facet.h"
#include "ast/seq/seq_power_facet.h"
#include "ast/seq/seq_replace_all_facet.h"
#include "ast/seq/seq_req_facet.h"
#include "ast/seq/seq_solver_facet_i.h"
#include "ast/seq/seq_stoi_facet.h"
#include "util/z3_exception.h"

namespace seq {

    proof_tracker::proof_tracker(ast_manager& m, proof_manager& dm) :
        m(m), u(m), m_dm(dm), m_proof(m), m_fact(m), m_root_state(m), m_context(m), m_pending(m),
        m_pending_cited(m), m_inputs(m) {
        dm.set_manager(m);
    }

    void proof_tracker::reset() {
        m_stack.clear();
        m_proof = nullptr;
        m_fact = nullptr;
        m_fact_stale = false;
        m_core = false;
        m_branch_step = false;
        m_root_state = nullptr;
        m_context.reset();
        m_context_set.reset();
        m_pending.reset();
        m_pending_info.reset();
        m_pending_cited.reset();
        m_inputs.reset();
        m_dm.end_rule();
        m_dm.set_external_facts(nullptr);
    }

    sort* proof_tracker::side_sort(expr_ref_vector const& lhs, expr_ref_vector const& rhs) {
        if (!lhs.empty())
            return lhs.get(0)->get_sort();
        if (!rhs.empty())
            return rhs.get(0)->get_sort();
        // Empty token lists have lost their sort, but every sequence sort
        // gives the same truth value to these empty/empty obligations.
        return u.str.mk_string_sort();
    }

    void proof_tracker::append_equality(expr_ref_vector const& lhs, expr_ref_vector const& rhs,
                                        bool equality, expr_ref_vector& facts) {
        sort* s = side_sort(lhs, rhs);
        expr_ref l(u.str.mk_concat(lhs, s), m);
        expr_ref r(u.str.mk_concat(rhs, s), m);
        expr_ref fact(m.mk_eq(l, r), m);
        if (!equality)
            fact = m.mk_not(fact);
        facts.push_back(fact);
    }

    // See seq_proof.h's module comment: this dynamic_cast chain, and
    // collect_proofs()'s parallel one below, are the facet-kind dispatch
    // the proof layer needs. Each case turns one facet's currently
    // active constraints into the fact(s) they assert (the premise side
    // of a refutation); collect_proofs() instead gathers those same
    // constraints' own justification proofs. The two chains are kept
    // separate rather than merged into one pass because snapshot()
    // (fact collection) and proof assembly happen at different points -
    // a snapshot is taken on every step, while proofs are only chased
    // once a branch actually closes.
    void proof_tracker::append_facts(stx::facet_i const& facet, expr_ref_vector& facts) {
        if (auto* f = dynamic_cast<eq_facet const*>(&facet)) {
            for (auto const& e : f->equations())
                if (e.active())
                    append_equality(e.m_lhs, e.m_rhs, true, facts);
            for (auto const& s : f->substitutions()) {
                expr_ref rhs(u.str.mk_concat(s.m_repl, s.m_var->get_sort()), m);
                expr_ref fact(m.mk_eq(s.m_var, rhs), m);
                facts.push_back(fact);
            }
        }
        else if (auto* f = dynamic_cast<deq_facet const*>(&facet)) {
            for (auto const& e : f->disequations())
                if (e.active())
                    append_equality(e.m_lhs, e.m_rhs, false, facts);
        }
        else if (auto* f = dynamic_cast<mem_facet const*>(&facet)) {
            for (auto const& sm : f->memberships()) {
                if (!sm.active())
                    continue;
                expr_ref fact = sm.fact(u);
                facts.push_back(fact);
            }
        }
        else if (auto* f = dynamic_cast<ncontains_facet const*>(&facet)) {
            for (auto const& nc : f->ncontains()) {
                if (!nc.active())
                    continue;
                sort* s = side_sort(nc.m_haystack, nc.m_needle);
                expr_ref haystack(u.str.mk_concat(nc.m_haystack, s), m);
                expr_ref needle(u.str.mk_concat(nc.m_needle, s), m);
                expr_ref contains(u.str.mk_contains(haystack, needle), m);
                expr_ref fact(m.mk_not(contains), m);
                facts.push_back(fact);
            }
        }
        else if (auto* f = dynamic_cast<power_facet const*>(&facet)) {
            for (auto const& p : f->powers()) {
                if (!p.active())
                    continue;
                expr_ref power(u.str.mk_power(p.m_s, p.m_n), m);
                expr_ref fact(m.mk_eq(p.m_e, power), m);
                facts.push_back(fact);
            }
        }
        else if (auto* f = dynamic_cast<replace_all_facet const*>(&facet)) {
            for (auto const& ra : f->obligations()) {
                if (!ra.active())
                    continue;
                sort* s = ra.m_pattern->get_sort();
                expr_ref result(u.str.mk_concat(ra.m_result, s), m);
                expr_ref input(u.str.mk_concat(ra.m_input, s), m);
                expr_ref repl(u.str.mk_concat(ra.m_repl, s), m);
                expr_ref replacement(m.mk_app(u.get_family_id(), OP_SEQ_REPLACE_ALL,
                                             input, ra.m_pattern, repl), m);
                expr_ref fact(m.mk_eq(result, replacement), m);
                facts.push_back(fact);
            }
        }
        else if (auto* f = dynamic_cast<req_facet const*>(&facet)) {
            for (auto const& r : f->reqs()) {
                expr_ref fact(m.mk_eq(r.m_p, r.m_q), m);
                if (!r.m_is_eq)
                    fact = m.mk_not(fact);
                facts.push_back(fact);
            }
        }
        else if (auto* f = dynamic_cast<lex_facet const*>(&facet)) {
            for (auto const& lx : f->lexs()) {
                sort* s = side_sort(lx.m_lhs, lx.m_rhs);
                expr_ref lhs(u.str.mk_concat(lx.m_lhs, s), m);
                expr_ref rhs(u.str.mk_concat(lx.m_rhs, s), m);
                expr_ref fact(m);
                if (lx.m_strict)
                    fact = u.str.mk_lex_lt(lhs, rhs);
                else
                    fact = u.str.mk_lex_le(lhs, rhs);
                facts.push_back(fact);
            }
        }
        else if (auto* f = dynamic_cast<assumption_facet const*>(&facet)) {
            for (auto const& a : f->assumptions())
                facts.push_back(a.first);
        }
        else if (auto* f = dynamic_cast<solver_facet_i const*>(&facet))
            f->append_proof_facts(facts);
        else if (dynamic_cast<ho_facet const*>(&facet) || dynamic_cast<stoi_facet const*>(&facet)) {
            // These facets track coherence/axiom instantiation, not branch
            // obligations. Resulting equalities and constraints live above.
        }
        else
            throw default_exception("sequence proof: unsupported facet in state snapshot");
    }

    void proof_tracker::collect_proofs(eq_tree::node const& n, proof_ref_vector& proofs) {
        auto add = [&](proof* pr) { if (pr && !proofs.contains(pr)) proofs.push_back(pr); };
        for (unsigned id = 0; id < n.num_facets(); ++id) {
            if (!n.has_facet(id)) continue;
            auto const& facet = n.facet(id);
            if (auto* f = dynamic_cast<eq_facet const*>(&facet)) {
                for (auto const& e : f->equations()) if (e.active()) add(e.m_proof);
                for (auto const& s : f->substitutions()) add(s.m_proof);
            }
            else if (auto* f = dynamic_cast<deq_facet const*>(&facet)) {
                for (auto const& e : f->disequations()) if (e.active()) add(e.m_proof);
            }
            else if (auto* f = dynamic_cast<mem_facet const*>(&facet)) {
                for (auto const& e : f->memberships()) if (e.active()) add(e.m_proof);
            }
            else if (auto* f = dynamic_cast<ncontains_facet const*>(&facet)) {
                for (auto const& e : f->ncontains()) if (e.active()) add(e.m_proof);
            }
            else if (auto* f = dynamic_cast<power_facet const*>(&facet)) {
                for (auto const& e : f->powers()) if (e.active()) add(e.m_proof);
            }
            else if (auto* f = dynamic_cast<replace_all_facet const*>(&facet)) {
                for (auto const& e : f->obligations()) if (e.active()) add(e.m_proof);
            }
            else if (auto* f = dynamic_cast<req_facet const*>(&facet)) {
                for (auto const& e : f->reqs()) add(e.m_proof);
            }
            else if (auto* f = dynamic_cast<lex_facet const*>(&facet)) {
                for (auto const& e : f->lexs()) add(e.m_proof);
            }
            else if (auto* f = dynamic_cast<assumption_facet const*>(&facet)) {
                for (auto const& e : f->assumptions()) add(e.m_proof);
            }
            else if (auto* f = dynamic_cast<solver_facet_i const*>(&facet)) {
                svector<eq_tree::dep_tracker> deps;
                f->append_proofs(proofs, deps);
            }
        }
    }

    // The proofs collect_proofs() lists, each with the dependency of its fact.
    void proof_tracker::add_sources(eq_tree::node const& n) {
        for (unsigned id = 0; id < n.num_facets(); ++id) {
            if (!n.has_facet(id)) continue;
            auto const& facet = n.facet(id);
            if (auto* f = dynamic_cast<eq_facet const*>(&facet)) {
                for (auto const& e : f->equations()) if (e.active()) m_dm.add_source(e.m_proof, e.m_dep);
                for (auto const& s : f->substitutions()) m_dm.add_source(s.m_proof, s.m_dep);
            }
            else if (auto* f = dynamic_cast<deq_facet const*>(&facet)) {
                for (auto const& e : f->disequations()) if (e.active()) m_dm.add_source(e.m_proof, e.m_dep);
            }
            else if (auto* f = dynamic_cast<mem_facet const*>(&facet)) {
                for (auto const& e : f->memberships()) if (e.active()) m_dm.add_source(e.m_proof, e.m_dep);
            }
            else if (auto* f = dynamic_cast<ncontains_facet const*>(&facet)) {
                for (auto const& e : f->ncontains()) if (e.active()) m_dm.add_source(e.m_proof, e.m_dep);
            }
            else if (auto* f = dynamic_cast<power_facet const*>(&facet)) {
                for (auto const& e : f->powers()) if (e.active()) m_dm.add_source(e.m_proof, e.m_dep);
            }
            else if (auto* f = dynamic_cast<replace_all_facet const*>(&facet)) {
                for (auto const& e : f->obligations()) if (e.active()) m_dm.add_source(e.m_proof, e.m_dep);
            }
            else if (auto* f = dynamic_cast<req_facet const*>(&facet)) {
                for (auto const& e : f->reqs()) m_dm.add_source(e.m_proof, e.m_dep);
            }
            else if (auto* f = dynamic_cast<lex_facet const*>(&facet)) {
                for (auto const& e : f->lexs()) m_dm.add_source(e.m_proof, e.m_dep);
            }
            else if (auto* f = dynamic_cast<assumption_facet const*>(&facet)) {
                for (auto const& e : f->assumptions()) m_dm.add_source(e.m_proof, e.second);
            }
            else if (auto* f = dynamic_cast<solver_facet_i const*>(&facet)) {
                proof_ref_vector proofs(m);
                svector<eq_tree::dep_tracker> deps;
                f->append_proofs(proofs, deps);
                SASSERT(proofs.size() == deps.size());
                for (unsigned i = 0; i < proofs.size(); ++i)
                    m_dm.add_source(proofs.get(i), deps[i]);
            }
        }
    }

    expr_ref proof_tracker::snapshot(eq_tree::node const& n) {
        expr_ref_vector facts(m);
        for (unsigned id = 0; id < n.num_facets(); ++id)
            if (n.has_facet(id))
                append_facts(n.facet(id), facts);
        // Facets can hold the same fact: an input disequation, for
        // instance, is in the disequation facet and in the solver facet.
        // List each fact once.
        obj_hashtable<expr> seen;
        unsigned j = 0;
        for (unsigned i = 0; i < facts.size(); ++i) {
            expr* fact = facts.get(i);
            if (!seen.contains(fact)) {
                seen.insert(fact);
                facts.set(j++, fact);
            }
        }
        facts.shrink(j);
        if (facts.empty())
            return expr_ref(m.mk_true(), m);
        if (facts.size() == 1)
            return expr_ref(facts.get(0), m);
        return expr_ref(mk_and(facts), m);
    }

    void proof_tracker::add_context(expr* fact, frame& f) {
        if (f.m_context_set.contains(fact))
            return;
        f.m_context_set.insert(fact);
        f.m_context.push_back(fact);
        f.m_hypotheses.push_back(m.mk_hypothesis(fact));
        SASSERT(f.m_context_set.size() == f.m_context.size());
        SASSERT(f.m_hypotheses.size() == f.m_context.size());
    }

    expr_ref proof_tracker::conditional_state(expr* state, expr_ref_vector const& context) const {
        if (context.empty())
            return expr_ref(state, m);
        expr_ref_vector facts(context);
        if (!facts.contains(state))
            facts.push_back(state);
        return expr_ref(mk_and(facts), m);
    }

    void proof_tracker::refresh_fact() const {
        if (!m_fact_stale || m_core)
            return;
        m_fact_stale = false;
        m_fact = conditional_state(m_root_state, m_context);
    }

    void proof_tracker::collect_context(eq_tree::node const& n, frame& f) {
        expr_ref_vector inputs(m);
        if (m_context_facts)
            m_context_facts(inputs);
        else if (n.ambient())
            throw default_exception("sequence proof: ambient input facts callback is required");
        // External premises guard the SMT conflict clause; split-local
        // choices remain in facets and are discharged by branch closures.
        if (n.is_conflict()) {
            auto* ac = dynamic_cast<ambient_context_i<eq_tree::dep_tracker>*>(n.ambient());
            if (ac) {
                vector<unsigned, false> idxs;
                m_dm.linearize(n.conflict_dep(), idxs);
                for (unsigned idx : idxs) {
                    if (idx & 1)
                        continue;
                    if (expr* fact = ac->external_conditional_dep_expr(idx / 2)) {
                        inputs.push_back(fact);
                        m_dm.add_premise(m.mk_hypothesis(fact));
                    }
                }
            }
        }
        for (expr* fact : inputs) {
            add_context(fact, f);
            if (!m_context_set.contains(fact)) {
                m_context_set.insert(fact);
                m_context.push_back(fact);
            }
        }
        SASSERT(m_context_set.size() == m_context.size());
        // get_fact() rebuilds the fact when it is read.
        m_fact_stale = true;
    }

    void proof_tracker::begin(eq_tree::node const& n, char const* rule) {
        if (m_stack.empty()) {
            reset();
            // Steps with a dependency cite the facts of its external leaves.
            if (auto* ac = dynamic_cast<ambient_context_i<eq_tree::dep_tracker>*>(n.ambient()))
                m_dm.set_external_facts([ac](unsigned v) -> expr* {
                    return (v & 1) ? nullptr : ac->external_conditional_dep_expr(v / 2);
                });
        }
        expr_ref state = snapshot(n);
        if (m_stack.empty()) {
            m_root_state = state;
            collect_proofs(n, m_inputs);
        }
        bool full = !m_stack.empty() && m_stack.back()->m_full;
        m_stack.push_back(std::make_unique<frame>(m, state, rule));
        frame& f = *m_stack.back();
        f.m_full = full;
        f.m_premises.append(m_pending);
        // The steps of the split step that created the frame. Its choices
        // tell the branch apart from its siblings.
        SASSERT(m_pending_info.size() == m_pending.size());
        for (unsigned i = 0; i < m_pending.size(); ++i) {
            if (i >= m_pending_info.size() || m_pending_info[i].m_full) {
                f.m_full = true;
                continue;
            }
            if (m_pending_info[i].m_choice) {
                f.m_choices.push_back(m_pending.get(i));
                f.m_choice_deps.push_back(m_pending_info[i].m_dep);
            }
        }
        m_pending.reset();
        m_pending_info.reset();
        f.m_cited.append(m_pending_cited);
        m_pending_cited.reset();
        collect_context(n, f);
    }

    void proof_tracker::start_step(eq_tree::node const& n, char const* rule, bool branch) {
        SASSERT(!m_stack.empty());
        frame& f = *m_stack.back();
        collect_context(n, f);
        m_branch_step = branch;
        m_dm.begin_rule(symbol(rule ? rule : "seq-step"), branch);
        add_sources(n);
        for (proof* h : f.m_hypotheses)
            m_dm.add_context_source(h);
    }

    void proof_tracker::append_input_proofs(proof_ref_vector& proofs) const {
        proofs.append(m_inputs);
        for (expr* fact : m_context)
            proofs.push_back(m.mk_hypothesis(fact));
    }

    void proof_tracker::finish_step(eq_tree::node const& n, char const* rule, bool committed) {
        if (n.is_conflict()) {
            propagate(n, rule);
            return;
        }
        collect_context(n, *m_stack.back());
        if (committed) {
            m_pending.reset();
            m_pending.append(m_dm.generated());
            m_pending_info.reset();
            m_pending_info.append(m_dm.generated_info());
            m_pending_cited.reset();
            m_pending_cited.append(m_dm.cited_external_facts());
        }
        m_dm.end_rule();
    }

    void proof_tracker::propagate(eq_tree::node const& n, char const* rule) {
        SASSERT(!m_stack.empty());
        frame& f = *m_stack.back();
        collect_context(n, f);
        if (n.is_conflict() && (m_dm.generated().empty() || !m.is_false(m.get_fact(m_dm.generated().back())))) {
            expr_ref fact(m.mk_false(), m);
            symbol conflict_rule(rule ? rule : "seq-conflict");
            // A conflict without a dependency may come from a rule that
            // does not track one; it lists every source.
            if (auto* d = n.conflict_dep())
                m_dm.mk_proof(conflict_rule, fact, d, {nullptr});
            else
                m_dm.mk_proof(conflict_rule, fact, {nullptr});
        }
        proof_ref_vector const& generated = m_dm.generated();
        svector<proof_manager::step_info> const& info = m_dm.generated_info();
        SASSERT(info.size() == generated.size());
        bool choice = false;
        for (unsigned i = 0; i < generated.size(); ++i) {
            if (i >= info.size() || info[i].m_full)
                f.m_full = true;
            else if (info[i].m_choice)
                choice = true;
            if (n.is_conflict() && m.is_false(m.get_fact(generated.get(i))))
                f.m_false_steps.push_back(generated.get(i));
        }
        // A split step whose branch conflicts before the branch begins
        // leaves the choices of the branch in this frame, where no split
        // closure discharges them.
        if (m_branch_step && choice && n.is_conflict()) {
            f.m_full = true;
            ++m_stats.m_aborted_branches;
        }
        f.m_premises.append(generated);
        f.m_cited.append(m_dm.cited_external_facts());
        m_dm.end_rule();
    }

    // The closure of f discharges the facts of its context and state. Pass
    // the other facts its steps cite to the parent, or count them at the root.
    void proof_tracker::close_cited(frame& f, bool root) {
        if (f.m_cited.empty())
            return;
        obj_hashtable<expr> const& context = root ? m_context_set : f.m_context_set;
        obj_hashtable<expr> state, seen;
        state.insert(f.m_initial);
        if (m.is_and(f.m_initial))
            for (expr* arg : *to_app(f.m_initial))
                state.insert(arg);
        for (expr* fact : f.m_cited) {
            if (context.contains(fact) || state.contains(fact) || seen.contains(fact))
                continue;
            seen.insert(fact);
            if (root)
                ++m_cited_outside;
            else
                m_stack.back()->m_cited.push_back(fact);
        }
    }

    // A closure over a dependency core instead of the full state. Let D be
    // the conflict dependency of the refuted node. When no step of the frame
    // or of its ancestors lists every source, a step with dependency d has
    // open hypotheses among the facts of the leaves of d and the choices on
    // the path whose dependencies d covers. The node's steps that derive
    // false have dependency D, and a node's conflict dependency covers those
    // of its refuted children. So the closure assumes just the facts of the
    // leaves of D and the choices on the path that D covers. It keeps the
    // frame's own choices that D covers: the parent's split discharges them.
    bool proof_tracker::project(eq_tree::node const& n, frame& f, bool root) {
        eq_tree::dep_tracker d = n.conflict_dep();
        if (!m_leaf_facts || f.m_full || !d)
            return false;
        if (f.m_false_steps.empty() && (f.m_refuted ? f.m_refutation : f.m_branches).empty())
            return false;
        m_dm.mark(d);
        expr_ref_vector ante(m);
        obj_hashtable<expr> seen;
        auto assume = [&](expr* fact) {
            if (fact && !seen.contains(fact)) {
                seen.insert(fact);
                ante.push_back(fact);
            }
        };
        for (unsigned v : m_dm.marked_leaves())
            assume(m_leaf_facts(v));
        // f is no longer on the stack: these are its ancestors.
        for (auto const& a : m_stack)
            for (unsigned i = 0; i < a->m_choices.size(); ++i)
                if (m_dm.covered(a->m_choice_deps[i]))
                    assume(m.get_fact(a->m_choices.get(i)));
        proof_ref_vector premises(m);
        unsigned pruned = 0;
        for (unsigned i = 0; i < f.m_choices.size(); ++i) {
            proof* choice = f.m_choices.get(i);
            if (m_dm.covered(f.m_choice_deps[i])) {
                premises.push_back(choice);
                assume(m.get_fact(choice));
            }
            else
                ++pruned;
        }
        if (ante.empty())
            return false;
        unsigned num_choices = premises.size();
        premises.append(f.m_false_steps);
        premises.append(f.m_refuted ? f.m_refutation : f.m_branches);
        expr_ref assumed(mk_and(ante), m);
        expr_ref conditional(m.mk_implies(assumed, m.mk_false()), m);
        proof_ref closure(u.mk_proof(symbol(root ? "seq-search" : "seq-split"), premises, conditional), m);
        if (root) {
            m_proof = closure;
            m_fact = assumed;
            m_fact_stale = false;
            m_core = true;
            ++m_stats.m_core_closures;
        }
        else {
            proof_ref_vector wrapped(m);
            wrapped.push_back(closure);
            symbol rule = f.m_incoming == symbol::null ? symbol("seq-branch") : f.m_incoming;
            proof_ref branch(u.mk_proof(rule, wrapped, conditional), m);
            frame& parent = *m_stack.back();
            parent.m_premises.push_back(branch);
            parent.m_branches.push_back(branch);
            // The branch refutes the parent without a choice of the split:
            // the parent's closure takes its refutation, which the parent's
            // core covers, and needs no split.
            if (num_choices == 0 && !parent.m_refuted) {
                parent.m_refutation.reset();
                for (unsigned i = num_choices; i < premises.size(); ++i)
                    parent.m_refutation.push_back(premises.get(i));
                parent.m_refuted = true;
                ++m_stats.m_direct_refutations;
            }
            for (expr* fact : f.m_context)
                add_context(fact, parent);
        }
        ++m_stats.m_projected_frames;
        m_stats.m_pruned_choices += pruned;
        return true;
    }

    void proof_tracker::end(eq_tree::node const& n, stx::search_result result) {
        SASSERT(!m_stack.empty());
        collect_context(n, *m_stack.back());
        std::unique_ptr<frame> f = std::move(m_stack.back());
        m_stack.pop_back();
        bool root = m_stack.empty();
        if (result != stx::search_result::unsat || !f->m_complete) {
            if (!root)
                m_stack.back()->m_complete = false;
            return;
        }
        if (project(n, *f, root))
            return;
        ++m_stats.m_full_frames;
        // The parent's core does not cover the full state.
        if (!root)
            m_stack.back()->m_full = true;
        close_cited(*f, root);
        expr_ref falsity(m.mk_false(), m);
        // A frame carries its own and all refuted children's external
        // premises outward. Branch-local facet states never enter this set.
        expr_ref initial = root ? expr_ref(get_fact(), m) : conditional_state(f->m_initial, f->m_context);
        expr_ref conditional(m.mk_implies(initial, falsity), m);
        proof_ref closure(u.mk_proof(symbol(root ? "seq-search" : "seq-split"),
                                     f->m_premises, conditional), m);
        if (root)
            m_proof = closure;
        else {
            proof_ref_vector premises(m);
            premises.push_back(closure);
            symbol rule = f->m_incoming == symbol::null ? symbol("seq-branch") : f->m_incoming;
            proof_ref branch(u.mk_proof(rule, premises, conditional), m);
            frame& parent = *m_stack.back();
            parent.m_premises.push_back(branch);
            for (expr* fact : f->m_context)
                add_context(fact, parent);
        }
    }

}
