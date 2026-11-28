/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    seq_eq_facet.cpp

Abstract:

    See seq_eq_facet.h.

Author:

    Nikolaj Bjorner (nbjorner) 2026
    Clemens Eisenhofer 2026
    Margus Veanes 2026

--*/
#include "ast/seq/seq_eq_facet.h"
#include "ast/seq/seq_assumption_facet.h"
#include "ast/seq/seq_mem_facet.h"
#include "ast/seq/seq_ncontains_facet.h"
#include "ast/seq/seq_solver_facet_i.h"
#include "ast/seq/seq_stoi_facet.h"
#include "ast/for_each_expr.h"
#include "ast/seq/seq_power_facet.h"
#include "ast/rewriter/expr_replacer.h"
#include "ast/rewriter/th_rewriter.h"
#include "ast/ast_pp.h"
#include "ast/occurs.h"
#include <algorithm>
#include <cstdlib>
#include <utility>

namespace seq {

    void subst_in(expr_ref_vector& ts, expr* var, expr_ref_vector const& repl) {
        expr_ref_vector orig(ts);
        ts.reset();
        for (unsigned i = 0; i < orig.size(); ++i) {
            if (orig.get(i) == var)
                ts.append(repl);
            else
                ts.push_back(orig.get(i));
        }
    }

    void eq_facet::apply_subst(expr* var, expr_ref_vector const& repl, eq_tree::dep_tracker subst_dep) {
        proof_ref substitution(m_dm.substitution_proof(), m);
        if (m_dm.proofs_enabled() && !substitution) {
            expr_ref fact = substitution_fact(u, var, repl);
            substitution = m_dm.mk_proof(symbol("seq-substitute"), fact);
        }
        m_subst.push_back(subst_entry(m, var, repl, subst_dep, substitution));
        m_trail.push(push_back_trail<subst_entry>(m_subst));
        for (unsigned i = 0; i < m_eqs.size(); ++i) {
            if (!m_eqs[i].active())
                continue;
            bool touched_l = subst_in_trailed(m_trail, m_eqs, i, &equation::m_lhs, var, repl);
            bool touched_r = subst_in_trailed(m_trail, m_eqs, i, &equation::m_rhs, var, repl);
            if ((touched_l || touched_r) && subst_dep) {
                m_trail.push(vector_field_trail<equation, eq_tree::dep_tracker>(m_eqs, i, &equation::m_dep));
                m_eqs[i].m_dep = m_dm.mk_join(m_eqs[i].m_dep, subst_dep);
            }
            if (touched_l || touched_r)
                update_proof(i, symbol("seq-eq-substitute"), substitution);
        }
    }

    stx::facet_i* eq_facet::clone(trail_stack& trail) const {
        eq_facet* f = alloc(eq_facet, trail, m, u, m_dm);
        f->m_eqs.append(m_eqs);
        f->m_subst.append(m_subst);
        return f;
    }

    namespace {

        bool canonical_needs_swap(expr_ref_vector const& lhs, expr_ref_vector const& rhs) {
            if (lhs.size() != rhs.size())
                return lhs.size() > rhs.size();
            unsigned n = lhs.size();
            for (unsigned i = 0; i < n; ++i) {
                if (lhs.get(i) != rhs.get(i))
                    return lhs.get(i)->get_id() > rhs.get(i)->get_id();
            }
            return false;
        }

        uint64_t canonical_pair_hash(uint64_t tag, expr_ref_vector const& lhs, expr_ref_vector const& rhs) {
            bool swap = canonical_needs_swap(lhs, rhs);
            expr_ref_vector const& a = swap ? rhs : lhs;
            expr_ref_vector const& b = swap ? lhs : rhs;
            uint64_t h = stx::stx_hash_tag(tag);
            h = stx::stx_hash_ids(h, a);
            h = stx::stx_hash_ids(h, b);
            return h;
        }
    }

    uint64_t eq_facet::equation::hash() const {
        return canonical_pair_hash(0x6571u, m_lhs, m_rhs); // tag: "eq"
    }

    bool eq_facet::equation::equals(stx::constraint_i const& other) const {
        auto const* o = dynamic_cast<equation const*>(&other);       
        return o && ((m_lhs == o->m_lhs && m_rhs == o->m_rhs) || (m_lhs == o->m_rhs && m_rhs == o->m_lhs));
    }

    void eq_facet::append_constraints(vector<stx::constraint_i const*>& out) const {
        for (auto const& eq : m_eqs)
            if (eq.active())
                out.push_back(&eq);
    }

    bool eq_facet::get_subst(expr* var, expr_ref_vector& out, eq_tree::dep_tracker* dep) const {
        for (unsigned i = m_subst.size(); i-- > 0; ) {
            if (m_subst[i].m_var == var) {
                out.reset();
                out.append(m_subst[i].m_repl);
                if (dep)
                    *dep = m_dm.mk_join(*dep, m_subst[i].m_dep);
                return true;
            }
        }
        return false;
    }

    void eq_facet::eliminate(expr* e, expr_ref_vector& out) const {
        expr_ref_vector in(m);
        u.str.get_concat_units(e, in);
        eliminate(in, out);
    }

    void eq_facet::eliminate(expr_ref_vector const& in, expr_ref_vector& out, eq_tree::dep_tracker* dep) const {
        out.reset();
        ptr_vector<expr> todo;
        obj_hashtable<expr> on_stack;
        auto push_token = [&](expr* t) {
            todo.push_back(t);
            on_stack.insert(t);
        };
        for (unsigned i = in.size(); i-- > 0; )
            push_token(in.get(i));
        while (!todo.empty()) {
            expr* t = todo.back();
            todo.pop_back();
            on_stack.remove(t);
            expr_ref_vector repl(m);
            if (!on_stack.contains(t) && get_subst(t, repl, dep)) {
                for (unsigned i = repl.size(); i-- > 0; )
                    push_token(repl.get(i));
            }
            else {
                out.push_back(t);
            }
        }
    }

    ambient_context_i<eq_tree::dep_tracker>& eq_facet::ambient(eq_tree::node const& n) const {
        if (auto* ac = dynamic_cast<ambient_context_i<eq_tree::dep_tracker>*>(n.ambient()))
            return *ac;
        throw default_exception("no facet");
    }

    ambient_ref<eq_tree::node, eq_tree::dep_tracker> get_ambient(eq_tree::node& n) {
        if (auto* ac = dynamic_cast<ambient_context_i<eq_tree::dep_tracker>*>(n.ambient()))
            return ambient_ref<eq_tree::node, eq_tree::dep_tracker>(n, *ac);
        throw default_exception("no facet");
    }

    ambient_ref<eq_tree::node const, eq_tree::dep_tracker> get_ambient(eq_tree::node const& n) {
        if (auto* ac = dynamic_cast<ambient_context_i<eq_tree::dep_tracker>*>(n.ambient()))
            return ambient_ref<eq_tree::node const, eq_tree::dep_tracker>(n, *ac);
        throw default_exception("no facet");
    }

    std::ostream& eq_facet::display(std::ostream& out) const {
        unsigned num_active = 0;
        for (auto const& eq : m_eqs)
            if (eq.active())
                ++num_active;
        out << "eq_facet: " << num_active << " equation(s) (" << m_eqs.size() << " total incl. inactive)\n";
        for (auto const& eq : m_eqs) {
            if (!eq.active())
                continue;
            out << "  ";
            for (expr* t : eq.m_lhs) out << mk_pp(t, m) << " ";
            out << "= ";
            for (expr* t : eq.m_rhs) out << mk_pp(t, m) << " ";
            out << "\n";
        }
        return out;
    }

    bool eq_facet::simplify_equation(eq_tree::node& n, ambient_context_i<eq_tree::dep_tracker>& ac, unsigned idx, bool& conflict, eq_tree::dep_tracker& conflict_dep, bool& changed) {
        equation& eq = m_eqs[idx];
        eq_tree::dep_tracker parent_dep = eq.m_dep;
        proof_ref parent_proof(eq.m_proof);
        expr_ref_vector L(eq.m_lhs);
        expr_ref_vector R(eq.m_rhs);
        sort* word_sort = !L.empty() ? L[0]->get_sort() : !R.empty() ? R[0]->get_sort() : nullptr;
        sort* element_sort = nullptr;
        if (word_sort)
            VERIFY(u.is_seq(word_sort, element_sort));
        expr_ref_pair_vector new_eqs(m);
        bool eq_changed = false;
        if (!m_rw.reduce_eq(L, R, new_eqs, eq_changed)) {
            if (m_dm.proofs_enabled()) {
                expr_ref fact(m.mk_false(), m);
                m_dm.mk_proof(symbol("seq-eq-clash"), fact, {eq.m_proof});
            }
            conflict = true;
            conflict_dep = eq.m_dep;
            return false;
        }
        // Even if reduce_eq reports no change, later checks still need to
        // handle empty-vs-nonempty states introduced by substitutions.
        if (eq_changed || !new_eqs.empty())
            changed = true;
        m_trail.push(vector_field_trail<equation, expr_ref_vector>(m_eqs, idx, &equation::m_lhs));
        m_trail.push(vector_field_trail<equation, expr_ref_vector>(m_eqs, idx, &equation::m_rhs));
        eq.m_lhs = std::move(L);
        eq.m_rhs = std::move(R);
        if (eq_changed || !new_eqs.empty())
            update_proof(idx, symbol("seq-eq-reduce"));

        // Only word equalities belong in the word-equation queue.
        // Use parent_dep because add_equation may invalidate `eq`.
        for (auto const& [l, r] : new_eqs) {
            expr_ref_vector lts(m), rts(m);
            bool word_eq = l->get_sort() == word_sort;
            bool element_eq = l->get_sort() == element_sort;
            eq_tree::dep_tracker eq_dep = parent_dep;
            if (word_eq || element_eq) {
                expr_ref left(l, m), right(r, m);
                if (element_eq) {
                    left = u.str.mk_unit(l);
                    right = u.str.mk_unit(r);
                }
                expr_ref_vector input(m);
                u.str.get_concat_units(left, input);
                eliminate(input, lts, &eq_dep);
                input.reset();
                u.str.get_concat_units(right, input);
                eliminate(input, rts, &eq_dep);
            }
            expr* lch = l, *rch = r;
            if (element_eq) {
                VERIFY(lts.size() == 1 && u.str.is_unit(lts.get(0), lch));
                VERIFY(rts.size() == 1 && u.str.is_unit(rts.get(0), rch));
            }
            if (!word_eq ||
                (lts.size() == 1 && rts.size() == 1 && u.str.is_unit(lts.get(0), lch) && u.str.is_unit(rts.get(0), rch))) {
                if (m.are_distinct(lch, rch)) {
                    conflict = true;
                    conflict_dep = eq_dep;
                    return false;
                }
                if (lch != rch) {
                    expr_ref eq_expr(m.mk_eq(lch, rch), m);
                    if (auto false_dep = ac.literal_if_false(eq_expr)) {
                        conflict = true;
                        conflict_dep = m_dm.mk_join(eq_dep, false_dep);
                        return false;
                    }
                    get_ambient(n).add_assumption(eq_expr, eq_dep, parent_proof, symbol("seq-eq-unit"));
                    if (element_eq) {
                        // Substitute whole unit tokens so other word equations
                        // and membership facets see the element equality.
                        expr_ref from(lts.get(0), m);
                        expr_ref to(rts.get(0), m);
                        if (m.is_value(lch) && !m.is_value(rch))
                            std::swap(from, to);
                        expr_ref_vector repl(m);
                        repl.push_back(to);
                        broadcast_subst(n, from, repl, eq_dep, parent_proof, symbol("seq-eq-unit"));
                    }
                }
            }
            if (word_eq)
                add_equation(lts, rts, eq_dep, parent_proof, symbol("seq-eq-factor"));
        }

        // If one side is empty, the other side must reduce to epsilon.
        // Leading variables become forced substitutions; a leading unit
        // is a conflict. Use broadcast_subst so sibling facets stay in sync.
        equation& cur = m_eqs[idx];
        if (cur.m_lhs.empty() != cur.m_rhs.empty()) {
            expr_ref_vector& side = cur.m_lhs.empty() ? cur.m_rhs : cur.m_lhs;
            eq_tree::dep_tracker eq_dep = cur.m_dep;
            while (!side.empty()) {
                expr* tok = side.get(0);
                if (u.str.is_unit(tok)) {
                    conflict = true;
                    conflict_dep = eq_dep;
                    return false;
                }
                expr_ref_vector empty_repl(m);
                broadcast_subst(n, tok, empty_repl, eq_dep, cur.m_proof, symbol("seq-eq-empty"));
            }
        }

        if (cur.m_lhs.empty() && cur.m_rhs.empty()) {
            remove_equation_trailed(idx);
        }

        // If x = t and x does not occur in t, substitute x := t.
        for (int side = 0; side < 2; ++side) {
            expr_ref_vector const& vs = side == 0 ? cur.m_lhs : cur.m_rhs;
            expr_ref_vector def(side == 0 ? cur.m_rhs : cur.m_lhs);
            if (vs.size() != 1 || !ac.is_var(vs.get(0)))
                continue;
            expr_ref x(vs.get(0), m);
            if (any_of(def, [&](expr* t) { return occurs(x, t); }))
                continue;
            broadcast_subst(n, x, def, cur.m_dep, cur.m_proof, symbol("seq-eq-solve"));
            changed = true;
            break;
        }
        return true;
    }

    bool eq_facet::simplify(eq_tree::node& n, ambient_context_i<eq_tree::dep_tracker>& ac, bool& conflict, eq_tree::dep_tracker& conflict_dep) {
        conflict = false;
        conflict_dep = nullptr;
        bool changed = false;
        // Append-only: m_eqs never shrinks, so a plain forward scan
        // suffices (new equations appended by simplify_equation are
        // reached in due course without adjusting i).
        for (unsigned i = 0; i < m_eqs.size(); ++i) {
            if (!m_eqs[i].active())
                continue;
            if (!simplify_equation(n, ac, i, conflict, conflict_dep, changed)) {
                SASSERT(conflict);
                return true;
            }
        }
        return changed;
    }

    bool eq_propagation::propagate_extract_bounds(eq_tree::node &n) {
        auto ac = get_ambient(n);
        if (!ac.context().has_solver_facet(n))
            return false;
        auto &f = ac.eq_facet_ref();
        arith_util &a = ac.solver_facet_ref().get_arith_util();
        obj_hashtable<expr> visited;
        unsigned budget = 16;
        auto bound = [&](expr *e, bool upper, rational &value, eq_tree::dep_tracker &dep) {
            dep = nullptr;
            return a.is_numeral(e, value) || (upper ? ac.upper_bound(e, value, dep) : ac.lower_bound(e, value, dep));
        };
        for (auto const &eq : f.equations()) {
            if (!eq.active())
                continue;
            expr_ref_vector tokens(eq.m_lhs);
            tokens.append(eq.m_rhs);
            auto equation_dep = eq.m_dep;
            proof_ref equation_proof(eq.m_proof);
            for (expr *token : tokens) {
                expr *source = nullptr, *offset = nullptr, *length = nullptr;
                if (!u.str.is_extract(token, source, offset, length) || visited.contains(token))
                    continue;
                visited.insert(token);
                if (budget-- == 0)
                    return false;
                expr *haystack = nullptr, *needle = nullptr, *search_offset = nullptr;
                // Direct index-result lengths are left to the index solver: eager
                // substitution here can repeatedly restart its search refinements.
                if (u.str.is_index(length, haystack, needle, search_offset))
                    continue;
                rational hi_length, hi_offset, lo_offset, hi_source, lo_length;
                eq_tree::dep_tracker length_dep = nullptr, offset_dep = nullptr;
                eq_tree::dep_tracker lo_offset_dep = nullptr, source_dep = nullptr;
                bool empty = bound(length, true, hi_length, length_dep) && hi_length <= 0;
                auto guard_dep = empty ? length_dep : nullptr;
                bool has_hi_offset = false;
                if (!empty) {
                    has_hi_offset = bound(offset, true, hi_offset, offset_dep);
                    empty = has_hi_offset && hi_offset < 0;
                    if (empty)
                        guard_dep = offset_dep;
                }
                bool whole = false;
                if (!empty && bound(offset, false, lo_offset, lo_offset_dep)) {
                    expr_ref source_length(u.str.mk_length(source), m);
                    if (bound(source_length, true, hi_source, source_dep)) {
                        empty = lo_offset >= hi_source;
                        if (empty)
                            guard_dep = f.dm().mk_join(lo_offset_dep, source_dep);
                        else if (lo_offset == 0 && has_hi_offset && hi_offset == 0 &&
                                 bound(length, false, lo_length, length_dep) && lo_length >= hi_source) {
                            whole = true;
                            guard_dep = f.dm().mk_join(f.dm().mk_join(lo_offset_dep, offset_dep),
                                                       f.dm().mk_join(length_dep, source_dep));
                        }
                    }
                    if (!empty && !whole && lo_offset == 0 && has_hi_offset && hi_offset == 0) {
                        // Arithmetic may register the bound in either difference orientation.
                        expr_ref difference(a.mk_sub(length, source_length), m);
                        th_rewriter rw(m);
                        rw(difference);
                        bool covered = bound(difference, false, lo_length, length_dep) && lo_length >= 0;
                        if (!covered) {
                            difference = a.mk_sub(source_length, length);
                            rw(difference);
                            covered = bound(difference, true, hi_length, length_dep) && hi_length <= 0;
                        }
                        if (covered) {
                            whole = true;
                            guard_dep = f.dm().mk_join(f.dm().mk_join(lo_offset_dep, offset_dep), length_dep);
                        }
                    }
                }
                if (!empty && !whole)
                    continue;
                expr_ref_vector replacement(m);
                if (whole)
                    u.str.get_concat_units(source, replacement);
                auto dep = f.dm().mk_join(equation_dep, guard_dep);
                broadcast_subst(n, token, replacement, dep, equation_proof,
                                symbol(empty ? "seq-extract-bounds-empty" : "seq-extract-bounds-whole"));
                ++m_stats.m_num_guarded_extracts;
                return true;
            }
        }
        return false;
    }

    stx::simplify_result eq_propagation::propagate(eq_tree::node& n) {
        auto ac = get_ambient(n);
        auto& f = ac.eq_facet_ref();
        bool conflict = false;
        eq_tree::dep_tracker conflict_dep = nullptr;
        m_stats.m_num_propagate++;
        bool changed = propagate_extract_bounds(n);
        changed = f.simplify(n, ac.context(), conflict, conflict_dep) || changed;
        if (!conflict && ac.context().has_solver_facet(n)) {
            auto& sf = ac.solver_facet_ref();
            // Keep positional bounds on the leading equation.
            for (auto const& eq : f.equations()) {
                if (!eq.active())
                    continue;
                if (eq.m_lhs.size() < 3 || eq.m_rhs.size() < 3)
                    break;
                expr* x = eq.m_lhs[0], *p = eq.m_rhs[0];
                expr* a = nullptr, *b = nullptr;
                if (!ac.is_var(x) || !ac.is_var(p) || !u.is_seq(x->get_sort()) ||
                    !u.str.is_unit(eq.m_lhs[1], a) || !u.str.is_unit(eq.m_rhs[1], b) ||
                    !m.are_distinct(a, b))
                    break;
                // Different unit delimiters cannot occupy the same position.
                expr_ref lx(u.str.mk_length(x), m), lp(u.str.mk_length(p), m);
                expr_ref different(m.mk_not(m.mk_eq(lx, lp)), m);
                if (sf.add_constraint(different, eq.m_dep, eq.m_proof, symbol("seq-eq-position"))) {
                    changed = true;
                    ++m_stats.m_num_positional_bounds;
                }
                break;
            }
        }
        if (changed)
            m_stats.m_num_progress++;
        if (conflict) {
            n.set_conflict(stx::br_plugin_base, conflict_dep);
            return stx::simplify_result::conflict;
        }
        if (!changed)
            return stx::simplify_result::noop;
        return f.is_satisfied() ? stx::simplify_result::satisfied : stx::simplify_result::proceed;
    }

    // Broadcast a substitution to every subst_sink_i facet in the node so
    // token-based facets stay synchronized.
    void broadcast_subst(eq_tree::node& target, expr* var, expr_ref_vector const& repl, eq_tree::dep_tracker subst_dep,
                         proof* premise, symbol const& rule) {
        auto ac = get_ambient(target);
        auto& sf = ac.solver_facet_ref();
        ast_manager& mgr = sf.get_arith_util().get_manager();
        proof_manager* dm = sf.get_proof_manager();
        proof_ref substitution(mgr);
        if (dm && dm->proofs_enabled()) {
            seq_util u(mgr);
            expr_ref fact = substitution_fact(u, var, repl);
            substitution = premise ? dm->mk_proof(rule, fact, {premise}) : dm->mk_proof(rule, fact);
        }
        proof* no_substitution = nullptr;
        flet<proof*> scoped_substitution(dm ? dm->substitution_proof_ref() : no_substitution, substitution.get());
        for (unsigned id = 0; id < target.num_facets(); ++id) {
            if (!target.has_facet(id))
                continue;
            if (auto* sink = dynamic_cast<subst_sink_i*>(&target.facet(id)))
                sink->apply_subst(var, repl, subst_dep);
        }
        // Also assert the matching length equation for sequence-sorted
        // variables. Character-sorted substitutions have no len().
        if (var->get_sort()->get_family_id() != mgr.mk_family_id("seq"))
            return;
        expr_ref_vector lhs(mgr);
        lhs.push_back(var);
        sf.add_length_constraint(lhs, repl, subst_dep, substitution);
    }

    bool word_eq_split::iterator::next(eq_tree::edge& out) {
        if (m_pos >= m_pending.size())
            return false;
        auto& a = m_pending[m_pos++];
        broadcast_subst(m_n, a.m_var.get(), a.m_repl, a.m_dep, nullptr, symbol(a.m_name));
        if (a.m_guard.get()) {
            auto ac = get_ambient(m_n);
            ac.solver_facet_ref().add_constraint(a.m_guard.get(), a.m_dep, nullptr, symbol(a.m_name));
        }
        out = eq_tree::edge(a.m_name, a.m_dep, a.m_progress, 0);
        return true;
    }

    scoped_ptr<eq_tree::split_iterator_i> word_eq_split::split(eq_tree::node& n, unsigned cost, eq_tree::edge& out, bool& has_more, bool& committed) {
        has_more = false;
        committed = false;
        auto ac = get_ambient(n);
        auto& f = ac.eq_facet_ref();
        auto& sf = ac.solver_facet_ref();
        for (auto const& eq : f.equations()) {
            if (!eq.active() || eq.m_lhs.size() < 2 || eq.m_rhs.size() < 2)
                continue;
            // Preserve the established search order for interpreted selectors.
            auto normalized = [&](expr* t) {
                return is_uninterp_const(t) || u.str.is_unit(t) || u.is_skolem(t) || u.str.is_power(t);
            };
            if (!all_of(eq.m_lhs, normalized) || !all_of(eq.m_rhs, normalized))
                break;
            for (unsigned dir = 0; dir < 2; ++dir) {
                expr* lhs = dir == 0 ? eq.m_lhs[0] : eq.m_lhs.back();
                expr* rhs = dir == 0 ? eq.m_rhs[0] : eq.m_rhs.back();
                bool lu = u.str.is_unit(lhs), ru = u.str.is_unit(rhs);
                if (lu == ru)
                    continue;
                expr* var = lu ? rhs : lhs;
                expr* value = lu ? lhs : rhs;
                if (!is_uninterp_const(var) || occurs(var, value))
                    continue;
                arith_util& a = sf.get_arith_util();
                expr_ref llen(lu ? a.mk_int(1) : u.str.mk_length(lhs), m);
                expr_ref rlen(ru ? a.mk_int(1) : u.str.mk_length(rhs), m);
                rational lval, rval;
                // Model agreement selects a query, not a justification.
                if (!sf.value(llen, lval) || !sf.value(rlen, rval) ||
                    lval != rval || lval.is_zero())
                    continue;
                expr_ref same_length(m.mk_eq(llen, rlen), m);
                eq_tree::dep_tracker length_dep = nullptr;
                ++m_stats.m_num_length_checks;
                if (sf.implies(same_length, &length_dep) != l_true)
                    continue;
                auto dep = f.dm().mk_join(eq.m_dep, length_dep);
                expr_ref_vector repl(m);
                repl.push_back(value);
                broadcast_subst(n, var, repl, dep);
                out = eq_tree::edge(dir == 0 ? "length-prefix" : "length-suffix", dep, true, 0);
                has_more = committed = true;
                ++m_stats.m_num_length_alignments;
                return nullptr;
            }
            break;
        }
        unsigned preferred = f.equations().size(), width = UINT_MAX;
        for (unsigned i = 0; i < f.equations().size(); ++i) {
            auto const& eq = f.equations()[i];
            if (!eq.active() || eq.m_lhs.empty() || eq.m_rhs.empty())
                continue;
            auto finite_width = [&](expr_ref_vector const& side) {
                return side.size() < width &&
                    all_of(side, [&](expr* token) { return u.str.is_unit(token); });
            };
            if (finite_width(eq.m_lhs)) {
                preferred = i;
                width = eq.m_lhs.size();
            }
            if (finite_width(eq.m_rhs)) {
                preferred = i;
                width = eq.m_rhs.size();
            }
            if (width == 1)
                break;
        }
        for (unsigned k = 0; k < f.equations().size(); ++k) {
            unsigned i = preferred == f.equations().size() ? k :
                k == 0 ? preferred : k <= preferred ? k - 1 : k;
            auto const& eq = f.equations()[i];
            if (!eq.active())
                continue;
            if (eq.m_lhs.empty() || eq.m_rhs.empty())
                continue; // fully resolved by propagation; shouldn't occur
            // Try both directions: a substitution may leave an equation
            // stuck only at the tail even if the head already simplifies.
            for (int dir = 0; dir < 2; ++dir) {
                bool fwd = dir == 0;
                expr* lh = fwd ? eq.m_lhs[0] : eq.m_lhs.back();
                expr* rh = fwd ? eq.m_rhs[0] : eq.m_rhs.back();
                bool lu = u.str.is_unit(lh);
                bool ru = u.str.is_unit(rh);
                bool lp = u.str.is_power(lh);
                bool rp = u.str.is_power(rh);
                if (lh == rh)
                    continue;
                if (lp || rp)
                    // Power tokens are handled by power_facet, not by
                    // Nielsen-style substitutions here.
                    continue;
                // A Nielsen-substitutable token is any non-unit, non-power token.
                bool lv = !lu && !lp;
                bool rv = !ru && !rp;
                // For two unit tokens, a distinct pair is a clash; an
                // incomparable symbolic pair is resolved by forcing the
                // tokens to coincide.
                if (lu && ru) {
                    expr* lch = nullptr, *rch = nullptr;
                    VERIFY(u.str.is_unit(lh, lch));
                    VERIFY(u.str.is_unit(rh, rch));
                    if (m.are_distinct(lch, rch))
                        continue;
                    if (lch == rch)
                        continue;
                    eq_tree::dep_tracker eq_dep = eq.m_dep;
                    proof_ref eq_proof(eq.m_proof, m);
                    // If the implied character equality is already false
                    // in the ambient context, report a conflict instead
                    // of substituting.
                    expr_ref eq_expr(m.mk_eq(lch, rch), m);
                    if (auto false_dep = ac.literal_if_false(eq_expr)) {
                        n.set_conflict(stx::br_plugin_base, f.dm().mk_join(eq_dep, false_dep));
                        return nullptr;
                    }
                    has_more = true;
                    // Prefer eliminating the non-constant side; otherwise
                    // eliminate the rhs token.
                    bool elim_lh = !u.is_const_char(lch) && u.is_const_char(rch);
                    expr* var_tok = elim_lh ? lh : rh;
                    expr* val_tok = elim_lh ? rh : lh;
                    expr_ref_vector repl(m);
                    repl.push_back(val_tok);
                    broadcast_subst(n, var_tok, repl, eq_dep, eq_proof, symbol("seq-eq-char"));
                    // Record the implied character equality alongside the
                    // substitution.
                    ac.solver_facet_ref().add_constraint(eq_expr, eq_dep, eq_proof, symbol("seq-eq-char"));
                    ac.assumption_facet_ref().add_assumption(eq_expr, ac.context(), eq_proof, symbol("seq-eq-char"));
                    out = eq_tree::edge("char-eq", eq_dep, true, 0);
                    committed = true;
                    m_stats.m_num_splits++;
                    return nullptr;
                }

                // Each alternative below resolves this single equation, so
                // all branches inherit eq_dep directly.
                eq_tree::dep_tracker eq_dep = eq.m_dep;

                if ((lv || !lu) && (rv || !ru)) {
                    // Two variables use the standard five Nielsen cases:
                    // either side is empty, the variables are equal, or
                    // one properly extends the other. The non-empty cases
                    // are guarded by len(v) > 0 to keep branches disjoint.
                    expr* v1 = lh;
                    expr* v2 = rh;
                    sort* s = v1->get_sort();
                    expr* v1p = ac.mk_fresh_var(fwd ? "word-eq-forward-lhs" : "word-eq-backward-lhs", s, { v1, v2 });
                    expr* v2p = ac.mk_fresh_var(fwd ? "word-eq-forward-rhs" : "word-eq-backward-rhs", s, { v1, v2 });

                    // The equal/extension branches require the eliminated
                    // variable to be non-empty.
                    expr* v1_pos = nullptr, *v2_pos = nullptr;
                    {
                        arith_util& a = ac.solver_facet_ref().get_arith_util();
                        // Character-sorted variables have no len() and are
                        // already non-empty.
                        if (u.is_seq(v1->get_sort()))
                            v1_pos = a.mk_gt(u.str.mk_length(v1), a.mk_int(0));
                        if (u.is_seq(v2->get_sort()))
                            v2_pos = a.mk_gt(u.str.mk_length(v2), a.mk_int(0));
                    }

                    // Pack the five standard alternatives so they can be
                    // reordered by length-bound feasibility before any of
                    // them is materialized. Index: 0 = v1:=eps, 1 =
                    // v2:=eps, 2 = v1:=v2, 3 = v1-extension, 4 =
                    // v2-extension.
                    struct branch { char const* name; expr* var; expr_ref_vector repl; expr* guard; bool progress; };
                    vector<branch> br;
                    {
                        expr_ref_vector e1(m);
                        br.push_back(branch{ "v1:=eps", v1, e1, nullptr, true });
                    }
                    {
                        expr_ref_vector e2(m);
                        br.push_back(branch{ "v2:=eps", v2, e2, nullptr, true });
                    }
                    {
                        expr_ref_vector repl(m);
                        repl.push_back(v2);
                        br.push_back(branch{ "v1:=v2", v1, repl, v1_pos, true });
                    }
                    {
                        expr_ref_vector repl(m);
                        if (fwd) { repl.push_back(v2); repl.push_back(v1p); }
                        else     { repl.push_back(v1p); repl.push_back(v2); }
                        br.push_back(branch{ fwd ? "v1:=v2.v1'" : "v1:=v1'.v2", v1, repl, v1_pos, false });
                    }
                    {
                        expr_ref_vector repl(m);
                        if (fwd) { repl.push_back(v1); repl.push_back(v2p); }
                        else     { repl.push_back(v2p); repl.push_back(v1); }
                        br.push_back(branch{ fwd ? "v2:=v1.v2'" : "v2:=v2'.v1", v2, repl, v2_pos, false });
                    }

                    // Try the branch that is most consistent with the
                    // ambient context's current length bounds on v1/v2
                    // first; this only reorders exploration (all five
                    // alternatives are still produced), so it cannot
                    // affect soundness or completeness. When bounds don't
                    // discriminate, the order is unchanged from before:
                    // v1:=eps, v2:=eps, v1:=v2, v1-ext, v2-ext.
                    unsigned order[5] = { 0, 1, 2, 3, 4 };
                    {
                        auto len_lo_hi = [&](expr* v, rational& lo, bool& has_hi, rational& hi) {
                            lo = rational::zero();
                            has_hi = false;
                            if (!u.is_seq(v->get_sort())) {
                                // Character-sorted variables have length
                                // exactly 1, never empty.
                                lo = rational::one();
                                has_hi = true;
                                hi = rational::one();
                                return;
                            }
                            eq_tree::dep_tracker dep = nullptr;
                            ac.lower_bound(u.str.mk_length(v), lo, dep);
                            has_hi = ac.upper_bound(u.str.mk_length(v), hi, dep);
                        };
                        rational lo1, hi1, lo2, hi2;
                        bool has_hi1, has_hi2;
                        len_lo_hi(v1, lo1, has_hi1, hi1);
                        len_lo_hi(v2, lo2, has_hi2, hi2);
                        bool v1_eps_ok = lo1.is_zero();
                        bool v2_eps_ok = lo2.is_zero();
                        unsigned pick = 2; // default: try equality first
                        if (has_hi2 && lo1 > hi2)
                            pick = 3; // v1 provably longer than any value v2 can take
                        else if (has_hi1 && lo2 > hi1)
                            pick = 4; // v2 provably longer than any value v1 can take
                        unsigned pos = 0;
                        if (v1_eps_ok)
                            order[pos++] = 0;
                        if (v2_eps_ok)
                            order[pos++] = 1;
                        order[pos++] = pick;
                        for (unsigned k = 2; k <= 4; ++k)
                            if (k != pick)
                                order[pos++] = k;
                        if (!v1_eps_ok)
                            order[pos++] = 0;
                        if (!v2_eps_ok)
                            order[pos++] = 1;
                        SASSERT(pos == 5);
                    }

                    // The arithmetic model guides exploration, never justifies a substitution.
                    // Keep every Nielsen alternative available if the preferred case fails.
                    if (is_uninterp_const(v1) && is_uninterp_const(v2)) {
                        expr_ref len1(u.str.mk_length(v1), m), len2(u.str.mk_length(v2), m);
                        rational k1, k2;
                        if (sf.value(len1, k1) && sf.value(len2, k2) && k1.is_unsigned() && k2.is_unsigned()) {
                            unsigned pick = k1.is_zero() ? 0 : k2.is_zero() ? 1 : k1 == k2 ? 2 : k1 > k2 ? 3 : 4;
                            unsigned pos = 0;
                            while (order[pos] != pick)
                                ++pos;
                            for (; pos > 0; --pos)
                                order[pos] = order[pos - 1];
                            order[0] = pick;
                        }
                    }

                    iterator* it = alloc(iterator, n, m, u);
                    for (unsigned i = 1; i < 5; ++i) {
                        branch& b = br[order[i]];
                        it->push_back(b.name, b.var, b.repl, eq_dep, b.guard, b.progress);
                    }

                    // Materialize the chosen first branch now, in the
                    // scope the driver already pushed for this call.
                    branch& first = br[order[0]];
                    broadcast_subst(n, first.var, first.repl, eq_dep, nullptr, symbol(first.name));
                    if (first.guard) {
                        auto gc = get_ambient(n);
                        gc.solver_facet_ref().add_constraint(first.guard, eq_dep, nullptr, symbol(first.name));
                    }
                    out = eq_tree::edge(first.name, eq_dep, first.progress, 0);
                    committed = true;
                    m_stats.m_num_splits++;
                    return it;
                }

                // One side is a variable, the other a run of unit tokens.
                // Split against the whole block instead of one character
                // per search level.
                bool var_on_lhs = lv || !lu;
                expr* var = var_on_lhs ? lh : rh;
                expr_ref_vector const& var_side = var_on_lhs ? eq.m_lhs : eq.m_rhs;
                expr_ref_vector const& unit_side = var_on_lhs ? eq.m_rhs : eq.m_lhs;
                unsigned cap = ac.fparams().m_seq_block_compression;
                if (cap == 0) cap = UINT_MAX;
                expr_ref_vector block(m); // leading units of unit_side in direction fwd
                for (unsigned i = 0; i < unit_side.size() && block.size() < cap; ++i) {
                    expr* t = fwd ? unit_side[i] : unit_side[unit_side.size() - 1 - i];
                    if (!u.str.is_unit(t))
                        break;
                    block.push_back(t);
                }
                // Build the first k block tokens in natural order, with an optional tail.
                auto prefix_repl = [&](unsigned k, expr* tail) {
                    expr_ref_vector repl(m);
                    if (!fwd && tail) repl.push_back(tail);
                    for (unsigned j = 0; j < k; ++j) repl.push_back(block.get(fwd ? j : k - 1 - j));
                    if (fwd && tail) repl.push_back(tail);
                    return repl;
                };
                expr_ref block_expr(u.str.mk_concat(block, var->get_sort()), m);
                expr* var2 = ac.mk_fresh_var(fwd ? "word-eq-block-forward" : "word-eq-block-backward",
                                           var->get_sort(), { var, block_expr });
                expr* next_tok = var_side.size() > 1 ? (fwd ? var_side[1] : var_side[var_side.size() - 2]) : nullptr;

                iterator* it = alloc(iterator, n, m, u);
                for (unsigned k = 1; next_tok && k < block.size(); ++k) {
                    expr* a = nullptr, *b = nullptr;
                    if (u.str.is_unit(next_tok, a) && u.str.is_unit(block.get(k), b) && m.are_distinct(a, b))
                        continue; // the token after v cannot match the block where v would end
                    it->push_back("v:=block-prefix", var, prefix_repl(k, nullptr), eq_dep);
                }
                it->push_back(fwd ? "v:=c.v'" : "v:=v'.c", var, prefix_repl(block.size(), var2), eq_dep, nullptr, false);

                // Materialize the first branch now in the caller's scope.
                expr_ref_vector empty(m);
                broadcast_subst(n, var, empty, eq_dep, nullptr, symbol("v:=eps"));
                out = eq_tree::edge("v:=eps", eq_dep, true, 0);
                committed = true;
                m_stats.m_num_splits++;
                return it;
            }
        }
        return nullptr;
    }

    // -- eq_approx_split --

    static bool eq_approx_is_ground(seq_util& u, expr_ref const& regex) {
        if (!u.re.is_ground(regex))
            return false;
        // re.of.pred is marked interpreted even when its predicate has
        // symbolic parameters, which the guard evaluator cannot decide.
        for (expr* e : subterms::ground(regex))
            if (u.re.is_of_pred(e))
                return false;
        return true;
    }

    scoped_ptr<eq_tree::split_iterator_i> eq_approx_split::split(eq_tree::node& n, unsigned cost, eq_tree::edge& out, bool& has_more, bool& committed) {
        has_more = false;
        committed = false;
        auto ac = get_ambient(n);
        // Optional refutation pass.
        if (!ac.fparams().m_seq_eq_approx)
            return nullptr;
        auto& f = ac.eq_facet_ref();
        auto& mf = ac.mem_facet_ref();
        m_approx.reset_views();
        obj_map<expr, eq_tree::dep_tracker> deps;
        for (auto const& sm : mf.memberships()) {
            // Reach views depend on their producer's transition mode. Omitting
            // them only weakens this whole-language abstraction.
            if (!sm.active() || !sm.is_plain() || !eq_approx_is_ground(u, sm.m_view.m_state))
                continue;
            sort* seq_sort = nullptr;
            VERIFY(u.is_re(sm.m_view.m_state->get_sort(), seq_sort));
            expr_ref term(u.str.mk_concat(sm.m_str, seq_sort), m);
            m_approx.add_view(term, sm.m_view);
            eq_tree::dep_tracker prior = nullptr;
            deps.find(term, prior);
            deps.insert(term, mf.dm().mk_join(prior, sm.m_dep));
        }

        for (auto const& eq : f.equations()) {
            if (!eq.active() || (eq.m_lhs.empty() && eq.m_rhs.empty()))
                continue;
            sort* seq_sort = (eq.m_lhs.empty() ? eq.m_rhs[0] : eq.m_lhs[0])->get_sort();
            expr_ref lhs(u.str.mk_concat(eq.m_lhs, seq_sort), m);
            expr_ref rhs(u.str.mk_concat(eq.m_rhs, seq_sort), m);
            m_stats.m_num_checks++;
            lbool r = m_approx.check(lhs, rhs);
            if (r == l_false) {
                // An empty segment-language intersection refutes the equation.
                m_stats.m_num_refuted++;
                eq_tree::dep_tracker dep = eq.m_dep;
                for (expr* term : m_approx.used()) {
                    eq_tree::dep_tracker d = nullptr;
                    if (deps.find(term, d))
                        dep = mf.dm().mk_join(dep, d);
                }
                n.set_conflict(stx::br_plugin_base, dep);
                return nullptr;
            }
        }
        // No refutation.
        return nullptr;
    }

    // -- eq_split (mid-equation split with padding variable) --

    // Walk both sides, tracking the net variable-token balance and
    // constant-length difference. A valid split is interior on both
    // sides, has zero token balance, and minimizes |const_diff|.
    bool eq_split::find_eq_split_point(seq_util& u, expr_ref_vector const& lhs, expr_ref_vector const& rhs,
                                        unsigned& out_lhs_idx, unsigned& out_rhs_idx, int& out_padding) {
        unsigned lhs_len = lhs.size();
        unsigned rhs_len = rhs.size();
        if (lhs_len <= 1 || rhs_len <= 1)
            return false;

        u_map<int> balance;
        unsigned nz = 0;
        int const_diff = 0;
        unsigned li = 0, ri = 0;
        unsigned lvars = 0, rvars = 0;
        bool seen_variable = false;
        bool has_best = false;
        unsigned best_lhs = 0, best_rhs = 0;
        int best_padding = 0;

        auto bump = [&](expr* tok, int d) {
            int b = 0;
            balance.find(tok->get_id(), b);
            if (b == 0) ++nz;
            b += d;
            if (b == 0) --nz;
            balance.insert(tok->get_id(), b);
        };

        while (true) {
            bool interior = li > 0 && li < lhs_len && ri > 0 && ri < rhs_len;
            if (seen_variable && nz == 0 && interior &&
                (!has_best || std::abs(const_diff) < std::abs(best_padding))) {
                has_best = true;
                best_padding = const_diff;
                best_lhs = li;
                best_rhs = ri;
            }
            bool l_done = li >= lhs_len;
            bool r_done = ri >= rhs_len;
            if (l_done && r_done)
                break;

            bool consume_lhs;
            if (l_done) consume_lhs = false;
            else if (r_done) consume_lhs = true;
            else if (lvars != rvars) consume_lhs = lvars < rvars;
            else consume_lhs = const_diff <= 0;

            expr* tok = consume_lhs ? lhs.get(li++) : rhs.get(ri++);
            // get_concat_units produces unit constants; every other token
            // has variable length.
            if (u.str.is_unit(tok)) {
                const_diff += (consume_lhs ? 1 : -1);
            }
            else {
                bump(tok, consume_lhs ? 1 : -1);
                ++(consume_lhs ? lvars : rvars);
                seen_variable = true;
            }
        }

        if (!has_best)
            return false;
        out_lhs_idx = best_lhs;
        out_rhs_idx = best_rhs;
        out_padding = best_padding;
        return true;
    }

    scoped_ptr<eq_tree::split_iterator_i> eq_split::split(eq_tree::node& n, unsigned cost, eq_tree::edge& out, bool& has_more, bool& committed) {
        has_more = false;
        committed = false;
        auto ac = get_ambient(n);
        auto& f = ac.eq_facet_ref();
        auto& sf = ac.solver_facet_ref();

        for (unsigned idx = 0; idx < f.equations().size(); ++idx) {
            eq_facet::equation const& eq = f.equations()[idx];
            if (!eq.active())
                continue;
            if (eq.m_lhs.empty() || eq.m_rhs.empty())
                continue; // resolved by propagation; not eq_split's business
            unsigned split_lhs = 0, split_rhs = 0;
            int padding = 0;
            if (!find_eq_split_point(u, eq.m_lhs, eq.m_rhs, split_lhs, split_rhs, padding))
                continue;
            has_more = true;

            eq_tree::dep_tracker eq_dep = eq.m_dep;
            expr_ref_vector lhs_prefix(m), lhs_suffix(m), rhs_prefix(m), rhs_suffix(m);
            lhs_prefix.append(split_lhs, eq.m_lhs.data());
            lhs_suffix.append(eq.m_lhs.size() - split_lhs, eq.m_lhs.data() + split_lhs);
            rhs_prefix.append(split_rhs, eq.m_rhs.data());
            rhs_suffix.append(eq.m_rhs.size() - split_rhs, eq.m_rhs.data() + split_rhs);

            expr* pad = nullptr;
            if (padding != 0) {
                sort* s = eq.m_lhs[0]->get_sort();
                expr_ref lhs(u.str.mk_concat(eq.m_lhs, s), m);
                expr_ref rhs(u.str.mk_concat(eq.m_rhs, s), m);
                pad = ac.mk_fresh_var("eq-split", s, { lhs, rhs });
            }
            expr_ref_vector eq1_lhs(m), eq1_rhs(m), eq2_lhs(m), eq2_rhs(m);
            eq1_lhs.append(lhs_prefix);
            eq1_rhs.append(rhs_prefix);
            eq2_lhs.append(lhs_suffix);
            eq2_rhs.append(rhs_suffix);
            if (pad) {
                if (padding > 0) {
                    // LHS prefix is longer by |padding|.
                    eq1_rhs.push_back(pad);
                    expr_ref_vector new_eq2_lhs(m);
                    new_eq2_lhs.push_back(pad);
                    new_eq2_lhs.append(eq2_lhs);
                    eq2_lhs.reset();
                    eq2_lhs.append(new_eq2_lhs);
                }
                else {
                    // Mirror: RHS prefix is longer by |padding|.
                    eq1_lhs.push_back(pad);
                    expr_ref_vector new_eq2_rhs(m);
                    new_eq2_rhs.push_back(pad);
                    new_eq2_rhs.append(eq2_rhs);
                    eq2_rhs.reset();
                    eq2_rhs.append(new_eq2_rhs);
                }
            }

            f.remove_equation_trailed(idx);
            f.add_equation(eq1_lhs, eq1_rhs, eq_dep);
            f.add_equation(eq2_lhs, eq2_rhs, eq_dep);

            if (pad) {
                expr_ref len_pad(u.str.mk_length(pad), m);
                sf.add_constraint(m.mk_eq(len_pad, sf.get_arith_util().mk_int(std::abs(padding))), eq_dep);
            }
            sf.add_length_constraint(eq1_lhs, eq1_rhs, eq_dep);
            sf.add_length_constraint(eq2_lhs, eq2_rhs, eq_dep);

            out = eq_tree::edge("eq-split", eq_dep, true, 0);
            committed = true;
            m_stats.m_num_splits++;
            return nullptr;
        }
        return nullptr;
    }

    // -- deq_facet --

    void deq_facet::apply_subst(expr* var, expr_ref_vector const& repl, eq_tree::dep_tracker subst_dep) {
        proof_ref substitution(m_dm.substitution_proof(), m);
        if (m_dm.proofs_enabled() && !substitution) {
            expr_ref fact = substitution_fact(u, var, repl);
            substitution = m_dm.mk_proof(symbol("seq-substitute"), fact);
        }
        for (unsigned i = 0; i < m_diseqs.size(); ++i) {
            if (!m_diseqs[i].active())
                continue;
            bool touched_l = subst_in_trailed(m_trail, m_diseqs, i, &disequation::m_lhs, var, repl);
            bool touched_r = subst_in_trailed(m_trail, m_diseqs, i, &disequation::m_rhs, var, repl);
            if ((touched_l || touched_r) && subst_dep) {
                m_trail.push(vector_field_trail<disequation, eq_tree::dep_tracker>(m_diseqs, i, &disequation::m_dep));
                m_diseqs[i].m_dep = m_dm.mk_join(m_diseqs[i].m_dep, subst_dep);
            }
            if (touched_l || touched_r)
                update_proof(i, symbol("seq-deq-substitute"), substitution);
        }
    }

    stx::facet_i* deq_facet::clone(trail_stack& trail) const {
        deq_facet* f = alloc(deq_facet, trail, m, u, m_dm);
        f->m_diseqs.append(m_diseqs);
        return f;
    }

    uint64_t deq_facet::disequation::hash() const {
        return canonical_pair_hash(0x6465717u, m_lhs, m_rhs); // tag: "deq"
    }

    bool deq_facet::disequation::equals(stx::constraint_i const& other) const {
        auto const* o = dynamic_cast<disequation const*>(&other);
        return o && ((m_lhs == o->m_lhs && m_rhs == o->m_rhs) || (m_lhs == o->m_rhs && m_rhs == o->m_lhs));
    }

    void deq_facet::append_constraints(vector<stx::constraint_i const*>& out) const {
        for (auto const& dq : m_diseqs)
            if (dq.active())
                out.push_back(&dq);
    }

    std::ostream& deq_facet::display(std::ostream& out) const {
        unsigned num_active = 0;
        for (auto const& dq : m_diseqs)
            if (dq.active())
                ++num_active;
        out << "deq_facet: " << num_active << " disequation(s) (" << m_diseqs.size() << " total incl. inactive)\n";
        for (auto const& dq : m_diseqs) {
            if (!dq.active())
                continue;
            out << "  ";
            for (expr* t : dq.m_lhs) out << mk_pp(t, m) << " ";
            out << "!= ";
            for (expr* t : dq.m_rhs) out << mk_pp(t, m) << " ";
            out << "\n";
        }
        return out;
    }

    bool deq_facet::simplify(bool& conflict, eq_tree::dep_tracker& conflict_dep) {
        conflict = false;
        conflict_dep = nullptr;
        bool changed = false;
        // Append-only: m_diseqs never shrinks, so a plain forward scan
        // suffices.
        for (unsigned i = 0; i < m_diseqs.size(); ++i) {
            if (!m_diseqs[i].active())
                continue;
            disequation& dq = m_diseqs[i];
            expr_ref_vector& L = dq.m_lhs;
            expr_ref_vector& R = dq.m_rhs;

            // If the equation is inconsistent, its negation is valid and
            // the disequation is discharged.
            {
                expr_ref_vector eq_lhs(L), eq_rhs(R);
                expr_ref_pair_vector new_eqs(m);
                bool eq_changed = false;
                if (!m_rw.reduce_eq(eq_lhs, eq_rhs, new_eqs, eq_changed)) {
                    remove_disequation_trailed(i);
                    changed = true;
                    continue;
                }
            }

            // Cancel common prefixes and suffixes.
            unsigned li = 0, ri = 0;
            while (li < L.size() && ri < R.size() && L.get(li) == R.get(ri)) {
                ++li; ++ri;
            }
            unsigned le = L.size(), re = R.size();
            while (li < le && ri < re && L.get(le - 1) == R.get(re - 1)) {
                --le; --re;
            }
            if (li > 0 || ri > 0 || le < L.size() || re < R.size()) {
                expr_ref_vector newL(m), newR(m);
                newL.append(le - li, L.data() + li);
                newR.append(re - ri, R.data() + ri);
                m_trail.push(vector_field_trail<disequation, expr_ref_vector>(m_diseqs, i, &disequation::m_lhs));
                m_trail.push(vector_field_trail<disequation, expr_ref_vector>(m_diseqs, i, &disequation::m_rhs));
                L = std::move(newL);
                R = std::move(newR);
                update_proof(i, symbol("seq-deq-cancel"));
                changed = true;
            }

            if (L.empty() && R.empty()) {
                if (m_dm.proofs_enabled()) {
                    expr_ref fact(m.mk_false(), m);
                    m_dm.mk_proof(symbol("seq-deq-identical"), fact, {dq.m_proof});
                }
                // both sides forced identical: the disequation cannot hold.
                conflict = true;
                conflict_dep = dq.m_dep;
                return true;
            }

            if (!L.empty() && !R.empty()) {
                expr* lh = L.get(0);
                expr* rh = R.get(0);
                if (u.str.is_unit(lh) && u.str.is_unit(rh) && m.are_distinct(lh, rh)) {
                    // distinct leading constants: the two sides can never
                    // be made equal by any future substitution - the
                    // disequation is proved and discharged.
                    remove_disequation_trailed(i);
                    changed = true;
                    continue;
                }
            }

            // Empty-side cases are reduced to arithmetic by deq_propagation.
            // Otherwise the leading tokens are a variable vs. constant
            // or two variables.
            // deq_facet never invents its own substitution (see module
            // comment) - it waits for eq_facet's split to narrow things
            // further and re-broadcast via apply_subst.
        }
        return changed;
    }

    // Sum the lengths of all tokens on one side.
    static expr_ref mk_side_len(seq_util& u, arith_util& a, ast_manager& m, expr_ref_vector const& toks) {
        expr_ref sum(a.mk_int(0), m);
        for (expr* tok : toks)
            sum = expr_ref(a.mk_add(sum, u.str.is_unit(tok) ? (expr*)a.mk_int(1) : (expr*)u.str.mk_length(tok)), m);
        return sum;
    }

    bool deq_facet::merge_adjacent(std::function<expr*(expr*, expr*)> const& merge) {
        bool changed = false;
        for (unsigned i = 0; i < m_diseqs.size(); ++i) {
            if (!m_diseqs[i].active())
                continue;
            for (expr_ref_vector disequation::* side : {&disequation::m_lhs, &disequation::m_rhs}) {
                expr_ref_vector out(m);
                bool side_changed = false;
                for (expr* t : m_diseqs[i].*side) {
                    expr* r = out.empty() ? nullptr : merge(out.back(), t);
                    if (r) {
                        out.set(out.size() - 1, r);
                        side_changed = true;
                    }
                    else
                        out.push_back(t);
                }
                if (side_changed) {
                    m_trail.push(vector_field_trail<disequation, expr_ref_vector>(m_diseqs, i, side));
                    m_diseqs[i].*side = std::move(out);
                    update_proof(i, symbol("seq-deq-merge-powers"));
                    changed = true;
                }
            }
        }
        return changed;
    }

    stx::simplify_result deq_propagation::propagate(eq_tree::node& n) {
        auto ac = get_ambient(n);
        auto& f = ac.deq_facet_ref();
        bool conflict = false;
        eq_tree::dep_tracker conflict_dep = nullptr;
        m_stats.m_num_propagate++;
        // Merge adjacent same-base powers: `w^a w^b = w^(a+b)`.
        bool merged = ac.context().has_power_facet() && f.merge_adjacent([&](expr* t1, expr* t2) -> expr* {
            auto& pf = ac.power_facet_ref();
            unsigned i, j;
            if (!pf.find_power(t1, i) || !pf.find_power(t2, j))
                return nullptr;
            if (pf.powers()[i].m_s.get() != pf.powers()[j].m_s.get())
                return nullptr;
            arith_util a(m);
            auto clamp = [&](expr* e) { return m.mk_ite(a.mk_ge(e, a.mk_int(0)), e, a.mk_int(0)); };
            expr_ref base(pf.powers()[i].m_s, m);
            expr_ref e1(clamp(pf.powers()[i].m_n), m), e2(clamp(pf.powers()[j].m_n), m);
            if (e1->get_id() > e2->get_id())
                std::swap(e1, e2); // canonical order: `w^a w^b` and `w^b w^a` merge alike
            expr_ref exp(a.mk_add(e1, e2), m);
            th_rewriter rw(m);
            rw(exp);
            expr_ref tok(u.str.mk_power(base, exp), m);
            pf.add_power(tok, base, exp); // keeps tok alive
            return tok.get();
        });
        bool changed = f.simplify(conflict, conflict_dep) || merged;
        if (conflict) {
            n.set_conflict(stx::br_plugin_base, conflict_dep);
            return stx::simplify_result::conflict;
        }
        for (unsigned i = 0; i < f.disequations().size(); ++i) {
            auto const& dq = f.disequations()[i];
            if (!dq.active() || (!dq.m_lhs.empty() && !dq.m_rhs.empty()))
                continue;
            auto& sf = ac.solver_facet_ref();
            auto& a = sf.get_arith_util();
            expr_ref len = mk_side_len(u, a, m, dq.m_lhs.empty() ? dq.m_rhs : dq.m_lhs);
            expr_ref zero(a.mk_int(0), m);
            sf.add_constraint(a.mk_gt(len, zero), dq.m_dep, dq.m_proof, symbol("seq-deq-nonempty"));
            f.remove_disequation_trailed(i);
            changed = true;
        }
        if (!changed)
            return stx::simplify_result::noop;
        return f.is_satisfied() ? stx::simplify_result::satisfied : stx::simplify_result::proceed;
    }

    // -- deq_split --

    // Split the first unresolved disequation into two length-order cases
    // and one equal-length decomposition. Branch resumption backtracks to
    // the same node state, so idx remains valid across iterator steps.
    scoped_ptr<eq_tree::split_iterator_i> deq_split::split(eq_tree::node& n, unsigned cost, eq_tree::edge& out, bool& has_more, bool& committed) {
        has_more = false;
        committed = false;
        auto ac = get_ambient(n);
        auto& f = ac.deq_facet_ref();

        for (unsigned idx = 0; idx < f.disequations().size(); ++idx) {
            deq_facet::disequation const& dq = f.disequations()[idx];
            if (!dq.active())
                continue;
            if (dq.m_lhs.empty() || dq.m_rhs.empty())
                continue; // resolved by propagation; shouldn't occur
            has_more = true;

            eq_tree::dep_tracker dq_dep = dq.m_dep;
            expr_ref_vector lhs(dq.m_lhs), rhs(dq.m_rhs);
            expr* a = nullptr, *b = nullptr;
            if (lhs.size() == 1 && rhs.size() == 1 && u.str.is_unit(lhs.get(0), a) && u.str.is_unit(rhs.get(0), b)) {
                proof_ref dq_proof(dq.m_proof, m);
                f.remove_disequation_trailed(idx);
                expr_ref fact(m.mk_not(m.mk_eq(a, b)), m);
                ac.add_assumption(fact, dq_dep, dq_proof, symbol("seq-deq-char"));
                out = eq_tree::edge("diseq char", dq_dep, true, 0);
                committed = true;
                return nullptr;
            }
            auto& sf = ac.solver_facet_ref();
            expr_ref len_lhs = mk_side_len(u, sf.get_arith_util(), m, lhs);
            expr_ref len_rhs = mk_side_len(u, sf.get_arith_util(), m, rhs);

            iterator* it = alloc(iterator, n, idx, lhs, rhs, dq_dep, 2, m, u);

            // A strict length mismatch already proves the disequation.
            f.remove_disequation_trailed(idx);
            sf.add_constraint(sf.get_arith_util().mk_lt(len_lhs, len_rhs), dq_dep, nullptr, symbol("seq-deq-length-less"));
            out = eq_tree::edge("diseq len<", dq_dep, true, 0);
            committed = true;
            m_stats.m_num_splits++;
            return it;
        }
        return nullptr;
    }

    bool deq_split::iterator::next(eq_tree::edge& out) {
        if (m_next_case > 3)
            return false;
        unsigned this_case = m_next_case++;
        auto ac = get_ambient(m_n);
        auto& sf = ac.solver_facet_ref();
        expr_ref len_lhs = mk_side_len(u, sf.get_arith_util(), m, m_lhs);
        expr_ref len_rhs = mk_side_len(u, sf.get_arith_util(), m, m_rhs);
        auto& f = ac.deq_facet_ref();

        if (this_case == 2) {
            // Symmetric length-mismatch branch.
            f.remove_disequation_trailed(m_diseq_idx);
            sf.add_constraint(sf.get_arith_util().mk_lt(len_rhs, len_lhs), m_dep, nullptr, symbol("seq-deq-length-greater"));
            out = eq_tree::edge("diseq len>", m_dep, true, 0);
            return true;
        }

        // Equal-length case: factor out a common prefix and reduce the
        // disequation to a single differing character.
        auto& ef = ac.eq_facet_ref();
        sort* seq_sort = m_lhs[0]->get_sort();
        sort* char_sort = nullptr;
        VERIFY(u.is_seq(seq_sort, char_sort));
        expr_ref lhs(u.str.mk_concat(m_lhs, seq_sort), m);
        expr_ref rhs(u.str.mk_concat(m_rhs, seq_sort), m);
        expr* w = ac.mk_fresh_var("diseq.w", seq_sort, { lhs, rhs });
        expr* a_ch = ac.mk_fresh_var("diseq.a", char_sort, { lhs, rhs });
        expr* b_ch = ac.mk_fresh_var("diseq.b", char_sort, { lhs, rhs });
        expr_ref a_unit(u.str.mk_unit(a_ch), m);
        expr_ref b_unit(u.str.mk_unit(b_ch), m);
        expr* up = ac.mk_fresh_var("diseq.u'", seq_sort, { lhs, rhs });
        expr* vp = ac.mk_fresh_var("diseq.v'", seq_sort, { lhs, rhs });

        expr_ref_vector u_rhs(m); u_rhs.push_back(w); u_rhs.push_back(a_unit); u_rhs.push_back(up);
        expr_ref_vector v_rhs(m); v_rhs.push_back(w); v_rhs.push_back(b_unit); v_rhs.push_back(vp);
        ef.add_equation(m_lhs, u_rhs, m_dep);
        ef.add_equation(m_rhs, v_rhs, m_dep);

        expr_ref len_up(u.str.mk_length(up), m);
        expr_ref len_vp(u.str.mk_length(vp), m);
        sf.add_constraint(m.mk_eq(len_up, len_vp), m_dep, nullptr, symbol("seq-deq-length-equal"));

        f.remove_disequation_trailed(m_diseq_idx);
        expr_ref_vector a_vec(m); a_vec.push_back(a_unit);
        expr_ref_vector b_vec(m); b_vec.push_back(b_unit);
        f.add_disequation(a_vec, b_vec, m_dep);

        out = eq_tree::edge("diseq split", m_dep, true, 0);
        return true;
    }

    // -- model_completion_split --

    bool model_completion_split::split_regex_difference(eq_tree::node& n, eq_tree::edge& out) {
        auto ac = get_ambient(n);
        auto& mf = ac.mem_facet_ref();
        for (auto const& dq : ac.deq_facet_ref().disequations()) {
            if (!dq.active())
                continue;
            for (unsigned side = 0; side < 2; ++side) {
                expr* var = side ? dq.m_rhs.get(0) : dq.m_lhs.get(0);
                expr* other = side ? dq.m_lhs.get(0) : dq.m_rhs.get(0);
                view_vector views;
                for (auto const& sm : mf.memberships())
                    if (sm.active() && sm.m_str.get(0) == var)
                        views.push_back(sm.m_view);
                if (views.empty())
                    continue;
                for (auto const& sm : mf.memberships()) {
                    expr* body = nullptr, *literal = nullptr;
                    zstring text;
                    if (!sm.active() || sm.m_str.get(0) != other ||
                        !u.re.is_star(sm.m_view.m_state, body) ||
                        !u.re.is_to_re(body, literal) || !u.str.is_string(literal, text) ||
                        text.empty() || text.length() > 256 ||
                        any_of(views, [&](view const& v) { return v == sm.m_view; }))
                        continue;
                    // A word outside one required peer language cannot equal
                    // the peer. This is still only a reversible branch choice.
                    expr_ref complement(u.re.mk_complement(sm.m_view.m_state), m);
                    view_vector trial(views);
                    trial.push_back(view::membership(complement, m));
                    expr_ref full_char(u.re.mk_full_char(u.re.mk_re(var->get_sort())), m);
                    mf.reset_vw_budget();
                    for (unsigned bound = 1; bound <= 256; bound *= 2) {
                        expr_ref bounded(u.re.mk_loop_proper(full_char, 0, bound), m);
                        trial.push_back(view::membership(bounded, m));
                        expr_ref word(m), reduced(m);
                        lbool result = mf.vw().product_nonempty(var, trial, &word);
                        trial.pop_back();
                        if (result == l_undef)
                            break;
                        if (result != l_true)
                            continue;
                        th_rewriter rw(m);
                        rw(word, reduced);
                        zstring value;
                        if (!u.str.is_string(reduced, value))
                            break;
                        expr_ref assumption(m.mk_eq(var, reduced), m);
                        auto dep = ac.assumption_facet_ref().add_assumption(assumption, ac.context());
                        expr_ref_vector tokens(m);
                        u.str.get_concat_units(reduced, tokens);
                        broadcast_subst(n, var, tokens, dep);
                        out = eq_tree::edge("regex-difference-completion", dep, true, 0);
                        m_stats.m_num_difference_splits++;
                        return true;
                    }
                }
            }
        }
        return false;
    }

    bool model_completion_split::split_regex_pair(eq_tree::node& n, eq_tree::edge& out) {
        auto ac = get_ambient(n);
        auto& mf = ac.mem_facet_ref();
        constexpr unsigned max_pair_length = 256;
        for (auto const& dq : ac.deq_facet_ref().disequations()) {
            if (!dq.active())
                continue;
            expr* left = dq.m_lhs.get(0);
            expr* right = dq.m_rhs.get(0);
            view_vector lhs, rhs;
            for (auto const& sm : mf.memberships()) {
                if (!sm.active())
                    continue;
                if (sm.m_str.get(0) == left)
                    lhs.push_back(sm.m_view);
                if (sm.m_str.get(0) == right)
                    rhs.push_back(sm.m_view);
            }
            auto included = [](view_vector const& a, view_vector const& b) {
                for (view const& v : a)
                    if (!any_of(b, [&](view const& w) { return v == w; }))
                        return false;
                return true;
            };
            if (lhs.empty() || !included(lhs, rhs) || !included(rhs, lhs))
                continue;
            expr_ref length(u.str.mk_length(left), m);
            rational len;
            if (!ac.solver_facet_ref().value(length, len) || !len.is_unsigned() ||
                len.is_zero() || len > rational(max_pair_length / 2))
                continue;
            expr_ref full_char(u.re.mk_full_char(u.re.mk_re(left->get_sort())), m);
            th_rewriter rw(m);
            mf.reset_vw_budget();
            // The old length's guess has already failed. Find a longer
            // length admitting two words, then commit only one endpoint.
            for (unsigned k = 2 * len.get_unsigned(); k <= max_pair_length; k *= 2) {
                expr_ref exact(u.re.mk_loop_proper(full_char, k, k), m);
                view_vector first_views(lhs);
                first_views.push_back(view::membership(exact, m));
                expr_ref first(m), first_literal(m), second(m), second_literal(m);
                lbool result = mf.vw().product_nonempty(left, first_views, &first);
                if (result == l_undef)
                    break;
                if (result != l_true)
                    continue;
                rw(first, first_literal);
                zstring first_text, second_text;
                if (!u.str.is_string(first_literal, first_text))
                    break;
                expr_ref singleton(u.re.mk_to_re(first_literal), m);
                expr_ref exclusion(u.re.mk_complement(singleton), m);
                view_vector second_views(rhs);
                second_views.push_back(view::membership(exact, m));
                second_views.push_back(view::membership(exclusion, m));
                result = mf.vw().product_nonempty(right, second_views, &second);
                if (result == l_undef)
                    break;
                if (result != l_true)
                    continue;
                rw(second, second_literal);
                if (!u.str.is_string(second_literal, second_text) || first_text == second_text)
                    break;
                expr_ref assumption(m.mk_eq(left, first_literal), m);
                auto dep = ac.assumption_facet_ref().add_assumption(assumption, ac.context());
                expr_ref_vector tokens(m);
                u.str.get_concat_units(first_literal, tokens);
                broadcast_subst(n, left, tokens, dep);
                out = eq_tree::edge("regex-pair-completion", dep, true, 0);
                m_stats.m_num_pair_splits++;
                return true;
            }
        }
        return false;
    }

    bool model_completion_split::iterator::next(eq_tree::edge& out) {
        if (!m_pending)
            return false;
        if (m_try_difference) {
            m_try_difference = false;
            if (m_owner.split_regex_difference(m_n, out))
                return true;
        }
        if (m_try_pair) {
            m_try_pair = false;
            if (m_owner.split_regex_pair(m_n, out))
                return true;
        }
        m_pending = false;
        get_ambient(m_n).assumption_facet_ref().block_model_completion();
        out = eq_tree::edge("model-completion-fallback", nullptr, true, 0);
        return true;
    }

    scoped_ptr<eq_tree::split_iterator_i> model_completion_split::split(
        eq_tree::node& n, unsigned, eq_tree::edge& out, bool& has_more, bool& committed) {
        has_more = false;
        committed = false;
        auto ac = get_ambient(n);
        auto& asf = ac.assumption_facet_ref();
        if (asf.model_completion_blocked())
            return nullptr;

        if (m_regex_diseq_only) {
            auto& mf = ac.mem_facet_ref();
            // Keep delayed conversion coherence on its original schedule.
            if (!ac.eq_facet_ref().is_satisfied() || !ac.ncontains_facet_ref().is_satisfied() ||
                !mf.is_structurally_satisfied() || mf.memberships().empty() || !ac.stoi_facet_ref().terms().empty())
                return nullptr;
            unsigned num_deqs = 0;
            for (auto const& dq : ac.deq_facet_ref().disequations()) {
                if (!dq.active())
                    continue;
                if (++num_deqs > 1 || dq.m_lhs.size() != 1 || dq.m_rhs.size() != 1 ||
                    !is_uninterp_const(dq.m_lhs.get(0)) || !is_uninterp_const(dq.m_rhs.get(0)))
                    return nullptr;
            }
            if (num_deqs != 1)
                return nullptr;
            for (auto const& sm : mf.memberships())
                if (sm.active() && (!sm.is_plain() || !mf.is_single_var_plain(sm)))
                    return nullptr;
        }

        ptr_vector<expr> vars;
        auto add_var = [&](expr* e) {
            expr* ch = nullptr;
            if (u.str.is_unit(e, ch)) {
                if (!m.is_value(e) && !vars.contains(e))
                    vars.push_back(e);
                return;
            }
            if (ac.is_var(e) && u.is_seq(e) && !m.is_value(e) && !vars.contains(e))
                vars.push_back(e);
        };
        for (auto const& eq : ac.eq_facet_ref().equations()) {
            if (!eq.active())
                continue;
            for (expr* t : eq.m_lhs) add_var(t);
            for (expr* t : eq.m_rhs) add_var(t);
        }
        for (auto const& dq : ac.deq_facet_ref().disequations()) {
            if (!dq.active())
                continue;
            for (expr* t : dq.m_lhs) add_var(t);
            for (expr* t : dq.m_rhs) add_var(t);
        }
        for (auto const& nc : ac.ncontains_facet_ref().ncontains()) {
            if (!nc.active())
                continue;
            for (expr* t : nc.m_haystack) add_var(t);
            for (expr* t : nc.m_needle) add_var(t);
        }
        auto& sf = ac.solver_facet_ref();
        if (!m_regex_diseq_only)
            for (auto const& [term, depth] : ac.stoi_facet_ref().terms()) {
                expr* arg = nullptr;
                rational value;
                if (u.str.is_stoi(term, arg) && is_uninterp_const(arg) &&
                    ac.current_value(term, value) && value.is_unsigned()) {
                    add_var(arg);
                    for (auto const& sm : ac.mem_facet_ref().memberships()) {
                        if (!sm.active())
                            continue;
                        for (expr* t : sm.m_str)
                            if (occurs(arg, t))
                                add_var(t);
                    }
                }
            }

        struct candidate {
            expr_ref var;
            expr_ref value;
            expr_ref_vector tokens;
            candidate(ast_manager& m, expr* v, expr* val, expr_ref_vector const& ts) :
                var(v, m), value(val, m), tokens(ts) {}
        };
        vector<candidate> candidates;
        constexpr unsigned max_completion_length = 256;
        th_rewriter rw(m);
        auto add_model_candidate = [&](expr* var, expr* preferred) {
            expr_ref value(m);
            if (preferred && preferred->get_sort() == var->get_sort() && m.is_value(preferred))
                value = preferred;
            else {
                rational len;
                expr_ref len_var(u.str.mk_length(var), m);
                rw(len_var);
                if (!sf.value(len_var, len)) {
                    value = u.str.mk_empty(var->get_sort());
                    expr_ref_vector tokens(m);
                    u.str.get_concat_units(value, tokens);
                    candidates.push_back(candidate(m, var, value, tokens));
                    return true;
                }
                if (!len.is_unsigned() || len > rational(max_completion_length))
                    return false;
                unsigned n = len.get_unsigned();
                if (!u.is_string(var->get_sort())) {
                    expr_ref_vector tokens(m);
                    for (unsigned i = 0; i < n; ++i) {
                        expr_ref nth(u.str.mk_nth_i(var, sf.get_arith_util().mk_int(i)), m);
                        expr_ref element(m);
                        if (!sf.value(nth, element) || !m.is_value(element))
                            return false;
                        tokens.push_back(u.str.mk_unit(element));
                    }
                    value = u.str.mk_concat(tokens, var->get_sort());
                    candidates.push_back(candidate(m, var, value, tokens));
                    return true;
                }
                svector<unsigned> chars;
                svector<bool> fixed;
                chars.resize(n, 0);
                fixed.resize(n, false);
                for (auto const& assumption : asf.assumptions()) {
                    expr* a = assumption.first;
                    expr* lhs = nullptr, *rhs = nullptr;
                    if (!m.is_eq(a, lhs, rhs))
                        continue;
                    expr* s = nullptr;
                    unsigned idx = 0, ch = 0;
                    if (u.str.is_nth_i(lhs, s, idx) && s == var && idx < n && u.is_const_char(rhs, ch)) {
                        chars[idx] = ch;
                        fixed[idx] = true;
                    }
                    else if (u.str.is_nth_i(rhs, s, idx) && s == var && idx < n && u.is_const_char(lhs, ch)) {
                        chars[idx] = ch;
                        fixed[idx] = true;
                    }
                }
                bool concrete = true;
                for (unsigned i = 0; i < n; ++i) {
                    if (fixed[i])
                        continue;
                    expr_ref nth(u.str.mk_nth_i(var, sf.get_arith_util().mk_int(i)), m);
                    expr_ref ch_value(m);
                    unsigned ch = 0;
                    if (!sf.value(nth, ch_value) || !u.is_const_char(ch_value, ch)) {
                        concrete = false;
                        break;
                    }
                    chars[i] = ch;
                }
                if (!concrete && !m_regex_diseq_only && is_uninterp_const(var)) {
                    // A decimal witness supplies missing characters without
                    // changing the conversion value or its model length.
                    for (auto const& [term, depth] : ac.stoi_facet_ref().terms()) {
                        expr* arg = nullptr;
                        rational number;
                        if (!u.str.is_stoi(term, arg) || arg != var ||
                            !ac.current_value(term, number) || !number.is_unsigned())
                            continue;
                        std::string digits = number.to_string();
                        if (digits.size() > n)
                            continue;
                        unsigned num_digits = static_cast<unsigned>(digits.size());
                        svector<unsigned> word;
                        word.resize(n, '0');
                        for (unsigned j = 0; j < num_digits; ++j)
                            word[n - num_digits + j] = digits[j];
                        bool compatible = true;
                        for (unsigned j = 0; j < n; ++j)
                            compatible &= !fixed[j] || chars[j] == word[j];
                        if (!compatible)
                            continue;
                        chars = word;
                        concrete = true;
                        break;
                    }
                }
                if (!concrete)
                    return false;
                value = u.str.mk_string(zstring(chars.size(), chars.data()));
            }
            expr_ref_vector tokens(m);
            u.str.get_concat_units(value, tokens);
            candidates.push_back(candidate(m, var, value, tokens));
            return true;
        };

        // First value user-level string constants directly from the local
        // model. Dependent terms such as tail(s,k) are rewritten from these
        // values in the second pass, rather than independently guessed.
        expr_substitution subst(m);
        for (expr* var : vars) {
            if (!is_uninterp_const(var) || !add_model_candidate(var, nullptr))
                continue;
            subst.insert(var, candidates.back().value);
        }

        scoped_ptr<expr_replacer> replacer = mk_default_expr_replacer(m, false);
        replacer->set_substitution(&subst);
        for (expr* var : vars) {
            if (is_uninterp_const(var))
                continue;
            expr* ch = nullptr;
            if (u.str.is_unit(var, ch)) {
                expr_ref ch_value(m);
                unsigned code = 0;
                bool found = false;
                for (auto const& assumption : asf.assumptions()) {
                    expr* a = assumption.first;
                    expr* lhs = nullptr, *rhs = nullptr;
                    if (!m.is_eq(a, lhs, rhs))
                        continue;
                    if (lhs == ch && u.is_const_char(rhs, code)) {
                        ch_value = rhs;
                        found = true;
                        break;
                    }
                    if (rhs == ch && u.is_const_char(lhs, code)) {
                        ch_value = lhs;
                        found = true;
                        break;
                    }
                }
                if (!found)
                    found = sf.value(ch, ch_value) && u.is_const_char(ch_value, code);
                if (found) {
                    expr_ref value(u.str.mk_string(zstring(1, &code)), m);
                    add_model_candidate(var, value);
                    continue;
                }
            }
            expr_ref replaced(m), reduced(m);
            (*replacer)(var, replaced);
            rw(replaced, reduced);
            add_model_candidate(var, reduced);
        }
        if (m_regex_diseq_only) {
            if (!candidates.empty())
                return nullptr;
            auto& mf = ac.mem_facet_ref();
            for (expr* var : vars) {
                if (!is_uninterp_const(var))
                    continue;
                view_vector views;
                for (auto const& sm : mf.memberships())
                    if (sm.active() && sm.m_str.get(0) == var)
                        views.push_back(sm.m_view);
                if (views.empty())
                    continue;
                expr_ref length(u.str.mk_length(var), m);
                rational len;
                if (!sf.value(length, len) || !len.is_unsigned() ||
                    len > rational(max_completion_length))
                    continue;
                expr_ref full_char(u.re.mk_full_char(u.re.mk_re(var->get_sort())), m);
                unsigned k = len.get_unsigned();
                expr_ref exact_length(u.re.mk_loop_proper(full_char, k, k), m);
                views.push_back(view::membership(exact_length, m));
                expr_ref word(m), reduced(m);
                mf.reset_vw_budget();
                if (mf.vw().product_nonempty(var, views, &word) == l_true) {
                    rw(word, reduced);
                    add_model_candidate(var, reduced);
                }
                // Independent words may coincide. Fix just one endpoint,
                // retaining the existing completion iterator's fallback.
                break;
            }
        }
        if (candidates.empty()) {
            if (m_regex_diseq_only)
                return nullptr;
            if (!ac.eq_facet_ref().is_satisfied() || ac.ncontains_facet_ref().is_satisfied())
                return nullptr;
            // Deferred exclusions must also resume when the local model
            // cannot supply a concrete completion candidate.
            asf.block_model_completion();
            out = eq_tree::edge("model-completion-fallback", nullptr, true, 0);
            has_more = true;
            committed = true;
            return nullptr;
        }

        // A model candidate is attempted at most once per path. If it does
        // not close the leaf, the explicit fallback preserves unknown
        // instead of repeatedly proposing equivalent assumptions.
        expr_ref_vector assumptions(m);
        // Conversion candidates must retain their outer SAT reconciliation.
        if (ac.stoi_facet_ref().terms().empty()) {
            for (auto const& c : candidates)
                assumptions.push_back(m.mk_eq(c.var, c.value));
            if (any_of(assumptions, [&](expr* a) { return ac.literal_if_false(a) != nullptr; })) {
                asf.block_model_completion();
                out = eq_tree::edge("model-completion-fallback", nullptr, true, 0);
                has_more = true;
                committed = true;
                return nullptr;
            }
        }
        asf.block_model_completion();
        eq_tree::dep_tracker joined = nullptr;
        for (auto const& c : candidates) {
            expr_ref assumption(m.mk_eq(c.var, c.value), m);
            eq_tree::dep_tracker dep = asf.add_assumption(assumption, ac.context());
            joined = ac.eq_facet_ref().dm().mk_join(joined, dep);
            broadcast_subst(n, c.var, c.tokens, dep);
        }

        out = eq_tree::edge(name(), joined, true, 0);
        has_more = true;
        committed = true;
        m_stats.m_num_splits++;
        return alloc(iterator, n, *this);
    }

} // namespace seq
