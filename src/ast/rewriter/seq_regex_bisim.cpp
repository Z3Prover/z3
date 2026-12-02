/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    seq_regex_bisim.cpp

Abstract:

    See seq_regex_bisim.h.

Author:

    Margus Veanes   (veanes)
    Nikolaj Bjorner (nbjorner)
    
--*/

#include "ast/rewriter/seq_regex_bisim.h"
#include "ast/rewriter/seq_range_collapse.h"
#include "ast/rewriter/seq_rewriter.h"
#include "ast/ast_pp.h"
#include "ast/ast_util.h"
#include "ast/for_each_expr.h"

namespace seq {

    regex_bisim::regex_bisim(seq_rewriter& rw):
        m(rw.m()),
        m_rw(rw),
        m_util(rw.u()),
        m_pinned(m),
        m_worklist(m),
        m_guard_cache(m) {
    }

    void regex_bisim::reset() {
        m_uf.reset();
        m_node_of.reset();
        m_pinned.reset();
        m_worklist.reset();
        m_certain.reset();
        m_num_certain = 0;
        m_uncertain = false;
        m_guard_cache.maybe_reset(1u << 16);
        m_steps = 0;
    }

    /*
       Map an expression to a union-find node, allocating a fresh node on
       first encounter.
    */
    unsigned regex_bisim::node_of(expr* r) {
        unsigned id = 0;
        if (m_node_of.find(r, id))
            return id;
        id = m_uf.mk_var();
        m_node_of.insert(r, id);
        m_pinned.push_back(r);
        return id;
    }

    /*
       Compute a definite nullability answer for r.
       If the seq_rewriter is unable to produce a literal true/false (for
       example because r contains an uninterpreted symbol), return l_undef.
    */
    lbool regex_bisim::nullability(expr* r) {
        expr_ref n = m_rw.is_nullable(r);
        if (m.is_true(n))
            return l_true;
        if (m.is_false(n))
            return l_false;
        return l_undef;
    }

    /*
       Test whether a regex expression is a kind that the bisimulation
       procedure can reason about. Its info must report min_length info
       (which implies that it parses cleanly as a regex constructor).
       Non-ground terms are allowed only for re.of_pred lambdas recognized
       as concrete character ranges by the predicate algebra.
       Free constants are allowed: path conditions mentioning them are
       handled by the guard evaluation in are_equivalent_core.
    */
    bool regex_bisim::is_supported(expr* r) {
        if (!m_util.is_re(r))
            return false;
        if (!m_util.re.get_info(r).is_known())
            return false;
        if (is_ground(r))
            return true;
        expr_mark visited;
        ptr_vector<expr> todo;
        todo.push_back(r);
        while (!todo.empty()) {
            expr* e = todo.back();
            todo.pop_back();
            if (is_ground(e) || visited.is_marked(e))
                continue;
            visited.mark(e);
            if (!is_app(e))
                return false;
            if (m_util.re.is_of_pred(e)) {
                range_predicate ranges(m_util.max_char());
                if (regex_to_range_predicate(m_util, e, ranges))
                    continue;
            }
            todo.append(to_app(e)->get_num_args(), to_app(e)->get_args());
        }
        return true;
    }

    /*
       Fast inequivalence check based on the get_info().classical flag.

       Invariant: if r is well-formed and get_info(r).classical is true,
       then L(r) is non-empty under every interpretation of the free
       constants of r. The flag is set for regexes built only from
       str.to_re, re.all, re.allchar, re.range with concrete bounds
       lo <= hi, union, concat, star, plus, opt, loop and ite; it excludes
       complement, intersection, diff, xor, re.of_pred, and the empty
       regex.

       A bare regex leaf l (i.e. not a XOR pair) represents the implicit
       pair (empty XOR l). If l is classical, L(l) is non-empty so the
       pair is non-empty: the original two regexes have a distinguishing
       prefix and are inequivalent.

       For an XOR leaf xor(a, b): if both a and b are classical and have
       different min_length, then the shortest word of one is not in the
       other, so the pair is non-empty and we can short-circuit. (The
       case a == b syntactically is already handled by mk_re_xor0.)
       min_length is the exact length of a shortest word only when the
       regex is also interpreted. For a parametric regex it is merely a
       lower bound: (str.to_re (str.++ x "b")) has min_length 1 but
       denotes {"ab"} when x = "a", so it must not be told apart from
       (str.to_re "ab") by min_length.

       Returns true if the leaf proves inequivalence; false if no
       conclusion can be drawn.
    */
    bool regex_bisim::classical_distinguishing(expr* l) {
        expr* a = nullptr, * b = nullptr;
        if (m_util.re.is_xor(l, a, b)) {
            auto ia = m_util.re.get_info(a);
            auto ib = m_util.re.get_info(b);
            if (ia.is_known() && ib.is_known() &&
                ia.classical && ib.classical &&
                ia.interpreted && ib.interpreted &&
                ia.min_length != ib.min_length)
                return true;
            return false;
        }
        if (m_util.re.is_empty(l))
            return false;
        auto info = m_util.re.get_info(l);
        return info.is_known() && info.classical;
    }

    /*
       Merge the two sides of the XOR pair, returning true if a fresh
       merge happened (i.e. the pair must still be processed) and false
       if the two sides were already in the same union-find class.

       For non-XOR leaves we treat the leaf l as the pair (empty XOR l).
    */
    bool regex_bisim::merge_leaf(expr* leaf) {
        expr* a = nullptr, * b = nullptr;
        if (!m_util.re.is_xor(leaf, a, b)) {
            a = m_util.re.mk_empty(leaf->get_sort());
            b = leaf;
            m_pinned.push_back(a);
        }
        unsigned ia = node_of(a);
        unsigned ib = node_of(b);
        if (m_uf.find(ia) == m_uf.find(ib))
            return false;
        m_uf.merge(ia, ib);
        return true;
    }

    void regex_bisim::push_work(expr* r, bool certain) {
        m_worklist.push_back(r);
        m_certain.push_back(certain);
        if (certain)
            ++m_num_certain;
    }

    /*
       Decide equivalence by bisimulation on D(p XOR q).
    */
    lbool regex_bisim::are_equivalent(expr* p, expr* q) {
        return are_equivalent_core(p, q);
    }

    /*
       Soundness with free constants (see also the header).

       l_true: every leaf whose guard is not proved unsatisfiable is
       checked and merged, so the explored edges over-approximate the
       derivative transitions of every interpretation. The merged pairs
       then form a bisimulation up to equivalence for each of them.

       l_false: the distinguishing leaf is reached from p XOR q along a
       certain path, i.e. every guard on it is satisfiable under every
       interpretation (predicate_algebra::eval returned l_true). Hence for
       each interpretation there is a word u such that the leaf denotes
       the derivative of L(p) XOR L(q) by u, and the leaf is nullable or
       non-empty under every interpretation.

       A state is pushed only on its first merge, so a state first reached
       along an uncertain path is never re-explored as certain. This loses
       completeness, never soundness.
    */
    lbool regex_bisim::are_equivalent_core(expr* p, expr* q) {
        if (!is_supported(p) || !is_supported(q))
            return l_undef;
        if (p == q)
            return l_true;

        reset();

        sort* seq_sort = nullptr, * elem_sort = nullptr;
        VERIFY(m_util.is_re(p, seq_sort));
        VERIFY(m_util.is_seq(seq_sort, elem_sort));
        // Guards are Boolean formulas over the same (:var 0) that the
        // derivative engine uses as the element variable.
        expr_ref v0(m.mk_var(0, elem_sort), m);
        predicate_algebra algebra(m, m_util, elem_sort, v0, &m_guard_cache);

        // Build the initial pair r0 = p XOR q applying the structural
        // XOR rewrites (r XOR r = empty, AC normalisation, etc.).
        expr_ref r0 = m_rw.mk_re_xor_simplified(p, q);

        // If r0 simplified to empty, the two regexes are equivalent.
        if (m_util.re.is_empty(r0))
            return l_true;

        // r0 is reached along the empty path, which is certain.
        lbool n0 = nullability(r0);
        if (n0 == l_true)
            return l_false; // distinguishing empty word
        if (n0 == l_undef)
            return l_undef;

        // Classical-leaf shortcut applied to r0 (covers the case where
        // mk_re_xor_simplified collapsed p XOR q to a bare classical
        // residual, e.g. when one side reduced to empty).
        if (classical_distinguishing(r0))
            return l_false;

        if (!merge_leaf(r0))
            return l_true; // already merged: trivially equivalent
        push_work(r0, true);

        expr_ref_vector leaves(m);
        bool_vector leaf_certain;
        while (!m_worklist.empty()) {
            // Once l_true is ruled out, only a certain path can still
            // decide (l_false), and every successor of an uncertain state
            // is uncertain.
            if (m_uncertain && m_num_certain == 0)
                return l_undef;
            if (++m_steps > m_step_bound)
                return l_undef;

            expr_ref r(m_worklist.back(), m);
            bool r_certain = m_certain.back();
            m_worklist.pop_back();
            m_certain.pop_back();
            if (r_certain)
                --m_num_certain;
            else if (m_uncertain)
                continue;

            // Compute the symbolic derivative wrt the canonical variable
            // (:var 0) and enumerate its reachable leaves in fully
            // ITE-hoisted normal form. Every if-then-else over the input
            // character — even one that would otherwise be buried under a
            // concat or union — is hoisted to the top and infeasible
            // minterms are pruned, so each leaf has no free de Bruijn
            // variables and its nullability is decidable unless it mentions
            // free constants. Unions are kept intact as single leaves (a
            // union leaf denotes a single bisimulation state, never a split
            // into separate states). The derivative engine prunes only the
            // path conditions it can refute on its own; the guard of every
            // remaining leaf is evaluated below.
            expr_ref_pair_vector cofs(m);
            m_rw.brz_derivative_cofactors(r, cofs);

            // First pass: discard leaves whose guard is unsatisfiable and
            // check the others for a nullable leaf (distinguishing
            // empty-continuation word) or a classically non-empty leaf
            // (distinguishing non-empty continuation). Such a leaf decides
            // l_false only along a certain path.
            leaves.reset();
            leaf_certain.reset();
            for (auto const& [g, l] : cofs) {
                if (m_util.re.is_empty(l))
                    continue;
                // A true guard is satisfiable under every interpretation,
                // even where predicate_algebra cannot exhibit an element
                // (e.g. of an uninterpreted sort).
                lbool sat = m.is_true(g) ? l_true : algebra.eval(g);
                if (sat == l_false)
                    continue;
                bool certain = r_certain && sat == l_true;
                lbool nl = nullability(l);
                if (nl == l_undef)
                    return l_undef;
                if (nl == l_true || classical_distinguishing(l)) {
                    if (certain)
                        return l_false;
                    // The leaf distinguishes only under the
                    // interpretations that take this path. Its successors
                    // cannot decide anything: do not merge or explore it.
                    m_uncertain = true;
                    continue;
                }
                leaves.push_back(l);
                leaf_certain.push_back(certain);
            }

            // Second pass: merge each remaining leaf into the union-find;
            // new merges go onto the worklist.
            for (unsigned i = 0; i < leaves.size(); ++i) {
                expr* l = leaves.get(i);
                if (merge_leaf(l)) {
                    m_pinned.push_back(l);
                    push_work(l, leaf_certain[i]);
                }
            }
        }
        return m_uncertain ? l_undef : l_true;
    }
}
