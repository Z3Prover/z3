/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    seq_derive.cpp

Abstract:

    Symbolic derivative computation for regular expressions.
    Produces an ITE-tree (transition regex) representation following
    the approach of RE# (Varatalu, Veanes, Ernits - POPL 2025).

    The symbolic derivative δ(r) maps each character to the resulting
    derivative state via an ITE-tree. The free variable (:var 0) represents
    the input character.

Authors:

    Nikolaj Bjorner (nbjorner) 2026-06-03

--*/

#include "ast/rewriter/seq_derive.h"
#include "ast/rewriter/seq_rewriter.h"
#include "ast/rewriter/guard_set.h"
#include "ast/rewriter/array_rewriter.h"
#include "ast/rewriter/var_subst.h"
#include "ast/ast_pp.h"
#include "ast/array_decl_plugin.h"
#include "ast/rewriter/bool_rewriter.h"
#include "util/util.h"
#include "util/z3_exception.h"
#include <algorithm>

namespace seq {

    const char* transition_mode_name(const transition_mode mode) {
        switch (mode) {
        case transition_mode::brzozowski_tm: return "brzozowski";
        case transition_mode::light_antimirov_tm: return "light-antimirov";
        }
        return "unknown";
    }

    derive::derive(ast_manager& m, seq_rewriter& re) :
        m(m),
        m_util(m),
        m_autil(m),
        m_br(m),
        m_re(re),
        m_trail(m), 
        m_op_trail(m),
        m_brz_cofactor_cache(m),
        m_ant_cofactor_cache(m),
        m_ele(m),
        m_path_expr(m) {
        m_br.set_flat_and_or(false);
    }

    void derive::reset() {
        m_acache.reset();
        m_bcache.reset();
        m_atop_cache.reset();
        m_btop_cache.reset();
        reset_op_caches();
        m_trail.reset();
        m_ele = nullptr;
    }

    // Reset only operation caches (union/inter/xor/concat/complement)
    // while preserving derivative caches (m_cache, m_top_cache)
    // The op cache does index on m_ele so it has to be reset if m_ele changes.
    // Their entries are pinned only by m_op_trail, so the maps must be
    // cleared no later than the trail: an entry that outlives its pins holds
    // freed keys and results, and a key AST later re-created at the same
    // address would return a dangling result.
    void derive::reset_op_caches() {
        m_predicate_cache.reset();
        m_aunion_cache.reset();
        m_ainter_cache.reset();
        m_axor_cache.reset();
        m_aconcat_cache.reset();
        m_acomplement_cache.reset();
        m_bunion_cache.reset();
        m_binter_cache.reset();
        m_bxor_cache.reset();
        m_bconcat_cache.reset();
        m_bcomplement_cache.reset();
        m_op_trail.reset();
        m_ele = nullptr;
    }

    expr_ref derive::operator()(derivative_kind k, expr* ele, expr* r) {
        // Protect ele/r before any cache reset: they may be alive only via
        // the previous call's m_trail/m_ele entries, which reset() below
        // can drop. Without this, reset() could free ele/r out from under
        // this very call (use-after-free) before they get re-pinned.
        expr_ref ele_protect(ele, m), r_protect(r, m);
        m_derivative_kind = k;
        SASSERT(m_util.is_re(r));
        if (m_trail.size() > m_max_trail)
            reset();
        else if (m_op_trail.size() > m_max_op_trail || ele != m_ele)
            reset_op_caches();
        sort *seq_sort = nullptr, *ele_sort = nullptr;
        VERIFY(m_util.is_re(r, seq_sort));
        VERIFY(m_util.is_seq(seq_sort, ele_sort));
        // Check top-level cache (post-simplify result)
        expr* cached = nullptr;
        expr_ref result(m);
        if (top_cache().find(ele, r, cached)) {
            result = cached;
            return result;
        }        
        // Pin ele and r
        m_trail.push_back(ele);
        m_trail.push_back(r);

        // Always compute the SYMBOLIC derivative wrt the canonical
        // variable v (so the cached result is reusable for any
        // concrete ele via substitution below). Using the concrete
        // `ele` here would bake it into the cached ITE-tree and
        // poison future lookups for the same r with a different ele.
        m_ele = ele;
        m_depth = 0;
        // Initialize path state for inline pruning
        m_path.reset();
        m_intervals.reset();
        m_intervals.push_back({0u, u().max_char()});
        m_intervals_start = 0;
        m_path_expr = m.mk_true();
        result = derive_rec(r);
        top_cache().insert(ele, r, result);        

        // pin the final result
        m_trail.push_back(result);
        return result;
    }

    expr_ref derive::operator()(derivative_kind k, expr* r) {
        SASSERT(m_util.is_re(r));
        sort* seq_sort = nullptr, * ele_sort = nullptr;
        VERIFY(m_util.is_re(r, seq_sort));
        VERIFY(m_util.is_seq(seq_sort, ele_sort));
        expr_ref v(m.mk_var(0, ele_sort), m);
        return (*this)(k,v, r);
    }

    // -------------------------------------------------------
    // Core derivative computation
    // -------------------------------------------------------

    expr_ref derive::derive_rec(expr* r) {
        SASSERT(m_util.is_re(r));

        // Check cache (indexed by both m_ele and r)
        expr* cached = nullptr;
        if (cache().find(m_ele, r, cached))
            return expr_ref(cached, m);

        // Depth check
        if (m_depth >= m_max_depth) {
            // Return stuck derivative (the derivative operator applied symbolically)
            return mk_stuck_derivative(r);
        }

        flet<unsigned> _scoped_depth(m_depth, m_depth + 1);
        expr_ref result = derive_core(r);

        // Cache the result
        cache().insert(m_ele, r, result);
        m_trail.push_back(m_ele);
        m_trail.push_back(r);
        m_trail.push_back(result);
        return result;
    }

    // Forward declaration helper
    expr_ref derive::derive_core(expr* r) {
        sort* s = nullptr;
        VERIFY(m_util.is_re(r, s));

        auto nothing = [&]() { return expr_ref(re().mk_empty(r->get_sort()), m); };
        auto epsilon = [&]() { return m_re.mk_to_re(u().str.mk_empty(s)); };
        auto dotstar = [&]() { return expr_ref(re().mk_full_seq(r->get_sort()), m); };

        expr* r1 = nullptr;
        expr* r2 = nullptr;
        expr* cond = nullptr;
        unsigned lo = 0, hi = 0;

        // δ(∅) = ∅, δ(ε) = ∅
        if (re().is_empty(r) || re().is_epsilon(r))
            return nothing();

        // δ(Σ*) = Σ*, δ(.+) = Σ*
        if (re().is_full_seq(r) || re().is_dot_plus(r))
            return dotstar();

        // δ(.) = ε (full char accepts any single character)
        if (re().is_full_char(r))
            return epsilon();

        // δ(str.to_re(s)) - derivative of a literal string
        if (re().is_to_re(r, r1))
            return derive_to_re(r1, s);

        // δ(re.range(lo, hi)) - character range
        if (re().is_range(r, r1, r2))
            return derive_range(r1, r2, s);

        // δ(re.of_pred(p)) - predicate-based regex
        if (re().is_of_pred(r, r1))
            return derive_of_pred(r1, s);

        // δ(r1 · r2) = δ(r1) · r2 ∪ (if nullable(r1) then δ(r2) else ∅)
        if (re().is_concat(r, r1, r2)) {
            // Ensure right-associative form first.  A left-nested concat
            // (a·b)·r2 makes the head r1 a large sub-concat, so deriving it
            // recurses through the whole left spine and can exceed
            // m_max_depth, producing stuck symbolic re.derivative terms that
            // accumulate across states and blow up.  mk_concat right-
            // associates in a single linear pass (without touching the
            // derivative depth counter), keeping the head atomic.
            if (re().is_concat(r1)) {
                expr_ref rr = mk_concat(r1, r2);
                if (rr != r)
                    return derive_rec(rr);
            }
            expr_ref d1 = derive_rec(r1);
            expr_ref d1_r2 = mk_deriv_concat(d1, r2);
            expr_ref nullable_r1 = is_nullable(r1);
            if (m.is_true(nullable_r1))
                return mk_union(d1_r2, derive_rec(r2));
            if (m.is_false(nullable_r1))
                return d1_r2;
            // Conditional: nullable is a Boolean expression
            expr_ref d2 = derive_rec(r2);
            expr_ref guarded = mk_ite(nullable_r1, d2, nothing());
            return mk_union(d1_r2, guarded);
        }

        // δ(r1 ∪ r2) = δ(r1) ∪ δ(r2)
        if (re().is_union(r, r1, r2)) {
            expr_ref d1 = derive_rec(r1);
            expr_ref d2 = derive_rec(r2);
            return mk_union(d1, d2);
        }

        // δ(r1 x r2) = δ(r1) x δ(r2)
        if (re().is_xor(r, r1, r2)) {
            expr_ref d1 = derive_rec(r1);
            expr_ref d2 = derive_rec(r2);
            return mk_xor(d1, d2);
        }

        // δ(r1 ∩ r2) = δ(r1) ∩ δ(r2)
        if (re().is_intersection(r, r1, r2)) {
            expr_ref d1 = derive_rec(r1);
            expr_ref d2 = derive_rec(r2);
            return mk_inter(d1, d2);
        }

        // handle unary unsimplified cases of operators
        if (re().is_union(r, r1)) 
            return derive_rec(r1);

        if (re().is_intersection(r, r1))
            return derive_rec(r1);

        if (re().is_concat(r, r1))
            return derive_rec(r1);

        if (re().is_xor(r, r1))
            return derive_rec(r1);

        // δ(~r1) = ~δ(r1)
        if (re().is_complement(r, r1)) {
            expr_ref d1 = derive_rec(r1);
            return mk_complement(d1);
        }

        // δ(r1*) = δ(r1) · r1*
        if (re().is_star(r, r1)) {
            expr_ref d1 = derive_rec(r1);
            expr_ref star_r1 = m_re.mk_star(r1);
            return mk_deriv_concat(d1, star_r1);
        }

        // δ(r1+) = δ(r1) · r1*
        if (re().is_plus(r, r1)) {
            expr_ref d1 = derive_rec(r1);
            expr_ref star_r1 = m_re.mk_star(r1);
            return mk_deriv_concat(d1, star_r1);
        }

        // δ(r1?) = δ(r1)
        if (re().is_opt(r, r1))
            return derive_rec(r1);

        // δ(r1{lo,hi})
        if (re().is_loop(r, r1, lo, hi)) {
            if (hi == 0 || hi < lo)
                return nothing();
            expr_ref d1 = derive_rec(r1);
            expr_ref tail = m_re.mk_loop(r1, (lo == 0 ? 0 : lo - 1), hi - 1);
            return mk_deriv_concat(d1, tail);
        }

        // δ(r1{lo,}) - unbounded loop
        if (re().is_loop(r, r1, lo)) {
            expr_ref d1 = derive_rec(r1);
            expr_ref tail = m_re.mk_loop(r1, (lo == 0 ? 0 : lo - 1));
            return mk_deriv_concat(d1, tail);
        }

        // Legacy form where the loop bounds are arguments rather than
        // decl parameters: (re.loop r lo hi) and (re.loop r lo).  The parser
        // accepts these and seq_rewriter normalizes them, but unrewritten
        // terms reach here directly.  Rewrite to the parameterized form.
        if (re().is_loop(r)) {
            expr* lo_e = nullptr, * hi_e = nullptr;
            rational nlo, nhi;
            if (re().is_loop(r, r1, lo_e, hi_e) &&
                m_autil.is_numeral(lo_e, nlo) && nlo.is_unsigned() &&
                m_autil.is_numeral(hi_e, nhi) && nhi.is_unsigned())
                return derive_rec(m_re.mk_loop(r1, nlo.get_unsigned(), nhi.get_unsigned()));
            if (re().is_loop(r, r1, lo_e) &&
                m_autil.is_numeral(lo_e, nlo) && nlo.is_unsigned())
                return derive_rec(m_re.mk_loop(r1, nlo.get_unsigned()));
        }

        // δ(r1 \ r2) = δ(r1) ∩ ~δ(r2)
        if (re().is_diff(r, r1, r2)) {
            expr_ref d1 = derive_rec(r1);
            expr_ref d2 = derive_rec(r2);
            expr_ref neg_d2 = mk_complement(d2);
            return mk_inter(d1, neg_d2);
        }

        // δ(ite(c, r1, r2)) = ite(c, δ(r1), δ(r2))
        if (m.is_ite(r, cond, r1, r2)) {
            expr_ref d1 = derive_rec(r1);
            expr_ref d2 = derive_rec(r2);
            return mk_ite(cond, d1, d2);
        }

        // δ(reverse(r1)) - normalize by pushing reverse inward, then derive
        if (re().is_reverse(r, r1)) {
            expr_ref norm = m_re.mk_reverse(r1);
            if (norm != r)
                return derive_rec(norm);
            return mk_stuck_derivative(r);
        }

        // Stuck/uninterpreted case
        return mk_stuck_derivative(r);
    }

    // -------------------------------------------------------
    // Derivative of specific regex constructs
    // -------------------------------------------------------

    expr_ref derive::derive_to_re(expr* s, sort* seq_sort) {
        sort* re_sort = re().mk_re(seq_sort);
        // δ(to_re("")) = ∅
        if (u().str.is_empty(s))
            return expr_ref(re().mk_empty(re_sort), m);

        // δ(to_re("c₁c₂...cₙ")) = ite(ele = c₁, to_re("c₂...cₙ"), ∅)
        zstring zs;
        if (u().str.is_string(s, zs)) {
            if (zs.length() == 0)
                return expr_ref(re().mk_empty(re_sort), m);
            // First character
            expr_ref head(m_util.mk_char(zs[0]), m);
            expr_ref cond(m.mk_eq(m_ele, head), m);
            // Tail string
            expr_ref tail_str(u().str.mk_string(zs.extract(1, zs.length() - 1)), m);
            expr_ref tail_re = m_re.mk_to_re(tail_str);
            expr_ref empty(re().mk_empty(re_sort), m);
            return mk_ite(cond, tail_re, empty);
        }

        // δ(to_re(unit(c))) = ite(ele = c, ε, ∅)
        expr* ch = nullptr;
        if (u().str.is_unit(s, ch)) {
            expr_ref eps = m_re.mk_to_re(u().str.mk_empty(seq_sort));
            expr_ref empty(re().mk_empty(re_sort), m);
            expr_ref cond(m.mk_eq(m_ele, ch), m);
            return mk_ite(cond, eps, empty);
        }

        // δ(to_re(s1 ++ s2)) = ite(head matches, to_re(tail ++ s2), ∅)
        expr* s1 = nullptr, * s2 = nullptr;
        if (u().str.is_concat(s, s1, s2)) {
            expr_ref hd(m), tl(m);
            if (get_head_tail(s1, s2, hd, tl)) {
                expr_ref cond(m.mk_eq(m_ele, hd), m);
                expr_ref tail_re = m_re.mk_to_re(tl);
                expr_ref empty(re().mk_empty(re_sort), m);
                return mk_ite(cond, tail_re, empty);
            }
        }

        // δ(to_re(itos(n))) - derivative of integer-to-string
        // itos(n) produces digits '0'-'9' when n >= 0, empty when n < 0
        expr* n = nullptr;
        if (u().str.is_itos(s, n)) {
            expr_ref empty(re().mk_empty(re_sort), m);
            // Guard: n >= 0 and element is a digit and element = s[0]
            expr_ref n_ge_0(m_autil.mk_ge(n, m_autil.mk_int(0)), m);
            expr_ref char_0(m_util.mk_char('0'), m);
            expr_ref char_9(m_util.mk_char('9'), m);
            expr_ref ge_0(m_util.mk_le(char_0, m_ele), m);
            expr_ref le_9(m_util.mk_le(m_ele, char_9), m);
            expr_ref is_digit(m.mk_and(ge_0, le_9), m);
            // First character of itos(n) matches ele
            expr_ref zero_idx(m_autil.mk_int(0), m);
            expr_ref first(u().str.mk_nth_i(s, zero_idx), m);
            expr_ref eq_first(m.mk_eq(m_ele, first), m);
            // Guard = n >= 0 && is_digit && ele = s[0]
            expr_ref guard(m.mk_and(n_ge_0, m.mk_and(is_digit, eq_first)), m);
            // Tail: to_re(substr(itos(n), 1, len(itos(n)) - 1))
            expr_ref one(m_autil.mk_int(1), m);
            expr_ref len(u().str.mk_length(s), m);
            expr_ref rest_len(m_autil.mk_sub(len, one), m);
            expr_ref rest(u().str.mk_substr(s, one, rest_len), m);
            expr_ref rest_re = m_re.mk_to_re(rest);
            return mk_ite(guard, rest_re, empty);
        }

        // Non-ground sequence: δ(to_re(s)) = ite(s ≠ "" ∧ ele = s[0], to_re(s[1:]), ∅)
        expr_ref empty_seq(u().str.mk_empty(seq_sort), m);
        expr_ref is_non_empty(m.mk_not(m.mk_eq(s, empty_seq)), m);
        expr_ref zero(m_autil.mk_int(0), m);
        expr_ref first(u().str.mk_nth_i(s, zero), m);
        expr_ref eq_first(m.mk_eq(m_ele, first), m);
        expr_ref guard(m.mk_and(is_non_empty, eq_first), m);
        expr_ref one(m_autil.mk_int(1), m);
        expr_ref len(u().str.mk_length(s), m);
        expr_ref rest_len(m_autil.mk_sub(len, one), m);
        expr_ref rest(u().str.mk_substr(s, one, rest_len), m);
        expr_ref rest_re = m_re.mk_to_re(rest);
        expr_ref empty(re().mk_empty(re_sort), m);
        return mk_ite(guard, rest_re, empty);
    }

    expr_ref derive::derive_range(expr* lo, expr* hi, sort* seq_sort) {
        sort* re_sort = re().mk_re(seq_sort);
        expr_ref empty(re().mk_empty(re_sort), m);
        expr_ref eps = m_re.mk_to_re(u().str.mk_empty(seq_sort));

        // Extract character values from unit strings
        expr_ref c_lo(m), c_hi(m);
        if (u().str.is_unit_string(lo, c_lo) && u().str.is_unit_string(hi, c_hi)) {
            // Build range condition, simplifying trivial bounds
            unsigned lo_val = 0, hi_val = 0;
            bool lo_trivial = m_util.is_const_char(c_lo, lo_val) && lo_val == 0;
            bool hi_trivial = m_util.is_const_char(c_hi, hi_val) && hi_val == u().max_char();

            if (lo_trivial && hi_trivial)
                return eps; // full charset range — always matches

            expr_ref in_range(m);
            if (lo_trivial)
                in_range = m_util.mk_le(m_ele, c_hi);
            else if (hi_trivial)
                in_range = m_util.mk_le(c_lo, m_ele);
            else {
                auto _seq416_0 = m_util.mk_le(c_lo, m_ele);
                auto _seq416_1 = m_util.mk_le(m_ele, c_hi);
                in_range = m.mk_and(_seq416_0, _seq416_1);
            }

            return mk_ite(in_range, eps, empty);
        }

        // One or both bounds are symbolic.  By SMT-LIB semantics re.range(lo,hi)
        // accepts a single character c iff lo and hi are both single-character
        // strings and lo[0] <= c <= hi[0].  Build the symbolic derivative
        //   ite(len(lo)=1 ∧ len(hi)=1 ∧ lo[0] ≤ ele ∧ ele ≤ hi[0], ε, ∅)
        // omitting length conditions for bounds that are already known to be
        // concrete single-character strings.
        expr_ref_vector conds(m);
        expr_ref zero(m_autil.mk_int(0), m);
        if (!u().str.is_unit_string(lo, c_lo)) {
            expr_ref len(u().str.mk_length(lo), m);
            conds.push_back(m.mk_eq(len, m_autil.mk_int(1)));
            c_lo = u().str.mk_nth_i(lo, zero);
        }
        if (!u().str.is_unit_string(hi, c_hi)) {
            expr_ref len(u().str.mk_length(hi), m);
            conds.push_back(m.mk_eq(len, m_autil.mk_int(1)));
            c_hi = u().str.mk_nth_i(hi, zero);
        }
        conds.push_back(m_util.mk_le(c_lo, m_ele));
        conds.push_back(m_util.mk_le(m_ele, c_hi));
        expr_ref in_range = m_br.mk_and(conds);
        return mk_ite(in_range, eps, empty);
    }

    /*
       δ(re.of_pred(p)) = ite(p[e], ε, ∅) for the element e.  select over a
       store chain is expanded into a case split on the store indices,
           select(store(a, i, v), e) = (e = i ∧ v) ∨ (e ≠ i ∧ select(a, e)),
       so that a predicate array built by stores over a constant array, such
       as (store (store ((as const (Array Unicode Bool)) false) 'a' true) 'c' true),
       yields the condition e = 'c' ∨ e = 'a' rather than an opaque select
       that path-condition reasoning (range pruning, guard evaluation in
       regex_bisim and in emptiness checks) cannot evaluate.
    */
    expr_ref derive::derive_of_pred(expr* pred, sort* seq_sort) {
        sort* re_sort = re().mk_re(seq_sort);
        expr_ref empty(re().mk_empty(re_sort), m);
        expr_ref eps = m_re.mk_to_re(u().str.mk_empty(seq_sort));

        array_util au(m);
        ptr_buffer<app> stores;
        expr* base = pred;
        while (au.is_store(base) && to_app(base)->get_num_args() == 3) {
            stores.push_back(to_app(base));
            base = to_app(base)->get_arg(0);
        }

        // Apply the array below the stores to the element
        expr* args[2] = { base, m_ele };
        array_rewriter arrays(m);
        expr_ref cond(m);
        arrays.mk_select(2, args, cond);
        // and add the stores from the innermost one outwards.
        for (unsigned i = stores.size(); i-- > 0; ) {
            expr* val = stores[i]->get_arg(2);
            expr_ref eq = m_br.mk_eq_rw(m_ele, stores[i]->get_arg(1));
            if (m.is_true(val)) {
                cond = m_br.mk_or(eq, cond);
                continue;
            }
            expr_ref miss = m_br.mk_and(m_br.mk_not(eq), cond);
            if (m.is_false(val))
                cond = miss;
            else
                cond = m_br.mk_or(m_br.mk_and(eq, val), miss);
        }
        return mk_ite(cond, eps, empty);
    }

    // Extract head character and remaining tail from a sequence
    // s1 is the first part, s2 is the continuation (from str.concat(s1, s2))
    bool derive::get_head_tail(expr* s1, expr* s2, expr_ref& hd, expr_ref& tl) {
        expr* ch = nullptr;
        expr* a = nullptr, * b = nullptr;
        if (u().str.is_unit(s1, ch)) {
            hd = ch;
            tl = s2;
            return true;
        }
        if (u().str.is_concat(s1, a, b)) {
            expr_ref new_s2 = m_re.mk_seq_concat(b, s2);
            return get_head_tail(a, new_s2, hd, tl);
        }
        zstring zs;
        if (u().str.is_string(s1, zs) && zs.length() > 0) {
            hd = m_util.mk_char(zs[0]);
            if (zs.length() == 1)
                tl = s2;
            else {
                expr_ref rest(u().str.mk_string(zs.extract(1, zs.length() - 1)), m);
                tl = m_re.mk_seq_concat(rest, s2);
            }
            return true;
        }
        return false;
    }

    // -------------------------------------------------------
    // Nullability - uses info class from seq_decl_plugin.h
    // -------------------------------------------------------

    expr_ref derive::is_nullable(expr* r) {
        SASSERT(m_util.is_re(r) || m_util.is_seq(r));
        if (m_util.is_re(r)) {
            auto info = re().get_info(r);
            switch (info.nullable) {
            case l_true: return expr_ref(m.mk_true(), m);
            case l_false: return expr_ref(m.mk_false(), m);
            default: break;
            }
        }
        // Derivatives can nest regexes very deeply (one ite per element of a long word),
        // so the nullability is computed bottom up with an explicit stack instead of a
        // recursion over the structure of r. The results of subterms are cached for the
        // duration of the call.
        obj_map<expr, expr*> cache;
        expr_ref_vector pinned(m);
        ptr_buffer<expr> todo;
        expr_ref result(m);
        todo.push_back(r);
        while (!todo.empty()) {
            expr* e = todo.back();
            if (cache.contains(e)) {
                todo.pop_back();
                continue;
            }
            if (!is_nullable_step(e, cache, todo, result))
                continue;
            todo.pop_back();
            pinned.push_back(result);
            cache.insert(e, result);
        }
        expr* n = nullptr;
        VERIFY(cache.find(r, n));
        return expr_ref(n, m);
    }

    // Computes the nullability of r from the nullability of its arguments in cache.
    // If an argument is not in the cache yet, it pushes the missing arguments on todo,
    // the one that is needed first on top, and returns false.
    bool derive::is_nullable_step(expr* r, obj_map<expr, expr*> const& cache, ptr_buffer<expr>& todo, expr_ref& result) {
        SASSERT(m_util.is_re(r) || m_util.is_seq(r));
        expr* r1 = nullptr, * r2 = nullptr, * cond = nullptr;
        sort* seq_sort = nullptr;
        unsigned lo = 0, hi = 0;
        zstring s1;
        if (m_util.is_re(r)) {
            auto info = re().get_info(r);
            switch (info.nullable) {
            case l_true: result = m.mk_true(); return true;
            case l_false: result = m.mk_false(); return true;
            default: break;
            }
        }
        // nullable1, nullable2 := the cached nullability of a and b (b may be null)
        expr* nullable1 = nullptr, * nullable2 = nullptr;
        auto args = [&](expr* a, expr* b) {
            bool has_a = cache.find(a, nullable1);
            bool has_b = !b || cache.find(b, nullable2);
            if (!has_b)
                todo.push_back(b);
            if (!has_a)
                todo.push_back(a);
            return has_a && has_b;
        };
        if (re().is_concat(r, r1, r2) ||
            re().is_intersection(r, r1, r2)) {
            if (!args(r1, r2))
                return false;
            m_br.mk_and(nullable1, nullable2, result);
        }
        else if (re().is_union(r, r1, r2)) {
            if (!args(r1, r2))
                return false;
            m_br.mk_or(nullable1, nullable2, result);
        }
        else if (re().is_diff(r, r1, r2)) {
            if (!args(r2, r1))
                return false;
            m_br.mk_not(nullable1, result);
            m_br.mk_and(result, nullable2, result);
        }
        else if (re().is_xor(r, r1, r2)) {
            if (!args(r1, r2))
                return false;
            m_br.mk_xor(nullable1, nullable2, result);
        }
        else if (re().is_star(r) ||
            re().is_opt(r) ||
            re().is_full_seq(r) ||
            re().is_epsilon(r) ||
            (re().is_loop(r, r1, lo) && lo == 0) ||
            (re().is_loop(r, r1, lo, hi) && lo == 0)) {
            result = m.mk_true();
        }
        else if (re().is_full_char(r) ||
            re().is_empty(r) ||
            re().is_of_pred(r) ||
            re().is_range(r)) {
            result = m.mk_false();
        }
        else if (re().is_plus(r, r1) ||
            (re().is_loop(r, r1, lo) && lo > 0) ||
            (re().is_loop(r, r1, lo, hi) && lo > 0) ||
            (re().is_reverse(r, r1))) {
            if (!args(r1, nullptr))
                return false;
            result = nullable1;
        }
        else if (re().is_complement(r, r1)) {
            if (!args(r1, nullptr))
                return false;
            m_br.mk_not(nullable1, result);
        }
        else if (re().is_to_re(r, r1)) {
            if (!args(r1, nullptr))
                return false;
            result = nullable1;
        }
        else if (m.is_ite(r, cond, r1, r2)) {
            if (!args(r1, r2))
                return false;
            m_br.mk_ite(cond, nullable1, nullable2, result);
        }
        else if (m_util.is_re(r, seq_sort)) {
            result = is_nullable_symbolic_regex(r, seq_sort);
        }
        else if (u().str.is_concat(r, r1, r2)) {
            if (!args(r1, r2))
                return false;
            m_br.mk_and(nullable1, nullable2, result);
        }
        else if (u().str.is_empty(r)) {
            result = m.mk_true();
        }
        else if (u().str.is_unit(r)) {
            result = m.mk_false();
        }
        else if (u().str.is_string(r, s1)) {
            result = m.mk_bool_val(s1.length() == 0);
        }
        else {
            SASSERT(m_util.is_seq(r));
            result = m.mk_eq(u().str.mk_empty(r->get_sort()), r);
        }
        return true;
    }

    expr_ref derive::is_nullable_symbolic_regex(expr* r, sort* seq_sort) {
        SASSERT(m_util.is_re(r));
        expr* elem = nullptr, * r1 = r, * r2 = nullptr, * s = nullptr;
        expr_ref elems(u().str.mk_empty(seq_sort), m);
        expr_ref result(m);
        while (re().is_derivative(r1, elem, r2)) {
            if (u().str.is_empty(elems))
                elems = u().str.mk_unit(elem);
            else
                elems = u().str.mk_concat(u().str.mk_unit(elem), elems);
            r1 = r2;
        }
        if (re().is_to_re(r1, s)) {
            result = m.mk_eq(elems, s);
            return result;
        }
        result = re().mk_in_re(u().str.mk_empty(seq_sort), r);
        return result;
    }

    // -------------------------------------------------------
    // Smart constructors with simplification
    // -------------------------------------------------------


    // Extract character range [lo, hi] from a derivative condition.
    // Conditions are of the form:
    //   ele == c                                          → range [c, c]
    //   char_le(lo_expr, ele) && char_le(ele, hi_expr)  → range [lo, hi]
    //   char_le(lo_expr, ele)                           → range [lo, max_char]
    //   char_le(ele, hi_expr)                           → range [0, hi]
    // Returns false if not a recognizable range condition.
    // Predicate implication for character range conditions.
    // Returns true if: whenever cond_a is true, cond_b must also be true.
    // pred_implies(sign_a, a, sign_b, b): does (sign_a ? ¬a : a) imply (sign_b ? ¬b : b)?
    bool derive::pred_implies(bool sign_a, expr* a, bool sign_b, expr* b) {
        // Same atom: check sign compatibility
        if (a == b) return sign_a == sign_b;

        // Both negated: ¬a → ¬b iff b → a, i.e. pred_implies(false, b, false, a)
        if (sign_a && sign_b)
            return pred_implies(false, b, false, a);

        unsigned lo_a, hi_a, lo_b, hi_b;
        bool neg_a, neg_b;

        if (!sign_a && !sign_b) {
            // a → b: range_a ⊆ range_b
            if (u().is_char_const_range(m_ele, a, lo_a, hi_a, neg_a) && !neg_a &&
                u().is_char_const_range(m_ele, b, lo_b, hi_b, neg_b) && !neg_b)
                return lo_b <= lo_a && hi_a <= hi_b;
        }
        else if (!sign_a && sign_b) {
            // a → ¬b: range_a ∩ range_b = ∅
            if (u().is_char_const_range(m_ele, a, lo_a, hi_a, neg_a) && !neg_a &&
                u().is_char_const_range(m_ele, b, lo_b, hi_b, neg_b) && !neg_b)
                return hi_a < lo_b || hi_b < lo_a;
        }
        else if (sign_a && !sign_b) {
            // ¬a → b: complement of range_a ⊆ range_b
            if (u().is_char_const_range(m_ele, a, lo_a, hi_a, neg_a) && !neg_a &&
                u().is_char_const_range(m_ele, b, lo_b, hi_b, neg_b) && !neg_b)
                return lo_b == 0 && hi_b >= u().max_char();
        }

        return false;
    }

    bool derive::pred_implies(expr* a, expr* b) {
        bool sign_a = m.is_not(a, a);
        bool sign_b = m.is_not(b, b);
        return pred_implies(sign_a, a, sign_b, b);
    }

    expr_ref derive::mk_xor(expr *a, expr *b) {
        if (m_op_depth >= m_max_op_depth)
            return expr_ref(m_re.mk_xor0(a, b), m);
        flet<unsigned> _scoped_op_depth(m_op_depth, m_op_depth + 1);
        return mk_core(OP_RE_XOR, a, b);
    }

    expr_ref derive::mk_xor_core(expr *a, expr *b) {

        return m_re.mk_xor0(a, b);
    }

    expr_ref derive::mk_core(decl_kind k, expr* a, expr* b) {
        expr *pe = get_path_expr();
        expr *cached = nullptr;
        auto& cache = k == OP_RE_UNION ? union_cache() : k == OP_RE_INTERSECT ? inter_cache() : xor_cache();
        if (cache.find(a, b, pe, cached))
            return expr_ref(cached, m);
        expr_ref result(m);
        // ITE handling with path pruning
        auto inter_op = [&](expr *x, expr *y) { return mk_inter(x, y); };
        auto union_op = [&](expr *x, expr *y) { return mk_union(x, y); };
        auto xor_op   = [&](expr *x, expr *y) { return mk_xor(x, y); };
        switch (k) { 
        case OP_RE_UNION:
            if (m_derivative_kind == derivative_kind::brzozowski_t) 
                result = hoist_ite(a, b, union_op);                        
            if (!result)
               result = mk_union_core(a, b); 
            break;
        case OP_RE_INTERSECT:
            result = hoist_ite(a, b, inter_op);
            if (!result)
                result = mk_inter_core(a, b);            
            break;
        case OP_RE_XOR: 
            result = hoist_ite(a, b, xor_op);
            if (!result)
                result = mk_xor_core(a, b); 
            break;
        default:
            UNREACHABLE(); 
            break;
        }
        // Store in cache
        cache.insert(a, b, pe, result);
        m_op_trail.push_back(a);
        m_op_trail.push_back(b);
        m_op_trail.push_back(pe);
        m_op_trail.push_back(result);
        return result;
    }

    expr_ref derive::mk_union(expr* a, expr* b) {
        // Bail out to the raw (unsimplified) constructor once the mutually
        // recursive union/inter/complement/hoist_ite family gets too deep,
        // rather than risking a stack overflow. See m_op_depth's comment.
        if (m_op_depth >= m_max_op_depth)
            return m_re.mk_union_base(a, b);
        flet<unsigned> _scoped_op_depth(m_op_depth, m_op_depth + 1);
        return mk_core(OP_RE_UNION, a, b);
    }

    // Lightweight structural subsumption: checks if L(a) ⊆ L(b)
    bool derive::is_subset(expr* a, expr* b) {
        return m_re.is_subset(a, b);
    }

    bool derive::are_complements(expr* a, expr* b) {
        expr* c = nullptr;
        if (re().is_complement(a, c) && c == b) return true;
        if (re().is_complement(b, c) && c == a) return true;
        return false;
    }    

    expr_ref derive::mk_union_core(expr* a, expr* b) {

        // Identity:    none ∪ R = R          (none is the unit of union)
        // Idempotence: R ∪ R = R
        // Absorption:  Σ* ∪ R = Σ*
        // Without these the derivative of an intersection accumulates
        // un-simplified unions such as union(inter, union(none, none)),
        // producing many syntactically distinct but semantically equal
        // states.  That defeats state dedup in the emptiness/bisim closure
        // and makes contains-pattern intersections blow up.
        if (re().is_empty(a)) return expr_ref(b, m);
        if (re().is_empty(b)) return expr_ref(a, m);
        if (a == b) return expr_ref(a, m);
        if (re().is_full_seq(a) || re().is_full_seq(b))
            return expr_ref(re().mk_full_seq(a->get_sort()), m);

        // Flatten the disjuncts of `a` and `b` into a single reduced set,
        // applying subsumption, prefix factoring and same-condition ITE merge
        // against *every* existing member (see add_union_elem).  Pairwise
        // reduction on the two direct operands alone misses a term subsumed by a
        // member nested inside an existing union — the root cause of the
        // loop ∩ comp derivative accumulating one a{0,k}·R state per k.
        //
        // The flattening uses an explicit worklist rather than recursion: a
        // recursive insert-into-union recurses with depth proportional to the
        // union width and overflows the stack on wide range-product unions.
        expr_ref_vector set(m);
        ptr_vector<expr> todo;
        todo.push_back(b);
        todo.push_back(a);
        while (!todo.empty()) {
            expr* e = todo.back();
            todo.pop_back();
            expr *e1, *e2;
            if (re().is_union(e, e1, e2)) {
                todo.push_back(e2);
                todo.push_back(e1);
                continue;
            }
            if (re().is_empty(e))
                continue;
            if (re().is_full_seq(e))
                return expr_ref(re().mk_full_seq(a->get_sort()), m);
            add_union_elem(set, e);
        }

        if (set.empty())
            return expr_ref(re().mk_empty(a->get_sort()), m);
        // Keep the derivative's union atoms intact except for class collapse.
        // Merging repetition intervals could introduce a new loop atom.
        expr_ref r(set.get(0), m);
        for (unsigned i = 1; i < set.size(); ++i)
            r = m_re.mk_union_base(r, set.get(i));
        return r;
    }

    // Reduce `e` against the disjunct set `set` and insert it, maintaining the
    // invariant that no member subsumes another.  Iterative (bounded loop) to
    // avoid the stack overflow a recursive formulation incurs on wide unions.
    void derive::add_union_elem(expr_ref_vector& set, expr* e0) {
        expr_ref e(e0, m);
        bool changed = true;
        while (changed) {
            changed = false;
            for (unsigned i = 0; i < set.size(); ++i) {
                expr* s = set.get(i);
                if (s == e)
                    return;                                  // duplicate
                // Subsumption: L(e) ⊆ L(s) ⇒ drop e; L(s) ⊆ L(e) ⇒ drop s.
                if (is_subset(e, s))
                    return;
                if (is_subset(s, e)) {
                    set.set(i, set.back());
                    set.pop_back();
                    changed = true;
                    break;
                }
                // Same-condition ITE merge:
                //   ite(c,t1,e1) ∪ ite(c,t2,e2) → ite(c, t1∪t2, e1∪e2).
                // Brings the bodies of same-condition ITE alternatives (e.g.
                // a{0,k-1}·R and a{0,k}·R) into a common union where the subset
                // rule above collapses them, preventing O(N) state blowup.
                expr *c1, *t1, *el1, *c2, *t2, *el2;
                if (m.is_ite(e, c1, t1, el1) && m.is_ite(s, c2, t2, el2) && c1 == c2) {
                    set.set(i, set.back());
                    set.pop_back();
                    {
                        auto _seq824_0 = mk_union(t1, t2);
                        auto _seq824_1 = mk_union(el1, el2);
                        e = mk_ite(c1, _seq824_0, _seq824_1);
                    }
                    changed = true;
                    break;
                }
                // Do not prefix-factor here: with a common nullable-star
                // prefix such as `(a|b)*`, `p·x ∪ p·y -> p·(x ∪ y)` creates
                // nested `S·(… ∪ …)` leaves that keep growing and defeat
                // state deduplication. Leaving the union distributed keeps
                // each disjunct in a bounded "position" form.
            }
        }
        set.push_back(e);
    }

    expr_ref derive::mk_inter(expr* a, expr* b) {
        if (m_op_depth >= m_max_op_depth)
            return expr_ref(m_re.mk_inter(a, b), m);
        flet<unsigned> _scoped_op_depth(m_op_depth, m_op_depth + 1);
        return mk_core(OP_RE_INTERSECT, a, b);
    }

    expr_ref derive::mk_inter_core(expr* a, expr* b) {

        // Subsumption covers: a==b, empty(a), empty(b), full(a), full(b), etc.
        if (is_subset(a, b)) return expr_ref(a, m);
        if (is_subset(b, a)) return expr_ref(b, m);

        // Complement absorption: r ∩ ~r = ∅
        expr* c = nullptr;
        if (re().is_complement(a, c) && c == b)
            return expr_ref(re().mk_empty(a->get_sort()), m);
        if (re().is_complement(b, c) && c == a)
            return expr_ref(re().mk_empty(a->get_sort()), m);
        // Distribution of intersection over union:  (x ∪ y) ∩ b → (x ∩ b) ∪ (y ∩ b).
        //
        // This is done only in *antimirov* mode.  Antimirov derivatives expose
        // nondeterminism by lifting unions to the top, so the emptiness/membership
        // solver (get_derivative_targets / mk_deriv_accept) can decompose the
        // transition regex into a set of individual ground product states
        // inter(A_i, B_j) and check each separately — detecting emptiness fast.
        //
        // In *brzozowski* mode (used by the regex_bisim equivalence procedure)
        // we deliberately keep the intersection *above* the union, mirroring the
        // classical product DFA.  Distributing there would lift unions above
        // intersections and turn one inter-state into a union of inter-states at
        // every derivative step, doubling the number of distinct bisimulation
        // states each step (super-linear blowup on product/equiv encodings such
        // as (R1 ∩ ~R2) = (~R1 ∩ R2)).  The cofactor enumeration handles an
        // intersection sitting above a union fine: get_cofactors uses
        // decompose_ite, which hoists the var-0 conditions out of arbitrarily
        // nested inter/union leaves, so states stay ground either way.
        expr *u1 = nullptr, *u2 = nullptr;
        if (m_derivative_kind == derivative_kind::antimirov_t) {
            if (re().is_union(a, u1, u2)) {
                auto _seq0 = mk_inter(u1, b);
                auto _seq1 = mk_inter(u2, b);
                return mk_union(_seq0, _seq1);
            }
            if (re().is_union(b, u1, u2)) {
                auto _seq0 = mk_inter(a, u1);
                auto _seq1 = mk_inter(a, u2);
                return mk_union(_seq0, _seq1);
            }
        }

        return m_re.mk_inter(a, b);
    }


    expr_ref derive::mk_concat(expr* a, expr* b) {
        return m_re.mk_re_append(a, b);
    }

    expr_ref derive::mk_complement(expr* a) {
        // Check path-aware op cache
        expr* pe = get_path_expr();
        expr* cached = nullptr;
        if (complement_cache().find(a, pe, cached))
            return expr_ref(cached, m);

        // Bail out to the raw (unsimplified) constructor once the mutually
        // recursive union/inter/complement/hoist_ite family gets too deep,
        // rather than risking a stack overflow. See m_op_depth's comment.
        if (m_op_depth >= m_max_op_depth)
            return expr_ref(m_re.mk_complement(a), m);
        flet<unsigned> _scoped_op_depth(m_op_depth, m_op_depth + 1);

        expr_ref result = mk_complement_core(a);

        // Store in cache
        complement_cache().insert(a, pe, result);
        m_op_trail.push_back(a);
        m_op_trail.push_back(pe);
        m_op_trail.push_back(result);
        return result;
    }

    expr_ref derive::mk_complement_core(expr* a) {
        // ~~r → r
        expr* r = nullptr;
        if (re().is_complement(a, r))
            return expr_ref(r, m);
        // ~∅ → Σ*
        if (re().is_empty(a))
            return expr_ref(re().mk_full_seq(a->get_sort()), m);
        // ~Σ* → ∅
        if (re().is_full_seq(a))
            return expr_ref(re().mk_empty(a->get_sort()), m);

        // Push through ITE with path pruning: ~(ite(c, t, e)) → ite(c, ~t, ~e)
        expr* c, * t, * e;
        if (m.is_ite(a, c, t, e)) {
            auto comp_op = [&](expr* x) { return mk_complement(x); };
            expr_ref r = apply_ite(c, t, e, comp_op);
            if (r) return r;
            return expr_ref(re().mk_full_seq(a->get_sort()), m);
        }

        // De Morgan: push complement through union/intersection to the leaves
        // so that complemented subterms stay invariant across successive
        // derivatives and unions are exposed at the top.  This keeps the
        // symbolic derivative in transition-regex normal form and lets the
        // antimirov non-emptiness check decide each union alternative
        // separately.  In particular ~(Σ*a ∪ ε) → ~(Σ*a) ∩ .+, so the ~(Σ*a)
        // state is shared rather than growing into ~(Σ*a ∪ ε ∪ ...), which
        // otherwise defeats dead-state detection on loop ∩ comp regexes.
        expr* e1 = nullptr, *e2 = nullptr;
        if (re().is_union(a, e1, e2)) {
            auto _seq0 = mk_complement(e1);
            auto _seq1 = mk_complement(e2);
            return mk_inter(_seq0, _seq1);
        }
        if (re().is_intersection(a, e1, e2)) {
            auto _seq0 = mk_complement(e1);
            auto _seq1 = mk_complement(e2);
            return mk_union(_seq0, _seq1);
        }

        return m_re.mk_complement(a);
    }

    expr_ref derive::mk_ite(expr* c, expr* t, expr* e) {
        expr_ref condition(c, m);
        if (is_var(m_ele)) {
            expr* normalized = nullptr;
            if (!m_predicate_cache.find(c, normalized)) {
                predicate_algebra algebra(m, u(), m_ele->get_sort(), m_ele);
                condition = algebra.normalize(c);
                m_predicate_cache.insert(c, condition);
                m_op_trail.push_back(c);
                m_op_trail.push_back(condition);
            }
            else
                condition = normalized;
            c = condition;
        }
        if (m.is_true(c) || t == e)
            return expr_ref(t, m);
        if (m.is_false(c))
            return expr_ref(e, m);
        // Use path-aware condition evaluation
        lbool cond_val = eval_path_cond(c);
        if (cond_val == l_true) return expr_ref(t, m);
        if (cond_val == l_false) return expr_ref(e, m);
        return expr_ref(m.mk_ite(c, t, e), m);
    }

    // -------------------------------------------------------
    // Distribute concat through ITE/union structure of derivative
    // -------------------------------------------------------

    expr_ref derive::mk_deriv_concat(expr* d, expr* tail) {
        // Check op cache
        expr* cached = nullptr;
        if (concat_cache().find(d, tail, cached))
            return expr_ref(cached, m);

        expr_ref result = mk_deriv_concat_core(d, tail);

        // Store in cache
        concat_cache().insert(d, tail, result);
        m_op_trail.push_back(d);
        m_op_trail.push_back(tail);
        m_op_trail.push_back(result);
        return result;
    }

    expr_ref derive::mk_deriv_concat_core(expr* d, expr* tail) {
        expr_ref _d(d, m), _tail(tail, m);
        expr* c, * t, * e;

        if (re().is_empty(d))
            return expr_ref(d, m);
        if (re().is_epsilon(d))
            return expr_ref(tail, m);

        if (m.is_ite(d, c, t, e)) {
            expr_ref then_r = mk_deriv_concat(t, tail);
            expr_ref else_r = mk_deriv_concat(e, tail);
            return mk_ite(c, then_r, else_r);
        }

        // (t ∪ e) · tail → (t · tail) ∪ (e · tail)
        //
        // Right-distribution of concatenation over a union derivative head.  Done
        // only in *antimirov* mode (the membership/accept path): exposing the union
        // at the top splits one residual into separate ground product states, which
        // lets the solver short-circuit witness search and keeps counting patterns
        // such as (.*a.{n}b.*) linear (NFA-style) instead of 2^n (DFA-style).
        // In *brzozowski* mode (bisim equivalence and the brzozowski emptiness
        // enumeration) we keep the union below the concatenation so transition
        // regexes stay deterministic, mirroring the classical product DFA.
        if (m_derivative_kind == derivative_kind::antimirov_t && re().is_union(d, t, e)) {
            expr_ref left = mk_deriv_concat(t, tail);
            expr_ref right = mk_deriv_concat(e, tail);
            return mk_union(left, right);
        }

        return mk_concat(d, tail);
    }

    // -------------------------------------------------------
    // Path management for inline pruning
    // -------------------------------------------------------

    lbool derive::push(expr* c, bool sign) {
        // Check if (c, sign) is already determined by the path
        lbool cv = eval_path_cond(c);
        if (cv == l_true && !sign) return l_true;   // c implied true, push(c,false) is redundant
        if (cv == l_false && sign) return l_true;   // c implied false, push(c,true) is redundant  
        if (cv == l_true && sign) return l_false;   // c implied true, push(c,true) contradicts
        if (cv == l_false && !sign) return l_false; // c implied false, push(c,false) contradicts

        // Save current state
        unsigned saved_path_sz = m_path.size();
        unsigned saved_intervals_sz = m_intervals.size();
        unsigned saved_intervals_start = m_intervals_start;
        expr* saved_path_expr = m_path_expr;

        // Push atoms onto path and check for contradiction or implication
        lbool result = push_path_atoms(c, sign);
        if (result != l_undef) {
            m_path.shrink(saved_path_sz);
            m_intervals.shrink(saved_intervals_sz);
            m_intervals_start = saved_intervals_start;
            return result;
        }

        // Update intervals
        result = push_intervals_impl(c, sign);
        if (result != l_undef) {
            m_path.shrink(saved_path_sz);
            m_intervals.shrink(saved_intervals_sz);
            m_intervals_start = saved_intervals_start;
            return result;
        }

        // Update path expression
        expr* atom = sign ? m.mk_not(c) : c;
        m_path_expr = m.mk_and(m_path_expr, atom);
        m_trail.push_back(m_path_expr);

        // Commit: save state for pop()
        m_path_stack.push_back({ saved_path_sz, saved_intervals_sz, saved_intervals_start, saved_path_expr });
        return l_undef;
    }

    void derive::pop() {
        SASSERT(!m_path_stack.empty());
        auto const& saved = m_path_stack.back();
        m_path.shrink(saved.path_sz);
        m_intervals.shrink(saved.intervals_sz);
        m_intervals_start = saved.intervals_start;
        m_path_expr = saved.path_expr;
        m_path_stack.pop_back();
    }

    // The apply_ite family is the classical BDD "apply with path pruning"
    // operation. Algebraically it is just Shannon expansion on c:
    //     op(ite(c, t, e), r) = ite(c, op(t, r), op(e, r))
    // but naively building both branches would reintroduce conditions this
    // path already decided and construct branches that can never be taken.
    // `push(c, sign)`/`pop()` consult and extend the path accumulated so far
    // (m_path/m_intervals - see their own comments): l_true means the path
    // already implies this branch, so only that branch's `apply_op` is
    // computed and no ite node is built at all; l_false means the path
    // already excludes it, so it is skipped outright; l_undef means neither
    // is known yet, so the path is extended for the recursive `apply_op`
    // call and popped back afterwards. The three overloads below only
    // differ in how many ITE operands are being merged at once (one, or two
    // sharing the same condition c - the "same-condition merge" overload -
    // or zero/one for a unary op).

    // Binary apply_ite: hoist ite(c, t, e) op r with path pruning
    expr_ref derive::apply_ite(expr* c, expr* t, expr* e, expr* r, std::function<expr_ref(expr*, expr*)> apply_op) {
        expr_ref then_br(m), else_br(m);
        switch (push(c, false)) {
        case l_true:  return apply_op(t, r);
        case l_undef: then_br = apply_op(t, r); pop(); break;
        case l_false: break;
        }
        switch (push(c, true)) {
        case l_true:  return apply_op(e, r);
        case l_undef: else_br = apply_op(e, r); pop(); break;
        case l_false: break;
        }
        if (then_br && else_br) return mk_ite(c, then_br, else_br);
        if (then_br) return then_br;
        if (else_br) return else_br;
        return expr_ref(nullptr, m);
    }

    // Same-condition merge: ite(c, t1, e1) op ite(c, t2, e2) → ite(c, t1 op t2, e1 op e2)
    expr_ref derive::apply_ite(expr* c, expr* t1, expr* e1, expr* t2, expr* e2, std::function<expr_ref(expr*, expr*)> apply_op) {
        expr_ref then_br(m), else_br(m);
        switch (push(c, false)) {
        case l_true:  return apply_op(t1, t2);
        case l_undef: then_br = apply_op(t1, t2); pop(); break;
        case l_false: break;
        }
        switch (push(c, true)) {
        case l_true:  return apply_op(e1, e2);
        case l_undef: else_br = apply_op(e1, e2); pop(); break;
        case l_false: break;
        }
        if (then_br && else_br) return mk_ite(c, then_br, else_br);
        if (then_br) return then_br;
        if (else_br) return else_br;
        return expr_ref(nullptr, m);
    }

    // Unary apply_ite: hoist ite(c, t, e) through unary op with path pruning
    expr_ref derive::apply_ite(expr* c, expr* t, expr* e, std::function<expr_ref(expr*)> apply_op) {
        expr_ref then_br(m), else_br(m);
        switch (push(c, false)) {
        case l_true:  return apply_op(t);
        case l_undef: then_br = apply_op(t); pop(); break;
        case l_false: break;
        }
        switch (push(c, true)) {
        case l_true:  return apply_op(e);
        case l_undef: else_br = apply_op(e); pop(); break;
        case l_false: break;
        }
        if (then_br && else_br) return mk_ite(c, then_br, else_br);
        if (then_br) return then_br;
        if (else_br) return else_br;
        return expr_ref(nullptr, m);
    }

    // Common ITE dispatch for binary ops (union/inter): this is where
    // mk_union/mk_inter/mk_xor actually apply Shannon expansion (see the
    // apply_ite family's comment above) to get at an argument hidden under
    // an ite. If both a and b are themselves ITEs, the one with the
    // structurally smaller condition (predicate_algebra::less) is hoisted
    // first, so repeatedly hoisting through nested ITEs converges on one
    // canonical nesting order instead of depending on argument order.
    // Returns nullptr if neither a nor b is ITE; the caller (mk_core) then
    // falls back to its own, non-ITE construction of the operator.
    expr_ref derive::hoist_ite(expr* a, expr* b, std::function<expr_ref(expr*, expr*)> apply_op) {
        expr *c1, *t1, *e1, *c2, *t2, *e2;
        if (m.is_ite(a, c1, t1, e1) && m.is_ite(b, c2, t2, e2) && predicate_algebra::less(c2, c1))
            std::swap(a, b);
        if (m.is_ite(a, c1, t1, e1) && m.is_ite(b, c2, t2, e2)) {
            expr_ref r(m);
            if (c1 == c2)
                r = apply_ite(c1, t1, e1, t2, e2, apply_op);
            else
                r = apply_ite(c1, t1, e1, b, apply_op);
            if (r) return r;
            return expr_ref(re().mk_empty(a->get_sort()), m);
        }
        // Single-ITE hoisting: must always recurse to maintain path-aware
        // soundness — falling back to a non-path-aware structural rewrite
        // here would bake unreachable branches into the result tree.
        if (m.is_ite(a, c1, t1, e1)) {
            expr_ref r = apply_ite(c1, t1, e1, b, apply_op);
            if (r) return r;
            return expr_ref(re().mk_empty(a->get_sort()), m);
        }
        if (m.is_ite(b, c2, t2, e2)) {
            expr_ref r = apply_ite(c2, t2, e2, a, apply_op);
            if (r) return r;
            return expr_ref(re().mk_empty(a->get_sort()), m);
        }
        return expr_ref(nullptr, m);
    }

    // Push signed atoms onto m_path. Returns l_true if implied, l_false if contradicted, l_undef if pushed.
    lbool derive::push_path_atoms(expr* c, bool sign) {
        // Check if (c, sign) is already determined by the path
        for (auto const& [cond, csign] : m_path) {
            if (c == cond)
                return csign == sign ? l_true : l_false;
            expr* lhs1 = nullptr, * rhs1 = nullptr, * lhs2 = nullptr, * rhs2 = nullptr;
            // x = v, v != w |-> x != w             
            if (!csign && m.is_eq(cond, lhs1, rhs1) && m.is_eq(c, lhs2, rhs2)) {
                if (m.is_value(lhs1)) std::swap(lhs1, rhs1);
                if (m.is_value(lhs2)) std::swap(lhs2, rhs2);
                if (lhs1 == lhs2 && m.are_distinct(rhs1, rhs2))
                    return sign ? l_true : l_false;
            }
        }

        // Composite: conjunction assumed true, or disjunction assumed false
        if ((!sign && m.is_and(c)) || (sign && m.is_or(c))) {
            bool all_implied = true;
            for (expr* arg : *to_app(c)) {
                lbool r = push_path_atoms(arg, sign);
                if (r == l_false) return l_false;
                if (r == l_undef) all_implied = false;
            }
            return all_implied ? l_true : l_undef;
        }

        // Atomic: push onto path
        m_path.push_back({ c, sign });
        return l_undef;
    }

    // Update m_intervals based on the condition. Returns l_true if implied, l_false if inconsistent, l_undef if pushed.
    // Operates on the active suffix m_intervals[m_intervals_start..end].
    // On modification, appends new intervals and updates m_intervals_start.
    lbool derive::push_intervals_impl(expr* c, bool sign) {
        unsigned lo = 0, hi = 0;
        bool negated = false;
        if (m_util.is_char_const_range(m_ele, c, lo, hi, negated)) {
            bool effective_neg = (negated != sign);
            if (!effective_neg) {
                if (lo <= hi) {
                    // Check if current intervals already imply [lo,hi]
                    bool already_subset = true;
                    for (unsigned i = m_intervals_start; i < m_intervals.size(); ++i) {
                        if (m_intervals[i].first < lo || m_intervals[i].second > hi) { already_subset = false; break; }
                    }
                    if (already_subset) return l_true;
                    intersect_intervals(lo, hi);
                } else {
                    // lo > hi means empty range — contradiction
                    return l_false;
                }
            } else {
                if (lo <= hi) {
                    // Check if current intervals already exclude [lo,hi]
                    bool already_excluded = true;
                    for (unsigned i = m_intervals_start; i < m_intervals.size(); ++i) {
                        if (m_intervals[i].first <= hi && m_intervals[i].second >= lo) { already_excluded = false; break; }
                    }
                    if (already_excluded) return l_true;
                    exclude_interval(lo, hi);
                }
            }
        } else if ((!sign && m.is_and(c)) || (sign && m.is_or(c))) {
            bool all_implied = true;
            for (expr* arg : *to_app(c)) {
                lbool r = push_intervals_impl(arg, sign);
                if (r == l_false) return l_false;
                if (r == l_undef) all_implied = false;
            }
            unsigned n = m_intervals.size() - m_intervals_start;
            return all_implied ? l_true : (n == 0 ? l_false : l_undef);
        }
        unsigned n = m_intervals.size() - m_intervals_start;
        return n == 0 ? l_false : l_undef;
    }

    // Evaluate a condition against the current path and intervals.
    lbool derive::eval_path_cond(expr* c) {
        // First try static evaluation (concrete m_ele, tautologies)
        lbool v = eval_cond(c);
        if (v != l_undef) return v;

        // Check against path atoms
        for (auto const& [cond, sign] : m_path) {
            if (c == cond)
                return sign ? l_false : l_true;
        }

        // Check against intervals
        v = eval_range_cond(c);
        if (v != l_undef) return v;

        // Check pred_implies from path atoms
        for (auto const& [cond, sign] : m_path) {
            if (pred_implies(sign, cond, false, c))
                return l_true;
            if (pred_implies(sign, cond, true, c))
                return l_false;
        }

        return l_undef;
    }

    // -------------------------------------------------------
    // Condition evaluation helpers
    // -------------------------------------------------------

    lbool derive::eval_cond(expr* cond) {
        expr* e1 = nullptr;

        if (m.is_true(cond)) return l_true;
        if (m.is_false(cond)) return l_false;

        // Use is_char_const_range to evaluate conditions involving m_ele
        unsigned lo = 0, hi = 0, ele_val = 0;
        bool negated = false;
        if (m_util.is_char_const_range(m_ele, cond, lo, hi, negated) && u().is_const_char(m_ele, ele_val)) {
            bool in_range = (lo <= ele_val && ele_val <= hi);
            return (in_range != negated) ? l_true : l_false;
        }

        // Handle self-equality and constant comparisons not involving m_ele
        expr* lhs = nullptr, * rhs = nullptr;
        if (m.is_eq(cond, lhs, rhs) && lhs == rhs)
            return l_true;

        unsigned vl = 0, vr = 0;
        if (u().is_char_le(cond, lhs, rhs)) {
            if (u().is_const_char(lhs, vl) && u().is_const_char(rhs, vr))
                return vl <= vr ? l_true : l_false;
            if (u().is_const_char(lhs, vl) && vl == 0)
                return l_true;
            if (u().is_const_char(rhs, vr) && vr == u().max_char())
                return l_true;
        }

        // not(e1)
        if (m.is_not(cond, e1))
            return ~eval_cond(e1);

        // and(...)
        if (m.is_and(cond)) {
            lbool r = l_true;
            for (expr* arg : *to_app(cond)) {
                lbool v = eval_cond(arg);
                if (v == l_false) return l_false;
                if (v == l_undef) r = l_undef;
            }
            return r;
        }

        // or(...)
        if (m.is_or(cond)) {
            lbool r = l_false;
            for (expr* arg : *to_app(cond)) {
                lbool v = eval_cond(arg);
                if (v == l_true) return l_true;
                if (v == l_undef) r = l_undef;
            }
            return r;
        }

        return l_undef;
    }

    lbool derive::eval_range_cond(expr* c) {
        unsigned n = m_intervals.size() - m_intervals_start;
        if (n == 0)
            return l_false;
        unsigned lo = 0, hi = 0;
        bool negated = false;
        if (!m_util.is_char_const_range(m_ele, c, lo, hi, negated))
            return l_undef;
        if (lo > hi) {
            return negated ? l_true : l_false;
        }
        // Check if [lo, hi] overlaps with intervals and/or contains all intervals
        bool any_overlap = false;
        bool all_contained = true;
        for (unsigned i = m_intervals_start; i < m_intervals.size(); ++i) {
            auto [r_lo, r_hi] = m_intervals[i];
            if (std::max(r_lo, lo) <= std::min(r_hi, hi))
                any_overlap = true;
            if (r_lo < lo || r_hi > hi)
                all_contained = false;
        }
        if (!negated) {
            if (!any_overlap) return l_false;
            if (all_contained) return l_true;
        } else {
            if (all_contained) return l_false;
            if (!any_overlap) return l_true;
        }
        return l_undef;
    }

    // Intersect the active suffix m_intervals[m_intervals_start..end] with [lo, hi]
    void derive::intersect_intervals(unsigned lo, unsigned hi) {
        // Copy active suffix to end, update start, then filter
        unsigned old_sz = m_intervals.size();
        for (unsigned i = m_intervals_start; i < old_sz; ++i) {
            auto e = m_intervals[i];
            m_intervals.push_back(e);
        }
        m_intervals_start = old_sz;
        // Filter in-place within new suffix: drop intervals disjoint from [lo,hi],
        // keep the intersection for overlapping ones.
        unsigned j = m_intervals_start;
        for (unsigned i = m_intervals_start; i < m_intervals.size(); ++i) {
            auto [lo1, hi1] = m_intervals[i];
            if (hi < lo1 || lo > hi1)
                continue;  // disjoint with this interval — drop it
            m_intervals[j++] = {std::max(lo1, lo), std::min(hi1, hi)};
        }
        m_intervals.shrink(j);
    }

    // Exclude [lo, hi] from the active suffix m_intervals[m_intervals_start..end]
    void derive::exclude_interval(unsigned lo, unsigned hi) {
        unsigned max_char = u().max_char();
        if (lo == 0 && hi >= max_char) { m_intervals_start = m_intervals.size(); return; }
        if (lo == 0) { intersect_intervals(hi + 1, max_char); return; }
        if (hi >= max_char) { intersect_intervals(0, lo - 1); return; }
        // Each interval [ilo, ihi] minus [lo, hi] → up to 2 pieces
        // Append new results past the end, then move start
        unsigned old_start = m_intervals_start;
        unsigned old_sz = m_intervals.size();
        for (unsigned i = old_start; i < old_sz; ++i) {
            auto [ilo, ihi] = m_intervals[i];
            if (ihi < lo || ilo > hi) {
                auto e = m_intervals[i];
                m_intervals.push_back(e);
            } else {
                if (ilo < lo)
                    m_intervals.push_back({ilo, lo - 1});
                if (ihi > hi)
                    m_intervals.push_back({hi + 1, ihi});
            }
        }
        m_intervals_start = old_sz;
    }

    // -------------------------------------------------------
    // Cofactor enumeration over a transition regex
    // -------------------------------------------------------

    expr_ref derive::clean_leaf(expr* r) {
        obj_map<expr, expr*> cache;
        expr_ref_vector pinned(m), args(m);
        ptr_vector<expr> todo;
        todo.push_back(r);
        while (!todo.empty()) {
            expr* e = todo.back();
            if (cache.contains(e)) {
                todo.pop_back();
                continue;
            }
            // Rewriting embedded sequence/Boolean terms can re-enter this
            // derivative engine through membership and invalidate its path.
            if (!is_app(e) || !m_util.is_re(e) || re().is_derivative(e)) {
                cache.insert(e, e);
                todo.pop_back();
                continue;
            }
            app* a = to_app(e);
            bool ready = true;
            for (expr* arg : *a) {
                if (!cache.contains(arg)) {
                    todo.push_back(arg);
                    ready = false;
                }
            }
            if (!ready)
                continue;
            args.reset();
            for (expr* arg : *a) {
                expr* value = nullptr;
                VERIFY(cache.find(arg, value));
                args.push_back(value);
            }
            expr_ref result(m);
            if (args.size() == 2 && re().is_union(e))
                result = mk_union(args.get(0), args.get(1));
            else if (args.size() == 2 && re().is_intersection(e))
                result = mk_inter(args.get(0), args.get(1));
            else if (args.size() == 2 && re().is_xor(e))
                result = mk_xor(args.get(0), args.get(1));
            else if (re().is_complement(e))
                result = mk_complement(args.get(0));
            else
                result = m_re.mk_app(a->get_decl(), args);
            cache.insert(e, result);
            pinned.push_back(result);
            todo.pop_back();
        }
        expr* result = nullptr;
        VERIFY(cache.find(r, result));
        return expr_ref(result, m);
    }

    void derive::get_cofactors_rec(expr* r, expr_ref_pair_vector& result) {
        // Hoist the (first) if-then-else condition to the top of r, splitting it
        // into the equivalent ite(c, th, el); when r contains no ite it is a
        // leaf of the transition regex.
        //
        // This recursion follows the nesting of *distinct* character-range
        // conditions accumulated in the ITE-tree of r, which is not bounded by
        // derive_rec's own m_max_depth: a transition regex built by combining
        // several derivative steps over multiple (possibly negated/looped)
        // membership constraints can carry an ITE-tree whose condition-nesting
        // and total leaf count blow up combinatorially. Two independent
        // recursive calls are made per node (then/else branch), so total work
        // is exponential in that nesting depth while the *stack* depth needed
        // to reach the deepest single path grows only logarithmically with the
        // total work performed - which is why throwing more stack budget at
        // this barely postpones a crash: reaching a handful of extra ITE
        // levels costs orders of magnitude more total enumeration time. Bail
        // out with a normal (catchable) resource exception rather than
        // exhausting the native stack.
        if (result.size() > m_max_cofactor_leaves || m_cofactor_rec_depth >= m_max_cofactor_depth)
            throw default_exception("seq derivative: transition regex too large to enumerate cofactors");
        flet<unsigned> _scoped_cofactor_depth(m_cofactor_rec_depth, m_cofactor_rec_depth + 1);
        expr_ref c(m), th(m), el(m);
        if (!m_br.decompose_ite(r, c, th, el)) {
            expr_ref cr = clean_leaf(r);
            // A smart constructor can expose another conditional, for example
            // when rebuilding str.to_re(str.at(s, i)).
            if (!m_br.decompose_ite(cr, c, th, el)) {
                if (!re().is_empty(cr))
                    result.push_back(get_path_expr(), cr);
                return;
            }
        }
        // Positive branch: c holds.
        switch (push(c, false)) {
        case l_true:  get_cofactors_rec(th, result); break;
        case l_undef: get_cofactors_rec(th, result); pop(); break;
        case l_false: break;
        }
        // Negative branch: c does not hold.
        switch (push(c, true)) {
        case l_true:  get_cofactors_rec(el, result); break;
        case l_undef: get_cofactors_rec(el, result); pop(); break;
        case l_false: break;
        }
    }

    void derive::get_cofactors(expr* ele, expr* r, expr_ref_pair_vector& result) {
        SASSERT(m_util.is_re(r));
        // Pin ele and r first: the reset below releases m_op_trail, which
        // may be all that keeps them alive.
        m_trail.push_back(ele);
        m_trail.push_back(r);
        if (ele != m_ele)
            reset_op_caches();
        m_ele = ele;
        // Initialize a fresh path/interval context for this traversal.
        m_path.reset();
        m_path_stack.reset();
        m_intervals.reset();
        m_intervals.push_back({0u, u().max_char()});
        m_intervals_start = 0;
        m_path_expr = m.mk_true();
        get_cofactors_rec(r, result);
    }

    expr_ref_pair_vector const &derive::get_cached_cofactors(transition_mode mode, expr *r) {
        cofactor_cache& cache =
            mode == transition_mode::light_antimirov_tm ?
            m_ant_cofactor_cache : m_brz_cofactor_cache;
        expr_ref_pair_vector *v = nullptr;
        if (cache.find(r, v))
            return *v;
        scoped_ptr<expr_ref_pair_vector> owned(alloc(expr_ref_pair_vector, m));
        v = owned.get();
        if (mode == transition_mode::light_antimirov_tm)
            light_ant_derivative_cofactors(r, *v);
        else
            derivative_cofactors(r, *v);
        cache.insert(r, owned.detach());  // takes ownership of v and pins the key r
        return *v;
    }

    void derive::derivative_cofactors(expr* r, expr_ref_pair_vector& result) {
        // Compute the symbolic derivative wrt the canonical variable
        // (:var 0); operator() sets m_ele to that variable.  We use the
        // brzozowski normal form (intersections kept above unions,
        // deterministic transition regexes) for both the regex_bisim
        // equivalence procedure and the emptiness solver.
        expr_ref d = (*this)(derivative_kind::brzozowski_t, r);
        // Enumerate the reachable, fully ITE-hoisted leaves of the
        // transition regex. get_cofactors uses the SAME m_ele set above,
        // so the (:var 0) conditions in d are matched and pruned.
        get_cofactors(m_ele, d, result);
    }

    void derive::light_ant_derivative_cofactors(expr* r, expr_ref_pair_vector& result) {
        expr_ref_pair_vector brz(m);
        derivative_cofactors(r, brz);

        obj_map<expr, unsigned> target_index;
        expr_ref_vector guards(m);
        expr_ref_vector targets(m);

        auto add = [&](expr* guard, expr* target) {
            unsigned index = 0;
            if (target_index.find(target, index)) {
                expr_ref merged(m);
                m_br.mk_or(guards.get(index), guard, merged);
                guards.set(index, merged);
            }
            else {
                target_index.insert(target, targets.size());
                targets.push_back(target);
                guards.push_back(guard);
            }
        };

        for (auto const& [guard, target] : brz) {
            ptr_vector<expr> pending;
            pending.push_back(target);
            while (!pending.empty()) {
                expr* t = pending.back();
                pending.pop_back();
                expr* left = nullptr, * right = nullptr;
                if (re().is_union(t, left, right)) {
                    pending.push_back(right);
                    pending.push_back(left);
                }
                else if (re().is_concat(t, left, right) && re().is_union(left)) {
                    ptr_vector<expr> heads;
                    heads.push_back(left);
                    while (!heads.empty()) {
                        expr* head = heads.back();
                        heads.pop_back();
                        expr* a = nullptr, * b = nullptr;
                        if (re().is_union(head, a, b)) {
                            heads.push_back(b);
                            heads.push_back(a);
                        }
                        else {
                            expr_ref split = m_re.mk_re_append(head, right);
                            add(guard, split);
                        }
                    }
                }
                else {
                    add(guard, t);
                }
            }
        }

        result.reset();
        for (unsigned i = 0; i < targets.size(); ++i)
            result.push_back(guards.get(i), targets.get(i));
    }

}
