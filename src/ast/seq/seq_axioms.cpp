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
#include "ast/ast_ll_pp.h"
#include "ast/recfun_decl_plugin.h"
#include "ast/rewriter/recfun_replace.h"
#include "ast/rewriter/var_subst.h"
#include "ast/seq/seq_axioms.h"


namespace seq {

    axioms::axioms(th_rewriter& r):
        m(r.m()),
        m_rewrite(r),
        a(m),
        seq(m),
        m_sk(m, r),
        m_clause(m),
        m_trail(m)
    {}
        
    expr_ref axioms::mk_sub(expr* x, expr* y) {
        expr_ref result(a.mk_sub(x, y), m);
        m_rewrite(result);
        return result;
    }

    expr_ref axioms::mk_ge_e(expr* x, expr* y) {
        expr_ref ge(a.mk_ge(x, y), m);
        m_rewrite(ge);
        return ge;
    }

    expr_ref axioms::mk_le_e(expr* x, expr* y) {
        expr_ref le(a.mk_le(x, y), m);
        m_rewrite(le);
        return le;
    }

    expr_ref axioms::mk_seq_eq(expr* a, expr* b) { 
        SASSERT(seq.is_seq(a) && seq.is_seq(b)); 
        expr_ref result(m_sk.mk_eq(a, b), m);
        m_set_phase(result);
        return result;
    }

    /**
     * Create a special equality predicate for sequences.
     * The sequence solver ignores the predicate when it
     * is assigned to false. If the predicate is assigned
     * to true it enforces the equality.
     * 
     * This is intended to save the solver from satisfying disequality
     * constraints that are not relevant. The use of this predicate
     * needs some care because it can lead to incompleteness.
     * The clauses where this predicate are used have to ensure
     * that whenever it is assigned false, the clause
     * is satisfied by a solution where the equality is either false
     * or irrelevant. 
     */
    expr_ref axioms::mk_eq_empty(expr* e) { 
        return mk_seq_eq(seq.str.mk_empty(e->get_sort()), e);
    }

    expr_ref axioms::purify(expr* e) { 
        if (!e)
            return expr_ref(m);
        if (get_depth(e) == 1)
            return expr_ref(e, m);
        if (m.is_value(e))
            return expr_ref(e, m);

        expr_ref p(e, m);
        m_rewrite(p);
        if (p == e)
            return p;

        expr* r = nullptr;
        if (m_purified.find(e, r)) 
            p = r;
        else {
            gc_purify();
            p = expr_ref(m.mk_fresh_const("seq.purify", e->get_sort()), m);
            m_purified.insert(e, p);
            m_trail.push_back(e);
            m_trail.push_back(p);
        }
        add_clause(mk_eq(p, e));
        return expr_ref(p, m);
    }

    void axioms::gc_purify() {
        if (m_trail.size() != 4000)
            return;
        unsigned new_size = 2000;
        expr_ref_vector new_trail(m, new_size, m_trail.data() + new_size);
        m_purified.reset();
        for (unsigned i = 0; i < new_size; i += 2) 
            m_purified.insert(new_trail.get(i), new_trail.get(i + 1));
        m_trail.reset();
        m_trail.append(new_trail);
    }
    
    expr_ref axioms::mk_len(expr* s) {
        expr_ref len_s(seq.str.mk_length(s), m);
        expr_ref result(len_s, m); 
        m_rewrite(result);
        if (result != len_s)
            add_clause(mk_eq(len_s, result));
        return result;
    }

    void axioms::add_clause(expr_ref const& a) {
        m_clause.reset();
        m_clause.push_back(a);
        m_add_clause(m_clause);
    }

    void axioms::add_clause(expr_ref const& a, expr_ref const& b) {
        m_clause.reset();
        m_clause.push_back(a);
        m_clause.push_back(b);
        m_add_clause(m_clause);
    }

    void axioms::add_clause(expr_ref const& a, expr_ref const& b, expr_ref const& c) {
        m_clause.reset();
        m_clause.push_back(a);
        m_clause.push_back(b);
        m_clause.push_back(c);
        m_add_clause(m_clause);
    }

    void axioms::add_clause(expr_ref const& a, expr_ref const& b, expr_ref const& c, expr_ref const & d) {
        m_clause.reset();
        m_clause.push_back(a);
        m_clause.push_back(b);
        m_clause.push_back(c);
        m_clause.push_back(d);
        m_add_clause(m_clause);
    }

    void axioms::add_clause(expr_ref const& a, expr_ref const& b, expr_ref const& c, expr_ref const & d, expr_ref const& e) {
        m_clause.reset();
        m_clause.push_back(a);
        m_clause.push_back(b);
        m_clause.push_back(c);
        m_clause.push_back(d);
        m_clause.push_back(e);
        m_add_clause(m_clause);
    }
    
    /***
        let e = extract(s, i, l)

        i is start index, l is length of substring starting at index.

        i < 0 => e = ""
        i >= |s| => e = ""
        l <= 0 => e = ""
        0 <= i < |s| & l > 0 => s = xey, |x| = i, |e| = min(l, |s|-i)
        l <= 0 => e = ""

        this translates to:

        0 <= i <= |s| -> s = xey 
        0 <= i <= |s| -> len(x) = i
        0 <= i <= |s| & 0 <= l <= |s| - i -> |e| = l
        0 <= i <= |s| & |s| < l + i  -> |e| = |s| - i
        |e| = 0 <=> i < 0 | |s| <= i | l <= 0 | |s| <= 0

        It follows that: 
        |e| = min(l, |s| - i) for 0 <= i < |s| and 0 < |l|

    */

    void axioms::extract_axiom(expr* e) {
        TRACE(seq, tout << mk_pp(e, m) << "\n";);
        expr* _s = nullptr, *_i = nullptr, *_l = nullptr;
        VERIFY(seq.str.is_extract(e, _s, _i, _l));
        auto s = purify(_s);
        auto i = purify(_i);
        auto l = purify(_l);
        if (small_segment_axiom(e, _s, _i, _l)) 
            return;

        if (is_tail(s, _i, _l)) {
            tail_axiom(e, s);
            return;
        }
        if (is_drop_last(s, _i, _l)) {
            drop_last_axiom(e, s);
            return;
        }
#if 1
        if (is_extract_prefix(s, _i, _l)) {
            extract_prefix_axiom(e, s, l);
            return;
        }
#endif
        if (is_extract_suffix(s, _i, _l)) {
            extract_suffix_axiom(e, s, i);
            return;
        }
        TRACE(seq, tout << s << " " << i << " " << l << "\n";);
        expr_ref x = m_sk.mk_pre(s, i);
        expr_ref ls = mk_len(_s);
        expr_ref lx = mk_len(x);
        expr_ref le = mk_len(e);
        expr_ref ls_minus_i_l(mk_sub(mk_sub(ls, _i), _l), m);
        expr_ref y = m_sk.mk_post(s, a.mk_add(i, l));
        expr_ref xe = mk_concat(x, e);
        expr_ref xey = mk_concat(x, e, y);
        expr_ref zero(a.mk_int(0), m);

        expr_ref i_ge_0    = mk_ge(_i, 0);
        expr_ref i_le_ls   = mk_le(mk_sub(_i, ls), 0);
        expr_ref ls_le_i   = mk_le(mk_sub(ls, _i), 0);
        expr_ref ls_ge_li  = mk_ge(ls_minus_i_l, 0);
        expr_ref l_ge_0    = mk_ge(l, 0);
        expr_ref l_le_0    = mk_le(l, 0);
        expr_ref ls_le_0   = mk_le(ls, 0);
        expr_ref le_is_0   = mk_eq(le, zero);


        // 0 <= i & i <= |s| & 0 <= l => xey = s
        // 0 <= i & i <= |s| => |x| = i
        // 0 <= i & i <= |s| & l >= 0 & |s| >= l + i => |e| = l
        // 0 <= i & i <= |s| & |s| < l + i => |e| = |s| - i
        // i < 0 => |e| = 0
        // |s| <= i => |e| = 0
        // |s| <= 0 => |e| = 0
        // l <= 0 => |e| = 0
        // |e| = 0 & i >= 0 & |s| > i & |s| > 0 => l <= 0
        // Argument evaluation order must not determine AST IDs.
        expr_ref i_lt_0 = ~i_ge_0;
        expr_ref i_gt_ls = ~i_le_ls;
        expr_ref l_lt_0 = ~l_ge_0;
        add_clause(i_lt_0, i_gt_ls, l_lt_0, mk_seq_eq(xey, s));
        add_clause(i_lt_0, i_gt_ls, mk_eq(lx, i));
        expr_ref ls_lt_li = ~ls_ge_li;
        add_clause(i_lt_0, i_gt_ls, l_lt_0, ls_lt_li, mk_eq(le, l));
        add_clause(i_lt_0, i_gt_ls, l_lt_0, ls_ge_li, mk_eq(le, mk_sub(ls, i)));
        add_clause(i_ge_0,   le_is_0);
        add_clause(~ls_le_i, le_is_0);
        add_clause(~ls_le_0, le_is_0);
        add_clause(~l_le_0,  le_is_0);
        add_clause(~le_is_0, i_lt_0, ls_le_i, ls_le_0, l_le_0);
    }

    void axioms::tail_axiom(expr* e, expr* s) {    
        expr_ref head(m), tail(m);
        m_sk.decompose(s, head, tail);
        TRACE(seq, tout << "tail " << mk_bounded_pp(e, m, 2) << " " << mk_bounded_pp(s, m, 2) << "\n";);
        expr_ref emp = mk_eq_empty(s);
        add_clause(emp, mk_seq_eq(s, mk_concat(head, e)));
        expr_ref non_empty = ~emp;
        add_clause(non_empty, mk_eq_empty(e));
    }

    void axioms::drop_last_axiom(expr* e, expr* s) {
        TRACE(seq, tout << "drop last " << mk_bounded_pp(e, m, 2) << " " << mk_bounded_pp(s, m, 2) << "\n";);
        expr_ref emp = mk_eq_empty(s);
        add_clause(emp, mk_seq_eq(s, mk_concat(e, seq.str.mk_unit(m_sk.mk_last(s)))));
        expr_ref non_empty = ~emp;
        add_clause(non_empty, mk_eq_empty(e));
    }

    bool axioms::is_drop_last(expr* s, expr* i, expr* l) {
        rational i1;
        if (!a.is_numeral(i, i1) || !i1.is_zero()) {
            return false;
        }
        expr_ref l1(l, m);
        expr_ref len(mk_len(s), m);
        expr_ref l2 = mk_sub(len, a.mk_int(1));
        m_rewrite(l1);
        m_rewrite(l2);
        return l1 == l2;
    }

    bool axioms::small_segment_axiom(expr* s, expr* e, expr* i, expr* l) {
        rational ln;
        if (a.is_numeral(i, ln) && ln >= 0 && a.is_numeral(l, ln) && ln <= 5) {
            expr_ref_vector es(m);
            for (unsigned j = 0; j < ln; ++j) 
                es.push_back(seq.str.mk_at(e, a.mk_add(i, a.mk_int(j))));
            expr_ref r(seq.str.mk_concat(es, e->get_sort()), m);
            add_clause(mk_seq_eq(r, s));
            return true;
        }
        return false;
    }


    bool axioms::is_tail(expr* s, expr* i, expr* l) {
        rational i1;
        if (!a.is_numeral(i, i1) || !i1.is_one()) 
            return false;
        expr_ref len_s = mk_len(s);
        expr_ref l1(l, m);
        expr_ref l2 = mk_sub(len_s, a.mk_int(1));
        m_rewrite(l1);
        m_rewrite(l2);
        return l1 == l2;
    }

    bool axioms::is_extract_prefix(expr* s, expr* i, expr* l) {
        rational i1;
        return a.is_numeral(i, i1) && i1.is_zero();    
    }

    bool axioms::is_extract_suffix(expr* s, expr* i, expr* l) {
        expr_ref len(a.mk_add(l, i), m);
        m_rewrite(len);
        return seq.str.is_length(len, l) && l == s;
    }


    /*
      s = ey
      l <= 0 => e = empty
      0 <= l <= len(s) => len(e) = l
      len(s) < l => e = s
    */
    void axioms::extract_prefix_axiom(expr* e, expr* s, expr* l) {        
        TRACE(seq, tout << "prefix " << mk_bounded_pp(e, m, 2) << " " << mk_bounded_pp(s, m, 2) << " " << mk_bounded_pp(l, m, 2) << "\n";);
        expr_ref le = mk_len(e);
        expr_ref ls = mk_len(s);
        expr_ref ls_minus_l(mk_sub(ls, l), m);
        expr_ref y = m_sk.mk_post(s, l);
        expr_ref ey = mk_concat(e, y);
        expr_ref l_le_s = mk_le(mk_sub(l, ls), 0);
        add_clause(mk_seq_eq(s, ey));
        expr_ref l_gt_0 = ~mk_le(l, 0);
        add_clause(l_gt_0, mk_eq_empty(e));
        expr_ref l_lt_0 = ~mk_ge(l, 0);
        expr_ref l_gt_s = ~l_le_s;
        add_clause(l_lt_0, l_gt_s, mk_eq(le, l));
        add_clause(l_le_s, mk_eq(e, s));
    }

    /*
      s = xe
      0 <= i <= len(s) => i = len(x)    
      i < 0 => e = empty
      i > len(s) => e = empty
    */
    void axioms::extract_suffix_axiom(expr* e, expr* s, expr* i) {
        TRACE(seq, tout << "suffix " << mk_bounded_pp(e, m, 2) << " " << mk_bounded_pp(s, m, 2) << "\n";);
        expr_ref x = m_sk.mk_pre(s, i);
        expr_ref lx = mk_len(x);
        expr_ref ls = mk_len(s);
        expr_ref xe = mk_concat(x, e);
        expr_ref emp = mk_eq_empty(e);
        expr_ref i_ge_0 = mk_ge(i, 0);
        expr_ref i_le_s = mk_le(mk_sub(i, ls), 0);
        add_clause(mk_eq(s, xe));
        expr_ref i_lt_0 = ~i_ge_0;
        expr_ref i_gt_s = ~i_le_s;
        add_clause(i_lt_0, i_gt_s, mk_eq(i, lx));
        add_clause(i_ge_0, emp);
        add_clause(i_le_s, emp);
    }        
    

    /*
      encode that s is not contained in of xs1
      where s1 is all of s, except the last element.
  
      s = "" or s = s1*(unit c)
      s = "" or !contains(x*s1, s)
    */
    void axioms::tightest_prefix(expr* s, expr* x) {
        expr_ref s_eq_emp = mk_eq_empty(s);
        if (seq.str.max_length(s) <= 1) {
            add_clause(s_eq_emp, ~expr_ref(seq.str.mk_contains(x, s), m));
            return;
        }
        expr_ref s1 = m_sk.mk_first(s);
        expr_ref c  = m_sk.mk_last(s);
        expr_ref s1c = mk_concat(s1, seq.str.mk_unit(c));
        add_clause(s_eq_emp, mk_seq_eq(s, s1c));
        add_clause(s_eq_emp, ~expr_ref(seq.str.mk_contains(mk_concat(x, s1), s), m));
    }

    /*
      [[str.indexof]](w, w2, i) is the smallest n such that for some some w1, w3
      - w = w1w2w3
      - i <= n = |w1|

      if [[str.contains]](w, w2) = true, |w2| > 0 and i >= 0.

      [[str.indexof]](w,w2,i) = -1  otherwise.


      let i = Index(t, s, offset):
      // index of s in t starting at offset.

  
      |t| = 0 => |s| = 0 or indexof(t,s,offset) = -1
      |t| = 0 & |s| = 0 => indexof(t,s,offset) = 0

      offset >= len(t) => |s| = 0 or i = -1
  
      len(t) != 0 & !contains(t, s) => i = -1


      offset = 0 & len(t) != 0 & contains(t, s) => t = xsy & i = len(x)
      tightest_prefix(x, s)


      0 <= offset < len(t) => xy = t &
      len(x) = offset &
      (-1 = indexof(y, s, 0) => -1 = i) &
      (indexof(y, s, 0) >= 0 => indexof(t, s, 0) + offset = i)

      offset < 0 => i = -1

      optional lemmas:
      (len(s) > len(t)  -> i = -1)
      (len(s) <= len(t) -> i <= len(t)-len(s))
    */
    void axioms::indexof_axiom(expr* i) {
        expr* _s = nullptr, *_t = nullptr, *_offset = nullptr;
        rational r;
        VERIFY(seq.str.is_index(i, _t, _s) ||
               seq.str.is_index(i, _t, _s, _offset));
        expr_ref minus_one(a.mk_int(-1), m);
        expr_ref zero(a.mk_int(0), m);
        auto offset = purify(_offset);
        auto s = purify(_s);
        auto t = purify(_t);
        expr_ref xsy(m);
        expr_ref cnt(seq.str.mk_contains(t, s), m);
        expr_ref i_eq_m1 = mk_eq(i, minus_one);
        expr_ref i_eq_0 = mk_eq(i, zero);
        expr_ref s_eq_empty = mk_eq(s, seq.str.mk_empty(s->get_sort()));
        expr_ref t_eq_empty = mk_eq_empty(t);

        // |t| = 0 => |s| = 0 or indexof(t,s,offset) = -1
        // ~contains(t,s) => indexof(t,s,offset) = -1

        add_clause(mk_ge(i, -1));

        add_clause(cnt,  i_eq_m1);
        add_clause(~t_eq_empty, s_eq_empty, i_eq_m1);

        if (!offset || (a.is_numeral(offset, r) && r.is_zero())) {
            // |s| = 0 => indexof(t,s,0) = 0
            add_clause(~s_eq_empty, i_eq_0);
#if 1
            expr_ref x  = m_sk.mk_indexof_left(t, s);
            expr_ref y  = m_sk.mk_indexof_right(t, s);
            xsy         = mk_concat(x, s, y);
            expr_ref lenx = mk_len(x);
            // contains(t,s) & |s| != 0 => t = xsy & indexof(t,s,0) = |x|
            {
                expr_ref not_contains = ~cnt;
                add_clause(not_contains, s_eq_empty, mk_seq_eq(t, xsy));
            }
            {
                auto lhs = ~cnt;
                auto third = mk_eq(i, lenx);
                add_clause(lhs, s_eq_empty, third);
            }
            {
                auto lhs = ~cnt;
                auto rhs = mk_ge(i, 0);
                add_clause(lhs, rhs);
            }
            tightest_prefix(s, x);
#else
            // let i := indexof(t,s,0)
            // contains(t, s) & |s| != 0 => ~contains(substr(t,0,i+len(s)-1), s)
            //                           => substr(t,0,i+len(s)) = substr(t,0,i) ++ s
            //
            expr_ref len_s = mk_len(s);
            expr_ref mone(a.mk_int(-1), m);
            add_clause(~cnt, s_eq_empty, ~mk_literal(seq.str.mk_contains(seq.str.mk_substr(t,zero,a.mk_add(i,len_s,mone)),s)));
            {
                auto _seq475_0 = seq.str.mk_substr(t, zero, a.mk_add(i, len_s));
                auto _seq475_1 = seq.str.mk_concat(seq.str.mk_substr(t, zero, i), s);
                add_clause(~cnt, s_eq_empty, mk_seq_eq(_seq475_0, _seq475_1));
            }
#endif
        }
        else {
            // offset >= len(t) => |s| = 0 or indexof(t, s, offset) = -1
            // offset > len(t) => indexof(t, s, offset) = -1
            // offset = len(t) & |s| = 0 => indexof(t, s, offset) = offset
            expr_ref len_t = mk_len(t);
            expr_ref offset_ge_len = mk_ge(mk_sub(offset, len_t), 0);
            expr_ref offset_le_len = mk_le(mk_sub(offset, len_t), 0);
            expr_ref i_eq_offset = mk_eq(i, offset);
            add_clause(~offset_ge_len, s_eq_empty, i_eq_m1);
            add_clause(offset_le_len, i_eq_m1);
            {
                expr_ref offset_lt_len = ~offset_ge_len;
                expr_ref offset_gt_len = ~offset_le_len;
                expr_ref s_non_empty = ~s_eq_empty;
                add_clause(offset_lt_len, offset_gt_len, s_non_empty, i_eq_offset);
            }

            expr_ref x = m_sk.mk_indexof_left(t, s, offset);
            expr_ref y = m_sk.mk_indexof_right(t, s, offset);
            expr_ref indexof0(seq.str.mk_index(y, s, zero), m);
            expr_ref offset_p_indexof0(a.mk_add(offset, indexof0), m);
            expr_ref offset_ge_0 = mk_ge(offset, 0);

            // 0 <= offset & offset < len(t) => t = xy
            // 0 <= offset & offset < len(t) => len(x) = offset
            // 0 <= offset & offset < len(t) & indexof(y,s,0) = -1 => -1 = i
            // 0 <= offset & offset < len(t) & indexof(y,s,0) >= 0 =>
            //                  indexof(y,s,0) + offset = indexof(t, s, offset)

            {
                expr_ref offset_lt_0 = ~offset_ge_0;
                add_clause(offset_lt_0, offset_ge_len, mk_seq_eq(t, mk_concat(x, y)));
            }
            {
                auto lhs = ~offset_ge_0;
                auto third = mk_eq(mk_len(x), offset);
                add_clause(lhs, offset_ge_len, third);
            }
            {
                auto lhs = ~offset_ge_0;
                auto third = ~mk_eq(indexof0, minus_one);
                add_clause(lhs, offset_ge_len, third, i_eq_m1);
            }
            {
                expr_ref offset_lt_0 = ~offset_ge_0;
                expr_ref indexof0_lt_0 = ~mk_ge(indexof0, 0);
                add_clause(offset_lt_0, offset_ge_len, indexof0_lt_0, mk_eq(offset_p_indexof0, i));
            }

            // offset < 0 => -1 = i        
            add_clause(offset_ge_0, i_eq_m1);
        }
    }

    /**
       i = last_indexof(t, s):

       !contains(t, s) => i = -1   
       |t| = 0 => |s| = 0 or i = -1
       |t| != 0 & contains(t, s) => t = xsy & i = len(x) 
       |s| = 0 => i = len(t)
       |s| = 0 or s = s_head*s_tail
       |s| = 0 or !contains(s_tail*y, s)

    */
    void axioms::last_indexof_axiom(expr* i) {
        expr* _s = nullptr, *_t = nullptr;
        VERIFY(seq.str.is_last_index(i, _t, _s));
        auto t = purify(_t);
        auto s = purify(_s);
        expr_ref minus_one(a.mk_int(-1), m);
        expr_ref zero(a.mk_int(0), m);
        expr_ref x  = m_sk.mk_last_indexof_left(t, s);
        expr_ref y  = m_sk.mk_last_indexof_right(t, s);
        expr_ref s_head(m), s_tail(m);
        m_sk.decompose(s, s_head, s_tail);
        expr_ref cnt        = expr_ref(seq.str.mk_contains(t, s), m);
        expr_ref cnt2       = expr_ref(seq.str.mk_contains(mk_concat(s_tail, y), s), m);
        expr_ref i_eq_m1    = mk_eq(i, minus_one);
        expr_ref i_eq_0     = mk_eq(i, zero);
        expr_ref s_eq_empty = mk_eq_empty(s);
        expr_ref t_eq_empty = mk_eq_empty(t);
        expr_ref xsy        = mk_concat(x, s, y);

        //        add_clause(~mk_eq(t, s), i_eq_0);
        add_clause(cnt, i_eq_m1);
        add_clause(~t_eq_empty, s_eq_empty, i_eq_m1);
        {
            expr_ref s_non_empty = ~s_eq_empty;
            add_clause(s_non_empty, mk_eq(i, mk_len(t)));
        }
        {
            expr_ref not_contains = ~cnt;
            add_clause(t_eq_empty, not_contains, mk_seq_eq(t, xsy));
        }
        {
            auto rhs = ~cnt;
            auto third = mk_eq(i, mk_len(x));
            add_clause(t_eq_empty, rhs, third);
        }
        add_clause(s_eq_empty, mk_eq(s, mk_concat(s_head, s_tail)));
        add_clause(s_eq_empty, ~cnt2);
    }


    /*
      let r = replace(u, s, t)

  
      - if s is empty, the result is to prepend t to u; 
      - if s does not occur in u then the result is u.

      s = "" => r = t+u
      u = "" => s = "" or r = u
      ~contains(u,s) => r = u
  
      tightest_prefix(s, x)
      contains(u, s) => r = xty & u = xsy
      ~contains(u, s) => r = u

    */
    void axioms::replace_axiom(expr* r) {
        expr* _u = nullptr, *_s = nullptr, *_t = nullptr;
        VERIFY(seq.str.is_replace(r, _u, _s, _t));
        auto u = purify(_u);
        auto s = purify(_s);
        auto t = purify(_t);
        expr_ref x  = m_sk.mk_indexof_left(u, s);
        expr_ref y  = m_sk.mk_indexof_right(u, s);
        expr_ref xty = mk_concat(x, t, y);
        expr_ref xsy = mk_concat(x, s, y);
        expr_ref u_emp = mk_eq_empty(u);
        expr_ref s_emp = mk_eq_empty(s);
        expr_ref cnt = expr_ref(seq.str.mk_contains(u, s), m);
        {
            expr_ref s_non_empty = ~s_emp;
            add_clause(s_non_empty, mk_seq_eq(r, mk_concat(t, u)));
        }
        {
            expr_ref u_non_empty = ~u_emp;
            add_clause(u_non_empty, s_emp, mk_seq_eq(r, u));
        }
        add_clause(cnt,  mk_seq_eq(r, u));
        {
            expr_ref not_contains = ~cnt;
            add_clause(not_contains, u_emp, s_emp, mk_seq_eq(u, xsy));
        }
        {
            auto lhs = ~cnt;
            auto fourth = mk_seq_eq(r, xty);
            add_clause(lhs, u_emp, s_emp, fourth);
        }
        tightest_prefix(s, x);
    }

    /*
      let e = at(s, i)

      0 <= i < len(s) -> s = xey & len(x) = i & len(e) = 1
      i < 0 \/ i >= len(s) -> e = empty

    */
    void axioms::at_axiom(expr* e) {
        TRACE(seq, tout << "at-axiom: " << mk_bounded_pp(e, m) << "\n";);
        expr* _s = nullptr, *_i = nullptr;
        VERIFY(seq.str.is_at(e, _s, _i));
        auto s = purify(_s);
        auto i = purify(_i);
        expr_ref zero(a.mk_int(0), m);
        expr_ref one(a.mk_int(1), m);
        expr_ref emp(seq.str.mk_empty(e->get_sort()), m);
        expr_ref len_s = mk_len(s);
        expr_ref i_ge_0 = mk_ge(i, 0);
        expr_ref i_ge_len_s = mk_ge(mk_sub(i, mk_len(s)), 0);
        expr_ref len_e = mk_len(e);

        rational iv;
        // Large numeral indices use the symbolic split instead of expanding every preceding element.
        if (a.is_numeral(i, iv) && iv.is_unsigned() && iv <= 1024) {
            expr_ref_vector es(m);
            expr_ref nth(m);
            unsigned k = iv.get_unsigned();
            for (unsigned j = 0; j <= k; ++j) {
                es.push_back(seq.str.mk_unit(mk_nth(s, j)));
            }
            nth = es.back();
            es.push_back(m_sk.mk_tail(s, i));
            {
                expr_ref i_lt_0 = ~i_ge_0;
                add_clause(i_lt_0, i_ge_len_s, mk_seq_eq(s, seq.str.mk_concat(es, e->get_sort())));
            }
            {
                auto lhs = ~i_ge_0;
                auto third = mk_seq_eq(nth, e);
                add_clause(lhs, i_ge_len_s, third);
            }
        }
        else {
            expr_ref x =     m_sk.mk_pre(s, i);
            expr_ref y =     m_sk.mk_tail(s, i);
            expr_ref xey   = mk_concat(x, e, y);
            expr_ref len_x = mk_len(x);
            {
                expr_ref i_lt_0 = ~i_ge_0;
                add_clause(i_lt_0, i_ge_len_s, mk_seq_eq(s, xey));
            }
            {
                auto lhs = ~i_ge_0;
                auto third = mk_eq(i, len_x);
                add_clause(lhs, i_ge_len_s, third);
            }
        }

        add_clause(i_ge_0, mk_eq(e, emp));
        {
            auto lhs = ~i_ge_len_s;
            auto rhs = mk_eq(e, emp);
            add_clause(lhs, rhs);
        }
        {
            expr_ref i_lt_0 = ~i_ge_0;
            add_clause(i_lt_0, i_ge_len_s, mk_eq(one, len_e));
        }
        add_clause(mk_le(len_e, 1));
    }


    /**
       i >= 0 i < len(s) => unit(nth_i(s, i)) = at(s, i)
       nth_i(unit(nth_i(s, i)), 0) = nth_i(s, i)
    */

    void axioms::nth_axiom(expr* e) {
        expr* s = nullptr, *i = nullptr;
        rational n;
        zstring str;
        VERIFY(seq.str.is_nth_i(e, s, i));
        if (seq.str.is_string(s, str) && a.is_numeral(i, n) && 
            n.is_unsigned() && n.get_unsigned() < str.length()) {
            app_ref ch(seq.str.mk_char(str[n.get_unsigned()]), m);
            add_clause(mk_eq(ch, e));
        }
        else {
            expr_ref zero(a.mk_int(0), m);
            expr_ref i_ge_0 =     mk_ge(i, 0);
            expr_ref i_ge_len_s = mk_ge(mk_sub(i, mk_len(s)), 0);
            // at(s,i) = [nth(s,i)]
            expr_ref rhs(s, m);
            expr_ref lhs(seq.str.mk_unit(e), m);
            if (!seq.str.is_at(s) || zero != i) rhs = seq.str.mk_at(s, i);
            m_rewrite(rhs);
            expr_ref i_lt_0 = ~i_ge_0;
            add_clause(i_lt_0, i_ge_len_s, mk_eq(lhs, rhs));
        }
    }


    void axioms::itos_axiom(expr* e) {
        expr* n = nullptr;
        TRACE(seq, tout << mk_pp(e, m) << "\n";);
        VERIFY(seq.str.is_itos(e, n));

        // itos(n) = "" <=> n < 0
        expr_ref zero(a.mk_int(0), m);
        expr_ref eq1 = expr_ref(seq.str.mk_is_empty(e), m);
        expr_ref ge0 = mk_ge(n, 0);
        // n >= 0 => itos(n) != ""
        // itos(n) = "" or n >= 0
        {
            expr_ref nonempty = ~eq1;
            add_clause(nonempty, ~ge0);
        }
        add_clause(eq1, ge0);
        add_clause(mk_ge(mk_len(e), 0));
    
        // n >= 0 => stoi(itos(n)) = n
        app_ref stoi(seq.str.mk_stoi(e), m);
        expr_ref eq = mk_eq(stoi, n);
        add_clause(~ge0, eq);
        m_set_phase(eq);

        // itos(n) does not start with "0" when n > 0
        // n = 0 or at(itos(n),0) != "0"
        // alternative: n >= 0 => itos(stoi(itos(n))) = itos(n)
        expr_ref zs(seq.str.mk_string("0"), m);
        m_rewrite(zs);
        expr_ref eq0 = mk_eq(n, zero);
        expr_ref at0 = mk_eq(seq.str.mk_at(e, zero), zs);
        add_clause(eq0, ~at0);
        {
            expr_ref nonzero = ~eq0;
            add_clause(nonzero, mk_eq(e, zs));
        }
    }

    void axioms::mk_itos_coherence_clause(expr* e, rational const& value, expr_ref_vector& clause) {
        expr* n = nullptr;
        VERIFY(seq.str.is_itos(e, n));
        SASSERT(value.is_int());
        expr_ref numeral(a.mk_numeral(value, true), m);
        expr_ref word(seq.str.mk_string(value.is_neg() ? "" : value.to_string()), m);
        expr_ref equality(m_sk.mk_eq(e, word), m);
        expr_ref lower(a.mk_ge(n, numeral), m), upper(a.mk_le(n, numeral), m);
        clause.reset();
        clause.push_back(m.mk_not(lower));
        clause.push_back(m.mk_not(upper));
        clause.push_back(equality);
    }

    void axioms::ho_predicate_axiom(expr* term) {
        expr* left = to_app(term)->get_arg(0), *right = to_app(term)->get_arg(1);
        expr* f, *g, *s, *t, *i = nullptr, *j = nullptr;
        bool indexed = seq.str.is_mapi(left, f, i, s) && seq.str.is_mapi(right, g, j, t);
        if (!indexed && !(seq.str.is_map(left, f, s) && seq.str.is_map(right, g, t)))
            return;
        expr_ref normalized_f(f, m), normalized_g(g, m), offset_i(i, m), offset_j(j, m);
        if (indexed && f != g) {
            auto recover_offset = [&](expr_ref& function, expr_ref& offset) {
                if (!is_lambda(function) || to_quantifier(function)->get_num_decls() != 2)
                    return;
                expr* body = to_quantifier(function)->get_expr();
                if (!array_util(m).is_select(body) || to_app(body)->get_num_args() != 3)
                    return;
                expr* array = to_app(body)->get_arg(0);
                expr* index = to_app(body)->get_arg(1);
                expr* element = to_app(body)->get_arg(2);
                expr_free_vars array_vars(array), index_vars(index);
                if (!is_var(element) || to_var(element)->get_idx() != 0 ||
                    array_vars.contains(0) || array_vars.contains(1) || index_vars.contains(0))
                    return;
                expr_ref bound_index(m.mk_var(1, a.mk_int()), m);
                expr_ref delta(a.mk_sub(index, bound_index), m);
                m_rewrite(delta);
                expr_free_vars delta_vars(delta);
                if (delta_vars.contains(0) || delta_vars.contains(1))
                    return;
                // Undo the index shift that seq.mapi normalization moves into its lambda.
                expr_ref zero(a.mk_int(0), m);
                expr* args[] = {zero, zero};
                function = var_subst(m)(array, 2, args);
                delta = var_subst(m)(delta, 2, args);
                offset = a.mk_add(offset, delta);
                m_rewrite(offset);
            };
            recover_offset(normalized_f, offset_i);
            recover_offset(normalized_g, offset_j);
            f = normalized_f;
            g = normalized_g;
            i = offset_i;
            j = offset_j;
        }
        if (f != g)
            return;
        expr_ref_vector clause(m);
        expr_ref guard(m);
        if (seq.str.is_prefix(term)) {
            guard = seq.str.mk_prefix(s, t);
            if (indexed)
                clause.push_back(m.mk_not(m.mk_eq(i, j)));
        }
        else if (seq.str.is_suffix(term)) {
            guard = seq.str.mk_suffix(s, t);
            if (indexed) {
                expr_ref length_s(seq.str.mk_length(s), m);
                expr_ref length_t(seq.str.mk_length(t), m);
                expr_ref offset(a.mk_sub(length_t, length_s), m);
                offset = a.mk_add(j, offset);
                clause.push_back(m.mk_not(m.mk_eq(i, offset)));
            }
        }
        else if (indexed) {
            expr_ref offset(a.mk_sub(j, i), m);
            expr_ref length(seq.str.mk_length(t), m);
            expr_ref end(a.mk_add(offset, length), m);
            expr_ref source_length(seq.str.mk_length(s), m);
            expr_ref zero(a.mk_int(0), m);
            clause.push_back(m.mk_not(a.mk_ge(offset, zero)));
            clause.push_back(m.mk_not(a.mk_le(end, source_length)));
            expr_ref slice(seq.str.mk_substr(s, offset, length), m);
            guard = m.mk_eq(t, slice);
        }
        else
            guard = seq.str.mk_contains(s, t);
        clause.push_back(m.mk_not(guard));
        clause.push_back(term);
        m_add_clause(clause);
    }

    /**
       stoi(s) >= -1
       stoi("") = -1
       stoi(s) >= 0 => is_digit(nth(s,0)) 
       stoi(s) >= 0 => len(s) >= 1
    */
    void axioms::stoi_axiom(expr* e) {
        TRACE(seq, tout << mk_pp(e, m) << "\n";);
        expr_ref ge0 = mk_ge(e, 0);      
        expr* s = nullptr;
        VERIFY (seq.str.is_stoi(e, s));
        add_clause(mk_ge(e, -1));
        {
            auto _seq717_0 = seq.str.mk_stoi(seq.str.mk_empty(s->get_sort()));
            auto _seq717_1 = a.mk_int(-1);
            add_clause(mk_eq(_seq717_0, _seq717_1));
        }
//      add_clause(~mk_eq_empty(s), mk_eq(e, a.mk_int(-1)));  // s = "" => stoi(s) = -1
        expr_ref negative = ~ge0;
        add_clause(negative, is_digit(mk_nth(s, 0)));         // stoi(s) >= 0 => is_digit(nth(s,0))
        add_clause(negative, mk_ge(mk_len(s), 1));            // stoi(s) >= 0 => len(s) >= 1
    }

    /**
       stoi(s) >= -1
       stoi("") = -1
       stoi(s) >= 0 <=> s in re.range("0","9")+

       A regex-based variant of stoi_axiom: instead of tying non-negativity to the
       first character being a digit, it ties non-negativity to membership of the
       whole string in [0-9]+. Both directions of the equivalence are asserted so
       that a solver that decides membership can propagate to stoi and vice versa.
    */
    void axioms::stoi_axiom_re(expr* e) {
        TRACE(seq, tout << mk_pp(e, m) << "\n";);
        expr* s = nullptr;
        VERIFY (seq.str.is_stoi(e, s));

        // stoi(s) >= -1
        add_clause(mk_ge(e, -1));

        // Bound short conversions before a concrete argument length is chosen.
        unsigned max_length = seq.str.max_length(s);
        if (max_length <= 1)
            add_clause(mk_le(e, max_length == 0 ? -1 : 9));

        // stoi("") = -1
        {
            expr_ref empty_s(seq.str.mk_empty(s->get_sort()), m);
            expr_ref stoi_empty(seq.str.mk_stoi(empty_s), m);
            add_clause(mk_eq(stoi_empty, a.mk_int(-1)));
        }

        // stoi(s) >= 0 <=> s in [0-9]+
        {
            expr_ref zero(seq.str.mk_string("0"), m);
            expr_ref nine(seq.str.mk_string("9"), m);
            expr_ref re_digit(seq.re.mk_range(zero, nine), m);
            expr_ref re_plus(seq.re.mk_plus(re_digit), m);
            expr_ref in_re(seq.re.mk_in_re(s, re_plus), m);
            expr_ref ge0 = mk_ge(e, 0);

            add_clause(~ge0, in_re);    // stoi(s) >= 0 => s in [0-9]+
            add_clause(~in_re, ge0);    // s in [0-9]+ => stoi(s) >= 0
        }
    }


    /**

       len(s) <= k => stoi(s) = stoi(s, k)
       len(s) > 0,  is_digit(nth(s,0)) => stoi(s, 0) = digit(nth_i(s, 0))
       len(s) > 0, ~is_digit(nth(s,0)) => stoi(s, 0) = -1

       0 < i, len(s) <= i =>        stoi(s, i) = stoi(s, i - 1)
       0 < i, len(s) > i, stoi(s, i - 1) >= 0, is_digit(nth(s, i - 1)) => stoi(s, i) = 10*stoi(s, i - 1) + digit(nth_i(s, i - 1))   
       0 < i, len(s) > i, stoi(s, i - 1) < 0       => stoi(s, i) = -1
       0 < i, len(s) > i, ~is_digit(nth(s, i - 1)) => stoi(s, i) = -1

                                

       Define auxiliary function with the property:
       for 0 <= i < k
       stoi(s, i) := stoi(extract(s, 0, i+1)) 

       for 0 < i < k:
       len(s) > i  => stoi(s, i) := stoi(extract(s, 0, i))*10 + stoi(extract(s, i, 1))
       len(s) <= i => stoi(s, i) := stoi(extract(s, 0, i-1), i-1)

       for i <= i < k:
       stoi(s) > = 0, len(s) > i => is_digit(nth(s, i))     

    */
    void axioms::stoi_axiom(expr* e, unsigned k) {
        SASSERT(k > 0);
        expr* _s = nullptr;
        VERIFY (seq.str.is_stoi(e, _s));
        expr_ref s(_s, m);
        m_rewrite(s);
        auto stoi2 = [&](unsigned j) {
            expr_ref index(a.mk_int(j), m);
            return m_sk.mk("seq.stoi", s, index, a.mk_int());
        };
        auto digit = [&](unsigned j) { return mk_digit2int(mk_nth(s, j)); };
        auto is_digit_ = [&](unsigned j) { return is_digit(mk_nth(s, j)); };
        expr_ref len = mk_len(s);
        expr_ref ge0 = mk_ge(e, 0);
        expr_ref lek = mk_le(len, k);
        // len(s) <= k => stoi(s) = stoi(s, k-1)
        {
            expr_ref longer = ~lek;
            add_clause(longer, mk_eq(e, stoi2(k-1)));
        }
        // len(s) > 0, is_digit(nth(s, 0)) => stoi(s,0) = digit(s,0)
        {
            expr_ref empty = mk_le(len, 0);
            expr_ref not_digit = ~is_digit_(0);
            expr_ref value = stoi2(0);
            add_clause(empty, not_digit, mk_eq(value, digit(0)));
        }
        // len(s) > 0, ~is_digit(nth(s, 0)) => stoi(s,0) = -1
        {
            expr_ref empty = mk_le(len, 0);
            expr_ref d = is_digit_(0);
            expr_ref value = stoi2(0);
            add_clause(empty, d, mk_eq(value, a.mk_int(-1)));
        }
        for (unsigned i = 1; i < k; ++i) {

            // len(s) <= i => stoi(s, i) = stoi(s, i - 1)

            {
                expr_ref longer = ~mk_le(len, i);
                expr_ref value = stoi2(i);
                add_clause(longer, mk_eq(value, stoi2(i-1)));
            }

            // len(s) > i, stoi(s, i - 1) >= 0, is_digit(nth(s, i)) => stoi(s, i) = 10*stoi(s, i - 1) + digit(i)
            // len(s) > i, stoi(s, i - 1) < 0 => stoi(s, i) = -1
            // len(s) > i, ~is_digit(nth(s, i)) => stoi(s, i) = -1

            {
                expr_ref short_enough = mk_le(len, i);
                expr_ref previous_negative = ~mk_ge(stoi2(i-1), 0);
                expr_ref not_digit = ~is_digit_(i);
                expr_ref value = stoi2(i);
                expr_ref lhs(a.mk_int(10), m);
                auto rhs = stoi2(i - 1);
                expr_ref scaled(a.mk_mul(lhs, rhs), m);
                add_clause(short_enough, previous_negative, not_digit, mk_eq(value, a.mk_add(scaled, digit(i))));
            }
            {
                expr_ref short_enough = mk_le(len, i);
                expr_ref d = is_digit_(i);
                expr_ref value = stoi2(i);
                add_clause(short_enough, d, mk_eq(value, a.mk_int(-1)));
            }
            {
                expr_ref short_enough = mk_le(len, i);
                expr_ref previous_nonnegative = mk_ge(stoi2(i-1), 0);
                {
                    auto lhs = stoi2(i);
                    expr_ref rhs(a.mk_int(-1), m);
                    add_clause(short_enough, previous_nonnegative, mk_eq(lhs, rhs));
                }
            }

            // stoi(s) >= 0, i < len(s) => is_digit(nth(s, i))

            {
                expr_ref negative = ~ge0;
                expr_ref short_enough = mk_le(len, i);
                add_clause(negative, short_enough, is_digit_(i));
            }
        }
        // Keep interpreted conversions on their existing axiom path.
        if (is_uninterp_const(_s)) {
            for (unsigned i = 0; i < k; ++i) {
                expr_ref negative = ~ge0;
                expr_ref short_enough = mk_le(len, i);
                expr_ref d = digit(i);
                add_clause(negative, short_enough, mk_ge(d, 0));
                add_clause(negative, short_enough, mk_le(d, 9));
            }
        }
    }

    void axioms::ubv2s_axiom(expr* b, unsigned k) {
        expr_ref ge10k(m), ge10k1(m), eq(m);
        bv_util bv(m);
        sort* bv_sort = b->get_sort();
        rational pow(1);
        for (unsigned i = 0; i < k; ++i)
            pow *= 10;
        ge10k = bv.mk_ule(bv.mk_numeral(pow, bv_sort), b);        
        ge10k1 = bv.mk_ule(bv.mk_numeral(pow * 10, bv_sort), b);
        unsigned sz = bv.get_bv_size(b);
        expr_ref_vector es(m);
        expr_ref bb(b, m), ten(bv.mk_numeral(10, sz), m);
        rational p(1);
        for (unsigned i = 0; i <= k; ++i) {
            if (p > 1)
                bb = bv.mk_bv_udiv(b, bv.mk_numeral(p, bv_sort));
            es.push_back(seq.str.mk_unit(m_sk.mk_ubv2ch(bv.mk_bv_urem(bb, ten))));
            p *= 10;
        }
        es.reverse();
        {
            auto _seq804_0 = seq.str.mk_ubv2s(b);
            auto _seq804_1 = seq.str.mk_concat(es, seq.str.mk_string_sort());
            eq = m.mk_eq(_seq804_0, _seq804_1);
        }
        SASSERT(pow < rational::power_of_two(sz));
        if (k == 0)
            add_clause(ge10k1, eq);
        else if (pow * 10 >= rational::power_of_two(sz))
            add_clause(~ge10k, eq);
        else 
            add_clause(~ge10k, ge10k1, eq);
    }

    /*
    * 1 <= len(ubv2s(b)) <= k, where k is min such that 10^k > 2^sz
    */
    void axioms::ubv2s_len_axiom(expr* b) {
        bv_util bv(m);
        sort* bv_sort = b->get_sort();
        unsigned sz = bv.get_bv_size(bv_sort);
        unsigned k = 1;
        rational pow(10);
        while (pow <= rational::power_of_two(sz))
            ++k, pow *= 10;
        expr_ref len(seq.str.mk_length(seq.str.mk_ubv2s(b)), m);
        expr_ref ge(a.mk_ge(len, a.mk_int(1)), m);
        expr_ref le(a.mk_le(len, a.mk_int(k)), m);
        add_clause(le);
        add_clause(ge);
    }

    /*
    *   len(ubv2s(b)) = k => 10^k-1 <= b < 10^{k}   k > 1
    *   len(ubv2s(b)) = 1 =>  b < 10^{1}   k = 1
    *   len(ubv2s(b)) >= k => is_digit(nth(ubv2s(b), 0)) & ... & is_digit(nth(ubv2s(b), k-1))
    */
    void axioms::ubv2s_len_axiom(expr* b, unsigned k) {
        expr_ref ge10k(m), ge10k1(m), eq(m), is_digit(m);
        expr_ref ubvs(seq.str.mk_ubv2s(b), m);
        expr_ref len(seq.str.mk_length(ubvs), m);
        expr_ref ge_len(a.mk_ge(len, a.mk_int(k)), m);
        bv_util bv(m);
        sort* bv_sort = b->get_sort();
        unsigned sz = bv.get_bv_size(bv_sort);
        rational pow(1);
        for (unsigned i = 1; i < k; ++i)
            pow *= 10;

        if (pow >= rational::power_of_two(sz)) {
            expr_ref ge(a.mk_ge(len, a.mk_int(k)), m);
            add_clause(~ge);
            return;
        }

        ge10k = bv.mk_ule(bv.mk_numeral(pow, bv_sort), b);        
        ge10k1 = bv.mk_ule(bv.mk_numeral(pow * 10, bv_sort), b);
        eq = m.mk_eq(len, a.mk_int(k));

        if (pow * 10 < rational::power_of_two(sz)) {
            expr_ref different_length = ~eq;
            add_clause(different_length, ~ge10k1);
        }
        if (k > 1)
            add_clause(~eq, ge10k);

        for (unsigned i = 0; i < k; ++i) {
            expr* ch = seq.str.mk_nth_c(ubvs, i);
            is_digit = seq.mk_char_is_digit(ch);
            add_clause(~ge_len, is_digit);
        }
    }

    void axioms::ubv2ch_axiom(sort* bv_sort) {
        bv_util bv(m);
        expr_ref eq(m);
        unsigned sz = bv.get_bv_size(bv_sort);
        for (unsigned i = 0; i < 10; ++i) {
            {
                auto _seq876_0 = m_sk.mk_ubv2ch(bv.mk_numeral(i, sz));
                auto _seq876_1 = seq.mk_char('0' + i);
                eq = m.mk_eq(_seq876_0, _seq876_1);
            }
            add_clause(eq);
        }
    }

    /**
       Let s := itos(e)

       Relate values of e with len(s) where len(s) is bounded by k.

       |s| = 0 => e < 0

       |s| <= 1 => e < 10
       |s| <= 2 => e < 100
       |s| <= 3 => e < 1000

       |s| >= 1 => e >= 0
       |s| >= 2 => e >= 10
       |s| >= 3 => e >= 100

       There are no constraints to ensure that the string itos(e) 
       contains the valid digits corresponding to e >= 0.
       The validity of itos(e) is ensured by the following property:
       e is either of the form stoi(s) for some s, or there is a term
       stoi(itos(e)) and axiom e >= 0 => stoi(itos(e)) = e.
       Then the axioms for stoi(itos(e)) ensure that the characters of
       itos(e) are valid digits and the axiom stoi(itos(e)) = e ensures 
       these digits encode e.
       The option of constraining itos(e) digits directly does not
       seem appealing becaues it requires an order of quadratic number
       of constraints for all possible lengths of itos(e) (e.g, log_10(e)).

    */

    void axioms::itos_axiom(expr* s, unsigned k) {
        expr* e = nullptr;
        VERIFY(seq.str.is_itos(s, e));
        expr_ref len = mk_len(s);
        {
            expr_ref ge10 = mk_ge(e, 10);
            add_clause(ge10, mk_le(len, 1));
        }
        {
            expr_ref negative = mk_le(e, -1);
            add_clause(negative, mk_ge(len, 1));
        }
        rational lo(1);
        for (unsigned i = 1; i <= k; ++i) {
            lo *= rational(10);
            {
                expr_ref ge_lo = mk_ge(e, lo);
                add_clause(ge_lo, mk_le(len, i));
            }
            {
                expr_ref lt_lo = mk_le(e, lo - 1);
                add_clause(lt_lo, mk_ge(len, i + 1));
            }
        }
    }

    expr_ref axioms::is_digit(expr* ch) {
        return expr_ref(seq.mk_char_is_digit(ch), m);
    }

    expr_ref axioms::mk_digit2int(expr* ch) {
        m_ensure_digits();
        return expr_ref(m_sk.mk_digit2int(ch), m);
    }

    /**
       e1 < e2 => prefix(e1, e2) or e1 = xcy 
       e1 < e2 => prefix(e1, e2) or c < d 
       e1 < e2 => prefix(e1, e2) or e2 = xdz 
       !(e1 < e2) => prefix(e2, e1) or e2 = xdz 
       !(e1 < e2) => prefix(e2, e1) or d < c 
       !(e1 < e2) => prefix(e2, e1) or e1 = xcy 
       !(e1 = e2) or !(e1 < e2) 

       optional: 
       e1 < e2 or e1 = e2 or e2 < e1 
       !(e1 = e2) or !(e2 < e1) 
       !(e1 < e2) or !(e2 < e1)

    */
    void axioms::lt_axiom(expr* n) {
        expr* _e1 = nullptr, *_e2 = nullptr;
        VERIFY(seq.str.is_lt(n, _e1, _e2));
        auto e1 = purify(_e1);
        auto e2 = purify(_e2);
        sort* s = e1->get_sort();
        sort* char_sort = nullptr;
        VERIFY(seq.is_seq(s, char_sort));
        expr_ref lt = expr_ref(n, m);
        expr_ref gt = expr_ref(seq.str.mk_lex_lt(e2, e1), m);
        expr_ref x = m_sk.mk("str.<.x", e1, e2);
        expr_ref y = m_sk.mk("str.<.y", e1, e2);
        expr_ref z = m_sk.mk("str.<.z", e1, e2);
        expr_ref c = m_sk.mk("str.<.c", e1, e2, char_sort);
        expr_ref d = m_sk.mk("str.<.d", e1, e2, char_sort);
        expr_ref xcy = mk_concat(x, seq.str.mk_unit(c), y);
        expr_ref xdz = mk_concat(x, seq.str.mk_unit(d), z);
        expr_ref eq   = mk_eq(e1, e2);
        expr_ref pref21 = expr_ref(seq.str.mk_prefix(e2, e1), m);
        expr_ref pref12 = expr_ref(seq.str.mk_prefix(e1, e2), m);
        expr_ref e1xcy = mk_eq(e1, xcy);
        expr_ref e2xdz = mk_eq(e2, xdz);
        expr_ref ltcd = expr_ref(seq.mk_lt(c, d), m);
        expr_ref ltdc = expr_ref(seq.mk_lt(d, c), m);
        add_clause(~lt, pref12, e2xdz);
        add_clause(~lt, pref12, e1xcy);
        add_clause(~lt, pref12, ltcd);
        add_clause(lt, pref21, e1xcy);
        add_clause(lt, pref21, ltdc);
        add_clause(lt, pref21, e2xdz);
        {
            expr_ref distinct = ~eq;
            add_clause(distinct, ~lt);
        }
        add_clause(eq, lt, gt); 
    }

    /**
       e1 <= e2 <=> e1 < e2 or e1 = e2
    */
    void axioms::le_axiom(expr* n) {
        expr* e1 = nullptr, *e2 = nullptr;
        VERIFY(seq.str.is_le(n, e1, e2));
        expr_ref lt = expr_ref(seq.str.mk_lex_lt(e1, e2), m);
        expr_ref le = expr_ref(n, m);
        expr_ref eq = mk_eq(e1, e2);
        add_clause(~le, lt, eq);
        add_clause(~eq, le);
        add_clause(~lt, le);
    }

    /**
       is_digit(e) <=> to_code('0') <= to_code(e) <= to_code('9')
    */
    void axioms::is_digit_axiom(expr* n) {
        expr* e = nullptr;
        VERIFY(seq.str.is_is_digit(n, e)); 
        expr_ref is_digit = expr_ref(n, m);
        expr_ref to_code(seq.str.mk_to_code(e), m);
        expr_ref ge0 = mk_ge(to_code, (unsigned)'0');
        expr_ref le9 = mk_le(to_code, (unsigned)'9');
        add_clause(~is_digit, ge0);
        add_clause(~is_digit, le9);
        expr_ref below_digit_range = ~ge0;
        add_clause(is_digit, below_digit_range, ~le9);
    }

    /**
       len(e) = 1 => 0 <= to_code(e) <= max_code
       len(e) = 1 => from_code(to_code(e)) = e
       len(e) != 1 => to_code(e) = -1
    */
    void axioms::str_to_code_axiom(expr* n) {
        expr* e = nullptr;
        VERIFY(seq.str.is_to_code(n, e));
        auto _seq1019_0 = mk_len(e);
        auto _seq1019_1 = a.mk_int(1);
        expr_ref len_is1 = mk_eq(_seq1019_0, _seq1019_1);
        {
            expr_ref length_not_one = ~len_is1;
            add_clause(length_not_one, mk_ge(n, 0));
        }
        {
            auto lhs = ~len_is1;
            auto rhs = mk_le(n, seq.max_char());
            add_clause(lhs, rhs);
        }
        {
            auto lhs = ~len_is1;
            auto rhs = mk_eq(n, seq.mk_char2int(mk_nth(e, 0)));
            add_clause(lhs, rhs);
        }
        if (!seq.str.is_from_code(e)) {
            auto lhs = ~len_is1;
            auto rhs = mk_eq(e, seq.str.mk_from_code(n));
            add_clause(lhs, rhs);
        }
        add_clause(len_is1, mk_eq(n, a.mk_int(-1)));
    }

    /**
       0 <= e <= max_char => len(from_code(e)) = 1
       0 <= e <= max_char => to_code(from_code(e)) = e
       e < 0 or e > max_char => len(from_code(e)) = ""
    */
    void axioms::str_from_code_axiom(expr* n) {
        expr* e = nullptr;
        VERIFY(seq.str.is_from_code(n, e)); 
        expr_ref ge = mk_ge(e, 0);
        expr_ref le = mk_le(e, seq.max_char());
        expr_ref emp = expr_ref(seq.str.mk_is_empty(n), m);
        {
            auto _seq1039_0 = mk_len(n);
            auto _seq1039_1 = a.mk_int(1);
            expr_ref negative = ~ge;
            expr_ref too_large = ~le;
            add_clause(negative, too_large, mk_eq(_seq1039_0, _seq1039_1));
        }
        if (!seq.str.is_to_code(e)) {
            auto lhs = ~ge;
            auto rhs = ~le;
            auto third = mk_eq(seq.str.mk_to_code(n), e);
            add_clause(lhs, rhs, third);
        }
        add_clause(ge, emp);
        add_clause(le, emp);
    }

    /**
     * Assume that r has the property that if r accepts string p
     * then r does *not* accept any suffix of p. It is conceptually easy to 
     * convert a deterministic automaton for a regex to a suffix blocking acceptor
     * by removing outgoing edges from accepting states and redirecting them
     * to a sink. Alternative, introduce a different string membership predicate that is 
     * prefix sensitive. 
     *
     * Let e = replace_re(s, r, t)
     * Then a claim is that the following axioms suffice to encode str.replace_re
     * 
     * s = "" => e = t
     * r = "" => e = s + t
     * s not in .*r.* => e = t
     * s = x + y + [z] + u & y + [z] in r & x + y not in .*r.* => e = x + t + u
     */
    void axioms::replace_re_axiom(expr* e) {
        expr* s = nullptr, *r = nullptr, *t = nullptr;
        VERIFY(seq.str.is_replace_re(e, s, r, t)); 
        throw default_exception("no support for replace-re");
    }

    // A basic strategy for supporting replace_all and other
    // similar functions is to use recursive relations.
    // Then the features for recursive functions that allow expanding definitions
    // using iterative deepening can be re-used.
    //
    // create recursive relation 'ra' with properties:
    // ra(i, j, s, p, t, r) <- len(s) = i && len(r) = j
    // ra(i, j, s, p, t, r) <- len(s) > i = 0 && p = "" && r = t + s
    // ra(i, j, s, p, t, r) <- len(s) > i && p != "" && s = extract(s, 0, i) + p + extract(s, i + len(p), len(s)) && r = extract(r, 0, i) + t + extract(r, i + len(p), len(r)) && ra(i + len(p), j + len(t), s, p, t, r)
    // ra(i, s, p, t, r) <- ~prefix(p, extract(s, i, len(s)) && at(s,i) = at(r,j) && ra(i + 1, j + 1, s, p, t, r)
    // which amounts to:
    //
    //
    // Then assert
    // ra(s, p, t, replace_all(s, p, t))
    //
    void axioms::replace_all_axiom(expr* r) {
        expr* s = nullptr, *p = nullptr, *t = nullptr;
        VERIFY(seq.str.is_replace_all(r, s, p, t)); 
        recfun::util rec(m);
        recfun::decl::plugin& plugin = rec.get_plugin();
        recfun_replace replace(m);
        sort* srt = s->get_sort();
        sort* domain[4] = { srt, srt, srt, srt };
        auto d = plugin.ensure_def(symbol("ra"), 4, domain, m.mk_bool_sort(), true);
        func_decl* ra = d.get_def()->get_decl();
        (void)ra;
        sort* isrt = a.mk_int();
        var_ref vi(m.mk_var(5, isrt), m);
        var_ref vj(m.mk_var(4, isrt), m);
        var_ref vs(m.mk_var(3, srt), m);
        var_ref vp(m.mk_var(2, srt), m);
        var_ref vt(m.mk_var(1, srt), m);
        var_ref vr(m.mk_var(0, srt), m);
        var* vars[6] = { vi, vj, vs, vp, vt, vr };
        (void)vars;
        expr_ref len_s(seq.str.mk_length(vs), m);
        expr_ref len_r(seq.str.mk_length(vr), m);
        expr_ref test1(m.mk_eq(len_s, vi), m);
        expr_ref branch1(m.mk_eq(len_r, vj), m);
        auto _seqt0 = a.mk_gt(len_s, vi);
        auto _seqt1 = m.mk_eq(vi, a.mk_int(0));
        auto _seqt2 = seq.str.mk_is_empty(vp);
        expr_ref test2(m.mk_and(_seqt0, _seqt1, _seqt2), m);
        expr_ref branch2(m.mk_eq(vr, seq.str.mk_concat(vt, vs)), m);
        throw default_exception("no support for replace-all");
#if 0
        expr_ref test3(, m);
        expr_ref s1(m_sk.mk_prefix_inv(vp, vs), m);
        expr_ref r1(m_sk.mk_prefix_inv(vp, vr), m);
        expr* args1[4] = { s1, vp, vt, r1 };
        expr_ref branch3(m.mk_and(m.mk_eq(seq.str.mk_concat(vp, s1), vs), 
                                  m.mk_eq(seq.str.mk_concat(vr, r1), vr),
                                  m.mk_app(ra, 4, args1)
                                  ), m);
        expr_ref s0(m), r0(m);
        m_sk.decompose(vs, s0, s1);
        m_sk.decompose(vr, r0, r1);
        expr* args2[4] = { s1, vp, vt, r1 };
        expr_ref branch4(m.mk_and(m.mk_eq(vs, seq.str.mk_concat(s0, s1)), 
                                  m.mk_eq(vr, seq.str.mk_concat(s0, r1)),
                                  m.mk_app(ra, 4, args2)), m);
        // s = [s0] + s' && r = [s0] + r' && ra(s', p, t, r')

        expr_ref body(m.mk_ite(test1, branch1, m.mk_ite(test2, branch2, m.mk_ite(test3, branch3, branch4))), m);        
        plugin.set_definition(replace, d, true, 4, vars, body);
        expr* args3[4] = { s, p, t, r };
        expr_ref lit(m.mk_app(ra, 4, args3), m);
        add_clause(lit);
#endif
    }

    void axioms::replace_re_all_axiom(expr* e) {
        expr* s = nullptr, *p = nullptr, *t = nullptr;
        VERIFY(seq.str.is_replace_re_all(e, s, p, t)); 
        throw default_exception("no support for replace-re-all");
    }



    /**
       Unit is injective:

       u = inv-unit(unit(u)) 
    */

    void axioms::unit_axiom(expr* n) {
        expr* u = nullptr;
        VERIFY(seq.str.is_unit(n, u));
        add_clause(mk_eq(u, m_sk.mk_unit_inv(n)));
    }

    /**
       let e = s^n

       n <= 0    => e = empty
       s = empty => e = empty
       n > 0     => len(e) = n * len(s)
       n > 0 and s != empty => n <= len(e)

       The last axiom is implied by the previous one, but it is linear and
       therefore bounds the exponent even when len(s) is not fixed.
       The unfolding into a concatenation is only added on demand, see power_unfold_axiom.
    */
    void axioms::power_axiom(expr* e) {
        expr* s = nullptr, *n = nullptr;
        VERIFY(seq.str.is_power(e, s, n));
        expr_ref emp(seq.str.mk_empty(e->get_sort()), m);
        expr_ref n_ge_1 = mk_ge(n, 1);
        expr_ref len_e = mk_len(e);
        add_clause(n_ge_1, mk_eq(e, emp));
        {
            auto lhs = ~mk_eq(s, emp);
            auto rhs = mk_eq(e, emp);
            add_clause(lhs, rhs);
        }
        {
            expr_ref n_lt_1 = ~n_ge_1;
            add_clause(n_lt_1, mk_eq(len_e, a.mk_mul(n, mk_len(s))));
        }
        {
            expr_ref n_lt_1 = ~n_ge_1;
            expr_ref s_empty = mk_eq(s, emp);
            add_clause(n_lt_1, s_empty, mk_ge_e(len_e, n));
        }
    }

    /**
       n = j => s^n = s ++ .. ++ s (j copies), for 1 <= j <= k

       The length limit of e bounds n by k, so the cases are exhaustive at
       the current unfolding depth.
    */
    void axioms::power_unfold_axiom(expr* e, unsigned k) {
        expr* s = nullptr, *n = nullptr;
        VERIFY(seq.str.is_power(e, s, n));
        expr_ref pow(s, m);
        rational v;
        // a known exponent only needs the case it matches
        if (a.is_numeral(n, v)) {
            if (!v.is_pos() || v > rational(k))
                return;
            for (unsigned j = 1; j < v.get_unsigned(); ++j)
                pow = mk_concat(s, pow);
            add_clause(mk_seq_eq(e, pow));
            return;
        }
        for (unsigned j = 1; j <= k; ++j) {
            expr_ref n_ne_j = ~mk_eq(n, a.mk_int(j));
            add_clause(n_ne_j, mk_seq_eq(e, pow));
            pow = mk_concat(s, pow);
        }
    }

    /**
       suffix(s, t):
       - the sequence s is a suffix of t.

       Positive case is handled by the solver when the atom is asserted
       suffix(s, t) => t = seq.suffix_inv(s, t) + s

       Negative case is handled by axioms when the negation of the atom is asserted
       ~suffix(s, t) => len(s) > len(t) or s = y(s, t) + unit(c(s, t)) + x(s, t)
       ~suffix(s, t) => len(s) > len(t) or t = z(s, t) + unit(d(s, t)) + x(s, t)
       ~suffix(s, t) => len(s) > len(t) or c(s,t) != d(s,t)

       Symmetric axioms are provided for prefix

    */

    void axioms::suffix_axiom(expr* e) {
        expr* _s = nullptr, *_t = nullptr;
        VERIFY(seq.str.is_suffix(e, _s, _t));
        auto s = purify(_s);
        auto t = purify(_t);
        expr_ref lit = expr_ref(e, m);
        auto _seql0 = mk_len(s);
        auto _seql1 = mk_len(t);
        expr_ref s_gt_t = mk_ge(mk_sub(_seql0, _seql1), 1);
#if 0
        expr_ref x = m_sk.mk_pre(t, mk_sub(mk_len(t), mk_len(s)));
        auto _seq1182_0 = mk_len(s);
        auto _seq1182_1 = a.mk_int(1);
        expr_ref y = m_sk.mk_tail(t, mk_sub(_seq1182_0, _seq1182_1));
        add_clause(lit, s_gt_t, mk_seq_eq(t, mk_concat(x, y)));
        {
            auto _seq1184_0 = mk_len(y);
            auto _seq1184_1 = mk_len(s);
            add_clause(lit, s_gt_t, mk_eq(_seq1184_0, _seq1184_1));
        }
        add_clause(lit, s_gt_t, ~mk_eq(y, s));    
#else
        sort* char_sort = nullptr;
        VERIFY(seq.is_seq(s->get_sort(), char_sort));
        expr_ref x = m_sk.mk("seq.suffix.x", s, t);
        expr_ref y = m_sk.mk("seq.suffix.y", s, t);
        expr_ref z = m_sk.mk("seq.suffix.z", s, t);
        expr_ref c = m_sk.mk("seq.suffix.c", s, t, char_sort);
        expr_ref d = m_sk.mk("seq.suffix.d", s, t, char_sort);
        add_clause(lit, s_gt_t, mk_seq_eq(s, mk_concat(y, seq.str.mk_unit(c), x)));
        add_clause(lit, s_gt_t, mk_seq_eq(t, mk_concat(z, seq.str.mk_unit(d), x)));
        add_clause(lit, s_gt_t, ~mk_eq(c, d));
#endif
    }

    void axioms::prefix_axiom(expr* e) {
        expr* _s = nullptr, *_t = nullptr;
        VERIFY(seq.str.is_prefix(e, _s, _t));
        auto s = purify(_s);
        auto t = purify(_t);
        expr_ref lit = expr_ref(e, m);
        auto _seql0 = mk_len(s);
        auto _seql1 = mk_len(t);
        expr_ref s_gt_t = mk_ge(mk_sub(_seql0, _seql1), 1);
#if 0
        expr_ref x = m_sk.mk_pre(t, mk_len(s));    auto _seq1241_0 = mk_len(t);
    auto _seq1241_1 = mk_len(s);
    auto _seq1209_0 = mk_sub(_seq1241_0, _seq1241_1);
    auto _seq1209_1 = a.mk_int(1);
    expr_ref y = m_sk.mk_tail(t, mk_sub(_seq1209_0, _seq1209_1));
        add_clause(lit, s_gt_t, mk_seq_eq(t, mk_concat(x, y)));
        {
            auto _seq1211_0 = mk_len(x);
            auto _seq1211_1 = mk_len(s);
            add_clause(lit, s_gt_t, mk_eq(_seq1211_0, _seq1211_1));
        }
        add_clause(lit, s_gt_t, ~mk_eq(x, s));

#else
        sort* char_sort = nullptr;
        VERIFY(seq.is_seq(s->get_sort(), char_sort));
        expr_ref x = m_sk.mk("seq.prefix.x", s, t);
        expr_ref y = m_sk.mk("seq.prefix.y", s, t);
        expr_ref z = m_sk.mk("seq.prefix.z", s, t);
        expr_ref c = m_sk.mk("seq.prefix.c", s, t, char_sort);
        expr_ref d = m_sk.mk("seq.prefix.d", s, t, char_sort);
        add_clause(lit, s_gt_t, mk_seq_eq(s, mk_concat(x, seq.str.mk_unit(c), y)));
        add_clause(lit, s_gt_t, mk_seq_eq(t, mk_concat(x, seq.str.mk_unit(d), z)));
        add_clause(lit, s_gt_t, ~mk_eq(c, d));
#endif
    }

    /***
        let n = len(x)
        - len(a ++ b) = len(a) + len(b) if x = a ++ b
        - len(unit(u)) = 1              if x = unit(u)
        - len(extract(x, o, l)) = l     if len(x) >= o + l etc
        - len(str) = str.length()       if x = str
        - len(empty) = 0                if x = empty
        - len(int.to.str(i)) >= 1       if x = int.to.str(i) and more generally if i = 0 then 1 else 1+floor(log(|i|))
        - len(x) >= 0                   otherwise
    */
    void axioms::length_axiom(expr* n) {
        expr* x = nullptr, * y = nullptr, * offs = nullptr, * l = nullptr;
        VERIFY(seq.str.is_length(n, x));
        if (seq.str.is_extract(x, y, offs, l)) {
            // len(extract(y, o, l)) = l if len(y) >= o + l, o >= 0, l >= 0
            // len(extract(y, o, l)) = 0 if o < 0 or l <= 0 or len(y) < o
            // len(extract(y, o, l)) = len(y) - o if o <= len(y) < o + l
            expr_ref len_y(mk_len(y), m);
            expr_ref z(a.mk_int(0), m);
            expr_ref y_ge_l = mk_ge(a.mk_sub(len_y, a.mk_add(offs, l)), 0);
            expr_ref y_ge_o = mk_ge(a.mk_sub(len_y, offs), 0); 
            expr_ref offs_ge_0 = mk_ge(offs, 0);
            expr_ref l_ge_0 = mk_ge(l, 0);
            
            {
                expr_ref offs_lt_0 = ~offs_ge_0;
                expr_ref l_lt_0 = ~l_ge_0;
                expr_ref y_lt_l = ~y_ge_l;
                add_clause(offs_lt_0, l_lt_0, y_lt_l, mk_eq(n, l));
            }
            add_clause(offs_ge_0, mk_eq(n, z));
            add_clause(l_ge_0, mk_eq(n, z));
            add_clause(y_ge_o, mk_eq(n, z));
            {
                expr_ref offs_lt_0 = ~offs_ge_0;
                expr_ref y_lt_o = ~y_ge_o;
                add_clause(offs_lt_0, y_lt_o, y_ge_l, mk_eq(n, a.mk_sub(len_y, offs)));
            }
        }
        else if (seq.str.is_unit(x) ||
            seq.str.is_empty(x) ||
            seq.str.is_concat(x) ||
            seq.str.is_string(x)) {
            expr_ref len(n, m);
            m_rewrite(len);
            SASSERT(m.limit().is_canceled() || n != len);
            add_clause(mk_eq(len, n));
        }
        else {
            add_clause(mk_ge(n, 0));
        }
    }


    /**
       ~contains(a, b) => ~prefix(b, a)
       ~contains(a, b) => ~contains(tail(a), b) 
       a = empty => tail(a) = empty
       ~(a = empty) => a = head + tail 
    */
    void axioms::unroll_not_contains(expr* e) {
        expr_ref head(m), tail(m);
        expr* a = nullptr, *b = nullptr;
        VERIFY(seq.str.is_contains(e, a, b));
        m_sk.decompose(a, head, tail);
        expr_ref pref(seq.str.mk_prefix(b, a), m);
        expr_ref postf(seq.str.mk_contains(tail, b), m);
        expr_ref emp = mk_eq_empty(a);
        expr_ref cnt = expr_ref(e, m);
        add_clause(cnt, ~pref);
        add_clause(cnt, emp, ~postf);
        {
            expr_ref non_empty = ~emp;
            add_clause(non_empty, mk_eq_empty(tail));
        }
        add_clause(emp, mk_eq(a, seq.str.mk_concat(head, tail)));
        expr* s, *idx;
        if (m_sk.is_tail(tail, s, idx))
            add_clause(emp, mk_ge_e(mk_len(s), idx));
    }

    expr_ref axioms::length_limit(expr* s, unsigned k) {
        expr_ref bound_tracker = m_sk.mk_length_limit(s, k);
        expr* s0 = nullptr, *n = nullptr;
        // the unfolding of a power is bounded by its exponent, not by its length
        if (seq.str.is_power(s, s0, n)) {
            expr_ref not_bound_tracker = ~bound_tracker;
            add_clause(not_bound_tracker, mk_le(n, k));
            return bound_tracker;
        }
        if (seq.str.is_stoi(s, s0)) 
            s = s0;
        expr_ref not_bound_tracker = ~bound_tracker;
        add_clause(not_bound_tracker, mk_le(mk_len(s), k));
        return bound_tracker;
    }


}
