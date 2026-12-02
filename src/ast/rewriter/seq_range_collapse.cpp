/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    seq_range_collapse.cpp

Abstract:

    Implementation of regex <-> range_predicate translation for the
    boolean-combination-of-ranges fragment. See header for the recognized
    grammar and the canonical regex AST emitted by materialization.

Authors:

    Margus Veanes (veanes) 2026

--*/

#include "ast/rewriter/seq_range_collapse.h"

namespace seq {

    // The character of a one-character string literal.  The literal is read
    // in place, where str.is_string(e, s) would copy it.
    static bool is_char_literal(seq_util& u, expr* e, unsigned& c) {
        if (!u.str.is_string(e))
            return false;
        zstring const& s = to_app(e)->get_decl()->get_parameter(0).get_zstring();
        if (s.length() != 1)
            return false;
        c = s[0];
        return true;
    }

    // Cofactor guard `guard` (a Boolean over the character variable v0 = (:var 0)) ->
    // the canonical range_predicate (union of ranges) of the characters satisfying it.
    // Returns false on a construct outside {true,false,and,or,not,=,char.<=} over v0.
    bool guard_to_range_predicate(seq_util& u, expr* v0, expr* guard, range_predicate& out) {
        ast_manager& m = u.get_manager();
        unsigned maxc = u.max_char();
        expr* a = nullptr, * b = nullptr;
        unsigned c = 0;
        if (m.is_true(guard)) {
            out = range_predicate::top(maxc);
            return true;
        }
        if (m.is_false(guard)) {
            out = range_predicate::empty(maxc);
            return true;
        }
        if (m.is_eq(guard, a, b)) {
            if (a == v0 && u.is_const_char(b, c)) {
                out = range_predicate::singleton(c, maxc);
                return true;
            }
            if (b == v0 && u.is_const_char(a, c)) {
                out = range_predicate::singleton(c, maxc);
                return true;
            }
            return false;
        }
        if (u.is_char_le(guard, a, b)) {
            if (b == v0 && u.is_const_char(a, c)) {
                out = range_predicate::range(c, maxc, maxc);
                return true;
            }
            if (a == v0 && u.is_const_char(b, c)) {
                out = range_predicate::range(0, c, maxc);
                return true;
            }
            return false;
        }
        if (m.is_not(guard, a)) {
            range_predicate s(maxc);
            if (!guard_to_range_predicate(u, v0, a, s))
                return false;
            out = ~s;
            return true;
        }
        if (m.is_and(guard)) {
            out = range_predicate::top(maxc);
            for (expr *arg : *to_app(guard)) {
                range_predicate s(maxc);
                if (!guard_to_range_predicate(u, v0, arg, s))
                    return false;
                out = out & s;
            }
            return true;
        }
        if (m.is_or(guard)) {
            out = range_predicate::empty(maxc);
            for (expr *arg : *to_app(guard)) {
                range_predicate s(maxc);
                if (!guard_to_range_predicate(u, v0, arg, s))
                    return false;
                out = out | s;
            }
            return true;
        }
        return false;
    }

    namespace {

        // Bounds on the character classes that regex_to_range_predicate
        // converts.  seq_rewriter tries to convert both arguments of every
        // union and intersection it builds, and it keeps a class with n
        // ranges as a right-nested union of depth about n.  Without a bound,
        // each union built on top of a large class would convert the whole
        // class again, so that building a class with n ranges one range at a
        // time takes cubic time.  A larger class is rejected in constant time
        // by its depth, and the node budget bounds the work on bushy or
        // shared terms.
        const unsigned max_class_depth = 128;
        const unsigned max_class_nodes = 512;

        class class_converter {
            seq_util&      u;
            unsigned const m_max_char;
            unsigned       m_budget;

            bool extract_char(expr* e, unsigned& c) const {
                if (u.is_const_char(e, c))
                    return true;
                expr* inner = nullptr;
                if (u.str.is_unit(e, inner) && u.is_const_char(inner, c))
                    return true;
                return is_char_literal(u, e, c);
            }

            static void append(range_predicate const& p, range_predicate::ranges_t& acc) {
                for (auto const& rg : p.ranges())
                    acc.push_back(rg);
            }

            bool collect_diff(expr* a, expr* b, range_predicate::ranges_t& acc) {
                range_predicate pa(m_max_char), pb(m_max_char);
                if (!convert(a, pa) || !convert(b, pb))
                    return false;
                append(pa - pb, acc);
                return true;
            }

            // Collects the conjuncts of r along nested intersections: pos is
            // the intersection of the conjuncts that are classes, neg is the
            // union of the classes whose complements are conjuncts, and
            // has_pos records that some conjunct is a class.
            bool collect_conjuncts(expr* r, range_predicate& pos, range_predicate& neg, bool& has_pos) {
                if (m_budget == 0)
                    return false;
                --m_budget;
                expr *a = nullptr, *b = nullptr;
                if (u.re.is_intersection(r, a, b))
                    return collect_conjuncts(a, pos, neg, has_pos) && collect_conjuncts(b, pos, neg, has_pos);
                range_predicate p(m_max_char);
                if (u.re.is_complement(r, a)) {
                    if (!convert(a, p))
                        return false;
                    neg = neg | p;
                    return true;
                }
                if (!convert(r, p))
                    return false;
                pos = pos & p;
                has_pos = true;
                return true;
            }

            // Appends the ranges of the character class r to acc, in no
            // particular order.  Unions are flattened into acc, so that a
            // class with n ranges is normalized by one sort instead of n
            // pairwise unions of growing predicates.
            bool collect(expr* r, range_predicate::ranges_t& acc) {
                if (m_budget == 0)
                    return false;
                --m_budget;
                auto& re = u.re;
                ast_manager& m = u.get_manager();
                if (re.is_empty(r))
                    return true;
                if (re.is_full_char(r)) {
                    acc.push_back({0u, m_max_char});
                    return true;
                }
                unsigned lo = 0, hi = 0;
                // A one-character literal (str.to_re "c") is the singleton class {c}.
                // It is also the form in which range_predicate_to_regex materializes
                // singletons (via seq_util::rex::mk_range), so recognizing it keeps
                // the collapse closed under its own output: no new term shape is
                // introduced and no rewrite can cycle.  The empty string and longer
                // literals are not character classes.
                expr* lit = nullptr;
                if (re.is_to_re(r, lit)) {
                    if (!extract_char(lit, lo) || lo > m_max_char)
                        return false;
                    acc.push_back({lo, lo});
                    return true;
                }
                expr* lo_e = nullptr;
                expr* hi_e = nullptr;
                if (re.is_range(r, lo_e, hi_e)) {
                    if (!extract_char(lo_e, lo) || !extract_char(hi_e, hi))
                        return false;
                    // An empty/inverted range [lo > hi] is the empty class.
                    if (lo <= hi && lo <= m_max_char)
                        acc.push_back({lo, hi <= m_max_char ? hi : m_max_char});
                    return true;
                }
                expr *a = nullptr, *b = nullptr;
                if (re.is_union(r, a, b))
                    return collect(a, acc) && collect(b, acc);
                if (re.is_diff(r, a, b))
                    return collect_diff(a, b, acc);
                if (re.is_intersection(r, a, b)) {
                    range_predicate p(m_max_char);
                    if (!convert_inter(a, b, p))
                        return false;
                    append(p, acc);
                    return true;
                }
                if (re.is_of_pred(r, a) && is_lambda(a)) {
                    auto q = to_quantifier(a);
                    if (q->get_num_decls() != 1)
                        return false;
                    sort* char_sort = q->get_decl_sort(0);
                    if (u.get_char_plugin().get_family_id() != char_sort->get_family_id())
                        return false;
                    expr_ref var(m.mk_var(0, char_sort), m);
                    range_predicate p(m_max_char);
                    if (!guard_to_range_predicate(u, var, q->get_expr(), p))
                        return false;
                    append(p, acc);
                    return true;
                }
                // NOTE: re.complement is intentionally NOT handled here.
                //   re.complement is the SEQUENCE-level complement: its language
                //   includes the empty string, strings of length >= 2, and any
                //   length-1 string outside the operand.  A character-class
                //   range_predicate can only describe a set of length-1 strings,
                //   so collapsing re.complement(R) to ~R (character-level
                //   complement) would change semantics whenever R is wrapped in
                //   any sequence-level context (e.g. re.diff at the top level,
                //   or membership tests).  De-Morgan equivalences and the
                //   special cases re.complement(re.empty) / re.complement(re.full)
                //   are already handled directly in seq_rewriter::mk_re_complement.
                //   A complement is only read as a conjunct of an intersection
                //   with a class (see convert_inter).
                return false;
            }

        public:
            class_converter(seq_util& u, unsigned budget = max_class_nodes) :
                u(u), m_max_char(u.max_char()), m_budget(budget) {}

            bool convert(expr* r, range_predicate& out) {
                range_predicate::ranges_t acc;
                if (!collect(r, acc))
                    return false;
                out = range_predicate::from_ranges(acc, m_max_char);
                return true;
            }

            // (re.inter a b) is a class when its conjuncts, collected along
            // nested intersections in any order, are classes and complements
            // of classes, and at least one of them is a class.  A class holds
            // sequences of length one only, so intersecting it with the
            // complement of a class B removes B from it:
            //   A & ~B1 & ... & ~Bn  =  A - (B1 | ... | Bn).
            bool convert_inter(expr* a, expr* b, range_predicate& out) {
                range_predicate pos = range_predicate::top(m_max_char);
                range_predicate neg(m_max_char);
                bool has_pos = false;
                if (!collect_conjuncts(a, pos, neg, has_pos) || !collect_conjuncts(b, pos, neg, has_pos) ||
                    !has_pos)
                    return false;
                out = pos - neg;
                return true;
            }
        };
    }

    bool regex_to_range_predicate(seq_util& u, expr* r, range_predicate& out) {
        // The range algebra only models sets of single characters over the
        // unsigned character domain [0, max_char].  Guard against any regex
        // whose element type is not a sequence of characters (e.g. a regex
        // over (Seq Int) or (Seq (Seq Char))): for such regexes the
        // re.range/re.union/... matchers below would silently fabricate a
        // character-class predicate and change semantics.  Reject them up
        // front so callers fall back to the generic regex path.
        sort* seq_sort = nullptr;
        if (!u.is_re(r, seq_sort) || !u.is_string(seq_sort))
            return false;
        if (get_depth(r) > max_class_depth)
            return false;
        class_converter conv(u);
        return conv.convert(r, out);
    }

    bool regex_inter_to_range_predicate(seq_util& u, expr* a, expr* b, range_predicate& out) {
        sort* seq_sort = nullptr;
        if (!u.is_re(a, seq_sort) || !u.is_string(seq_sort))
            return false;
        // The bounds of regex_to_range_predicate on (re.inter a b): its depth,
        // and one node of the budget for the intersection itself.
        if (std::max(get_depth(a), get_depth(b)) >= max_class_depth)
            return false;
        class_converter conv(u, max_class_nodes - 1);
        return conv.convert_inter(a, b, out);
    }

    static expr_ref mk_single_range_regex(seq_util& u, unsigned lo, unsigned hi, sort* re_sort) {
        ast_manager& m = u.get_manager();
        return expr_ref(u.re.mk_range(re_sort, lo, hi), m);
    }

    expr_ref range_predicate_to_regex(seq_util& u, range_predicate const& p, sort* seq_sort) {
        ast_manager& m = u.get_manager();
        sort* re_sort = u.re.mk_re(seq_sort);
        sort *char_sort = nullptr;
        VERIFY(u.is_seq(seq_sort, char_sort));
        if (p.is_empty())
            return expr_ref(u.re.mk_empty(re_sort), m);
        unsigned const n = p.num_ranges();
        SASSERT(n > 0);
        if (n == 1) {
            auto [lo, hi] = p[0];
            return mk_single_range_regex(u, lo, hi, re_sort);
        }
        // Build single-range AST nodes first, then sort by expression id
        // so the resulting right-associated union matches the canonical
        // id-sorted shape that seq_rewriter::merge_regex_sets expects.
        // Without this the merge algorithm produces incorrect unions
        // when it has to combine our materialized output with another
        // (id-sorted) regex set.
        //
        // An re.of_pred lambda would be more compact than a union of ranges,
        // but it was measured to be no better on a regex benchmark corpus,
        // and it is opaque to consumers that match on re.range / re.union
        // structurally.
        expr_ref_vector ranges(m);

        for (unsigned i = 0; i < n; ++i) {
            auto [lo, hi] = p[i];
            ranges.push_back(mk_single_range_regex(u, lo, hi, re_sort));
        }
        std::sort(ranges.data(), ranges.data() + ranges.size(),
                  [](expr *a, expr *b) { return a->get_id() < b->get_id(); });
        expr_ref acc(ranges.get(n - 1), m);
        for (unsigned i = n - 1; i-- > 0;)
            acc = expr_ref(u.re.mk_union(ranges.get(i), acc), m);
        return acc;
    }

    // A range as range_predicate_to_regex materializes it in a union of two
    // or more ranges: (str.to_re "c") for {c}, and (re.range "lo" "hi") for
    // lo < hi.
    static bool is_materialized_range(seq_util& u, expr* r, unsigned maxc) {
        expr* lo = nullptr, * hi = nullptr;
        unsigned l = 0, h = 0;
        if (u.re.is_to_re(r, lo))
            return is_char_literal(u, lo, l) && l <= maxc;
        return u.re.is_range(r, lo, hi) && is_char_literal(u, lo, l) && is_char_literal(u, hi, h) &&
               l < h && h <= maxc;
    }

    bool is_materialized_union(seq_util& u, expr* a, expr* b, range_predicate const& p) {
        // The pieces along the right spine of (re.union a b) must be
        // materialized ranges in increasing order of expression id.  As p is
        // the union of their ranges, p has as many ranges as there are pieces
        // exactly when no two pieces overlap or touch, and then the pieces are
        // the materialized ranges of p.
        //
        // max_char is taken from p: seq_util::max_char looks up the encoding
        // in the global parameters on each call, which would dominate the
        // cost of this walk.
        unsigned const maxc = p.max_char();
        SASSERT(maxc == u.max_char());
        if (!is_materialized_range(u, a, maxc))
            return false;
        unsigned n = 1;
        expr* prev = a;
        expr* piece = nullptr, * rest = nullptr;
        while (u.re.is_union(b, piece, rest)) {
            if (!is_materialized_range(u, piece, maxc) || piece->get_id() <= prev->get_id())
                return false;
            prev = piece;
            b = rest;
            ++n;
        }
        if (!is_materialized_range(u, b, maxc) || b->get_id() <= prev->get_id())
            return false;
        return n + 1 == p.num_ranges();
    }

    expr_ref unfold_fold(seq_rewriter &rw, expr *r) {
        auto &m = rw.m();
        auto& u = rw.u();
        expr_ref_pair_vector cofactors(m);  
        rw.brz_derivative_cofactors(r, cofactors);
        if (cofactors.empty()) 
            return expr_ref(u.re.mk_empty(r->get_sort()), m);
        
        sort *seq_sort = nullptr, *char_sort = nullptr;
        VERIFY(u.is_re(r, seq_sort));
        VERIFY(u.is_seq(seq_sort, char_sort));
        expr_ref var(m.mk_var(0, char_sort), m);
        expr_ref result(m);
        symbol ch("ch");
        for (auto const &[c, cof] : cofactors) {
            auto prefix = u.re.mk_of_pred(m.mk_lambda(1, &char_sort, &ch, c));
            auto term = u.re.mk_concat(prefix, cof);
            if (result) 
                result = u.re.mk_union(term, result);            
            else 
                result = term;                   
        }
        return result;
    }

}
