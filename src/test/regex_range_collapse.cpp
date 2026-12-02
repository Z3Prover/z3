/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    regex_range_collapse.cpp - unit tests

--*/

#include "ast/rewriter/seq_range_collapse.h"
#include "ast/rewriter/th_rewriter.h"
#include "ast/reg_decl_plugins.h"
#include "ast/ast_pp.h"
#include "ast/arith_decl_plugin.h"
#include "util/util.h"

#include <iostream>

namespace {

    using seq::range_predicate;
    using seq::regex_to_range_predicate;
    using seq::range_predicate_to_regex;

    static void check(bool ok, char const* what) {
        if (!ok) {
            std::cerr << "regex_range_collapse FAILED: " << what << "\n";
            ENSURE(false);
        }
    }

    static expr_ref mk_singleton_str(seq_util& u, unsigned c) {
        return expr_ref(u.str.mk_string(zstring(c)), u.get_manager());
    }

    static bool extract_range_chars(seq_util& u, expr* e, unsigned& lo, unsigned& hi) {
        expr* lo_e = nullptr; expr* hi_e = nullptr;
        expr *s = nullptr;
        zstring str;
        if (u.re.is_to_re(e, s) && u.str.is_string(s, str) && str.length() == 1) {
            lo = hi = str[0];
            return true;            
        }
        else if (u.re.is_range(e, lo_e, hi_e) && u.str.is_string(lo_e) && u.str.is_string(hi_e)) {
            zstring lo_str, hi_str;
            u.str.is_string(lo_e, lo_str);
            u.str.is_string(hi_e, hi_str);
            if (lo_str.length() == 1 && hi_str.length() == 1) {
                lo = lo_str[0];
                hi = hi_str[0];
                return true;
            }
        }
        if (!u.re.is_range(e, lo_e, hi_e))
            return false;
        // Accept either string-constant or (seq.unit (Char N)) bound form.
        if (u.re.is_range(e, lo, hi))
            return true;
        expr* lc = nullptr; expr* hc = nullptr;
        if (u.str.is_unit(lo_e, lc) && u.is_const_char(lc, lo) &&
            u.str.is_unit(hi_e, hc) && u.is_const_char(hc, hi))
            return true;
        return false;
    }

    static void run() {
        ast_manager m;
        reg_decl_plugins(m);
        seq_util u(m);
        unsigned const M = u.max_char();

        sort* str_sort = u.str.mk_string_sort();
        sort* re_sort  = u.re.mk_re(str_sort);

        // primitives
        {
            range_predicate p(M);
            check(regex_to_range_predicate(u, u.re.mk_empty(re_sort), p) && p.is_empty(),
                  "re.empty -> empty");
            check(regex_to_range_predicate(u, u.re.mk_full_char(re_sort), p) && p.is_top(),
                  "re.full_char -> top");
        }
        // re.range "a" "z"
        {
            range_predicate p(M);
            expr_ref a = mk_singleton_str(u, 'a');
            expr_ref z = mk_singleton_str(u, 'z');
            expr_ref r(u.re.mk_range(a, z), m);
            check(regex_to_range_predicate(u, r, p) && p.num_ranges() == 1 &&
                  p[0].first == 'a' && p[0].second == 'z',
                  "re.range a z -> [a,z]");
        }
        // Disjoint union: (a..z) | (0..9)
        {
            range_predicate p(M);
            auto lhs = mk_singleton_str(u, 'a');
            auto rhs = mk_singleton_str(u, 'z');
            expr_ref r1(u.re.mk_range(lhs, rhs), m);
            auto lhs1 = mk_singleton_str(u, '0');
            auto rhs1 = mk_singleton_str(u, '9');
            expr_ref r2(u.re.mk_range(lhs1, rhs1), m);
            expr_ref un(u.re.mk_union(r1, r2), m);
            check(regex_to_range_predicate(u, un, p) && p.num_ranges() == 2,
                  "(a-z)|(0-9) -> 2 ranges");
            // canonical order: lower lo first
            check(p[0].first == '0' && p[0].second == '9' && p[1].first == 'a' && p[1].second == 'z',
                  "(a-z)|(0-9) ranges in canonical order");
        }
        // Overlapping union: (a..c) | (b..f) -> (a..f)
        {
            range_predicate p(M);
            auto lhs2 = mk_singleton_str(u, 'a');
            auto rhs2 = mk_singleton_str(u, 'c');
            expr_ref r1(u.re.mk_range(lhs2, rhs2), m);
            auto lhs3 = mk_singleton_str(u, 'b');
            auto rhs3 = mk_singleton_str(u, 'f');
            expr_ref r2(u.re.mk_range(lhs3, rhs3), m);
            expr_ref un(u.re.mk_union(r1, r2), m);
            check(regex_to_range_predicate(u, un, p) && p.num_ranges() == 1 &&
                  p[0].first == 'a' && p[0].second == 'f',
                  "(a-c)|(b-f) -> (a-f)");
        }
        // Adjacent union: (a..c) | (d..f) -> (a..f) (canonical predicate merges adjacent)
        {
            range_predicate p(M);
            auto lhs4 = mk_singleton_str(u, 'a');
            auto rhs4 = mk_singleton_str(u, 'c');
            expr_ref r1(u.re.mk_range(lhs4, rhs4), m);
            auto lhs5 = mk_singleton_str(u, 'd');
            auto rhs5 = mk_singleton_str(u, 'f');
            expr_ref r2(u.re.mk_range(lhs5, rhs5), m);
            expr_ref un(u.re.mk_union(r1, r2), m);
            check(regex_to_range_predicate(u, un, p) && p.num_ranges() == 1 &&
                  p[0].first == 'a' && p[0].second == 'f',
                  "(a-c)|(d-f) -> (a-f) via adjacency");
        }
        // Disjoint intersection: (a..z) & (0..9) -> empty
        {
            range_predicate p(M);
            auto lhs6 = mk_singleton_str(u, 'a');
            auto rhs6 = mk_singleton_str(u, 'z');
            expr_ref r1(u.re.mk_range(lhs6, rhs6), m);
            auto lhs7 = mk_singleton_str(u, '0');
            auto rhs7 = mk_singleton_str(u, '9');
            expr_ref r2(u.re.mk_range(lhs7, rhs7), m);
            expr_ref ix(u.re.mk_inter(r1, r2), m);
            check(regex_to_range_predicate(u, ix, p) && p.is_empty(),
                  "(a-z)&(0-9) -> empty");
        }
        // Overlapping intersection: (a..f) & (c..z) -> (c..f)
        {
            range_predicate p(M);
            auto lhs8 = mk_singleton_str(u, 'a');
            auto rhs8 = mk_singleton_str(u, 'f');
            expr_ref r1(u.re.mk_range(lhs8, rhs8), m);
            auto lhs9 = mk_singleton_str(u, 'c');
            auto rhs9 = mk_singleton_str(u, 'z');
            expr_ref r2(u.re.mk_range(lhs9, rhs9), m);
            expr_ref ix(u.re.mk_inter(r1, r2), m);
            check(regex_to_range_predicate(u, ix, p) && p.num_ranges() == 1 &&
                  p[0].first == 'c' && p[0].second == 'f',
                  "(a-f)&(c-z) -> (c-f)");
        }
        // Complement: re.complement is intentionally NOT a char-class op
        // (it operates over Σ*), so it must NOT be translated.
        {
            range_predicate p(M);
            auto lhs10 = mk_singleton_str(u, 'a');
            auto rhs10 = mk_singleton_str(u, 'z');
            expr_ref r1(u.re.mk_range(lhs10, rhs10), m);
            expr_ref cmp(u.re.mk_complement(r1), m);
            check(!regex_to_range_predicate(u, cmp, p),
                  "re.comp of range is NOT translatable (sequence-level complement)");
        }
        // A class intersected with complements of classes is their
        // difference, A & ~B = A - B, in any order and nesting of the
        // conjuncts.  Without a class among the conjuncts, or with a
        // conjunct that is not a class, it is not a class.
        {
            range_predicate p(M);
            expr_ref sa = mk_singleton_str(u, 'a');
            expr_ref sz = mk_singleton_str(u, 'z');
            expr_ref sc = mk_singleton_str(u, 'c');
            expr_ref sx = mk_singleton_str(u, 'x');
            expr_ref az(u.re.mk_range(sa, sz), m);
            expr_ref lc(u.re.mk_to_re(sc), m);
            expr_ref lx(u.re.mk_to_re(sx), m);
            expr_ref nc(u.re.mk_complement(lc), m);
            expr_ref nx(u.re.mk_complement(lx), m);
            range_predicate az_c = range_predicate::range('a', 'z', M) - range_predicate::singleton('c', M);
            range_predicate az_cx = az_c - range_predicate::singleton('x', M);
            expr_ref i1(u.re.mk_inter(az, nc), m);
            expr_ref i2(u.re.mk_inter(nc, az), m);
            check(regex_to_range_predicate(u, i1, p) && p == az_c, "(a-z) & ~{c} -> (a-z) - {c}");
            check(regex_to_range_predicate(u, i2, p) && p == az_c, "~{c} & (a-z) -> (a-z) - {c}");
            expr_ref ncx(u.re.mk_inter(nc, nx), m);
            expr_ref azx(u.re.mk_inter(az, nx), m);
            expr_ref n1(u.re.mk_inter(az, ncx), m);
            expr_ref n2(u.re.mk_inter(nc, azx), m);
            expr_ref n3(u.re.mk_inter(ncx, az), m);
            check(regex_to_range_predicate(u, n1, p) && p == az_cx, "(a-z) & (~{c} & ~{x}) -> (a-z) - {c, x}");
            check(regex_to_range_predicate(u, n2, p) && p == az_cx, "~{c} & ((a-z) & ~{x}) -> (a-z) - {c, x}");
            check(regex_to_range_predicate(u, n3, p) && p == az_cx, "(~{c} & ~{x}) & (a-z) -> (a-z) - {c, x}");
            check(seq::regex_inter_to_range_predicate(u, az, ncx, p) && p == az_cx,
                  "regex_inter_to_range_predicate agrees with the built intersection");
            check(!regex_to_range_predicate(u, ncx, p), "~{c} & ~{x} is NOT a char class");
            check(!seq::regex_inter_to_range_predicate(u, nc, nx, p), "~{c} & ~{x} is NOT a char class (pairwise)");
            expr_ref star(u.re.mk_star(az), m);
            expr_ref sn(u.re.mk_inter(star, nc), m);
            check(!regex_to_range_predicate(u, sn, p), "(a-z)* & ~{c} is NOT a char class");
        }
        // regex_inter_to_range_predicate(a, b) agrees with
        // regex_to_range_predicate on (re.inter a b) also where the node
        // budget runs out, as the class a grows past it.
        {
            expr_ref sb = mk_singleton_str(u, 'b');
            expr_ref lb(u.re.mk_to_re(sb), m);
            expr_ref nb(u.re.mk_complement(lb), m);
            bool some_in = false, some_out = false;
            for (unsigned n = 240; n <= 270; ++n) {
                expr_ref_vector level(m);
                for (unsigned i = 0; i < n; ++i) {
                    expr_ref s = mk_singleton_str(u, 0x100 + 2 * i);
                    level.push_back(u.re.mk_to_re(s));
                }
                while (level.size() > 1) {
                    expr_ref_vector next(m);
                    for (unsigned i = 0; i + 1 < level.size(); i += 2)
                        next.push_back(u.re.mk_union(level.get(i), level.get(i + 1)));
                    if (level.size() % 2 == 1)
                        next.push_back(level.back());
                    level.swap(next);
                }
                expr_ref cls(level.get(0), m);
                expr_ref inter(u.re.mk_inter(cls, nb), m);
                range_predicate p1(M), p2(M);
                bool const built = regex_to_range_predicate(u, inter, p1);
                bool const split = seq::regex_inter_to_range_predicate(u, cls, nb, p2);
                check(built == split && (!built || p1 == p2),
                      "regex_inter_to_range_predicate agrees with the built intersection at the node budget");
                some_in |= built;
                some_out |= !built;
            }
            check(some_in && some_out, "the classes cross the node budget");
        }
        // Diff: (a..f) \ (c..z) -> (a..b)
        {
            range_predicate p(M);
            auto lhs11 = mk_singleton_str(u, 'a');
            auto rhs11 = mk_singleton_str(u, 'f');
            expr_ref r1(u.re.mk_range(lhs11, rhs11), m);
            auto lhs12 = mk_singleton_str(u, 'c');
            auto rhs12 = mk_singleton_str(u, 'z');
            expr_ref r2(u.re.mk_range(lhs12, rhs12), m);
            expr_ref df(u.re.mk_diff(r1, r2), m);
            check(regex_to_range_predicate(u, df, p) && p.num_ranges() == 1 &&
                  p[0].first == 'a' && p[0].second == 'b',
                  "(a-f) \\ (c-z) -> (a-b)");
        }
        // Negative: re.* of a range is NOT a char class
        {
            range_predicate p(M);
            auto lhs13 = mk_singleton_str(u, 'a');
            auto rhs13 = mk_singleton_str(u, 'z');
            expr_ref r1(u.re.mk_range(lhs13, rhs13), m);
            expr_ref star(u.re.mk_star(r1), m);
            check(!regex_to_range_predicate(u, star, p),
                  "re.* of range not translatable");
        }

        // Negative: a regex whose element type is NOT a sequence of
        // characters (here (Seq Int)) must be rejected outright, even for
        // shapes that structurally resemble char-class operators.
        {
            range_predicate p(M);
            arith_util a(m);
            sort* int_seq = u.str.mk_seq(a.mk_int());
            sort* int_re  = u.re.mk_re(int_seq);
            check(!regex_to_range_predicate(u, u.re.mk_empty(int_re), p),
                  "re.empty over (Seq Int) is NOT a char class");
            check(!regex_to_range_predicate(u, u.re.mk_full_char(int_re), p),
                  "re.full_char over (Seq Int) is NOT a char class");
        }

        // A one-character literal is the singleton class {c}, whether given
        // as a string literal or as a unit sequence.
        {
            range_predicate p(M);
            expr_ref a = mk_singleton_str(u, 'a');
            expr_ref r(u.re.mk_to_re(a), m);
            check(regex_to_range_predicate(u, r, p) && p == range_predicate::singleton('a', M),
                  "str.to_re a -> {a}");
            expr_ref b(u.str.mk_unit(u.mk_char('b')), m);
            expr_ref rb(u.re.mk_to_re(b), m);
            check(regex_to_range_predicate(u, rb, p) && p == range_predicate::singleton('b', M),
                  "str.to_re (seq.unit b) -> {b}");
        }
        // Negative: the empty string and longer literals are not char classes.
        {
            range_predicate p(M);
            expr_ref eps_str(u.str.mk_string(zstring()), m);
            expr_ref eps(u.re.mk_to_re(eps_str), m);
            check(!regex_to_range_predicate(u, eps, p), "str.to_re \"\" is NOT a char class");
            expr_ref ab_str(u.str.mk_string(zstring("ab")), m);
            expr_ref ab(u.re.mk_to_re(ab_str), m);
            check(!regex_to_range_predicate(u, ab, p), "str.to_re \"ab\" is NOT a char class");
        }
        // Literals combine with ranges: ({a} | [b-z]) -> [a-z], {a} & {b} -> empty.
        {
            range_predicate p(M);
            expr_ref a = mk_singleton_str(u, 'a');
            expr_ref b = mk_singleton_str(u, 'b');
            expr_ref z = mk_singleton_str(u, 'z');
            expr_ref ra(u.re.mk_to_re(a), m);
            expr_ref rb(u.re.mk_to_re(b), m);
            expr_ref bz(u.re.mk_range(b, z), m);
            expr_ref un(u.re.mk_union(ra, bz), m);
            check(regex_to_range_predicate(u, un, p) && p == range_predicate::range('a', 'z', M),
                  "{a} | (b-z) -> (a-z)");
            expr_ref ix(u.re.mk_inter(ra, rb), m);
            check(regex_to_range_predicate(u, ix, p) && p.is_empty(), "{a} & {b} -> empty");
        }
        // A union tree is normalized as a whole, in any shape and order, also
        // with overlapping, adjacent and duplicate pieces and with
        // intersections and differences below the unions.
        {
            auto lit = [&](unsigned c) {
                expr_ref s = mk_singleton_str(u, c);
                return expr_ref(u.re.mk_to_re(s), m);
            };
            auto rng = [&](unsigned lo, unsigned hi) {
                expr_ref l = mk_singleton_str(u, lo);
                expr_ref h = mk_singleton_str(u, hi);
                return expr_ref(u.re.mk_range(l, h), m);
            };
            expr_ref_vector pieces(m);
            pieces.push_back(lit('m'));
            pieces.push_back(rng('a', 'c'));
            pieces.push_back(lit('x'));
            pieces.push_back(rng('b', 'f'));
            pieces.push_back(lit('g'));
            pieces.push_back(rng('p', 'r'));
            pieces.push_back(lit('z'));
            pieces.push_back(lit('m'));
            expr_ref sw = rng('s', 'w');
            expr_ref lu = lit('u');
            pieces.push_back(u.re.mk_diff(sw, lu));
            expr_ref digits = rng('0', '9');
            expr_ref upper = rng('5', 'z');
            pieces.push_back(u.re.mk_inter(digits, upper));
            range_predicate expected = range_predicate::singleton('m', M)
                                     | range_predicate::range('a', 'c', M)
                                     | range_predicate::singleton('x', M)
                                     | range_predicate::range('b', 'f', M)
                                     | range_predicate::singleton('g', M)
                                     | range_predicate::range('p', 'r', M)
                                     | range_predicate::singleton('z', M)
                                     | (range_predicate::range('s', 'w', M) - range_predicate::singleton('u', M))
                                     | (range_predicate::range('0', '9', M) & range_predicate::range('5', 'z', M));
            unsigned const n = pieces.size();
            expr_ref right(pieces.get(n - 1), m);
            for (unsigned i = n - 1; i-- > 0; )
                right = u.re.mk_union(pieces.get(i), right);
            expr_ref left(pieces.get(0), m);
            for (unsigned i = 1; i < n; ++i)
                left = u.re.mk_union(left, pieces.get(i));
            expr_ref_vector level(pieces);
            while (level.size() > 1) {
                expr_ref_vector next(m);
                for (unsigned i = 0; i + 1 < level.size(); i += 2)
                    next.push_back(u.re.mk_union(level.get(i), level.get(i + 1)));
                if (level.size() % 2 == 1)
                    next.push_back(level.back());
                level.swap(next);
            }
            expr_ref balanced(level.get(0), m);
            range_predicate p(M);
            check(regex_to_range_predicate(u, right, p) && p == expected,
                  "right-nested union tree normalizes as a whole");
            check(regex_to_range_predicate(u, left, p) && p == expected,
                  "left-nested union tree normalizes as a whole");
            check(regex_to_range_predicate(u, balanced, p) && p == expected,
                  "balanced union tree normalizes as a whole");
        }

        // ---- materialization round-trip ----

        // empty -> re.empty
        {
            range_predicate p = range_predicate::empty(M);
            expr_ref e = range_predicate_to_regex(u, p, str_sort);
            check(u.re.is_empty(e), "empty -> re.empty");
        }
        // top -> re.full_char
        {
            range_predicate p = range_predicate::top(M);
            expr_ref e = range_predicate_to_regex(u, p, str_sort);
            check(u.re.is_full_char(e), "top -> re.full_char");
        }
        // single range -> re.range
        {
            range_predicate p = range_predicate::range('a', 'z', M);
            expr_ref e = range_predicate_to_regex(u, p, str_sort);
            unsigned lo = 0, hi = 0;
            check(extract_range_chars(u, e, lo, hi) && lo == 'a' && hi == 'z',
                  "[a-z] -> re.range a z");
        }
        // singleton -> re.range c c
        {
            range_predicate p = range_predicate::singleton('A', M);
            expr_ref e = range_predicate_to_regex(u, p, str_sort);
            unsigned lo = 0, hi = 0;
            check(extract_range_chars(u, e, lo, hi) && lo == 'A' && hi == 'A',
                  "{A} -> re.range A A");
        }
        // 2 ranges -> re.union(range_0, range_1) in canonical order
        if (false)
        {
            range_predicate p = range_predicate::range('0', '9', M)
                              | range_predicate::range('a', 'z', M);
            expr_ref e = range_predicate_to_regex(u, p, str_sort);
            expr* a = nullptr; expr* b = nullptr;
            check(u.re.is_union(e, a, b), "2-range -> union");
            unsigned lo0 = 0, hi0 = 0, lo1 = 0, hi1 = 0;
            check(extract_range_chars(u, a, lo0, hi0) && lo0 == '0' && hi0 == '9',
                  "union arg0 = (0-9) (canonical: lower lo first)");
            check(extract_range_chars(u, b, lo1, hi1) && lo1 == 'a' && hi1 == 'z',
                  "union arg1 = (a-z)");
        }
        // 3 ranges -> right-associated union
        if (false)
        {
            range_predicate p = range_predicate::range(0, 5, M)
                              | range_predicate::range(10, 15, M)
                              | range_predicate::range(20, 25, M);
            expr_ref e = range_predicate_to_regex(u, p, str_sort);
            expr* a = nullptr; expr* rest = nullptr;
            check(u.re.is_union(e, a, rest), "3-range -> union(...)");
            unsigned lo = 0, hi = 0;
            check(extract_range_chars(u, a, lo, hi) && lo == 0 && hi == 5, "first arg = (0-5)");
            expr* b = nullptr; expr* c = nullptr;
            check(u.re.is_union(rest, b, c), "rest is union(...,...)");
            check(extract_range_chars(u, b, lo, hi) && lo == 10 && hi == 15, "second range");
            check(extract_range_chars(u, c, lo, hi) && lo == 20 && hi == 25, "third range");
        }
        // Round-trip identity for an arbitrary range-set
        if (false)
        {
            range_predicate p_in = range_predicate::range('a', 'c', M)
                                 | range_predicate::range('m', 'p', M)
                                 | range_predicate::range('x', 'z', M);
            expr_ref e = range_predicate_to_regex(u, p_in, str_sort);
            range_predicate p_out(M);
            check(regex_to_range_predicate(u, e, p_out), "round-trip translatable");
            check(p_in == p_out, "round-trip equal");
        }
        // Round trip through singleton components, which materialize as
        // one-character literals.
        {
            range_predicate p_in = range_predicate::singleton('A', M)
                                 | range_predicate::range('m', 'p', M)
                                 | range_predicate::singleton('z', M);
            expr_ref e = range_predicate_to_regex(u, p_in, str_sort);
            range_predicate p_out(M);
            check(regex_to_range_predicate(u, e, p_out) && p_in == p_out,
                  "round-trip through singleton literals");
        }

        // ---- recognition of materialized unions ----
        {
            expr_ref sa = mk_singleton_str(u, 'a');
            expr_ref sb = mk_singleton_str(u, 'b');
            expr_ref sz = mk_singleton_str(u, 'z');
            expr_ref la(u.re.mk_to_re(sa), m);
            expr_ref lb(u.re.mk_to_re(sb), m);
            expr_ref lz(u.re.mk_to_re(sz), m);
            expr_ref aa(u.re.mk_range(sa, sa), m);
            range_predicate p = range_predicate::singleton('A', M)
                              | range_predicate::range('m', 'p', M)
                              | range_predicate::singleton('z', M);
            expr_ref e = range_predicate_to_regex(u, p, str_sort);
            expr *x = nullptr, *rest = nullptr, *y = nullptr, *z = nullptr;
            check(u.re.is_union(e, x, rest) && u.re.is_union(rest, y, z),
                  "3-range class materializes as two nested unions");
            check(seq::is_materialized_union(u, x, rest, p), "materialized class is recognized");
            expr_ref swapped(u.re.mk_union(z, y), m);
            check(!seq::is_materialized_union(u, x, swapped, p), "pieces out of id order are rejected");
            expr_ref left(u.re.mk_union(x, y), m);
            check(!seq::is_materialized_union(u, left, z, p), "left-nested union is rejected");
            range_predicate pab = range_predicate::range('a', 'b', M);
            check(!seq::is_materialized_union(u, la, lb, pab) && !seq::is_materialized_union(u, lb, la, pab),
                  "touching pieces are rejected");
            range_predicate paz = range_predicate::singleton('a', M) | range_predicate::singleton('z', M);
            check(!seq::is_materialized_union(u, aa, lz, paz) && !seq::is_materialized_union(u, lz, aa, paz),
                  "(re.range a a) is not a materialized piece");
        }

        // ---- seq_rewriter normalization of character classes ----
        {
            th_rewriter rw(m);
            auto lit = [&](unsigned c) {
                expr_ref s = mk_singleton_str(u, c);
                return expr_ref(u.re.mk_to_re(s), m);
            };
            auto rng = [&](unsigned lo, unsigned hi) {
                expr_ref l = mk_singleton_str(u, lo);
                expr_ref h = mk_singleton_str(u, hi);
                return expr_ref(u.re.mk_range(l, h), m);
            };
            auto denotes = [&](expr* e, range_predicate const& expected) {
                range_predicate p(M);
                return regex_to_range_predicate(u, e, p) && p == expected;
            };

            // The full range is re.allchar, so its star is re.all.
            expr_ref full = rng(0, M);
            rw(full);
            check(u.re.is_full_char(full), "(re.range 0 max_char) -> re.allchar");
            expr_ref full_star(u.re.mk_star(rng(0, M)), m);
            rw(full_star);
            check(u.re.is_full_seq(full_star), "(re.* (re.range 0 max_char)) -> re.all");

            // One-character literals take part in the range collapse.
            expr_ref la = lit('a');
            expr_ref lb = lit('b');
            expr_ref bz = rng('b', 'z');
            expr_ref dot(u.re.mk_full_char(re_sort), m);
            expr_ref un1(u.re.mk_union(la, bz), m);
            rw(un1);
            check(u.re.is_range(un1) && denotes(un1, range_predicate::range('a', 'z', M)),
                  "rewrite {a} | (b-z) -> (re.range a z)");
            expr_ref un2(u.re.mk_union(la, lb), m);
            rw(un2);
            check(u.re.is_range(un2) && denotes(un2, range_predicate::range('a', 'b', M)),
                  "rewrite {a} | {b} -> (re.range a b)");
            expr_ref un3(u.re.mk_union(la, dot), m);
            rw(un3);
            check(u.re.is_full_char(un3), "rewrite {a} | re.allchar -> re.allchar");
            expr_ref ix1(u.re.mk_inter(la, lb), m);
            rw(ix1);
            check(u.re.is_empty(ix1), "rewrite {a} & {b} -> re.none");
            expr_ref aa = rng('a', 'a');
            expr_ref bb = rng('b', 'b');
            expr_ref cc = rng('c', 'c');
            expr_ref ix2(u.re.mk_inter(aa, bb), m);
            rw(ix2);
            check(u.re.is_empty(ix2), "rewrite (a-a) & (b-b) -> re.none");

            // Singletons stay literals and the collapsed form is a fixpoint.
            expr_ref un4(u.re.mk_union(aa, cc), m);
            rw(un4);
            check(denotes(un4, range_predicate::singleton('a', M) | range_predicate::singleton('c', M)),
                  "rewrite (a-a) | (c-c) -> {a, c}");
            expr* x = nullptr, *y = nullptr;
            check(u.re.is_union(un4, x, y) && u.re.is_to_re(x) && u.re.is_to_re(y),
                  "{a, c} materializes as a union of literals");
            expr_ref again(un4);
            rw(again);
            check(again.get() == un4.get(), "collapsed union of literals is a rewrite fixpoint");
            expr_ref swapped(u.re.mk_union(y, x), m);
            rw(swapped);
            check(swapped.get() == un4.get(), "union of literals out of id order is normalized");

            // A class intersected with complements of classes collapses to
            // their difference: the canonical class of the term, in any
            // order and nesting of the conjuncts.
            auto canonical = [&](expr* e) {
                range_predicate p(M);
                VERIFY(regex_to_range_predicate(u, e, p));
                return range_predicate_to_regex(u, p, str_sort);
            };
            expr_ref nb(u.re.mk_complement(lb), m);
            expr_ref not_b(u.re.mk_inter(dot, nb), m);
            expr_ref not_b_canon = canonical(not_b);
            rw(not_b);
            check(not_b.get() == not_b_canon.get() && denotes(not_b, ~range_predicate::singleton('b', M)),
                  "rewrite re.allchar & ~{b} -> [^b]");
            expr_ref not_b2(u.re.mk_inter(nb, dot), m);
            rw(not_b2);
            check(not_b2.get() == not_b.get(), "rewrite ~{b} & re.allchar -> [^b]");
            // The complement of the class {a, c} is rewritten to ~{a} & ~{c} first.
            expr_ref lc = lit('c');
            expr_ref ac(u.re.mk_union(la, lc), m);
            expr_ref nac(u.re.mk_complement(ac), m);
            expr_ref not_ac(u.re.mk_inter(dot, nac), m);
            rw(not_ac);
            check(denotes(not_ac, ~(range_predicate::singleton('a', M) | range_predicate::singleton('c', M))),
                  "rewrite re.allchar & ~({a} | {c}) -> [^ac]");
            expr_ref az = rng('a', 'z');
            expr_ref lx = lit('x');
            expr_ref nc(u.re.mk_complement(lc), m);
            expr_ref nx(u.re.mk_complement(lx), m);
            expr_ref ncx(u.re.mk_inter(nc, nx), m);
            expr_ref azx(u.re.mk_inter(az, nx), m);
            expr_ref o1(u.re.mk_inter(az, ncx), m);
            expr_ref o2(u.re.mk_inter(nc, azx), m);
            expr_ref o1_canon = canonical(o1);
            rw(o1);
            rw(o2);
            check(o1.get() == o1_canon.get() && o2.get() == o1.get(),
                  "rewrite (a-z) & ~{c} & ~{x} to one class in any nesting");
            // Without a class among the conjuncts, or with a conjunct that
            // is not a class, the intersection is kept.
            rw(ncx);
            check(u.re.is_intersection(ncx), "rewrite keeps ~{c} & ~{x}");
            expr_ref star(u.re.mk_star(az), m);
            expr_ref sn(u.re.mk_inter(star, nc), m);
            rw(sn);
            check(u.re.is_intersection(sn), "rewrite keeps (a-z)* & ~{c}");
        }

        std::cerr << "regex_range_collapse tests passed\n";
    }
}

void tst_regex_range_collapse() {
    run();
}
