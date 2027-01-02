// Regression test for the seq::derive::intersect_intervals bug.
//
// Background: derive uses a path-tracking interval set to compute symbolic
// derivatives.  The intersect_intervals routine used to react to a single
// disjoint interval by dropping the entire kept suffix and skipping the rest
// of the list, which silently killed valid branches in derivatives such as
// D(a|b).  That made the bisimulation procedure conclude bogus equalities
// like a* == (a|b)*.
//
// This file also covers the seq::derive top-level-cache poisoning bug.
// `m_top_cache` is keyed only by the regex; the routine used to populate it
// while `m_ele` was set to a *concrete* character, baking that character
// into the cached "symbolic" derivative.  Subsequent calls with the same
// regex but a different ele then returned a stale concrete answer instead
// of the true symbolic derivative.  The simplest victim is
//   (str.in_re "aP" (re.++ (re.* "a") "P"))
// which used to return false because the derivative wrt 'a' was cached and
// re-used as the derivative wrt 'P'.
//
// Derivative unions must also use the rewriter's ordered, right-associated
// normal form so equivalent operand orderings share the same residual.
//
// Regexes may mention free constants, and bisimulation verdicts must hold
// for every interpretation of them, so the path conditions of derivative
// leaves are evaluated rather than assumed satisfiable.
#include "api/z3.h"
#include "ast/ast.h"
#include "ast/ast_pp.h"
#include "ast/arith_decl_plugin.h"
#include "ast/array_decl_plugin.h"
#include "ast/bv_decl_plugin.h"
#include "ast/reg_decl_plugins.h"
#include "ast/seq_decl_plugin.h"
#include "ast/rewriter/seq_rewriter.h"
#include "ast/rewriter/seq_regex_bisim.h"
#include "ast/rewriter/th_rewriter.h"
#include <algorithm>
#include <array>
#include <bitset>
#include <iostream>
#include <string>
#include <vector>

static void test_a_star_neq_ab_star() {
    ast_manager m;
    reg_decl_plugins(m);
    seq_util u(m);
    seq_rewriter rw(m);

    sort_ref str_sort(u.str.mk_string_sort(), m);

    zstring sa("a"), sb("b");
    expr_ref re_a(u.re.mk_to_re(u.str.mk_string(sa)), m);
    expr_ref re_b(u.re.mk_to_re(u.str.mk_string(sb)), m);
    expr_ref a_star(u.re.mk_star(re_a), m);
    expr_ref ab(u.re.mk_union(re_a, re_b), m);
    expr_ref ab_star(u.re.mk_star(ab), m);

    expr_ref d_ab = rw.mk_brz_derivative(ab);
    std::cout << "D(a|b) = " << mk_pp(d_ab, m) << "\n";

    // Both the 'a' branch and the 'b' branch of D(a|b) must reach epsilon.
    // Collect the regex leaves of the symbolic derivative and require at
    // least two distinct accepting leaves (one for 'a' and one for 'b').
    expr_ref_vector leaves(m);
    auto collect = [&](expr* e, auto&& self) -> void {
        expr* c, *t, *f;
        if (m.is_ite(e, c, t, f) || u.re.is_union(e, t, f)) {
            self(t, self);
            self(f, self);
            return;
        }
        if (u.re.is_empty(e)) return;
        leaves.push_back(e);
    };
    collect(d_ab, collect);
    unsigned nullable_leaves = 0;
    for (expr* l : leaves) {
        expr_ref n = rw.is_nullable(l);
        if (m.is_true(n)) ++nullable_leaves;
    }
    std::cout << "D(a|b) leaves=" << leaves.size()
              << " nullable=" << nullable_leaves << "\n";
    ENSURE(nullable_leaves >= 2);

    // Bisim must report the two languages are not equivalent.
    seq::regex_bisim bisim(rw);
    lbool eq = bisim.are_equivalent(a_star, ab_star);
    std::cout << "bisim(a*, (a|b)*) = "
              << (eq == l_true ? "true" : eq == l_false ? "false" : "undef") << "\n";
    ENSURE(eq == l_false);
}

// Regression for the derive top-level-cache poisoning bug.
// Take r = (re.* "a") ++ "P" and check str.in_re "aP" r.  Before the fix
// the first per-char derivative call (wrt 'a') populated m_top_cache with
// 'a' baked into the symbolic ITE-tree, so the next call (wrt 'P') returned
// that stale cached value instead of computing D_P(r) = epsilon, making
// str.in_re wrongly return false.
static void test_derive_cache_per_ele() {
    ast_manager m;
    reg_decl_plugins(m);
    seq_util u(m);
    seq_rewriter rw(m);

    sort_ref str_sort(u.str.mk_string_sort(), m);

    zstring sa("a"), sP("P"), s_aP("aP");
    expr_ref re_a(u.re.mk_to_re(u.str.mk_string(sa)), m);
    expr_ref re_P(u.re.mk_to_re(u.str.mk_string(sP)), m);
    expr_ref a_star(u.re.mk_star(re_a), m);
    expr_ref r(u.re.mk_concat(a_star, re_P), m);
    expr_ref aP(u.str.mk_string(s_aP), m);

    // Compute D_'a'(a*P) and D_'P'(a*P) directly via mk_derivative.
    // Before the fix, m_top_cache was populated while m_ele = ele (the
    // concrete char), so the second call hit the stale cached answer from
    // the first.  After the fix the cache is keyed by a symbolic var, so
    // each concrete-ele substitution produces the right answer.
    expr_ref ch_a(u.mk_char('a'), m);
    expr_ref ch_P(u.mk_char('P'), m);
    expr_ref d_a = rw.mk_derivative(ch_a, r);
    expr_ref d_P = rw.mk_derivative(ch_P, r);
    std::cout << "D_a(a*P) = " << mk_pp(d_a, m) << "\n";
    std::cout << "D_P(a*P) = " << mk_pp(d_P, m) << "\n";

    // D_P(a*P) must be nullable (it accepts the empty suffix), while
    // D_a(a*P) must not be (it still needs a trailing 'P').
    expr_ref n_a = rw.is_nullable(d_a);
    expr_ref n_P = rw.is_nullable(d_P);
    th_rewriter trw(m);
    trw(n_a);
    trw(n_P);
    std::cout << "nullable(D_a) = " << mk_pp(n_a, m) << "\n";
    std::cout << "nullable(D_P) = " << mk_pp(n_P, m) << "\n";
    ENSURE(m.is_false(n_a));
    ENSURE(m.is_true(n_P));
}

static void test_derive_union_normalization() {
    ast_manager m;
    reg_decl_plugins(m);
    seq_util u(m);
    seq_rewriter rw(m);
    auto literal = [&](char const* s) {
        return expr_ref(u.re.mk_to_re(u.str.mk_string(zstring(s))), m);
    };

    // Multi-character residuals prevent character-range collapsing from
    // hiding a noncanonical union tree.
    expr_ref axx = literal("axx"), ayy = literal("ayy"), azz = literal("azz");
    expr_ref xx = literal("xx"), yy = literal("yy"), zz = literal("zz");
    expr_ref xy(u.re.mk_union(axx, ayy), m);
    expr_ref yx(u.re.mk_union(ayy, axx), m);
    expr_ref yz(u.re.mk_union(ayy, azz), m);
    expr_ref_vector inputs(m);
    inputs.push_back(u.re.mk_union(xy, azz));
    inputs.push_back(u.re.mk_union(azz, yx));
    inputs.push_back(u.re.mk_union(axx, yz));
    inputs.push_back(u.re.mk_union(inputs.get(0), axx));
    expr_ref expected = rw.mk_union(xx, rw.mk_union(yy, zz));
    expr_ref ch_a(u.mk_char('a'), m);

    for (expr* input : inputs) {
        for (auto kind : {seq::derivative_kind::antimirov_t, seq::derivative_kind::brzozowski_t}) {
            expr_ref derivative = rw.get_derive()(kind, ch_a, input);
            ENSURE(derivative == expected);
        }

        expr_ref_pair_vector cofactors(m);
        rw.brz_derivative_cofactors(input, cofactors);
        unsigned nonempty_targets = 0;
        for (auto const& cofactor : cofactors) {
            if (u.re.is_empty(cofactor.second))
                continue;
            ++nonempty_targets;
            ENSURE(cofactor.second == expected);
        }
        ENSURE(nonempty_targets == 1);
    }

    expr_ref not_axx(u.re.mk_complement(axx), m);
    expr_ref complemented(u.re.mk_union(yz, not_axx), m);
    {
        auto lhs = rw.mk_complement(xx);
        auto rhs = rw.mk_union(yy, zz);
        expected = rw.mk_union(lhs, rhs);
    }
    expr_ref derivative = rw.get_derive()(seq::derivative_kind::brzozowski_t, ch_a, complemented);
    ENSURE(derivative == expected);

    expr_ref a = literal("a");
    expr_ref optional_a(u.re.mk_opt(a), m);
    expr_ref tail = rw.mk_union(axx, rw.mk_union(ayy, azz));
    expr_ref nullable_concat(u.re.mk_concat(optional_a, tail), m);
    expected = rw.mk_union(tail, rw.mk_union(xx, rw.mk_union(yy, zz)));
    for (auto kind : {seq::derivative_kind::antimirov_t, seq::derivative_kind::brzozowski_t}) {
        derivative = rw.get_derive()(kind, ch_a, nullable_concat);
        ENSURE(derivative == expected);
    }
}

static void test_derive_reverse_union_normalization() {
    ast_manager m;
    reg_decl_plugins(m);
    seq_util u(m);
    seq_rewriter rw(m);
    sort_ref re_sort(u.re.mk_re(u.str.mk_string_sort()), m);
    expr_ref digit(u.re.mk_range(re_sort, '0', '1'), m);
    expr_ref ab(u.re.mk_range(re_sort, 'a', 'b'), m);
    expr_ref cd(u.re.mk_range(re_sort, 'c', 'd'), m);
    expr_ref ef(u.re.mk_range(re_sort, 'e', 'f'), m);
    expr_ref dab(u.re.mk_concat(digit, ab), m);
    expr_ref dcd(u.re.mk_concat(digit, cd), m);
    expr_ref def(u.re.mk_concat(digit, ef), m);
    expr_ref abd(u.re.mk_concat(ab, digit), m);
    expr_ref cdd(u.re.mk_concat(cd, digit), m);
    expr_ref efd(u.re.mk_concat(ef, digit), m);
    expr_ref reversed_body = rw.mk_union(abd, rw.mk_union(cdd, efd));
    expr_ref reversed_star(u.re.mk_star(reversed_body), m);
    expr_ref expected(u.re.mk_concat(digit, reversed_star), m);

    expr_ref first_two(u.re.mk_union(dab, dcd), m);
    expr_ref last_two(u.re.mk_union(dcd, def), m);
    expr_ref_vector inputs(m);
    inputs.push_back(u.re.mk_union(first_two, def));
    inputs.push_back(u.re.mk_union(def, first_two));
    inputs.push_back(u.re.mk_union(dab, last_two));

    // The union survives inside the star tail of each derivative.
    for (expr* body : inputs) {
        expr_ref star(u.re.mk_star(body), m);
        expr_ref reversed(u.re.mk_reverse(star), m);
        for (unsigned c : {'a', 'c', 'e'}) {
            expr_ref ch(u.mk_char(c), m);
            for (auto kind : {seq::derivative_kind::antimirov_t, seq::derivative_kind::brzozowski_t}) {
                expr_ref derivative = rw.get_derive()(kind, ch, reversed);
                ENSURE(derivative == expected);
            }
        }
    }
}

static void test_derive_concat_normalization() {
    ast_manager m;
    reg_decl_plugins(m);
    seq_util u(m);
    seq_rewriter rw(m);
    sort_ref re_sort(u.re.mk_re(u.str.mk_string_sort()), m);
    expr_ref full(u.re.mk_full_seq(re_sort), m);
    expr_ref ab(u.re.mk_range(re_sort, 'a', 'b'), m);
    expr_ref cd(u.re.mk_range(re_sort, 'c', 'd'), m);
    expr_ref ef(u.re.mk_range(re_sort, 'e', 'f'), m);
    expr_ref body = rw.mk_re_append(full, rw.mk_re_append(ab, full));
    expr_ref ch_z(u.mk_char('z'), m), ch_a(u.mk_char('a'), m);
    auto literal = [&](char const* s) {
        return expr_ref(u.re.mk_to_re(u.str.mk_string(zstring(s))), m);
    };

    for (auto kind : {seq::derivative_kind::antimirov_t, seq::derivative_kind::brzozowski_t}) {
        for (unsigned n : {3u, 30u, 40u, 50u}) {
            expr_ref loop(u.re.mk_loop(body, n, n), m);
            expr_ref derivative = rw.get_derive()(kind, ch_z, loop);
            ENSURE(derivative == loop);
        }
        expr_ref loop(u.re.mk_loop(body, 2, 4), m);
        ENSURE(rw.get_derive()(kind, ch_z, loop) == loop);

        expr_ref ax = literal("ax"), yz = literal("yz"), xyz = literal("xyz");
        expr_ref strings(u.re.mk_concat(ax, yz), m);
        ENSURE(rw.get_derive()(kind, ch_a, strings) == xyz);

        expr_ref left(u.re.mk_concat(literal("a"), ab), m);
        left = u.re.mk_concat(left, cd);
        left = u.re.mk_concat(left, ef);
        expr_ref expected = rw.mk_re_append(ab, rw.mk_re_append(cd, ef));
        ENSURE(rw.get_derive()(kind, ch_a, left) == expected);
    }
}

static void test_derive_repetition_normalization() {
    ast_manager m;
    reg_decl_plugins(m);
    seq_util u(m);
    seq_rewriter rw(m);
    sort_ref re_sort(u.re.mk_re(u.str.mk_string_sort()), m);
    expr_ref ab(u.re.mk_range(re_sort, 'a', 'b'), m);
    expr_ref star(u.re.mk_star(ab), m), plus(u.re.mk_plus(ab), m);
    expr_ref ch_a(u.mk_char('a'), m);
    expr_ref_vector inputs(m);
    inputs.push_back(u.re.mk_star(star));
    inputs.push_back(u.re.mk_star(plus));
    inputs.push_back(u.re.mk_plus(star));
    inputs.push_back(u.re.mk_loop(ab, 1));

    for (auto kind : {seq::derivative_kind::antimirov_t, seq::derivative_kind::brzozowski_t}) {
        for (expr* input : inputs)
            ENSURE(rw.get_derive()(kind, ch_a, input) == star);

        expr_ref twice(u.re.mk_loop(ab, 2, 2), m);
        expr_ref six(u.re.mk_loop(twice, 3, 3), m);
        expr_ref five(u.re.mk_loop(ab, 5, 5), m);
        ENSURE(rw.get_derive()(kind, ch_a, six) == five);
    }
}

static void test_derive_reverse_smart_constructors() {
    ast_manager m;
    reg_decl_plugins(m);
    seq_util u(m);
    seq_rewriter rw(m);
    sort_ref re_sort(u.re.mk_re(u.str.mk_string_sort()), m);
    expr_ref ab(u.re.mk_range(re_sort, 'a', 'b'), m);
    expr_ref af(u.re.mk_range(re_sort, 'a', 'f'), m);
    expr_ref cz(u.re.mk_range(re_sort, 'c', 'z'), m);
    expr_ref cf(u.re.mk_range(re_sort, 'c', 'f'), m);
    expr_ref cf_star(u.re.mk_star(cf), m);
    expr_ref ab_star(u.re.mk_star(ab), m);
    expr_ref ch_a(u.mk_char('a'), m), ch_c(u.mk_char('c'), m);
    expr_ref twice(u.re.mk_loop(ab, 2, 2), m);
    expr_ref repeated(u.re.mk_concat(ab, twice), m);
    expr_ref reversed(u.re.mk_reverse(repeated), m);

    for (auto kind : {seq::derivative_kind::antimirov_t, seq::derivative_kind::brzozowski_t}) {
        ENSURE(rw.get_derive()(kind, ch_a, reversed) == twice);

        expr_ref_vector bodies(m);
        bodies.push_back(u.re.mk_inter(af, cz));
        bodies.push_back(u.re.mk_diff(af, ab));
        for (expr* body : bodies) {
            expr_ref input(u.re.mk_reverse(u.re.mk_star(body)), m);
            ENSURE(rw.get_derive()(kind, ch_c, input) == cf_star);
        }
        bodies.reset();
        bodies.push_back(u.re.mk_complement(u.re.mk_complement(ab)));
        bodies.push_back(u.re.mk_loop(ab, 0u));
        bodies.push_back(u.re.mk_opt(ab));
        for (expr* body : bodies) {
            expr_ref input(u.re.mk_reverse(u.re.mk_star(body)), m);
            ENSURE(rw.get_derive()(kind, ch_a, input) == ab_star);
        }

        expr_ref ba(u.re.mk_to_re(u.str.mk_string(zstring("ba"))), m);
        expr_ref b(u.re.mk_to_re(u.str.mk_string(zstring("b"))), m);
        expr_ref reverse_ba(u.re.mk_reverse(ba), m);
        ENSURE(rw.get_derive()(kind, ch_a, reverse_ba) == b);
    }
}

static void test_cofactor_smart_constructors() {
    ast_manager m;
    reg_decl_plugins(m);
    seq_util u(m);
    seq_rewriter rw(m);
    sort_ref re_sort(u.re.mk_re(u.str.mk_string_sort()), m);
    expr_ref ele(m.mk_var(0, u.mk_char_sort()), m);
    expr_ref guard(m.mk_eq(ele, u.mk_char('a')), m);
    expr_ref empty(u.re.mk_empty(re_sort), m);
    expr_ref full(u.re.mk_full_seq(re_sort), m);
    expr_ref epsilon(u.re.mk_to_re(u.str.mk_string(zstring(""))), m);
    expr_ref ab(u.re.mk_range(re_sort, 'a', 'b'), m);
    expr_ref twice(u.re.mk_loop(ab, 2, 2), m);
    expr_ref thrice(u.re.mk_loop(ab, 3, 3), m);

    auto check = [&](expr* input, expr* first, expr* second = nullptr) {
        expr_ref_pair_vector cofactors(m);
        rw.get_cofactors(ele, input, cofactors);
        ENSURE(cofactors.size() == (second ? 2u : first ? 1u : 0u));
        bool found_first = false, found_second = false;
        for (auto const& [condition, target] : cofactors) {
            ENSURE(target == first || target == second);
            found_first |= target == first;
            found_second |= target == second;
        }
        ENSURE(!first || found_first);
        ENSURE(!second || found_second);
    };

    expr_ref conditional_ab(m.mk_ite(guard, ab, empty), m);
    expr_ref concat(u.re.mk_concat(conditional_ab, twice), m);
    check(concat, thrice);

    expr_ref conditional(m.mk_ite(guard, full, empty), m);
    expr_ref complement(u.re.mk_complement(conditional), m);
    check(complement, full);
    expr_ref plus(u.re.mk_plus(conditional), m);
    check(plus, full);
    expr_ref optional(u.re.mk_opt(conditional), m);
    check(optional, full, epsilon);
    expr_ref star(u.re.mk_star(conditional), m);
    check(star, full, epsilon);
    expr_ref loop(u.re.mk_loop(conditional, 0u), m);
    check(loop, full, epsilon);
    expr_ref xor_re(u.re.mk_xor(conditional, full), m);
    check(xor_re, full);

    expr_ref nested(u.re.mk_complement(u.re.mk_complement(concat)), m);
    check(nested, thrice);

    expr_ref unknown(m.mk_fresh_const("R", re_sort), m);
    expr_ref stuck(u.re.mk_derivative(ele, unknown), m);
    check(stuck, stuck);
}

static void test_shared_regex_constructor_boundaries() {
    ast_manager m;
    reg_decl_plugins(m);
    seq_util u(m);
    seq_rewriter rw(m);
    sort_ref re_sort(u.re.mk_re(u.str.mk_string_sort()), m);
    expr_ref ab(u.re.mk_range(re_sort, 'a', 'b'), m);
    expr_ref full(u.re.mk_full_seq(re_sort), m);
    expr_ref dot(u.re.mk_full_char(re_sort), m);
    expr_ref dot_plus(u.re.mk_plus(dot), m);
    expr_ref epsilon = rw.mk_to_re(u.str.mk_string(zstring("")));
    ENSURE(rw.mk_plus(dot) == dot_plus);
    ENSURE(rw.mk_re_append(dot, full) == dot_plus);
    ENSURE(rw.mk_re_append(full, dot) == dot_plus);
    ENSURE(rw.mk_complement(epsilon) == dot_plus);
    ENSURE(rw.mk_star(dot_plus) == full);
    ENSURE(rw.mk_re_xor_simplified(full, rw.mk_complement(ab)) == ab);

    expr_ref max_loop = rw.mk_loop(ab, UINT_MAX, UINT_MAX);
    expr_ref almost_max = rw.mk_loop(ab, UINT_MAX - 1, UINT_MAX - 1);
    expr_ref twice = rw.mk_loop(ab, 2, 2);
    ENSURE(rw.mk_re_append(ab, almost_max) == max_loop);
    ENSURE(rw.mk_re_append(almost_max, ab) == max_loop);
    ENSURE(u.re.is_concat(rw.mk_re_append(ab, max_loop)));
    ENSURE(u.re.is_concat(rw.mk_re_append(max_loop, ab)));
    ENSURE(u.re.is_concat(rw.mk_re_append(max_loop, twice)));
    expr_ref unbounded = rw.mk_loop(ab, UINT_MAX);
    expr_ref one_or_more = rw.mk_loop(ab, 1);
    ENSURE(u.re.is_concat(rw.mk_re_append(unbounded, one_or_more)));
    ENSURE(u.re.is_concat(rw.mk_re_append(unbounded, twice)));

    expr_ref many = rw.mk_loop(ab, 65536, 65536);
    expr_ref nested = rw.mk_loop(many, 65536, 65536);
    expr* inner = nullptr;
    unsigned lo = 0, hi = 0;
    ENSURE(u.re.is_loop(nested, inner, lo, hi));
    ENSURE(inner == many && lo == 65536 && hi == 65536);
    many = rw.mk_loop(ab, 65536);
    nested = rw.mk_loop(many, 65536);
    ENSURE(u.re.is_loop(nested, inner, lo));
    ENSURE(inner == many && lo == 65536);

    // A star absorbs a loop whose interval contains one repetition.
    expr_ref ab_star = rw.mk_star(ab);
    ENSURE(rw.mk_star(rw.mk_loop(ab, 0, 3)) == ab_star);
    ENSURE(rw.mk_star(rw.mk_loop(ab, 1, 3)) == ab_star);
    ENSURE(rw.mk_star(one_or_more) == ab_star);
    ENSURE(rw.mk_star(rw.mk_loop(dot, 0, 1)) == full);
    ENSURE(rw.mk_star(u.re.mk_loop(ab, 0u, 0u)) != ab_star);

    expr_ref two_or_three = rw.mk_loop(ab, 2, 3);
    expr_ref bounded_star = rw.mk_star(two_or_three);
    ENSURE(u.re.is_star(bounded_star, inner) && inner == two_or_three);
    ENSURE(rw.mk_star(rw.mk_loop(rw.mk_loop(two_or_three, 0, 3), 1)) == bounded_star);
    expr_ref at_least_two = rw.mk_loop(ab, 2);
    expr_ref zero_or_at_least_two = rw.mk_loop(at_least_two, 0);
    ENSURE(u.re.is_star(zero_or_at_least_two, inner) && inner == at_least_two);
    expr_ref ch_a(u.mk_char('a'), m);
    for (auto kind : {seq::derivative_kind::antimirov_t, seq::derivative_kind::brzozowski_t}) {
        for (expr* r : {bounded_star.get(), zero_or_at_least_two.get()}) {
            expr_ref derivative = rw.get_derive()(kind, ch_a, r);
            ENSURE(m.is_false(rw.is_nullable(derivative)));
        }
    }
}

// mk_re_xor must not pull a single complement out of an XOR, as in
// r XOR comp(s) = comp(r XOR s).  regex_bisim reads a non-XOR state t as
// the pair (empty, t), and derivatives of comp(r XOR s) are again
// complemented, non-XOR states, so the bisimulation of comp(P_7) and
// P_11.N used to degenerate into an emptiness check over all 7 * 11 pairs
// of derivatives instead of merging the derivatives of the two sides.
// P_k = (a^k)*.a{0,k-1} denotes a* with k derivatives and
// N = (allchar \ a).all, so both sides denote the words that contain a
// character other than 'a'.
static void test_xor_keeps_single_complement() {
    ast_manager m;
    reg_decl_plugins(m);
    seq_util u(m);
    seq_rewriter rw(m);
    th_rewriter trw(m);
    sort_ref re_sort(u.re.mk_re(u.str.mk_string_sort()), m);
    expr_ref a(u.re.mk_to_re(u.str.mk_string(zstring("a"))), m);
    auto mk_P = [&](unsigned k) {
        expr_ref cycle(u.re.mk_star(u.re.mk_loop(a, k, k)), m);
        expr_ref tail(u.re.mk_loop(a, 0u, k - 1), m);
        return expr_ref(u.re.mk_concat(cycle, tail), m);
    };
    expr_ref dot(u.re.mk_full_char(re_sort), m);
    expr_ref not_a(u.re.mk_diff(dot, a), m);
    expr_ref N(u.re.mk_concat(not_a, u.re.mk_full_seq(re_sort)), m);
    expr_ref lhs(u.re.mk_complement(mk_P(7)), m);
    expr_ref rhs(u.re.mk_concat(mk_P(11), N), m);
    trw(lhs);
    trw(rhs);
    ENSURE(u.re.is_complement(lhs) && !u.re.is_complement(rhs));

    // The pair (comp(P_7), P_11.N) needs fewer than 7 + 11 merges, while
    // the product of derivative pairs needed 7 * 11 = 77 steps.
    for (bool swap : {false, true}) {
        seq::regex_bisim bisim(rw);
        bisim.set_step_bound(50);
        lbool eq = swap ? bisim.are_equivalent(rhs, lhs) : bisim.are_equivalent(lhs, rhs);
        ENSURE(eq == l_true);
    }
    ENSURE(u.re.is_xor(rw.mk_re_xor_simplified(lhs, rhs)));
    ENSURE(u.re.is_xor(rw.mk_re_xor_simplified(rhs, lhs)));
}

// regex_bisim decides equivalence for every interpretation of the free
// constants of its arguments.  The path condition of each derivative leaf
// is evaluated: a leaf with an unsatisfiable path condition is never
// reached, and a distinguishing leaf proves inequivalence only when every
// path condition leading to it is satisfiable under every interpretation.
static void test_guard_evaluation() {
    ast_manager m;
    reg_decl_plugins(m);
    seq_util u(m);
    seq_rewriter rw(m);
    arith_util a(m);
    bv_util bv(m);
    array_util ar(m);

    auto check = [&](expr* p, expr* q, lbool expected) {
        seq::regex_bisim bisim(rw);
        lbool eq = bisim.are_equivalent(p, q);
        if (eq != expected)
            std::cout << "bisim(" << mk_pp(p, m) << ", " << mk_pp(q, m) << ") = " << eq
                      << ", expected " << expected << "\n";
        ENSURE(eq == expected);
    };
    auto unit_re = [&](expr* e) { return expr_ref(u.re.mk_to_re(u.str.mk_unit(e)), m); };
    auto re_sort_of = [&](sort* elem) { return u.re.mk_re(u.str.mk_seq(elem)); };
    auto str_re = [&](char const* s) { return expr_ref(u.re.mk_to_re(u.str.mk_string(zstring(s))), m); };

    // The values of a finite element sort cover it: the leaf on the path
    // where the element differs from every value is unreachable.
    expr_ref bools(u.re.mk_union(unit_re(m.mk_true()), unit_re(m.mk_false())), m);
    check(bools, u.re.mk_full_char(re_sort_of(m.mk_bool_sort())), l_true);
    expr_ref bv1s(u.re.mk_union(unit_re(bv.mk_numeral(rational(0), 1)), unit_re(bv.mk_numeral(rational(1), 1))), m);
    check(bv1s, u.re.mk_full_char(re_sort_of(bv.mk_sort(1))), l_true);
    // Over Int that path is reachable.
    expr_ref ints(u.re.mk_union(unit_re(a.mk_int(0)), unit_re(a.mk_int(1))), m);
    check(ints, u.re.mk_full_char(re_sort_of(a.mk_int())), l_false);

    // Constants of an uninterpreted sort may or may not be equal, but the
    // element v0 = c exists under every interpretation.
    sort* U = m.mk_uninterpreted_sort(symbol("U"));
    expr_ref c1(m.mk_const(symbol("c1"), U), m), c2(m.mk_const(symbol("c2"), U), m);
    check(unit_re(c1), unit_re(c2), l_undef);
    expr_ref c1c2(u.re.mk_to_re(u.str.mk_concat(u.str.mk_unit(c1), u.str.mk_unit(c2))), m);
    check(unit_re(c1), c1c2, l_false);

    // The predicate array of re.of_pred is a free constant.
    sort* char_re = re_sort_of(u.mk_char_sort());
    expr_ref A(m.mk_const(symbol("A"), ar.mk_array_sort(u.mk_char_sort(), m.mk_bool_sort())), m);
    expr_ref ofA(u.re.mk_of_pred(A), m);
    check(ofA, str_re("a"), l_undef);
    check(ofA, u.re.mk_empty(char_re), l_undef);
    // Leaves behind an undecided path condition are still explored.
    expr_ref ab_star(u.re.mk_star(u.re.mk_union(str_re("a"), str_re("b"))), m);
    expr_ref a_star_b_star(u.re.mk_star(u.re.mk_concat(u.re.mk_star(str_re("a")), u.re.mk_star(str_re("b")))), m);
    expr_ref lhs(u.re.mk_concat(ofA, ab_star), m), rhs(u.re.mk_concat(ofA, a_star_b_star), m);
    check(lhs, rhs, l_true);
    check(lhs, u.re.mk_concat(ofA, u.re.mk_star(str_re("a"))), l_undef);

    // The min_length of a parametric regex is only a lower bound:
    // to_re(x ++ "b") denotes {"ab"} for x = "a".
    expr_ref x(m.mk_const(symbol("x"), u.str.mk_string_sort()), m);
    expr_ref xb(u.re.mk_to_re(u.str.mk_concat(x, u.str.mk_string(zstring("b")))), m);
    expr_ref all(u.re.mk_full_seq(char_re), m);
    check(u.re.mk_concat(xb, all), u.re.mk_concat(str_re("ab"), all), l_undef);
    check(u.re.mk_union(xb, str_re("zz")), u.re.mk_union(str_re("ab"), str_re("zz")), l_undef);

    // A predicate array built by stores over a constant array is expanded
    // into conditions on the element, which are evaluated exactly: AC = [ac].
    sort* char_set = ar.mk_array_sort(u.mk_char_sort(), m.mk_bool_sort());
    auto store = [&](expr* arr, unsigned ch, expr* val) {
        expr* args[3] = { arr, u.mk_char(ch), val };
        return expr_ref(ar.mk_store(3, args), m);
    };
    expr_ref no_chars(ar.mk_const_array(char_set, m.mk_false()), m);
    expr_ref AC(u.re.mk_of_pred(store(store(no_chars, 'a', m.mk_true()), 'c', m.mk_true())), m);
    check(AC, u.re.mk_union(str_re("a"), str_re("c")), l_true);
    check(AC, str_re("a"), l_false);
    expr_ref ACd(u.re.mk_concat(AC, str_re("d")), m);
    expr_ref ACb(u.re.mk_inter(u.re.mk_concat(AC, all), u.re.mk_concat(str_re("b"), all)), m);
    check(ACd, u.re.mk_union(ACd, ACb), l_true);
    // The outermost store at an index takes precedence.
    expr_ref overwritten(u.re.mk_of_pred(store(store(no_chars, 'a', m.mk_true()), 'a', m.mk_false())), m);
    check(overwritten, u.re.mk_empty(char_re), l_true);
}

static void test_unsupported_lambda_predicates() {
    ast_manager m;
    reg_decl_plugins(m);
    seq_util u(m);
    seq_rewriter rw(m);
    seq::regex_bisim bisim(rw);
    sort* char_sort = u.mk_char_sort();
    sort_ref re_sort(u.re.mk_re(u.str.mk_string_sort()), m);
    symbol name("ch");
    expr_ref ch(m.mk_var(0, char_sort), m);
    expr_ref literal(u.re.mk_range(re_sort, 'a', 'a'), m);
    auto check = [&](expr* body) {
        expr_ref pred(m.mk_lambda(1, &char_sort, &name, body), m);
        expr_ref regex(u.re.mk_of_pred(pred), m);
        ENSURE(bisim.are_equivalent(regex, literal) == l_undef);
        ENSURE(bisim.are_equivalent(literal, regex) == l_undef);
        expr_ref star(u.re.mk_star(regex), m);
        expr_ref literal_star(u.re.mk_star(literal), m);
        ENSURE(bisim.are_equivalent(star, literal_star) == l_undef);
    };

    func_decl_ref p(m.mk_func_decl(symbol("P"), 1, &char_sort, m.mk_bool_sort()), m);
    expr_ref application(m.mk_app(p.get(), ch.get()), m);
    check(application);
    expr_ref parameter(m.mk_const(symbol("parameter"), char_sort), m);
    expr_ref symbolic(m.mk_eq(ch, parameter), m);
    check(symbolic);
    expr_ref free_var(m.mk_var(1, char_sort), m);
    expr_ref open(m.mk_eq(ch, free_var), m);
    check(open);
    expr_ref free_word(u.str.mk_unit(ch), m);
    expr_ref free_regex(u.re.mk_to_re(free_word), m);
    ENSURE(bisim.are_equivalent(free_regex, literal) == l_undef);
}

static void test_lambda_range_predicates() {
    ast_manager m;
    reg_decl_plugins(m);
    seq_util u(m);
    seq_rewriter rw(m);
    seq::regex_bisim bisim(rw);
    sort* char_sort = u.mk_char_sort();
    sort_ref re_sort(u.re.mk_re(u.str.mk_string_sort()), m);
    symbol name("ch");
    expr_ref ch(m.mk_var(0, char_sort), m);
    auto of_pred = [&](expr* body) {
        expr_ref pred(m.mk_lambda(1, &char_sort, &name, body), m);
        return expr_ref(u.re.mk_of_pred(pred), m);
    };
    auto interval = [&](unsigned lo, unsigned hi) {
        expr_ref lower(u.mk_char(lo), m), upper(u.mk_char(hi), m);
        expr_ref ge(u.mk_le(lower, ch), m), le(u.mk_le(ch, upper), m);
        return expr_ref(m.mk_and(ge, le), m);
    };
    auto check = [&](expr* p, expr* q, lbool expected) {
        lbool result = bisim.are_equivalent(p, q);
        if (result != expected)
            std::cout << "bisim(" << mk_pp(p, m) << ", " << mk_pp(q, m) << ") = " << result
                      << ", expected " << expected << "\n";
        ENSURE(result == expected);
        ENSURE(bisim.are_equivalent(q, p) == expected);
    };

    expr_ref az_body = interval('a', 'z');
    expr_ref az = of_pred(az_body);
    expr_ref range(u.re.mk_range(re_sort, 'a', 'z'), m);
    expr_ref shorter(u.re.mk_range(re_sort, 'a', 'y'), m);
    check(az, range, l_true);
    check(az, shorter, l_false);
    expr_ref a(u.mk_char('a'), m);
    expr_ref singleton_body(m.mk_eq(ch, a), m);
    expr_ref singleton = of_pred(singleton_body);
    expr_ref singleton_range(u.re.mk_range(re_sort, 'a', 'a'), m);
    check(singleton, singleton_range, l_true);

    expr_ref empty_body = interval('z', 'a');
    expr_ref empty = of_pred(empty_body);
    expr_ref none(u.re.mk_empty(re_sort), m), dot(u.re.mk_full_char(re_sort), m);
    check(empty, none, l_true);
    expr_ref no_chars = of_pred(m.mk_false()), all_chars = of_pred(m.mk_true());
    check(no_chars, none, l_true);
    check(all_chars, dot, l_true);
    for (unsigned c : {0u, u.max_char()}) {
        expr_ref body = interval(c, c);
        expr_ref pred = of_pred(body);
        expr_ref expected(u.re.mk_range(re_sort, c, c), m);
        check(pred, expected, l_true);
    }

    expr_ref af_body = interval('a', 'f'), xz_body = interval('x', 'z');
    expr_ref union_body(m.mk_or(af_body, xz_body), m);
    expr_ref union_pred = of_pred(union_body);
    expr_ref af(u.re.mk_range(re_sort, 'a', 'f'), m), xz(u.re.mk_range(re_sort, 'x', 'z'), m);
    expr_ref union_range(u.re.mk_union(af, xz), m);
    check(union_pred, union_range, l_true);
    expr_ref not_body(m.mk_not(az_body), m);
    expr_ref not_pred = of_pred(not_body);
    expr_ref difference(u.re.mk_diff(dot, range), m);
    check(not_pred, difference, l_true);
    expr_ref complement(u.re.mk_complement(range), m);
    check(not_pred, complement, l_false);

    expr_ref pred_star(u.re.mk_star(az), m), range_star(u.re.mk_star(range), m);
    check(pred_star, range_star, l_true);
    expr_ref pred_concat(u.re.mk_concat(union_pred, pred_star), m);
    expr_ref range_concat(u.re.mk_concat(union_range, range_star), m);
    check(pred_concat, range_concat, l_true);
    expr_ref excluded(u.re.mk_complement(shorter), m);
    expr_ref pred_inter(u.re.mk_inter(az, excluded), m);
    expr_ref range_inter(u.re.mk_inter(range, excluded), m);
    check(pred_inter, range_inter, l_true);
    expr_ref pred_loop(u.re.mk_loop(az, 2, 4), m), range_loop(u.re.mk_loop(range, 2, 4), m);
    check(pred_loop, range_loop, l_true);
}

static void test_lambda_predicate_language_oracle() {
    ast_manager m;
    reg_decl_plugins(m);
    seq_util u(m);
    seq_rewriter rw(m);
    seq::regex_bisim bisim(rw);
    sort* char_sort = u.mk_char_sort();
    sort_ref re_sort(u.re.mk_re(u.str.mk_string_sort()), m);
    symbol name("ch");
    expr_ref ch(m.mk_var(0, char_sort), m);

    // These disjoint cells cover Unicode. Every generated predicate is
    // constant on each cell, so one representative per cell is exhaustive.
    unsigned const bounds[][2] = {
        {0, 0}, {1, 'a' - 1}, {'a', 'a'}, {'b', 'b'}, {'b' + 1, u.max_char() - 1}, {u.max_char(), u.max_char()}
    };
    constexpr unsigned alphabet = 6, max_length = 3, word_count = 259;
    using language = std::bitset<word_count>;
    std::vector<std::vector<unsigned>> words(1);
    words.reserve(word_count);
    for (unsigned i = 0; i < words.size(); ++i) {
        if (words[i].size() == max_length)
            continue;
        for (unsigned c = 0; c < alphabet; ++c) {
            auto next = words[i];
            next.push_back(c);
            words.push_back(next);
        }
    }
    ENSURE(words.size() == word_count);
    auto index = [&](std::vector<unsigned> const& word, unsigned begin, unsigned end) {
        unsigned result = 0;
        for (unsigned i = begin; i < end; ++i)
            result = 1 + alphabet * result + word[i];
        return result;
    };
    std::array<std::array<unsigned, max_length + 1>, word_count> prefixes{}, suffixes{};
    std::array<unsigned, word_count> reversed{};
    for (unsigned i = 0; i < word_count; ++i) {
        for (unsigned k = 0; k <= words[i].size(); ++k) {
            prefixes[i][k] = index(words[i], 0, k);
            suffixes[i][k] = index(words[i], k, static_cast<unsigned>(words[i].size()));
        }
        auto reverse = words[i];
        std::reverse(reverse.begin(), reverse.end());
        reversed[i] = index(reverse, 0, static_cast<unsigned>(reverse.size()));
    }
    auto concat = [&](language const& a, language const& b) {
        language result;
        for (unsigned i = 0; i < word_count; ++i)
            for (unsigned k = 0; k <= words[i].size(); ++k)
                if (a[prefixes[i][k]] && b[suffixes[i][k]]) {
                    result[i] = true;
                    break;
                }
        return result;
    };
    auto star = [&](language const& a) {
        language result;
        result[0] = true;
        for (unsigned i = 1; i < word_count; ++i)
            for (unsigned k = 1; k <= words[i].size(); ++k)
                if (a[prefixes[i][k]] && result[suffixes[i][k]]) {
                    result[i] = true;
                    break;
                }
        return result;
    };
    struct test_case {
        expr_ref regex;
        expr_ref concrete;
        language accepts;
    };
    std::vector<test_case> cases;
    expr_ref_vector guards(m), ranges(m);
    for (auto const& bound : bounds) {
        expr_ref lo(u.mk_char(bound[0]), m), hi(u.mk_char(bound[1]), m);
        expr_ref lower(u.mk_le(lo, ch), m), upper(u.mk_le(ch, hi), m);
        guards.push_back(m.mk_and(lower, upper));
        ranges.push_back(u.re.mk_range(re_sort, bound[0], bound[1]));
    }
    for (unsigned mask = 0; mask < (1u << alphabet); ++mask) {
        language accepts;
        expr_ref concrete(u.re.mk_empty(re_sort), m);
        for (unsigned c = 0; c < alphabet; ++c)
            if (mask & (1u << c)) {
                accepts[c + 1] = true;
                concrete = u.re.mk_union(concrete, ranges.get(c));
            }
        cases.push_back({concrete, concrete, accepts});
        for (bool negated : {false, true}) {
            expr_ref body(m.mk_false(), m);
            for (unsigned c = 0; c < alphabet; ++c)
                if (bool(mask & (1u << c)) != negated)
                    body = m.mk_or(body, guards.get(c));
            if (negated)
                body = m.mk_not(body);
            expr_ref lambda(m.mk_lambda(1, &char_sort, &name, body), m);
            expr_ref regex(u.re.mk_of_pred(lambda), m);
            cases.push_back({regex, concrete, accepts});
        }
    }
    language epsilon, full;
    epsilon[0] = true;
    full.set();
    expr_ref empty_word(u.str.mk_string(zstring("")), m);
    expr_ref epsilon_regex(u.re.mk_to_re(empty_word), m), full_regex(u.re.mk_full_seq(re_sort), m);
    cases.push_back({epsilon_regex, epsilon_regex, epsilon});
    cases.push_back({full_regex, full_regex, full});

    auto build = [&](unsigned op, expr* a, expr* b) -> expr_ref {
        switch (op) {
        case 0: return expr_ref(u.re.mk_union(a, b), m);
        case 1: return expr_ref(u.re.mk_inter(a, b), m);
        case 2: return expr_ref(u.re.mk_diff(a, b), m);
        case 3: return expr_ref(u.re.mk_xor(a, b), m);
        case 4: return expr_ref(u.re.mk_concat(a, b), m);
        case 5: return expr_ref(u.re.mk_complement(a), m);
        case 6: return expr_ref(u.re.mk_star(a), m);
        case 7: return expr_ref(u.re.mk_plus(a), m);
        case 8: return expr_ref(u.re.mk_opt(a), m);
        case 9: return expr_ref(u.re.mk_loop(a, 2, 3), m);
        case 10: return expr_ref(u.re.mk_loop(a, 1), m);
        case 11: return expr_ref(u.re.mk_reverse(a), m);
        default: UNREACHABLE(); return expr_ref(m);
        }
    };

    unsigned seed = 17;
    auto choose = [&]() {
        seed = 1664525u * seed + 1013904223u;
        return seed % static_cast<unsigned>(cases.size());
    };
    for (unsigned round = 0; round < 4; ++round) {
        for (unsigned op = 0; op < 12; ++op) {
            auto a = cases[choose()];
            auto b = cases[choose()];
            expr_ref regex = build(op, a.regex, b.regex);
            expr_ref concrete = build(op, a.concrete, b.concrete);
            language accepts;
            switch (op) {
            case 0: accepts = a.accepts | b.accepts; break;
            case 1: accepts = a.accepts & b.accepts; break;
            case 2: accepts = a.accepts & ~b.accepts; break;
            case 3: accepts = a.accepts ^ b.accepts; break;
            case 4: accepts = concat(a.accepts, b.accepts); break;
            case 5: accepts = ~a.accepts; break;
            case 6: accepts = star(a.accepts); break;
            case 7: accepts = concat(a.accepts, star(a.accepts)); break;
            case 8: accepts = a.accepts | epsilon; break;
            case 9: {
                language square = concat(a.accepts, a.accepts);
                accepts = square | concat(square, a.accepts);
                break;
            }
            case 10: accepts = concat(a.accepts, star(a.accepts)); break;
            case 11:
                for (unsigned i = 0; i < word_count; ++i)
                    accepts[i] = a.accepts[reversed[i]];
                break;
            }
            cases.push_back({regex, concrete, accepts});
        }
    }

    // Clipping makes equality of the finite truth tables equality of the
    // entire languages, not merely agreement on a bounded sample of words.
    expr_ref dot(u.re.mk_full_char(re_sort), m);
    expr_ref bound(u.re.mk_loop(dot, 0, max_length), m);
    expr_ref_vector inputs(m);
    unsigned unbounded_checks = 0;
    for (auto const& c : cases) {
        ENSURE(bisim.are_equivalent(c.regex, c.concrete) == l_true);
        ENSURE(bisim.are_equivalent(c.concrete, c.regex) == l_true);
        unbounded_checks += 2;
        inputs.push_back(u.re.mk_inter(c.regex, bound));
    }
    unsigned checks = 0;
    for (unsigned i = 0; i < cases.size(); ++i)
        for (unsigned j = 0; j < cases.size(); ++j) {
            if (i == j)
                continue;
            lbool expected = cases[i].accepts == cases[j].accepts ? l_true : l_false;
            lbool actual = bisim.are_equivalent(inputs.get(i), inputs.get(j));
            if (actual != expected)
                std::cout << "oracle pair " << i << ", " << j << ": " << actual << " expected " << expected
                          << "\nleft: " << mk_pp(inputs.get(i), m) << "\nright: " << mk_pp(inputs.get(j), m) << "\n";
            ENSURE(actual == expected);
            ++checks;
            if (expected == l_false) {
                // A differing truth-table entry is also a distinguishing
                // word for the original, unbounded languages.
                ENSURE(bisim.are_equivalent(cases[i].regex, cases[j].regex) == l_false);
                ++unbounded_checks;
            }
        }
    std::cout << "lambda predicate oracle: " << cases.size() << " regexes, " << word_count
              << " character-class words, " << checks << " bounded and " << unbounded_checks
              << " unbounded equivalence checks\n";
}

static void test_lambda_predicate_cycles() {
    ast_manager m;
    reg_decl_plugins(m);
    seq_util u(m);
    seq_rewriter rw(m);
    seq::regex_bisim bisim(rw);
    sort* char_sort = u.mk_char_sort();
    sort_ref re_sort(u.re.mk_re(u.str.mk_string_sort()), m);
    symbol name("ch");
    expr_ref ch(m.mk_var(0, char_sort), m), a(u.mk_char('a'), m), b(u.mk_char('b'), m);
    expr_ref is_a(m.mk_eq(a, ch), m), is_b(m.mk_eq(b, ch), m);
    expr_ref body(m.mk_or(is_a, is_b), m);
    expr_ref lambda(m.mk_lambda(1, &char_sort, &name, body), m);
    expr_ref pred(u.re.mk_of_pred(lambda), m);
    auto periodic = [&](unsigned k) {
        expr_ref block(u.re.mk_loop(pred, k, k), m);
        expr_ref cycle(u.re.mk_star(block), m);
        expr_ref tail(u.re.mk_loop(pred, 0u, k - 1), m);
        return expr_ref(u.re.mk_concat(cycle, tail), m);
    };
    expr_ref p7 = periodic(7), p11 = periodic(11);
    expr_ref dot(u.re.mk_full_char(re_sort), m), full(u.re.mk_full_seq(re_sort), m);
    expr_ref outside(u.re.mk_diff(dot, pred), m);
    expr_ref suffix(u.re.mk_concat(outside, full), m);
    expr_ref lhs(u.re.mk_complement(p7), m), rhs(u.re.mk_concat(p11, suffix), m);
    bisim.set_step_bound(50);
    ENSURE(bisim.are_equivalent(lhs, rhs) == l_true);
    ENSURE(bisim.are_equivalent(rhs, lhs) == l_true);
    expr_ref seven(u.re.mk_loop(pred, 7, 7), m), eight(u.re.mk_loop(pred, 8, 8), m);
    ENSURE(bisim.are_equivalent(seven, eight) == l_false);
    ENSURE(bisim.are_equivalent(eight, seven) == l_false);
}

static void test_lambda_predicate_unknown() {
    ast_manager m;
    reg_decl_plugins(m);
    seq_util u(m);
    seq_rewriter rw(m);
    seq::regex_bisim bisim(rw);
    sort* char_sort = u.mk_char_sort();
    sort_ref re_sort(u.re.mk_re(u.str.mk_string_sort()), m);
    symbol name("ch");
    expr_ref ch(m.mk_var(0, char_sort), m), a(u.mk_char('a'), m), b(u.mk_char('b'), m);
    expr_ref lo(u.mk_le(a, ch), m), hi(u.mk_le(ch, b), m);
    expr_ref body(m.mk_and(lo, hi), m);
    expr_ref lambda(m.mk_lambda(1, &char_sort, &name, body), m);
    expr_ref pred(u.re.mk_of_pred(lambda), m), range(u.re.mk_range(re_sort, 'a', 'b'), m);
    expr_ref only_a(u.re.mk_range(re_sort, 'a', 'a'), m);
    bisim.set_step_bound(0);
    ENSURE(bisim.are_equivalent(pred, only_a) == l_undef);
    bisim.set_step_bound(50000);
    ENSURE(bisim.are_equivalent(pred, only_a) == l_false);

    expr_ref x(m.mk_const(symbol("x"), u.str.mk_string_sort()), m);
    expr_ref tail(u.re.mk_to_re(x), m), a_tail(u.re.mk_to_re(u.str.mk_string(zstring("a"))), m);
    expr_ref lhs(u.re.mk_concat(pred, tail), m), rhs(u.re.mk_concat(range, tail), m);
    ENSURE(bisim.are_equivalent(lhs, rhs) == l_true);
    rhs = u.re.mk_concat(range, a_tail);
    ENSURE(bisim.are_equivalent(lhs, rhs) == l_undef);
    ENSURE(bisim.are_equivalent(rhs, lhs) == l_undef);

    array_util arrays(m);
    sort_ref char_set(arrays.mk_array_sort(char_sort, m.mk_bool_sort()), m);
    expr_ref parameter(m.mk_const(symbol("A"), char_set), m);
    expr_ref prefix(u.re.mk_of_pred(parameter), m);
    lhs = u.re.mk_concat(prefix, pred);
    rhs = u.re.mk_concat(prefix, range);
    ENSURE(bisim.are_equivalent(lhs, rhs) == l_true);
    rhs = u.re.mk_concat(prefix, only_a);
    ENSURE(bisim.are_equivalent(lhs, rhs) == l_undef);
    ENSURE(bisim.are_equivalent(rhs, lhs) == l_undef);

    expr_ref flag(m.mk_const(symbol("flag"), m.mk_bool_sort()), m);
    expr_ref conditional(m.mk_ite(flag, pred, only_a), m);
    ENSURE(bisim.are_equivalent(conditional, range) == l_undef);

    expr_ref opaque(m.mk_const(symbol("R"), re_sort), m);
    expr_ref opaque_star(u.re.mk_star(opaque), m);
    lhs = u.re.mk_concat(pred, opaque_star);
    rhs = u.re.mk_concat(range, opaque_star);
    ENSURE(bisim.are_equivalent(lhs, rhs) == l_true);
    ENSURE(bisim.are_equivalent(lhs, range) == l_undef);
}

// The same queries end to end: the rewriter, the nseq request facet and
// the emptiness check of the seq solver consult regex_bisim or evaluate
// derivative path conditions in the same way.
static void test_guard_evaluation_end_to_end() {
    struct query {
        char const* spec;
        char const* result;
        bool        expected; // whether the response must be (or must not be) result
    };
    query const queries[] = {
        { "(define-fun P () RegLan (re.of.pred (lambda ((c Unicode)) (and (char.<= (_ Char 97) c) (char.<= c (_ Char 98))))))\n"
          "(assert (not (= (re.* (re.++ P P)) (re.* (re.++ (re.range \"a\" \"b\") (re.range \"a\" \"b\"))))))\n", "unsat\n", true },
        { "(define-fun P () RegLan (re.of.pred (lambda ((c Unicode)) (and (char.<= (_ Char 97) c) (char.<= c (_ Char 98))))))\n"
          "(assert (= P (str.to_re \"a\")))\n", "unsat\n", true },
        { "(define-fun P () RegLan (re.of.pred (lambda ((c Unicode)) (not (and (char.<= (_ Char 97) c) (char.<= c (_ Char 98)))))))\n"
          "(assert (= P (re.comp (re.range \"a\" \"b\"))))\n", "unsat\n", true },
        // {true} | {false} denotes every Bool word of length one.
        { "(define-fun L () (RegEx (Seq Bool)) (re.union (seq.to.re (seq.unit true)) (seq.to.re (seq.unit false))))\n"
          "(assert (not (= L (as re.allchar (RegEx (Seq Bool))))))\n", "unsat\n", true },
        // A = (lambda c. c = 'a') is a solution.
        { "(declare-const A (Array Unicode Bool))\n"
          "(assert (= (re.of.pred A) (str.to_re \"a\")))\n", "unsat\n", false },
        // x = "a" is a solution.
        { "(declare-const x String)\n"
          "(assert (= (re.++ (str.to_re (str.++ x \"b\")) re.all) (re.++ (str.to_re \"ab\") re.all)))\n", "unsat\n", false },
        // (re.range x y) is empty unless x and y are single characters.
        { "(declare-const x String)\n(declare-const y String)\n"
          "(assert (= (str.len x) 2))\n"
          "(assert (not (= (re.range x y) re.none)))\n", "sat\n", false },
        // AC = [ac], so AC·Σ* ∩ "b"·Σ* is empty.
        { "(define-fun AC () RegLan (re.of.pred (store (store ((as const (Array Unicode Bool)) false) (_ Char 97) true) (_ Char 99) true)))\n"
          "(define-fun L () RegLan (re.++ AC (str.to_re \"d\")))\n"
          "(assert (not (= L (re.union L (re.inter (re.++ AC re.all) (re.++ (str.to_re \"b\") re.all))))))\n", "unsat\n", true },
        { "(define-fun AC () RegLan (re.of.pred (store (store ((as const (Array Unicode Bool)) false) (_ Char 97) true) (_ Char 99) true)))\n"
          "(assert (= (re.inter (re.++ AC re.all) (re.++ (str.to_re \"b\") re.all)) re.none))\n", "sat\n", true },
    };
    for (char const* solver : { "nseq", "seq" }) {
        for (auto const& q : queries) {
            Z3_config cfg = Z3_mk_config();
            Z3_context ctx = Z3_mk_context(cfg);
            Z3_del_config(cfg);
            std::string spec = std::string("(set-option :smt.string_solver ") + solver + ")\n" + q.spec + "(check-sat)\n";
            std::string response = Z3_eval_smtlib2_string(ctx, spec.c_str());
            bool ok = (response == q.result) == q.expected;
            if (!ok)
                std::cout << spec << "-> " << response;
            ENSURE(ok);
            Z3_del_context(ctx);
        }
    }
}

// re.allchar is classical, so a leaf built from it is non-empty under every
// interpretation and decides inequivalence without being explored.
static void test_classical_allchar() {
    ast_manager m;
    reg_decl_plugins(m);
    seq_util u(m);
    seq_rewriter rw(m);
    sort* re_sort = u.re.mk_re(u.str.mk_string_sort());

    auto check = [&](expr* p0, expr* q0, unsigned step_bound, lbool expected) {
        expr_ref p(p0, m), q(q0, m);
        for (bool swap : { false, true }) {
            seq::regex_bisim bisim(rw);
            bisim.set_step_bound(step_bound);
            lbool eq = swap ? bisim.are_equivalent(q, p) : bisim.are_equivalent(p, q);
            if (eq != expected)
                std::cout << "bisim(" << mk_pp(p, m) << ", " << mk_pp(q, m) << ") = " << eq
                          << ", expected " << expected << "\n";
            ENSURE(eq == expected);
        }
    };
    auto str_re = [&](char const* s) { return expr_ref(u.re.mk_to_re(u.str.mk_string(zstring(s))), m); };
    expr_ref dot(u.re.mk_full_char(re_sort), m);
    expr_ref a = str_re("a"), b = str_re("b");
    expr_ref dot_a(u.re.mk_concat(dot, a), m), dot_b(u.re.mk_concat(dot, b), m);

    // Without exploration steps only the shortcuts on p XOR q can decide:
    // the sides have shortest words of lengths 2 and 1, and .+ is non-empty.
    check(dot_a, a, 0, l_false);
    expr_ref dot_plus(u.re.mk_plus(dot), m);
    expr_ref none(u.re.mk_empty(re_sort), m);
    check(dot_plus, none, 0, l_false);
    // The derivative of .. XOR a. for v0 != 'a' is the bare leaf re.allchar.
    expr_ref dot_dot(u.re.mk_concat(dot, dot), m);
    expr_ref a_dot(u.re.mk_concat(a, dot), m);
    check(dot_dot, a_dot, 1, l_false);
    // Equivalences are still proved.
    expr_ref a_or_b(u.re.mk_union(a, b), m);
    expr_ref dot_a_or_b(u.re.mk_concat(dot, a_or_b), m);
    expr_ref dot_a_or_dot_b(u.re.mk_union(dot_a, dot_b), m);
    check(dot_a_or_b, dot_a_or_dot_b, 50000, l_true);
    expr_ref dot_star(u.re.mk_star(dot), m);
    expr_ref dot_dot_star(u.re.mk_concat(dot, dot_star), m);
    expr_ref dot_star_dot(u.re.mk_concat(dot_star, dot), m);
    check(dot_dot_star, dot_star_dot, 50000, l_true);
}

void tst_seq_regex_bisim() {
    test_a_star_neq_ab_star();
    test_derive_cache_per_ele();
    test_derive_union_normalization();
    test_derive_reverse_union_normalization();
    test_derive_concat_normalization();
    test_derive_repetition_normalization();
    test_derive_reverse_smart_constructors();
    test_cofactor_smart_constructors();
    test_shared_regex_constructor_boundaries();
    test_xor_keeps_single_complement();
    test_guard_evaluation();
    test_unsupported_lambda_predicates();
    test_lambda_range_predicates();
    test_lambda_predicate_language_oracle();
    test_lambda_predicate_cycles();
    test_lambda_predicate_unknown();
    test_guard_evaluation_end_to_end();
    test_classical_allchar();
}
