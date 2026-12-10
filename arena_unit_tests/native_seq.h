/*++
Copyright (c) 2026 Microsoft Corporation

Native sequence-helper fixtures for ArenaCertified rows without SMT dispatch.

The caller supplies the honest native-helper proof-wrapper boundary. These
adapters do not claim that reduce_contains, mk_seq_reverse or elim_condition
returns a proof. Expected terms are independently constructed, raw helper
outputs: use fixture_exact:true and do not normalize the inputs before calling
arena_seq_rewrite. In particular, single-disjunct outputs retain their OR.
--*/
#pragma once

#include "ast/arith_decl_plugin.h"
#include "ast/ast_util.h"
#include "ast/rewriter/expr_safe_replace.h"
#include "ast/rewriter/seq_rewriter.h"

namespace arena_seq_fixture_detail {

// seq_util::mk_le is a smart constructor that would erase the literal
// comparisons needed to test elim_condition itself. Construct those raw.
inline app* raw_le(ast_manager& m, seq_util const& u, expr* a, expr* b) {
    expr* args[] = {a, b};
    return m.mk_app(u.get_char_family_id(), OP_CHAR_LE, 2, args);
}

inline bool contains_fixture(unsigned row, ast_manager& m, seq_util& u,
                             expr_ref& source, expr_ref& expected) {
    if (row < 679 || row > 682)
        return false;
    expr_ref_vector alternatives(m);
    if (row == 680) {
        // An unknown initial piece, with a literal needle, takes the regex
        // fallback. No literal *source* piece is used here: the helper's
        // literal-source expansion is a separate branch, not assumed sound.
        expr_ref s(m.mk_fresh_const("native-seq!S", u.mk_string_sort()), m);
        expr_ref needle(u.str.mk_string(zstring("ab")), m);
        expr_ref all(u.re.mk_full_seq(u.re.mk_re(u.mk_string_sort())), m);
        expr_ref singleton(u.re.mk_to_re(needle), m);
        expr_ref suffix(u.re.mk_concat(singleton, all), m);
        expr_ref regex(u.re.mk_concat(all, suffix), m);
        source = u.str.mk_contains(s, needle);
        alternatives.push_back(u.re.mk_in_re(s, regex));
    }
    else {
        arith_util arith(m);
        sort_ref seq_int(u.str.mk_seq(arith.mk_int()), m);
        expr_ref x(m.mk_fresh_const("native-seq!x", arith.mk_int()), m);
        expr_ref y(m.mk_fresh_const("native-seq!y", arith.mk_int()), m);
        expr_ref needle(m.mk_fresh_const("native-seq!needle", seq_int), m);
        expr_ref ux(u.str.mk_unit(x), m), uy(u.str.mk_unit(y), m);
        expr_ref haystack(m);
        if (row == 679) {
            // Known unit chunk: one candidate start, then empty needle.
            haystack = ux;
            alternatives.push_back(u.str.mk_prefix(needle, ux));
            alternatives.push_back(u.str.mk_is_empty(needle));
        }
        else if (row == 681) {
            // After a known unit, a nonliteral needle keeps containment of
            // the unknown remainder, rather than taking the regex fallback.
            expr_ref tail(m.mk_fresh_const("native-seq!tail", seq_int), m);
            haystack = u.str.mk_concat(ux, tail);
            alternatives.push_back(u.str.mk_prefix(needle, haystack));
            alternatives.push_back(u.str.mk_contains(tail, needle));
        }
        else {
            // Exhaust both units: append the final needle-is-empty disjunct.
            haystack = u.str.mk_concat(ux, uy);
            alternatives.push_back(u.str.mk_prefix(needle, haystack));
            alternatives.push_back(u.str.mk_prefix(needle, uy));
            alternatives.push_back(u.str.mk_is_empty(needle));
        }
        source = u.str.mk_contains(haystack, needle);
    }
    expected = m.mk_or(alternatives);
    return true;
}

inline bool condition_fixture(unsigned row, ast_manager& m, seq_util& u,
                              expr_ref& source, expr_ref& expected) {
    if (row < 986 || row > 989)
        return false;
    expr_ref a(u.mk_char(97), m), b(u.mk_char(98), m);
    expr_ref z(u.mk_char(122), m);
    if (row == 986) {
        // [98,max] intersect [0,97] is empty, for every value of elem.
        expr_ref elem(m.mk_fresh_const("native-seq!elem", u.mk_char_sort()), m);
        expr_ref lower(raw_le(m, u, b, elem), m);
        expr_ref upper(raw_le(m, u, elem, a), m);
        source = m.mk_and(lower, upper);
        expected = m.mk_false();
        return true;
    }
    if (row == 987) {
        // The helper treats an uninterpreted element existentially. Expose
        // that quantifier in the source theorem; never assert that a free
        // character's nontrivial range constraint is identically true.
        sort* character = u.mk_char_sort();
        symbol name("elem");
        expr_ref elem(m.mk_var(0, character), m);
        expr_ref lower(raw_le(m, u, a, elem), m);
        expr_ref upper(raw_le(m, u, elem, z), m);
        expr_ref body(m.mk_and(lower, upper), m);
        source = m.mk_exists(1, &character, &name, body);
        expected = m.mk_true();
        return true;
    }

    // A non-uninterpreted element must retain its constraints. nth_i has
    // character result sort, but is deliberately not a fresh nullary symbol.
    arith_util arith(m);
    expr_ref s(m.mk_fresh_const("native-seq!S", u.mk_string_sort()), m);
    expr_ref zero(arith.mk_int(0), m);
    expr_ref elem(u.str.mk_nth_i(s, zero), m);
    expr_ref lower(raw_le(m, u, a, elem), m);
    expr_ref upper(raw_le(m, u, elem, z), m);
    if (row == 988) {
        // Keep the genuine range while removing every listed trivially true
        // comparison category (including raw literal character comparisons).
        expr_ref_vector conditions(m);
        conditions.push_back(lower);
        conditions.push_back(upper);
        conditions.push_back(m.mk_true());
        conditions.push_back(m.mk_eq(elem, elem));
        expr_ref neq(m.mk_eq(a, b), m);
        conditions.push_back(m.mk_not(neq));
        conditions.push_back(raw_le(m, u, a, b));
        expr_ref backwards(raw_le(m, u, b, a), m);
        conditions.push_back(m.mk_not(backwards));
        source = m.mk_and(conditions);
        expected = m.mk_and(lower, upper);
        return true;
    }

    // Substitute elem=97 throughout the condition, but retain that defining
    // equality because elem is an application, not an existential constant.
    expr_ref defining(m.mk_eq(elem, a), m);
    source = m.mk_and(defining, upper);
    expr_ref reflexive(m.mk_eq(a, a), m);
    expr_ref substituted_upper(raw_le(m, u, a, z), m);
    expr_ref substituted(m.mk_and(reflexive, substituted_upper), m);
    expected = m.mk_and(defining, substituted);
    return true;
}

} // namespace arena_seq_fixture_detail

inline bool arena_seq_fixture(unsigned row, ast_manager& m,
                              expr_ref& source, expr_ref& expected) {
    // Check dispatch before constructing utilities; the parent may try this
    // adapter for fixture rows owned by other native-helper headers.
    if (!((679 <= row && row <= 682) || row == 826 || (986 <= row && row <= 989)))
        return false;
    seq_util u(m);
    if (arena_seq_fixture_detail::contains_fixture(row, m, u, source, expected) ||
        arena_seq_fixture_detail::condition_fixture(row, m, u, source, expected))
        return true;

    // There is no sequence-reverse SMT operator. Regex reversal of a singleton
    // language supplies the sound expression-level theorem:
    // reverse(to_re(("ab")^9)) = to_re(("ba")^9).
    arith_util arith(m);
    expr_ref exponent(arith.mk_int(9), m);
    expr_ref ab(u.str.mk_string(zstring("ab")), m);
    expr_ref ba(u.str.mk_string(zstring("ba")), m);
    expr_ref forward(u.str.mk_power(ab, exponent), m);
    expr_ref backward(u.str.mk_power(ba, exponent), m);
    expr_ref singleton(u.re.mk_to_re(forward), m);
    source = u.re.mk_reverse(singleton);
    expected = u.re.mk_to_re(backward);
    return true;
}

inline bool arena_seq_rewrite(unsigned row, ast_manager& m, expr* source,
                              expr_ref& actual, params_ref const& params) {
    if (!((679 <= row && row <= 682) || row == 826 || (986 <= row && row <= 989)))
        return false;
    seq_rewriter rw(m, params);
    seq_util& u = rw.u();
    if (679 <= row && row <= 682) {
        expr *haystack = nullptr, *needle = nullptr;
        if (!u.str.is_contains(source, haystack, needle))
            return false;
        expr_ref_vector alternatives(m);
        if (!rw.reduce_contains(haystack, needle, alternatives))
            return false;
        // reduce_contains returns alternatives, NOT conjunctive obligations.
        // Keep the exact vector result, including a one-argument disjunction.
        actual = m.mk_or(alternatives);
        return true;
    }
    if (row == 826) {
        expr *regex = nullptr, *sequence = nullptr;
        if (!u.re.is_reverse(source, regex) || !u.re.is_to_re(regex, sequence))
            return false;
        expr_ref reversed(m);
        if (!rw.mk_seq_reverse(sequence, reversed))
            return false;
        actual = u.re.mk_to_re(reversed);
        return true;
    }
    if (row == 987) {
        if (!is_exists(source))
            return false;
        auto* q = to_quantifier(source);
        if (q->get_num_decls() != 1 || !u.is_char(q->get_decl_sort(0)))
            return false;
        // Open the existential with a fresh, otherwise-unused symbol. Only
        // a Boolean constant result is allowed to escape this local scope.
        expr_ref witness(m.mk_fresh_const("native-seq!exists", q->get_decl_sort(0)), m);
        expr_ref bound(m.mk_var(0, q->get_decl_sort(0)), m);
        expr_safe_replace instantiate(m);
        instantiate.insert(bound, witness);
        actual = q->get_expr();
        instantiate(actual);
        rw.elim_condition(witness, actual);
        return m.is_true(actual) || m.is_false(actual);
    }

    if (!m.is_and(source) || to_app(source)->get_num_args() < 2)
        return false;
    expr* first = to_app(source)->get_arg(0);
    expr *elem = nullptr, *other = nullptr;
    if (row == 989) {
        if (!m.is_eq(first, elem, other) || is_uninterp_const(elem))
            return false;
    }
    else {
        if (!u.is_char_le(first, other, elem))
            return false;
        // Row 988 must exercise retained conditions, not existential removal.
        if (row == 988 && is_uninterp_const(elem))
            return false;
    }
    actual = source;
    rw.elim_condition(elem, actual);
    return true;
}
