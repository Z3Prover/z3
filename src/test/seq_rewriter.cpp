/*++
Copyright (c) 2024 Microsoft Corporation

Regression tests for seq_rewriter smart constructors for regex ranges.

Tests:
  1. Empty range (lo > hi) → re.none
  2. Singleton range (lo == hi) → str.to_re lo
  3. Range ∩ Range → reduced range or re.none
  4. Range ∪ Range → merged range for overlapping/adjacent
  5. Complement of range → one or two ranges
  6. Downstream operators absorb empty ranges correctly
 15. Symbolic-bound range membership rewrite (structural)
 16. Symbolic-bound range membership: concrete element, symbolic bounds (structural)
 17. Solver: (str.in_re x (re.range x x)) sat when len(x)=1
 18. Solver: (str.in_re x (re.range x x)) unsat when len(x)=2
 19. Solver: inverted symbolic bounds make membership unsatisfiable
 20. Solver: contradictory constant lexical bounds are unsatisfiable
 22. re.loop with bounds as arguments agrees with the indexed form
 23. (Σ*·S)* is flattened to () | Σ*·S
 24. Regex info tracks inferred maximal lengths
 25. Bag splitting ignores a whole-equation bag match
 26. mk_seq_reverse reverses concrete sequences and rejects non-concrete ones
 27. Solver: seq.nth_i on a concat with an ite of unequal-length-1 branches
     followed by unit elements resolves to the correct element (regression
     for a refutational soundness bug, issue #10621)
 28. Solver: sequence-valued ite branch equalities reach the sequence theory
     (issue #11268)
 29. last_indexof uses element positions, including symbolic-length prefixes
     (issue #11327)
 30. replace_all compares finite-set elements as sets and leaves undecided
     equalities unsimplified (issue #12338)
--*/

#include "ast/arith_decl_plugin.h"
#include "ast/array_decl_plugin.h"
#include "ast/bv_decl_plugin.h"
#include "ast/ast_pp.h"
#include "ast/finite_set_decl_plugin.h"
#include "ast/for_each_expr.h"
#include "ast/reg_decl_plugins.h"
#include "ast/rewriter/seq_rewriter.h"
#include "ast/rewriter/th_rewriter.h"
#include "ast/rewriter/var_subst.h"
#include "ast/rewriter/expr_safe_replace.h"
#include "ast/seq_decl_plugin.h"
#include "ast/seq/seq_skolem.h"
#include "model/model.h"
#include "smt/smt_context.h"
#include "cmd_context/cmd_context.h"
#include "parsers/smt2/smt2parser.h"
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

// Build a single-char string literal expression.
static expr_ref mk_str(ast_manager& m, seq_util& su, unsigned c) {
    return expr_ref(su.str.mk_string(zstring(c)), m);
}

static void tst_ho_structural_rewrites() {
    char const* cases[] = {
        R"(
            (declare-const s (Seq Bool))
            (assert (not (= (seq.map (lambda ((x Bool)) x) s) s)))
        )",
        R"(
            (declare-const s (Seq (Seq Int)))
            (declare-const k Int)
            (assert (not (= (seq.mapi (lambda ((i Int) (x (Seq Int))) x) k s) s)))
        )",
        R"(
            (declare-const s (Seq Bool))
            (declare-const a (Array Int Int))
            (assert (not (= (seq.fold_left (lambda ((b (Array Int Int)) (x Bool)) b) a s) a)))
        )",
        R"(
            (declare-const s (Seq Bool))
            (declare-const a (Seq Int))
            (declare-const k Int)
            (assert (not (= (seq.fold_lefti (lambda ((i Int) (b (Seq Int)) (x Bool)) b) k a s) a)))
        )",
        R"(
            (declare-const s (Seq Bool))
            (declare-const F (Array Bool Int))
            (declare-const G (Array Int Bool))
            (assert (not (= (seq.map G (seq.map F s))
                (seq.map (lambda ((x Bool)) (select G (select F x))) s))))
        )",
        R"(
            (declare-const s (Seq Bool))
            (declare-const F (Array Int Bool Int))
            (declare-const G (Array Int Int Bool))
            (declare-const i Int)
            (declare-const j Int)
            (assert (not (= (seq.mapi G j (seq.mapi F i s))
                (seq.mapi (lambda ((k Int) (x Bool))
                    (select G (+ k (- j i)) (select F k x))) i s))))
        )",
        R"(
            (declare-const s (Seq Int))
            (declare-const F (Array Int Int Int))
            (declare-const i Int)
            (declare-const d Int)
            (assert (not (= (seq.mapi F (+ i d) s)
                (seq.mapi (lambda ((k Int) (x Int)) (select F (+ k d) x)) i s))))
        )",
        R"(
            (declare-const s (Seq Bool))
            (declare-const b (Array Int Int))
            (declare-const F (Array (Array Int Int) Int (Array Int Int)))
            (declare-const G (Array Bool Int))
            (assert (not (= (seq.fold_left F b (seq.map G s))
                (seq.fold_left (lambda ((a (Array Int Int)) (x Bool))
                    (select F a (select G x))) b s))))
        )",
        R"(
            (declare-const s (Seq Bool))
            (declare-const b (Seq Int))
            (declare-const F (Array Int (Seq Int) Int (Seq Int)))
            (declare-const G (Array Bool Int))
            (declare-const k Int)
            (assert (not (= (seq.fold_lefti F k b (seq.map G s))
                (seq.fold_lefti (lambda ((i Int) (a (Seq Int)) (x Bool))
                    (select F i a (select G x))) k b s))))
        )",
        R"(
            (assert (not (forall ((offset Int) (s (Seq Int)))
                (= (seq.map (lambda ((x Int)) (+ x offset))
                       (seq.map (lambda ((x Int)) (- x offset)) s)) s))))
        )",
        R"(
            (assert (not (forall ((F (Array Int Int Int)) (G (Array Int Int))
                                 (s (Seq Int)) (b Int))
                (= (seq.fold_left F b (seq.map G s))
                   (seq.fold_left (lambda ((a Int) (x Int))
                       (select F a (select G x))) b s)))))
        )",
        R"(
            (assert (not (forall ((F (Array Int Int Int)) (s (Seq Int)) (i Int) (d Int))
                (= (seq.mapi F (+ i d) s)
                   (seq.mapi (lambda ((k Int) (x Int)) (select F (+ k d) x)) i s)))))
        )"
    };
    for (char const* input : cases) {
        ast_manager m;
        reg_decl_plugins(m);
        cmd_context cmd(false, &m);
        std::istringstream is(input);
        ENSURE(parse_smt2_commands(cmd, is));
        ENSURE(cmd.assertions().size() == 1);
        expr_ref result(cmd.assertions().get(0), m);
        th_rewriter rw(m);
        rw(result);
        if (!m.is_false(result))
            std::cerr << input << "\nrewritten: " << mk_pp(result, m) << "\n";
        ENSURE(m.is_false(result));
    }
}

static void tst_eq_skolem_arity() {
    ast_manager m;
    reg_decl_plugins(m);
    th_rewriter rw(m);
    seq::skolem sk(m, rw);
    seq_util su(m);
    sort* str_sort = su.str.mk_string_sort();
    app_ref x(m.mk_const("x", str_sort), m);
    app_ref y(m.mk_const("y", str_sort), m);
    expr* args[] = { x, y, x };
    expr* a = m.mk_true();
    expr* b = m.mk_false();

    for (unsigned arity : {0u, 1u, 3u}) {
        expr_ref marker(su.mk_skolem(symbol("seq.eq"), arity, args, m.mk_bool_sort()), m);
        ENSURE(!sk.is_eq(marker, a, b));
        ENSURE(a == m.mk_true() && b == m.mk_false());
    }

    expr_ref marker(sk.mk_eq(x, y));
    ENSURE(sk.is_eq(marker, a, b));
    ENSURE(a == x && b == y);
}

static void tst_nested_sequence_models() {
    for (bool uninterpreted : {false, true}) {
        for (unsigned seed : {0u, 1u}) {
            for (unsigned length : {0u, 1u, 3u}) {
                for (unsigned variant = 0; variant < 4; ++variant) {
                    ast_manager m;
                    reg_decl_plugins(m);
                    seq_util su(m);
                    arith_util a(m);
                    sort_ref element(uninterpreted ? m.mk_uninterpreted_sort(symbol("U")) : a.mk_int(), m);
                    sort_ref inner_sort(su.str.mk_seq(element), m);
                    sort_ref outer_sort(su.str.mk_seq(inner_sort), m);
                    app_ref s(m.mk_const("s", outer_sort), m);
                    expr_ref nth(su.str.mk_nth(s, a.mk_int(0)), m);
                    expr_ref inner(nth);
                    expr_ref_vector assertions(m);
                    if (variant == 1) {
                        expr_ref outer_length(su.str.mk_length(s), m);
                        assertions.push_back(a.mk_ge(outer_length, a.mk_int(1)));
                    }
                    if (variant == 2) {
                        inner = m.mk_const("t", inner_sort);
                        assertions.push_back(m.mk_eq(inner, nth));
                    }
                    if (variant == 3) {
                        expr_ref outer_length(su.str.mk_length(s), m);
                        assertions.push_back(m.mk_eq(outer_length, a.mk_int(2)));
                        expr_ref second(su.str.mk_nth(s, a.mk_int(1)), m);
                        expr_ref second_length(su.str.mk_length(second), m);
                        assertions.push_back(m.mk_eq(second_length, a.mk_int(length + 1)));
                    }
                    expr_ref inner_length(su.str.mk_length(inner), m);
                    assertions.push_back(m.mk_eq(inner_length, a.mk_int(length)));
                    smt_params sp;
                    sp.m_random_seed = seed;
                    smt::context ctx(m, sp);
                    for (expr* assertion : assertions)
                        ctx.assert_expr(assertion);
                    ENSURE(ctx.check() == l_true);
                    model_ref mdl;
                    ctx.get_model(mdl);
                    ENSURE(mdl);
                    expr_ref value(m);
                    for (expr* assertion : assertions)
                        ENSURE(mdl->eval_expr(assertion, value, true) && m.is_true(value));
                }
            }
        }
    }
}

static void tst_nested_sequence_assumptions() {
    for (unsigned seed = 0; seed < 100; ++seed) {
        for (bool reverse : {false, true}) {
            ast_manager m;
            reg_decl_plugins(m);
            seq_util su(m);
            arith_util a(m);
            sort_ref seq_int(su.str.mk_seq(a.mk_int()), m);
            sort_ref seq_seq_int(su.str.mk_seq(seq_int), m);
            app_ref x(m.mk_fresh_const("x", seq_seq_int), m);
            app_ref xp(m.mk_fresh_const("xp", seq_seq_int), m);
            app_ref z(m.mk_fresh_const("z", seq_int), m);
            app_ref n(m.mk_fresh_const("n", a.mk_int()), m);
            app_ref l0(m.mk_fresh_const("l0", m.mk_bool_sort()), m);
            app_ref l1(m.mk_fresh_const("l1", m.mk_bool_sort()), m);
            app_ref l3(m.mk_fresh_const("l3", m.mk_bool_sort()), m);
            app_ref l4(m.mk_fresh_const("l4", m.mk_bool_sort()), m);
            app_ref l5(m.mk_fresh_const("l5", m.mk_bool_sort()), m);
            expr_ref zero(a.mk_int(0), m), one(a.mk_int(1), m);
            expr_ref empty(su.str.mk_empty(seq_int), m);
            expr_ref empty_outer(su.str.mk_empty(seq_seq_int), m);
            smt_params sp;
            sp.m_random_seed = seed;
            sp.m_string_solver = symbol("seq");
            smt::context ctx(m, sp);

            {
                expr_ref lhs(su.str.mk_unit(one), m);
                expr_ref rhs(su.str.mk_substr(z, zero, one), m);
                ctx.assert_expr(m.mk_not(m.mk_eq(lhs, rhs)));
            }
            ctx.assert_expr(m.mk_eq(l5, l0));
            {
                expr_ref lhs(su.str.mk_substr(z, n, one), m);
                expr_ref rhs(su.str.mk_unit(zero), m);
                ctx.assert_expr(m.mk_not(m.mk_eq(lhs, rhs)));
            }
            ctx.assert_expr(m.mk_eq(
                l4, m.mk_eq(x, su.str.mk_concat(xp, su.str.mk_unit(z)))));
            expr* first[] = {l1, l3, l5};
            expr* second[] = {l4};
            if (reverse) {
                ENSURE(ctx.check(1, second) == l_true);
                ENSURE(ctx.check(3, first) == l_true);
            }
            else {
                ENSURE(ctx.check(3, first) == l_true);
                ENSURE(ctx.check(1, second) == l_true);
            }

            ctx.push();
            ctx.assert_expr(m.mk_eq(x, empty_outer));
            ENSURE(ctx.check(1, second) == l_false);
            ctx.pop(1);
            ENSURE(ctx.check(1, second) == l_true);

            ctx.push();
            ctx.assert_expr(m.mk_eq(xp, empty_outer));
            ctx.assert_expr(m.mk_eq(z, empty));
            ENSURE(ctx.check(1, second) == l_true);
            ctx.push();
            ctx.assert_expr(m.mk_not(m.mk_eq(su.str.mk_nth(x, zero), empty)));
            ENSURE(ctx.check(1, second) == l_false);
            ctx.pop(2);
            ENSURE(ctx.check(1, second) == l_true);
        }
    }
}

static void tst_extract_equal_offset_length() {
    ast_manager m;
    reg_decl_plugins(m);
    seq_util su(m);
    arith_util a(m);
    th_rewriter rw(m);
    expr_ref one(a.mk_int(1), m);
    expr_ref index(m.mk_const("index", a.mk_int()), m);
    expr_ref offset(a.mk_sub(index, one), m);
    for (bool is_string : {true, false}) {
        sort_ref seq_sort(is_string ? su.str.mk_string_sort() : su.str.mk_seq(a.mk_int()), m);
        expr_ref word(m.mk_const("word", seq_sort), m);
        expr_ref head(is_string ? su.str.mk_string("A") : su.str.mk_unit(one), m);
        expr_ref prefixed(su.str.mk_concat(head, word), m);
        expr_ref doubled(su.str.mk_concat(head, prefixed), m);
        expr_ref actual(su.str.mk_substr(prefixed, index, index), m);
        expr_ref expected(su.str.mk_substr(word, offset, index), m);
        rw(actual);
        rw(expected);
        ENSURE(actual == expected);
        actual = su.str.mk_substr(doubled, index, index);
        expected = su.str.mk_substr(prefixed, offset, index);
        rw(actual);
        rw(expected);
        ENSURE(actual == expected);
        actual = su.str.mk_substr(head, index, index);
        rw(actual);
        ENSURE(actual == su.str.mk_empty(seq_sort));
    }
}

static void tst_delete_first_character() {
    ast_manager m;
    reg_decl_plugins(m);
    seq_util su(m);
    arith_util a(m);
    th_rewriter rw(m);
    sort_ref seq_int(su.str.mk_seq(a.mk_int()), m);
    expr_ref zero(a.mk_int(0), m), one(a.mk_int(1), m);
    for (sort* seq_sort : {su.str.mk_string_sort(), seq_int.get()}) {
        expr_ref source(m.mk_fresh_const("source", seq_sort), m);
        expr_ref replacement(m.mk_fresh_const("replacement", seq_sort), m);
        expr_ref other(m.mk_fresh_const("other", seq_sort), m);
        expr_ref empty(su.str.mk_empty(seq_sort), m);
        expr_ref length(su.str.mk_length(source), m);
        expr_ref suffix(su.str.mk_substr(source, one, length), m);
        expr_ref pattern(su.str.mk_at(source, zero), m);
        expr_ref actual(su.str.mk_replace(source, pattern, empty), m);
        rw(actual);
        rw(suffix);
        ENSURE(actual == suffix);
        actual = su.str.mk_replace(source, pattern, replacement);
        rw(actual);
        ENSURE(su.str.is_replace(actual));
        pattern = su.str.mk_at(source, one);
        actual = su.str.mk_replace(source, pattern, empty);
        rw(actual);
        ENSURE(actual != suffix);
        pattern = su.str.mk_at(other, zero);
        actual = su.str.mk_replace(source, pattern, empty);
        rw(actual);
        ENSURE(actual != suffix);
    }
}

static void tst_extract_length_products() {
    ast_manager m;
    reg_decl_plugins(m);
    seq_util su(m);
    arith_util a(m);
    th_rewriter rw(m);
    expr_ref one(a.mk_int(1), m);
    app_ref count(m.mk_const("count", a.mk_int()), m);
    for (bool is_string : {true, false}) {
        sort_ref seq_sort(is_string ? su.str.mk_string_sort() : su.str.mk_seq(a.mk_int()), m);
        app_ref s(m.mk_const("s", seq_sort), m);
        app_ref t(m.mk_const("t", seq_sort), m);
        expr_ref len(su.str.mk_length(s), m);
        expr_ref empty(su.str.mk_empty(seq_sort), m);
        for (unsigned power : {1u, 2u, 3u}) {
            for (unsigned coefficient : {1u, 2u, 11u}) {
                expr_ref offset(a.mk_int(coefficient), m);
                for (unsigned i = 0; i < power; ++i)
                    offset = a.mk_mul(offset, len);
                expr* sizes[] = {one, count};
                for (expr* size : sizes) {
                    expr_ref extracted(su.str.mk_substr(s, offset, size), m);
                    rw(extracted);
                    ENSURE(extracted == empty);
                }
            }
        }

        expr_ref other_len(su.str.mk_length(t), m);
        expr_ref square(a.mk_mul(len, len), m);
        expr_ref shifted(a.mk_sub(square, one), m);
        expr_ref_vector offsets(m);
        offsets.push_back(a.mk_mul(len, other_len));
        offsets.push_back(a.mk_mul(len, count));
        offsets.push_back(a.mk_mul(a.mk_int(0), len));
        offsets.push_back(shifted);
        expr_ref value(is_string ? su.str.mk_string("a") : su.str.mk_unit(one), m);
        for (expr* offset : offsets) {
            expr_ref extracted(su.str.mk_substr(s, offset, one), m);
            rw(extracted);
            ENSURE(extracted != empty);
            smt_params sp;
            smt::context ctx(m, sp);
            ctx.assert_expr(m.mk_eq(s, value));
            ctx.assert_expr(m.mk_eq(t, empty));
            ctx.assert_expr(m.mk_eq(count, a.mk_int(0)));
            ctx.assert_expr(m.mk_eq(extracted, value));
            ENSURE(ctx.check() == l_true);
        }

        if (is_string) {
            expr_ref extracted(su.str.mk_substr(s, square, len), m);
            expr_ref regex(su.re.mk_to_re(extracted), m);
            regex = su.re.mk_plus(regex);
            expr_ref digits(su.str.mk_itos(len), m);
            expr_ref membership(su.re.mk_in_re(digits, regex), m);
            for (unsigned seed : {0u, 1u, 10u}) {
                smt_params sp;
                sp.m_random_seed = seed;
                smt::context ctx(m, sp);
                ctx.assert_expr(membership);
                ENSURE(ctx.check() == l_false);
            }
        }
    }
}

static void tst_nested_extract_prefix_of_suffix() {
    ast_manager m;
    reg_decl_plugins(m);
    seq_util su(m);
    arith_util a(m);
    th_rewriter rw(m);
    for (bool is_string : {true, false}) {
        sort_ref seq_sort(is_string ? su.str.mk_string_sort() : su.str.mk_seq(a.mk_int()), m);
        app_ref s(m.mk_const("s", seq_sort), m);
        for (unsigned size : {0u, 1u, 2u, 4u}) {
            expr_ref value(su.str.mk_empty(seq_sort), m);
            if (is_string)
                value = su.str.mk_string(zstring("abcd").extract(0, size));
            else
                for (unsigned i = 0; i < size; ++i)
                    value = su.str.mk_concat(value, su.str.mk_unit(a.mk_int(i)));
            rw(value);
            for (unsigned offset : {1u, 3u}) {
                for (unsigned multiple : {1u, 2u}) {
                    for (unsigned drop : {1u, 2u}) {
                        expr_ref rhs(a.mk_int(offset), m);
                        expr_ref lhs(a.mk_int(multiple), m);
                        expr_ref rhs1(su.str.mk_length(s), m);
                        expr_ref lhs1(a.mk_mul(lhs, rhs1), m);
                        expr_ref rhs2(a.mk_int(offset), m);
                        expr_ref third(a.mk_sub(lhs1, rhs2), m);
                        expr_ref inner(su.str.mk_substr(s, rhs, third), m);
                        expr_ref rhs3(a.mk_int(0), m);
                        expr_ref lhs2(su.str.mk_length(inner), m);
                        expr_ref rhs4(a.mk_int(drop), m);
                        expr_ref third1(a.mk_sub(lhs2, rhs4), m);
                        expr_ref nested(su.str.mk_substr(inner, rhs3, third1), m);
                        rw(nested);
                        expr_ref rhs5(a.mk_int(offset), m);
                        expr_ref lhs3(su.str.mk_length(s), m);
                        expr_ref rhs6(a.mk_int(offset), m);
                        expr_ref lhs4(a.mk_sub(lhs3, rhs6), m);
                        expr_ref rhs7(a.mk_int(drop), m);
                        expr_ref third2(a.mk_sub(lhs4, rhs7), m);
                        expr_ref flat(su.str.mk_substr(s, rhs5, third2), m);
                        rw(flat);
                        ENSURE(nested == flat);
                        unsigned suffix_size = size > offset ? size - offset : 0;
                        unsigned prefix_size = suffix_size > drop ? suffix_size - drop : 0;
                        expr_ref rhs8(a.mk_int(offset), m);
                        expr_ref third3(a.mk_int(prefix_size), m);
                        expr_ref expected(su.str.mk_substr(value, rhs8, third3), m);
                        rw(expected);

                        smt_params sp;
                        smt::context ctx(m, sp);
                        ctx.assert_expr(m.mk_eq(s, value));
                        ctx.push();
                        ctx.assert_expr(m.mk_eq(nested, expected));
                        ENSURE(ctx.check() == l_true);
                        ctx.pop(1);
                        ctx.assert_expr(m.mk_not(m.mk_eq(nested, expected)));
                        ENSURE(ctx.check() == l_false);
                    }
                }
            }
        }
    }
}

static void tst_incremental_length_bounds() {
    ast_manager m;
    reg_decl_plugins(m);
    seq_util su(m);
    arith_util a(m);
    app_ref x(m.mk_const("x", su.str.mk_string_sort()), m);
    expr_ref len(su.str.mk_length(x), m);
    smt_params sp;
    smt::context ctx(m, sp);
    ctx.assert_expr(a.mk_ge(len, a.mk_int(2)));
    ENSURE(ctx.check() == l_true);
    ctx.assert_expr(a.mk_gt(len, a.mk_int(2)));
    ENSURE(ctx.check() == l_true);
}

static void tst_seq_index_empty_pattern() {
    ast_manager m;
    reg_decl_plugins(m);
    seq_util su(m);
    arith_util a(m);
    th_rewriter rw(m);
    expr_ref empty(su.str.mk_string(zstring("")), m);

    for (char const* text : {"", "a"}) {
        expr_ref haystack(su.str.mk_string(zstring(text)), m);
        for (char const* offset : {"-4294967296", "-1", "0", "1", "2",
                                  "4294967295", "4294967296", "18446744073709551616"}) {
            rational index(offset);
            expr_ref start(a.mk_int(index), m);
            expr_ref result(su.str.mk_index(haystack, empty, start), m);
            rw(result);
            rational actual;
            rational expected = index.is_nonneg() && index <= rational(zstring(text).length()) ?
                index : rational(-1);
            ENSURE(a.is_numeral(result, actual) && actual == expected);
        }

        app_ref start(m.mk_const("i", a.mk_int()), m);
        expr_ref result(su.str.mk_index(haystack, empty, start), m);
        expr_ref lower(a.mk_le(a.mk_int(0), start), m);
        expr_ref upper(a.mk_le(start, a.mk_int(zstring(text).length())), m);
        expr_ref condition(m.mk_and(lower, upper), m);
        expr_ref expected(m.mk_ite(condition, start, a.mk_int(-1)), m);
        rw(result);
        rw(expected);
        ENSURE(result == expected);
    }
}

static void tst_seq_last_index() {
    ast_manager m;
    reg_decl_plugins(m);
    seq_util su(m);
    arith_util a(m);
    th_rewriter rw(m);

    auto check = [&](expr* haystack, expr* needle, expr* expected) {
        expr_ref result(su.str.mk_last_index(haystack, needle), m);
        expr_ref normalized(expected, m);
        rw(result);
        rw(normalized);
        ENSURE(result == normalized);
    };

    expr_ref ten(su.str.mk_unit(a.mk_int(10)), m);
    expr_ref twenty(su.str.mk_unit(a.mk_int(20)), m);
    expr_ref thirty(su.str.mk_unit(a.mk_int(30)), m);
    expr_ref sequence(su.str.mk_concat(ten, twenty), m);
    check(sequence, twenty, a.mk_int(1));
    check(sequence, ten, a.mk_int(0));

    expr_ref repeated(su.str.mk_concat(sequence, sequence, ten), m);
    expr_ref pattern(su.str.mk_concat(sequence, ten), m);
    check(repeated, pattern, a.mk_int(2));

    sort_ref seq_int(su.str.mk_seq(a.mk_int()), m);
    app_ref p(m.mk_const("p", seq_int), m);
    expr_ref prefix(su.str.mk_concat(p, ten), m);
    expr_ref needle(su.str.mk_concat(p, twenty), m);
    expr_ref position(a.mk_add(su.str.mk_length(p), a.mk_int(1)), m);
    check(su.str.mk_concat(prefix, needle), needle, position);
    check(su.str.mk_concat(prefix, needle, thirty), needle, position);
}

static void tst_seq_replace_prefix_suffix() {
    ast_manager m;
    reg_decl_plugins(m);
    seq_util su(m);
    arith_util a(m);
    th_rewriter rw(m);
    app_ref element(m.mk_const("element", a.mk_int()), m);
    expr_ref_vector needles(m);
    needles.push_back(su.str.mk_string("A"));
    needles.push_back(su.str.mk_string(zstring(0x100u)));
    needles.push_back(su.str.mk_unit(element));
    for (expr* needle : needles) {
        app_ref x(m.mk_fresh_const("x", needle->get_sort()), m);
        app_ref y(m.mk_fresh_const("y", needle->get_sort()), m);
        expr_ref empty(su.str.mk_empty(needle->get_sort()), m);
        expr_ref contains(su.str.mk_contains(x, needle), m);
        expr_ref absent(m.mk_not(contains), m);
        expr_ref prefix(su.str.mk_prefix(needle, x), m);
        expr_ref expected(m.mk_or(absent, prefix), m);
        rw(expected);
        expr_ref replacement(su.str.mk_replace(x, needle, x), m);
        expr_ref deleted(su.str.mk_replace(x, needle, empty), m);
        expr_ref actual_prefix(su.str.mk_prefix(x, replacement), m);
        expr_ref actual_suffix(su.str.mk_suffix(deleted, x), m);
        rw(actual_prefix);
        rw(actual_suffix);
        ENSURE(actual_prefix == expected && actual_suffix == expected);

        expr_ref other_source(su.str.mk_replace(y, needle, x), m);
        expr_ref other_destination(su.str.mk_replace(x, needle, y), m);
        expr_ref wrong_source(su.str.mk_prefix(x, other_source), m);
        expr_ref wrong_destination(su.str.mk_prefix(x, other_destination), m);
        rw(wrong_source);
        rw(wrong_destination);
        ENSURE(wrong_source != expected && wrong_destination != expected);
    }

    app_ref x(m.mk_const("multi", su.str.mk_string_sort()), m);
    expr_ref needle(su.str.mk_string("CD"), m);
    expr_ref empty(su.str.mk_string(""), m);
    expr_ref deleted(su.str.mk_replace(x, needle, empty), m);
    expr_ref suffix(su.str.mk_suffix(deleted, x), m);
    expr_ref contains(su.str.mk_contains(x, needle), m);
    expr_ref absent(m.mk_not(contains), m);
    expr_ref prefix(su.str.mk_prefix(needle, x), m);
    expr_ref invalid_generalization(m.mk_or(absent, prefix), m);
    expr_ref concrete(su.str.mk_string("DCD"), m);
    smt_params sp;
    sp.m_string_solver = symbol("seq");
    smt::context ctx(m, sp);
    ctx.assert_expr(m.mk_eq(x, concrete));
    ctx.assert_expr(suffix);
    ctx.assert_expr(m.mk_not(invalid_generalization));
    ENSURE(ctx.check() == l_true);
}

static void tst_positive_closure_repetition() {
    ast_manager m;
    reg_decl_plugins(m);
    seq_util su(m);
    th_rewriter rw(m);
    seq_rewriter smart(m);
    expr_ref ab(su.re.mk_to_re(su.str.mk_string("ab")), m);
    expr_ref positive(su.re.mk_plus(ab), m);
    auto loop = [&](expr* base, unsigned lo, unsigned hi) {
        expr_ref closure(su.re.mk_plus(base), m);
        expr_ref result(su.re.mk_loop_proper(closure, lo, hi), m);
        rw(result);
        return result;
    };
    auto member = [&](expr* regex, char const* text, bool expected) {
        expr_ref word(su.str.mk_string(text), m);
        expr_ref result(su.re.mk_in_re(word, regex), m);
        rw(result);
        ENSURE(expected ? m.is_true(result) : m.is_false(result));
    };
    expr_ref repeated = loop(ab, 2, 3);
    expr_ref direct = smart.mk_loop(positive, 2, 3);
    expr_ref unbounded = smart.mk_loop(positive, 2);
    expr* body = nullptr;
    unsigned lo = 0;
    for (expr* result : {repeated.get(), direct.get(), unbounded.get()}) {
        ENSURE(su.re.is_loop(result, body, lo) && body == ab && lo == 2);
        member(result, "", false);
        member(result, "ab", false);
        member(result, "abab", true);
        member(result, "ababababab", true);
        member(result, "ababa", false);
    }
    expr_ref optional = loop(ab, 0, 2);
    member(optional, "", true);
    member(optional, "ababababab", true);
    expr_ref zero = loop(ab, 0, 0);
    member(zero, "", true);
    member(zero, "ab", false);
    expr_ref invalid = loop(ab, 3, 2);
    member(invalid, "", false);
    member(invalid, "ababab", false);
    expr_ref epsilon(su.re.mk_epsilon(su.str.mk_string_sort()), m);
    expr_ref nullable(su.re.mk_union(epsilon, ab), m);
    repeated = loop(nullable, 2, 3);
    member(repeated, "", true);
    member(repeated, "ab", true);
    member(repeated, "ababababab", true);
    expr_ref empty(su.re.mk_empty(ab->get_sort()), m);
    repeated = loop(empty, 0, 2);
    member(repeated, "", true);
    member(repeated, "ab", false);
    repeated = loop(empty, 2, 3);
    member(repeated, "", false);
}

static void tst_nested_repetition() {
    ast_manager m;
    reg_decl_plugins(m);
    seq_util su(m);
    seq_rewriter rw(m);
    expr_ref a(su.re.mk_to_re(su.str.mk_string("a")), m);
    expr_ref two_three = rw.mk_loop(a, 2, 3);
    // [2,3] and [4,6] are adjacent. With an exact outer count there
    // is only one interval, even if the next one would leave a gap.
    ENSURE(rw.mk_loop(two_three, 1, 2) == su.re.mk_loop(a, 2, 6));
    ENSURE(rw.mk_loop(two_three, 2, 4) == su.re.mk_loop(a, 4, 12));
    ENSURE(rw.mk_loop(rw.mk_loop(a, 4, 5), 2, 2) == su.re.mk_loop(a, 8, 10));
    ENSURE(rw.mk_loop(two_three, 1) == su.re.mk_loop(a, 2));
    expr_ref three_four = rw.mk_loop(a, 3, 4);
    ENSURE(rw.mk_loop(three_four, 1, 2) == su.re.mk_loop(three_four, 1, 2));
    ENSURE(rw.mk_loop(three_four, 2, 3) == su.re.mk_loop(a, 6, 12));
    ENSURE(rw.mk_loop(rw.mk_loop(a, 1, 3), 0, 2) == su.re.mk_loop(a, 0u, 6));
    expr_ref two_up = rw.mk_loop(a, 2);
    ENSURE(rw.mk_loop(two_up, 3, 5) == su.re.mk_loop(a, 6));
    ENSURE(rw.mk_loop(rw.mk_loop(a, 1), 0, 3) == rw.mk_star(a));
    expr_ref star = rw.mk_star(a);
    ENSURE(rw.mk_loop(star, 0, 3) == star);
    ENSURE(rw.mk_loop(star, 2) == star);
    expr_ref full(su.re.mk_full_seq(a->get_sort()), m);
    ENSURE(rw.mk_loop(full, 2, 3) == full);
    ENSURE(su.re.is_epsilon(rw.mk_loop(star, 0, 0)));
    ENSURE(su.re.is_empty(rw.mk_loop(star, 3, 2)));

    // A gap must survive the rewrite. (a{3}){1,2} accepts 3 or 6 copies.
    expr_ref three = rw.mk_loop(a, 3, 3);
    expr_ref gap = rw.mk_loop(three, 1, 2);
    ENSURE(gap == su.re.mk_loop(three, 1, 2));
    ENSURE(rw.mk_loop(three, 1) == su.re.mk_loop(three, 1));
    ENSURE(rw.mk_loop(two_up, 0, 3) == su.re.mk_loop(two_up, 0u, 3));
    th_rewriter simplify(m);
    auto check = [&](char const* word, bool expected) {
        expr_ref member(su.re.mk_in_re(su.str.mk_string(word), gap), m);
        simplify(member);
        ENSURE(expected ? m.is_true(member) : m.is_false(member));
    };
    check("aaa", true);
    check("aaaa", false);
    check("aaaaa", false);
    check("aaaaaa", true);

    // Check both products and the arithmetic in the gap test itself.
    expr_ref wide = rw.mk_loop(a, 1, UINT_MAX);
    ENSURE(rw.mk_loop(wide, 1, 2) == su.re.mk_loop(wide, 1, 2));
    ENSURE(rw.mk_loop(wide, 1) == su.re.mk_loop(a, 1));
    ENSURE(rw.mk_loop(two_up, UINT_MAX, UINT_MAX) == su.re.mk_loop(two_up, UINT_MAX, UINT_MAX));
    expr_ref twice = rw.mk_loop(a, 2, 2);
    ENSURE(rw.mk_loop(twice, UINT_MAX / 2) == su.re.mk_loop(twice, UINT_MAX / 2));
}

static void tst_empty_language_repetition() {
    ast_manager m;
    reg_decl_plugins(m);
    seq_util su(m);
    th_rewriter rw(m);
    app_ref x(m.mk_const("x", su.str.mk_string_sort()), m);
    expr_ref prefix(su.re.mk_to_re(x), m);
    expr_ref empty_word(su.str.mk_string(""), m);
    expr_ref empty_range(su.re.mk_range(empty_word, empty_word), m);
    for (unsigned lo : {0u, 1u, 2u}) {
        for (bool bounded : {false, true}) {
            expr_ref repeated(bounded ? su.re.mk_loop_proper(empty_range, lo, 3) :
                                        su.re.mk_loop(empty_range, lo), m);
            expr_ref regex(su.re.mk_concat(prefix, repeated), m);
            expr_ref member(su.re.mk_in_re(x, regex), m);
            rw(member);
            ENSURE(lo == 0 ? m.is_true(member) : m.is_false(member));
        }
    }
}

static void tst_invalid_repetition_bounds() {
    ast_manager m;
    reg_decl_plugins(m);
    seq_util su(m);
    arith_util a(m);
    for (bool generic : {false, true}) {
        sort_ref sequence(generic ? su.str.mk_seq(a.mk_int()) : su.str.mk_string_sort(), m);
        sort_ref regex_sort(su.re.mk_re(sequence), m);
        expr_ref empty(su.str.mk_empty(sequence), m);
        expr_ref epsilon(su.re.mk_to_re(empty), m);
        expr_ref arbitrary(m.mk_fresh_const("R", regex_sort), m);
        for (expr* body : {epsilon.get(), arbitrary.get()}) {
            for (unsigned upper : {0u, 2u}) {
                expr_ref repeated(su.re.mk_loop(body, upper + 1, upper), m);
                auto info = su.re.get_info(repeated);
                ENSURE(info.is_known() && info.nullable == l_false);
                ENSURE(info.min_length > info.max_length);
                smt_params sp;
                sp.m_string_solver = symbol("nseq");
                smt::context ctx(m, sp);
                expr_ref membership(su.re.mk_in_re(empty, repeated), m);
                ctx.assert_expr(membership);
                ENSURE(ctx.check() == l_false);
            }
        }
    }
}

static void tst_epsilon_intersection() {
    ast_manager m;
    reg_decl_plugins(m);
    seq_util su(m);
    arith_util a(m);
    th_rewriter rw(m);
    for (bool generic : {false, true}) {
        sort_ref sequence(generic ? su.str.mk_seq(a.mk_int()) : su.str.mk_string_sort(), m);
        sort_ref regex_sort(su.re.mk_re(sequence), m);
        app_ref x(m.mk_fresh_const("x", sequence), m);
        app_ref r(m.mk_fresh_const("R", regex_sort), m);
        expr_ref empty(su.str.mk_empty(sequence), m);
        expr_ref epsilon(su.re.mk_to_re(empty), m);
        expr_ref bottom(su.re.mk_empty(regex_sort), m);
        expr_ref suffix(generic ? su.str.mk_unit(a.mk_int(7)) : su.str.mk_string("a"), m);
        expr_ref suffix_re(su.re.mk_to_re(suffix), m);
        expr_ref_vector regexes(m);
        regexes.push_back(r);
        regexes.push_back(su.re.mk_to_re(x));
        for (expr* body : regexes) {
            expr_ref nullable(su.re.mk_in_re(empty, body), m);
            expr_ref expected(m.mk_ite(nullable, epsilon, bottom), m);
            expr_ref expected_concat(m.mk_ite(nullable, suffix_re, bottom), m);
            rw(expected);
            rw(expected_concat);
            for (bool reverse : {false, true}) {
                expr_ref intersection(reverse ? su.re.mk_inter(body, epsilon) : su.re.mk_inter(epsilon, body), m);
                expr_ref actual(intersection, m);
                rw(actual);
                ENSURE(actual == expected);

                expr_ref concatenated(su.re.mk_concat(intersection, suffix_re), m);
                rw(concatenated);
                ENSURE(concatenated == expected_concat);
            }
        }
    }
}

static void tst_negated_complement_membership() {
    ast_manager m;
    reg_decl_plugins(m);
    seq_util su(m);
    arith_util a(m);
    th_rewriter rw(m);
    for (bool generic : {false, true}) {
        sort_ref sequence(generic ? su.str.mk_seq(a.mk_int()) : su.str.mk_string_sort(), m);
        sort_ref regex_sort(su.re.mk_re(sequence), m);
        app_ref x(m.mk_fresh_const("x", sequence), m);
        app_ref r(m.mk_fresh_const("R", regex_sort), m);
        expr_ref membership(su.re.mk_in_re(x, r), m);
        expr_ref complement(su.re.mk_complement(r), m);
        expr_ref complemented_membership(su.re.mk_in_re(x, complement), m);
        expr_ref input(m.mk_not(complemented_membership), m);
        rw(input);
        ENSURE(input == membership);

        app_ref guard(m.mk_fresh_const("guard", m.mk_bool_sort()), m);
        expr_ref negated(m.mk_not(complemented_membership), m);
        expr_ref guarded(m.mk_or(guard, negated), m);
        expr_ref expected(m.mk_or(guard, membership), m);
        rw(guarded);
        rw(expected);
        ENSURE(guarded == expected);

        expr_ref positive(complemented_membership, m);
        rw(positive);
        ENSURE(positive == complemented_membership);
    }
}

// Issue #12040: memberships in regexes that are not ground are decomposed
// into word constraints where the regex has a word at hand.
static void tst_non_ground_membership() {
    ast_manager m;
    reg_decl_plugins(m);
    seq_util su(m);
    th_rewriter rw(m);
    sort* string_sort = su.str.mk_string_sort();
    app_ref a(m.mk_const("a", string_sort), m);
    app_ref b(m.mk_const("b", string_sort), m);
    expr_ref to_a(su.re.mk_to_re(a), m);
    expr_ref to_b(su.re.mk_to_re(b), m);
    expr_ref to_z(su.re.mk_to_re(su.str.mk_string("z")), m);
    expr_ref star_z(su.re.mk_star(to_z), m);
    auto has_membership = [&](expr* e) {
        for (expr* t : subterms::all(expr_ref(e, m)))
            if (su.str.is_in_re(t))
                return true;
        return false;
    };
    auto has_conjunct = [&](expr* e, expr* conjunct) {
        if (!m.is_and(e))
            return false;
        for (expr* arg : *to_app(e))
            if (arg == conjunct)
                return true;
        return false;
    };
    auto rewrite = [&](expr* regex) {
        expr_ref result(su.re.mk_in_re(a, regex), m);
        // A rewriting loop exhausts the limit and throws.
        scoped_rlimit limit(m.limit(), 100000);
        rw(result);
        return result;
    };
    // Words under Boolean operators turn into equations.
    expr_ref result = rewrite(su.re.mk_union(to_z, to_b));
    ENSURE(m.is_or(result) && !has_membership(result));
    result = rewrite(su.re.mk_inter(star_z, su.re.mk_complement(to_b)));
    ENSURE(m.is_and(result) && has_membership(result));
    result = rewrite(su.re.mk_complement(to_b));
    ENSURE(!has_membership(result));
    // A word at either end of a concatenation is a prefix or a suffix.
    result = rewrite(su.re.mk_concat(to_b, star_z));
    expr_ref prefix(su.str.mk_prefix(b, a), m);
    ENSURE(has_conjunct(result, prefix) && has_membership(result));
    result = rewrite(su.re.mk_concat(star_z, to_b));
    expr_ref suffix(su.str.mk_suffix(b, a), m);
    ENSURE(has_conjunct(result, suffix) && has_membership(result));
    // No word is at hand: the membership is kept, and conjunctions of
    // memberships of the same sequence are still merged into one.
    expr_ref b_not_a(su.re.mk_inter(to_b, su.re.mk_complement(to_a)), m);
    expr_ref a_not_b(su.re.mk_inter(su.re.mk_complement(to_b), to_a), m);
    expr_ref opaque(su.re.mk_concat(b_not_a, a_not_b), m);
    result = rewrite(opaque);
    ENSURE(su.str.is_in_re(result));
    result = rewrite(su.re.mk_inter(star_z, su.re.mk_complement(opaque)));
    ENSURE(su.str.is_in_re(result));
    result = rewrite(su.re.mk_star(to_b));
    ENSURE(su.str.is_in_re(result));

    expr_ref z(su.str.mk_string("z"), m);
    expr_ref offset(su.str.mk_length(a), m), length(su.str.mk_length(b), m);
    expr_ref slice(su.str.mk_substr(z, offset, length), m);
    expr_ref slice_word(su.re.mk_to_re(slice), m);
    expr_ref slice_star(su.re.mk_star(slice_word), m);
    expr_ref prefixed(su.str.mk_concat(z, b), m);
    expr_ref membership(su.re.mk_in_re(prefixed, slice_star), m);
    smt_params params;
    smt::context ctx(m, params);
    ctx.assert_expr(membership);
    ENSURE(ctx.check() == l_true);
}

static void tst_replace_contains() {
    ast_manager m;
    reg_decl_plugins(m);
    seq_util su(m);
    th_rewriter rw(m);

    expr_ref source(m.mk_fresh_const("source", su.str.mk_string_sort()), m);
    expr_ref needle(su.str.mk_string("T"), m);
    expr_ref replacement(su.str.mk_string("t"), m);
    expr_ref observed(su.str.mk_string("Y"), m);
    expr_ref replaced(su.str.mk_replace(source, needle, replacement), m);

    expr_ref contains(su.str.mk_contains(replaced, observed), m);
    expr_ref expected(su.str.mk_contains(source, observed), m);
    rw(contains);
    ENSURE(contains == expected);

    expr_ref needle_contains(su.str.mk_contains(replaced, needle), m);
    expr_ref needle_expected(su.str.mk_contains(source, needle), m);
    rw(needle_contains);
    ENSURE(needle_contains != needle_expected);

    expr_ref replacement_contains(su.str.mk_contains(replaced, replacement), m);
    expr_ref replacement_expected(su.str.mk_contains(source, replacement), m);
    rw(replacement_contains);
    ENSURE(replacement_contains != replacement_expected);

    expr_ref multi(su.str.mk_string("YY"), m);
    expr_ref multi_contains(su.str.mk_contains(replaced, multi), m);
    expr_ref multi_expected(su.str.mk_contains(source, multi), m);
    rw(multi_contains);
    ENSURE(multi_contains != multi_expected);
}

static void tst_fold_summaries() {
    ast_manager m;
    reg_decl_plugins(m);
    seq_util su(m);
    arith_util arith(m);
    bv_util bv(m);
    th_rewriter rw(m);
    sort* integers = arith.mk_int();
    sort_ref sequence_sort(su.str.mk_seq(integers), m);
    sort_ref boolean_sequence(su.str.mk_seq(m.mk_bool_sort()), m);
    expr_ref s(m.mk_const("s", sequence_sort), m);
    expr_ref offset(m.mk_const("offset", integers), m);
    expr_ref x(m.mk_var(0, integers), m);
    expr_ref index(m.mk_var(2, integers), m);
    for (bool indexed : {false, true}) {
        unsigned arity = indexed ? 3 : 2;
        expr_ref capture(m.mk_var(arity, integers), m);
        for (unsigned kind = 0; kind < 3; ++kind) {
            sort_ref accumulator_sort(kind == 0 ? integers : kind == 1 ? bv.mk_sort(8) : boolean_sequence.get(), m);
            expr_ref acc(m.mk_var(1, accumulator_sort), m);
            expr_ref initial(m.mk_const("initial", accumulator_sort), m);
            expr_ref body(m), concrete_initial(m);
            if (kind == 0) {
                body = arith.mk_add(acc, capture);
                if (indexed)
                    body = arith.mk_add(body, index);
                concrete_initial = arith.mk_int(-2);
            }
            else if (kind == 1) {
                body = bv.mk_bv_and(acc, bv.mk_numeral(rational(85), 8));
                concrete_initial = bv.mk_numeral(rational(57), 8);
            }
            else {
                expr_ref threshold(capture);
                if (indexed)
                    threshold = arith.mk_add(threshold, index);
                expr_ref predicate(arith.mk_gt(x, threshold), m);
                expr_ref unit(su.str.mk_unit(predicate), m);
                body = su.str.mk_concat(acc, unit);
                concrete_initial = su.str.mk_unit(m.mk_true());
            }
            sort* sorts[] = {integers, accumulator_sort, integers};
            symbol names[] = {symbol("i"), symbol("a"), symbol("x")};
            unsigned skip = indexed ? 0 : 1;
            expr_ref function(m.mk_lambda(arity, sorts + skip, names + skip, body), m);
            expr_ref fold(indexed ? su.str.mk_foldli(function, offset, initial, s) : su.str.mk_foldl(function, initial, s), m);
            expr_ref summary(fold);
            rw(summary);
            ENSURE(summary != fold);
            for (unsigned length : {0u, 1u, 3u}) {
                expr_ref_vector units(m);
                for (unsigned j = 0; j < length; ++j)
                    units.push_back(su.str.mk_unit(arith.mk_int(j)));
                expr_ref shape(su.str.mk_concat(units, sequence_sort), m);
                for (int start : {-3, 0, 4}) {
                    expr_ref numeral(arith.mk_int(start), m);
                    expr_ref expected(indexed ? su.str.mk_foldli(function, numeral, concrete_initial, shape) : su.str.mk_foldl(function, concrete_initial, shape), m);
                    rw(expected);
                    expr_ref actual(summary);
                    expr_safe_replace replace(m);
                    replace.insert(s, shape);
                    replace.insert(initial, concrete_initial);
                    replace.insert(offset, numeral);
                    replace(actual);
                    expr_ref captured(arith.mk_int(2), m);
                    actual = var_subst(m)(actual, captured);
                    expected = var_subst(m)(expected, captured);
                    rw(actual);
                    rw(expected);
                    if (actual != expected)
                        std::cout << "fold summary: " << indexed << " " << kind << " " << length << " " << start
                                  << "\nactual: " << mk_pp(actual, m) << "\nexpected: " << mk_pp(expected, m) << std::endl;
                    ENSURE(actual == expected);
                }
            }
        }
    }
    for (bool indexed : {false, true}) {
        expr_ref acc(m.mk_var(1, integers), m);
        expr_ref initial(m.mk_const("integer_seed", integers), m);
        expr_ref_vector unsupported(m);
        unsupported.push_back(x);
        unsupported.push_back(arith.mk_uminus(acc));
        if (indexed)
            unsupported.push_back(index);
        sort* sorts[] = {integers, integers, integers};
        symbol names[] = {symbol("i"), symbol("a"), symbol("x")};
        unsigned skip = indexed ? 0 : 1;
        for (expr* body : unsupported) {
            expr_ref function(m.mk_lambda(indexed ? 3 : 2, sorts + skip, names + skip, body), m);
            expr_ref fold(indexed ? su.str.mk_foldli(function, offset, initial, s) : su.str.mk_foldl(function, initial, s), m);
            rw(fold);
            ENSURE(indexed ? su.str.is_foldli(fold) : su.str.is_foldl(fold));
        }
    }
    for (bool indexed : {false, true}) {
        sort* string_sort = su.str.mk_string_sort();
        expr_ref initial(m.mk_const("text", string_sort), m);
        expr_ref acc(m.mk_var(1, string_sort), m);
        expr_ref element(m.mk_var(0, su.mk_char_sort()), m);
        expr_ref unit(su.str.mk_unit(element), m);
        expr_ref text(m.mk_const("source", string_sort), m);
        sort* sorts[] = {integers, string_sort, su.mk_char_sort()};
        symbol names[] = {symbol("i"), symbol("a"), symbol("x")};
        unsigned skip = indexed ? 0 : 1;
        for (bool prefix : {false, true}) {
            expr_ref body(prefix ? su.str.mk_concat(acc, acc) : su.str.mk_concat(unit, acc), m);
            expr_ref function(m.mk_lambda(indexed ? 3 : 2, sorts + skip, names + skip, body), m);
            expr_ref fold(indexed ? su.str.mk_foldli(function, offset, initial, text) : su.str.mk_foldl(function, initial, text), m);
            expr_ref property(prefix ? su.str.mk_prefix(initial, fold) : su.str.mk_suffix(initial, fold), m);
            rw(property);
            ENSURE(m.is_true(property));
            expr_ref other(m.mk_const("other", string_sort), m);
            property = prefix ? su.str.mk_prefix(other, fold) : su.str.mk_suffix(other, fold);
            rw(property);
            ENSURE(!m.is_true(property));
        }
    }
    expr_ref ch(m.mk_const("ch", su.mk_char_sort()), m);
    expr_ref code(su.mk_char2int(ch), m);
    expr_ref roundtrip(su.str.mk_from_code(code), m);
    expr_ref unit(su.str.mk_unit(ch), m);
    rw(roundtrip);
    ENSURE(roundtrip == unit);
}

static void tst_map_nth() {
    ast_manager m;
    reg_decl_plugins(m);
    seq_util su(m);
    arith_util arith(m);
    array_util arrays(m);
    params_ref params;
    params.set_bool("sort_sums", true);
    th_rewriter rw(m, params);
    sort* integers = arith.mk_int();
    sort_ref sequence_sort(su.str.mk_seq(integers), m);
    expr_ref s(m.mk_const("s", sequence_sort), m);
    expr_ref k(m.mk_const("k", integers), m);
    expr_ref start(m.mk_const("start", integers), m);
    expr_ref_vector positions(m);
    positions.push_back(k);
    positions.push_back(arith.mk_int(2));
    for (bool indexed : {false, true}) {
        ptr_buffer<sort> domain;
        if (indexed)
            domain.push_back(integers);
        domain.push_back(integers);
        sort_ref function_sort(arrays.mk_array_sort(domain.size(), domain.data(), m.mk_bool_sort()), m);
        expr_ref f(m.mk_const("f", function_sort), m);
        for (expr* position : positions) {
            expr_ref mapped(indexed ? su.str.mk_mapi(f, start, s) : su.str.mk_map(f, s), m);
            expr_ref actual(su.str.mk_nth_i(mapped, position), m);
            expr_ref index(arith.mk_add(start, position), m);
            expr_ref_vector args(m);
            args.push_back(f);
            if (indexed)
                args.push_back(index);
            args.push_back(su.str.mk_nth_i(s, position));
            expr_ref expected(arrays.mk_select(args.size(), args.data()), m);
            rw(actual);
            rw(expected);
            ENSURE(actual == expected);

            expr_ref outside(su.str.mk_nth(mapped, arith.mk_int(-1)), m);
            rw(outside);
            ENSURE(su.str.is_nth_u(outside));

            expr_ref count(m.mk_const("count", integers), m);
            expr_ref slice(su.str.mk_substr(mapped, position, count), m);
            expr_ref input_slice(su.str.mk_substr(s, position, count), m);
            expected = indexed ? su.str.mk_mapi(f, index, input_slice) : su.str.mk_map(f, input_slice);
            rw(slice);
            rw(expected);
            ENSURE(slice == expected);
        }
    }
}

// re.allchar is classical: it denotes a non-empty language whose shortest word has
// length one. The rule that rewrites replace_all(x, a, b) in R to x in h^-1(R) is
// licensed by R being ground and classical, and must give up on nodes that the
// inverse image does not cover rather than keep them unchanged.
static void tst_classical_allchar() {
    ast_manager m;
    reg_decl_plugins(m);
    seq_util su(m);
    array_util arrays(m);
    th_rewriter rw(m);
    seq_rewriter srw(m);
    sort* str_sort = su.str.mk_string_sort();
    sort* re_sort = su.re.mk_re(str_sort);
    auto lit = [&](char const* s) { return expr_ref(su.re.mk_to_re(su.str.mk_string(s)), m); };
    auto unit = [&](unsigned c) { return expr_ref(su.str.mk_unit(su.mk_char(c)), m); };

    expr_ref dot(su.re.mk_full_char(re_sort), m);
    expr_ref dot_plus(su.re.mk_plus(dot), m);
    expr_ref dot_a(su.re.mk_concat(dot, lit("a")), m);
    auto i_dot = su.re.get_info(dot);
    ENSURE(i_dot.is_known() && i_dot.classical && i_dot.interpreted && i_dot.min_length == 1);
    ENSURE(su.re.get_info(dot_plus).classical);
    ENSURE(su.re.get_info(dot_a).classical);
    // The predicate of re.of_pred may be unsatisfiable.
    sort* char_sort = su.mk_char_sort();
    sort* bool_sort = m.mk_bool_sort();
    sort* pred_sort = arrays.mk_array_sort(char_sort, bool_sort);
    expr_ref pred(m.mk_const("P", pred_sort), m);
    expr_ref of_pred(su.re.mk_of_pred(pred), m);
    ENSURE(!su.re.get_info(of_pred).classical);

    expr_ref x(m.mk_const("x", str_sort), m);
    expr_ref a_str(su.str.mk_string("a"), m);
    expr_ref b_str(su.str.mk_string("b"), m);
    expr_ref replaced(m.mk_app(su.get_family_id(), OP_SEQ_REPLACE_ALL, x, a_str, b_str), m);
    auto mentions_replace_all = [&](expr* e) {
        ptr_vector<expr> todo;
        todo.push_back(e);
        while (!todo.empty()) {
            expr* t = todo.back();
            todo.pop_back();
            if (su.str.is_replace_all(t))
                return true;
            if (is_app(t))
                for (expr* arg : *to_app(t))
                    todo.push_back(arg);
        }
        return false;
    };
    // Both sides must evaluate to the same truth value for every x over {a, b, c}
    // of length at most 3.
    auto agree_on_small_words = [&](expr* original, expr* rewritten) {
        for (unsigned len = 0, count = 1; len <= 3; ++len, count *= 3) {
            for (unsigned code = 0; code < count; ++code) {
                zstring w;
                for (unsigned i = 0, c = code; i < len; ++i, c /= 3)
                    w = w + zstring('a' + c % 3);
                expr_safe_replace subst(m);
                subst.insert(x, su.str.mk_string(w));
                expr_ref lhs(m), rhs(m);
                subst(original, lhs);
                subst(rewritten, rhs);
                rw(lhs);
                rw(rhs);
                bool ok = (m.is_true(lhs) || m.is_false(lhs)) && lhs == rhs;
                if (!ok)
                    std::cout << "x = \"" << w << "\": " << mk_pp(lhs, m) << " vs " << mk_pp(rhs, m) << "\n";
                ENSURE(ok);
            }
        }
    };

    // The rule applies to a regex that mentions re.allchar.
    expr_ref in_dot_b(su.re.mk_in_re(replaced, su.re.mk_concat(dot, lit("b"))), m);
    expr_ref result(in_dot_b, m);
    rw(result);
    std::cout << "replace_all in allchar.b: " << mk_pp(result, m) << "\n";
    ENSURE(!mentions_replace_all(result));
    agree_on_small_words(in_dot_b, result);

    // Range bounds given as (seq.unit (_ Char c)) are concrete, so the range is
    // classical and its inverse image must account for 'a' mapping to 'b'.
    // The concat with an opaque to_re(seq.unit (_ Char c)) is not covered, so the
    // rule must not fire there. Both shapes would be normalized by th_rewriter
    // before the rule sees them, so they are given to seq_rewriter directly.
    expr_ref unit_a = unit('a'), unit_b = unit('b');
    expr_ref range_b(su.re.mk_range(unit_b, unit_b), m);
    expr_ref to_re_unit_a(su.re.mk_to_re(unit_a), m);
    expr_ref all(su.re.mk_full_seq(re_sort), m);
    expr_ref unit_a_all(su.re.mk_concat(to_re_unit_a, all), m);
    for (expr* r : { range_b.get(), unit_a_all.get() }) {
        ENSURE(su.re.is_ground(r) && su.re.get_info(r).classical);
        expr_ref in_r(su.re.mk_in_re(replaced, r), m);
        expr_ref rewritten = srw.mk_app(to_app(in_r)->get_decl(), 2, to_app(in_r)->get_args());
        std::cout << "replace_all in " << mk_pp(r, m) << ": " << mk_pp(rewritten, m) << "\n";
        agree_on_small_words(in_r, rewritten);
    }
}

static void tst_identity_replace_all_membership() {
    ast_manager m;
    reg_decl_plugins(m);
    seq_util u(m);
    seq_rewriter srw(m);
    th_rewriter rw(m);
    expr_ref x(m.mk_const("x", u.mk_string_sort()), m);
    expr_ref pattern(m.mk_const("p", u.mk_string_sort()), m);
    expr_ref empty(u.str.mk_string(""), m);
    expr_ref a(u.str.mk_string("a"), m);
    expr_ref aa(u.str.mk_string("aa"), m);
    expr_ref aa_re(u.re.mk_to_re(aa), m);
    expr_ref regex(u.re.mk_star(aa_re), m);
    expr_ref expected(u.re.mk_in_re(x, regex), m);
    rw(expected);
    for (expr* p : {pattern.get(), empty.get(), a.get()}) {
        expr_ref replaced(m.mk_app(u.get_family_id(), OP_SEQ_REPLACE_ALL, x, p, p), m);
        app_ref membership(u.re.mk_in_re(replaced, regex), m);
        for (bool theory : {false, true}) {
            expr_ref result = theory ? rw.mk_app(membership->get_decl(), 2, membership->get_args()) :
                srw.mk_app(membership->get_decl(), 2, membership->get_args());
            ENSURE(m.is_bool(result));
            rw(result);
            ENSURE(result == expected);
        }
    }
}

// replace_all compares finite-set elements as sets (issue #12338). When the
// finite-set rewriter cannot decide whether two elements are equal, the term
// must stay unsimplified instead of the elements being treated as different.
static void tst_seq_replace_all_finite_set_values() {
    ast_manager m;
    reg_decl_plugins(m);
    seq_util su(m);
    arith_util a(m);
    finite_set_util fsets(m);
    seq_rewriter srw(m);

    auto unit = [&](expr* e) { return expr_ref(su.str.mk_unit(e), m); };
    auto singleton = [&](int i) { return expr_ref(fsets.mk_singleton(a.mk_int(i)), m); };
    auto replace_all = [&](expr* s, expr* p, expr* r) {
        expr_ref t(m.mk_app(su.get_family_id(), OP_SEQ_REPLACE_ALL, s, p, r), m);
        return srw.mk_app(to_app(t)->get_decl(), 3, to_app(t)->get_args());
    };

    expr_ref one = singleton(1), two = singleton(2), three = singleton(3), four = singleton(4);
    expr_ref union12(fsets.mk_union(one, two), m);
    expr_ref union21(fsets.mk_union(two, one), m);
    expr_ref lo(a.mk_int(1), m), hi(a.mk_int(2), m);
    expr_ref range12(fsets.mk_range(lo, hi), m);
    expr_ref empty(su.str.mk_empty(su.str.mk_seq(union12->get_sort())), m);
    expr_ref u_union12 = unit(union12), u_union21 = unit(union21), u_range12 = unit(range12);

    // unions in a different order denote the same set, so the occurrence is replaced
    ENSURE(replace_all(u_union12, u_union21, empty) == empty);

    // set.range 1 2 is the same set as {1} u {2}, but this is not decided by the rewriter
    ENSURE(su.str.is_replace_all(replace_all(u_range12, u_union12, empty)));

    // same for nested sets
    expr_ref nested12(fsets.mk_singleton(union12), m);
    expr_ref nested21(fsets.mk_singleton(union21), m);
    expr_ref nested_empty(su.str.mk_empty(su.str.mk_seq(nested12->get_sort())), m);
    expr_ref u_nested12 = unit(nested12), u_nested21 = unit(nested21);
    ENSURE(su.str.is_replace_all(replace_all(u_nested12, u_nested21, nested_empty)));

    // the second elements {3} and {4} differ, so there is no match although the first is undecided
    expr_ref u_three = unit(three), u_four = unit(four);
    expr_ref source(su.str.mk_concat(u_union12, u_three), m);
    expr_ref pattern(su.str.mk_concat(u_range12, u_four), m);
    ENSURE(replace_all(source, pattern, unit(one)) == source);

    // the second elements are equal, so the match stays undecided
    pattern = su.str.mk_concat(u_range12, u_three);
    ENSURE(su.str.is_replace_all(replace_all(source, pattern, unit(one))));

    // an empty set differs from a singleton, also when the element of the singleton has no unique value
    expr_ref u_none = unit(fsets.mk_empty(nested12->get_sort()));
    ENSURE(replace_all(u_none, u_nested12, nested_empty) == u_none);
}

void tst_seq_rewriter() {
    tst_identity_replace_all_membership();
    tst_seq_replace_all_finite_set_values();
    tst_fold_summaries();
    tst_map_nth();
    tst_classical_allchar();
    tst_ho_structural_rewrites();
    tst_replace_contains();
    tst_extract_equal_offset_length();
    tst_delete_first_character();
    tst_empty_language_repetition();
    tst_invalid_repetition_bounds();
    tst_positive_closure_repetition();
    tst_nested_repetition();
    tst_epsilon_intersection();
    tst_negated_complement_membership();
    tst_non_ground_membership();
    tst_seq_replace_prefix_suffix();
    tst_seq_index_empty_pattern();
    tst_seq_last_index();
    tst_extract_length_products();
    tst_eq_skolem_arity();
    tst_nested_extract_prefix_of_suffix();
    tst_incremental_length_bounds();
    ast_manager m;
    reg_decl_plugins(m);
    th_rewriter rw(m);
    seq_util su(m);

    sort* str_sort = su.str.mk_string_sort();
    sort* re_sort  = su.re.mk_re(str_sort);

    auto range = [&](unsigned lo, unsigned hi) -> expr_ref {
        auto lhs = mk_str(m, su, lo);
        auto rhs = mk_str(m, su, hi);
        return expr_ref(su.re.mk_range(lhs, rhs), m);
    };

    // Arbitrary regex variable for downstream tests.
    app_ref R(m.mk_fresh_const("R", re_sort), m);

    // -----------------------------------------------------------------------
    // 1. Empty range (lo > hi) → re.none
    // -----------------------------------------------------------------------
    {
        expr_ref e = range('z', 'a');
        rw(e);
        std::cout << "empty range lo>hi: " << mk_pp(e, m) << "\n";
        ENSURE(su.re.is_empty(e));
    }

    // -----------------------------------------------------------------------
    // 2. Singleton range (lo == hi) → str.to_re lo
    // -----------------------------------------------------------------------
    {
        expr_ref e = range('a', 'a');
        rw(e);
        std::cout << "singleton range: " << mk_pp(e, m) << "\n";
        expr* inner = nullptr;
        ENSURE(su.re.is_to_re(e, inner));
    }

    // -----------------------------------------------------------------------
    // 3. Range intersection: overlapping → smaller range
    // -----------------------------------------------------------------------
    {
        auto lhs1 = range('a', 'z');
        auto rhs = range('f', 'k');
        expr_ref e(su.re.mk_inter(lhs1, rhs), m);
        rw(e);
        std::cout << "range inter overlapping: " << mk_pp(e, m) << "\n";
        unsigned lo = 0, hi = 0;
        ENSURE(su.re.is_range(e, lo, hi) && lo == 'f' && hi == 'k');
    }

    // -----------------------------------------------------------------------
    // 4. Range intersection: disjoint → re.none
    // -----------------------------------------------------------------------
    {
        auto lhs2 = range('a', 'f');
        auto rhs1 = range('k', 'z');
        expr_ref e(su.re.mk_inter(lhs2, rhs1), m);
        rw(e);
        std::cout << "range inter disjoint: " << mk_pp(e, m) << "\n";
        ENSURE(su.re.is_empty(e));
    }

    // -----------------------------------------------------------------------
    // 5. Range intersection: touching at boundary → singleton (str.to_re "f")
    // -----------------------------------------------------------------------
    {
        auto lhs3 = range('a', 'f');
        auto rhs2 = range('f', 'z');
        expr_ref e(su.re.mk_inter(lhs3, rhs2), m);
        rw(e);
        std::cout << "range inter touching: " << mk_pp(e, m) << "\n";
        expr* inner = nullptr;
        ENSURE(su.re.is_to_re(e, inner));
    }

    // -----------------------------------------------------------------------
    // 6. Range union: overlapping → merged range
    // -----------------------------------------------------------------------
    {
        auto lhs4 = range('a', 'f');
        auto rhs3 = range('e', 'k');
        expr_ref e(su.re.mk_union(lhs4, rhs3), m);
        rw(e);
        std::cout << "range union overlapping: " << mk_pp(e, m) << "\n";
        unsigned lo = 0, hi = 0;
        ENSURE(su.re.is_range(e, lo, hi) && lo == 'a' && hi == 'k');
    }

    // -----------------------------------------------------------------------
    // 7. Range union: adjacent → merged range
    // -----------------------------------------------------------------------
    {
        auto lhs5 = range('a', 'f');
        auto rhs4 = range('g', 'k');
        expr_ref e(su.re.mk_union(lhs5, rhs4), m);
        rw(e);
        std::cout << "range union adjacent: " << mk_pp(e, m) << "\n";
        unsigned lo = 0, hi = 0;
        ENSURE(su.re.is_range(e, lo, hi) && lo == 'a' && hi == 'k');
    }

    // -----------------------------------------------------------------------
    // 8. Range union: disjoint → stays as union
    // -----------------------------------------------------------------------
    {
        auto lhs6 = range('a', 'c');
        auto rhs5 = range('m', 'z');
        expr_ref e(su.re.mk_union(lhs6, rhs5), m);
        rw(e);
        std::cout << "range union disjoint (stays as union): " << mk_pp(e, m) << "\n";
        ENSURE(!su.re.is_range(e));
    }


    // -----------------------------------------------------------------------
    // 11. Downstream: (re.* (re.range "z" "a")) → str.to_re ""
    // -----------------------------------------------------------------------
    {
        expr_ref e(su.re.mk_star(range('z', 'a')), m);
        rw(e);
        std::cout << "star of empty range: " << mk_pp(e, m) << "\n";
        expr* inner = nullptr;
        // star of empty → epsilon (str.to_re "")
        ENSURE(su.re.is_to_re(e, inner) && su.str.is_empty(inner));
    }

    // -----------------------------------------------------------------------
    // 12. Downstream: concat absorbs empty range → re.none
    // -----------------------------------------------------------------------
    {
        expr_ref e(su.re.mk_concat(R, su.re.mk_concat(range('z', 'a'), R)), m);
        rw(e);
        std::cout << "concat absorbs empty range: " << mk_pp(e, m) << "\n";
        ENSURE(su.re.is_empty(e));
    }

    // -----------------------------------------------------------------------
    // 13. Downstream: union absorbs empty range → R
    // -----------------------------------------------------------------------
    {
        expr_ref e(su.re.mk_union(R, range('z', 'a')), m);
        rw(e);
        std::cout << "union absorbs empty range: " << mk_pp(e, m) << "\n";
        ENSURE(e.get() == R.get());
    }

    // -----------------------------------------------------------------------
    // 14. Downstream: inter absorbs empty range → re.none
    // -----------------------------------------------------------------------
    {
        expr_ref e(su.re.mk_inter(R, range('z', 'a')), m);
        rw(e);
        std::cout << "inter absorbs empty range: " << mk_pp(e, m) << "\n";
        ENSURE(su.re.is_empty(e));
    }

    // -----------------------------------------------------------------------
    // 15. Symbolic-bound range membership rewrite (structural).
    //     (str.in_re x (re.range x x)) with symbolic x should be unfolded
    //     by the rewriter into a conjunction of length and ordering
    //     constraints, not left stuck as an uninterpreted membership term.
    // -----------------------------------------------------------------------
    {
        app_ref x(m.mk_fresh_const("x", str_sort), m);
        expr_ref rng(su.re.mk_range(x, x), m);
        expr_ref e(su.re.mk_in_re(x, rng), m);
        rw(e);
        std::cout << "symbolic range (x in [x,x]): " << mk_pp(e, m) << "\n";
        ENSURE(m.is_and(e));
    }

    // -----------------------------------------------------------------------
    // 16. Symbolic-bound range membership: concrete element, symbolic bounds.
    //     (str.in_re "b" (re.range lo hi)) should also be unfolded to a
    //     conjunction when lo/hi are free variables.
    // -----------------------------------------------------------------------
    {
        app_ref lo(m.mk_fresh_const("lo", str_sort), m);
        app_ref hi(m.mk_fresh_const("hi", str_sort), m);
        expr_ref b_str(su.str.mk_string(zstring('b')), m);
        expr_ref rng(su.re.mk_range(lo, hi), m);
        expr_ref e(su.re.mk_in_re(b_str, rng), m);
        rw(e);
        std::cout << "symbolic range (\"b\" in [lo,hi]): " << mk_pp(e, m) << "\n";
        ENSURE(m.is_and(e));
    }

    // -----------------------------------------------------------------------
    // Solver-level tests: the unfolded conjunction must be decidable.
    // -----------------------------------------------------------------------
    {
        arith_util a_util(m);

        // 17. sat: (str.in_re x (re.range x x)) ∧ len(x)=1
        {
            smt_params sp;
            smt::context ctx(m, sp);
            app_ref x(m.mk_fresh_const("x", str_sort), m);
            ctx.assert_expr(su.re.mk_in_re(x, su.re.mk_range(x, x)));
            {
                expr_ref lhs1(su.str.mk_length(x), m);
                expr_ref rhs(a_util.mk_int(1), m);
                ctx.assert_expr(m.mk_eq(lhs1, rhs));
            }
            lbool res = ctx.check();
            std::cout << "symbolic range solver sat (len=1): " << res << "\n";
            ENSURE(res == l_true);
        }

        // 18. unsat: (str.in_re x (re.range x x)) ∧ len(x)=2
        //     The unfolded membership requires len(x)=1, which contradicts len(x)=2.
        {
            smt_params sp;
            smt::context ctx(m, sp);
            app_ref x(m.mk_fresh_const("x", str_sort), m);
            ctx.assert_expr(su.re.mk_in_re(x, su.re.mk_range(x, x)));
            {
                expr_ref lhs1(su.str.mk_length(x), m);
                expr_ref rhs(a_util.mk_int(2), m);
                ctx.assert_expr(m.mk_eq(lhs1, rhs));
            }
            lbool res = ctx.check();
            std::cout << "symbolic range solver unsat (len=2): " << res << "\n";
            ENSURE(res == l_false);
        }

        // 19. unsat: inverted symbolic bounds make membership false.
        //     (str.in_re "b" (re.range lo hi)) ∧ lo="z" ∧ hi="a"
        //     The unfolded conjunction requires lo <=_lex "b" <=_lex hi, but
        //     "z" > "b" > "a" so the ordering constraints are unsatisfiable.
        {
            smt_params sp;
            smt::context ctx(m, sp);
            app_ref lo(m.mk_fresh_const("lo", str_sort), m);
            app_ref hi(m.mk_fresh_const("hi", str_sort), m);
            expr_ref b_str(su.str.mk_string(zstring('b')), m);
            ctx.assert_expr(su.re.mk_in_re(b_str, su.re.mk_range(lo, hi)));
            ctx.assert_expr(m.mk_eq(lo, su.str.mk_string(zstring('z'))));
            ctx.assert_expr(m.mk_eq(hi, su.str.mk_string(zstring('a'))));
            lbool res = ctx.check();
            std::cout << "symbolic range solver inverted bounds unsat: " << res << "\n";
            ENSURE(res == l_false);
        }

        // 22. Symbolic range equality must not use the ground-regex shortcut.
        {
            smt_params sp;
            smt::context ctx(m, sp);
            app_ref lo(m.mk_fresh_const("lo", str_sort), m);
            app_ref hi(m.mk_fresh_const("hi", str_sort), m);
            expr_ref b_str(su.str.mk_string(zstring('b')), m);
            expr_ref c_str(su.str.mk_string(zstring('c')), m);
            expr_ref symbolic_range(su.re.mk_range(lo, hi), m);
            expr_ref concrete_range(su.re.mk_range(b_str, c_str), m);
            ENSURE(!su.re.is_ground(symbolic_range));
            ENSURE(su.re.is_ground(concrete_range));
            ctx.assert_expr(m.mk_eq(lo, b_str));
            ctx.assert_expr(m.mk_eq(hi, c_str));
            ctx.assert_expr(m.mk_eq(symbolic_range, concrete_range));
            lbool res = ctx.check();
            std::cout << "symbolic range equality sat: " << res << "\n";
            ENSURE(res == l_true);
        }

        // 21. sat: (str.in_re "a" (re.++ re.all (re.range s "c")))
        //     Regression for nested symbolic re.range under re.++.
        //     The string "a" satisfies the regex when s = "a":
        //     re.all matches "" and re.range "a" "c" accepts "a".
        //     This must not hang; it should return sat.
        {
            smt_params sp;
            smt::context ctx(m, sp);
            app_ref s(m.mk_fresh_const("s", str_sort), m);
            expr_ref a_str(su.str.mk_string(zstring('a')), m);
            expr_ref c_str(su.str.mk_string(zstring('c')), m);
            expr_ref re_all(su.re.mk_full_seq(re_sort), m);
            expr_ref re_range(su.re.mk_range(s, c_str), m);
            expr_ref regex(su.re.mk_concat(re_all, re_range), m);
            ctx.assert_expr(su.re.mk_in_re(a_str, regex));
            lbool res = ctx.check();
            std::cout << "nested symbolic re.range under re.++ sat: " << res << "\n";
            ENSURE(res == l_true);
        }

        // 25. A whole-equation bag match is not a split point.
        {
            smt_params sp;
            smt::context ctx(m, sp);
            app_ref a(m.mk_fresh_const("a", str_sort), m);
            app_ref b(m.mk_fresh_const("b", str_sort), m);
            app_ref c(m.mk_fresh_const("c", str_sort), m);
            expr_ref abc(su.str.mk_concat(a, su.str.mk_concat(b, c)), m);
            expr_ref bca(su.str.mk_concat(b, su.str.mk_concat(c, a)), m);
            ctx.assert_expr(m.mk_eq(abc, bca));
            ctx.assert_expr(m.mk_not(m.mk_eq(a, c)));
            lbool res = ctx.check();
            std::cout << "whole bag equality solver sat: " << res << "\n";
            ENSURE(res == l_true);
        }

        // 22. (Σ*·S)* is rewritten to the flat form () | Σ*·S.
        //     Σ*·S is idempotent under concatenation — Σ*·S·Σ*·S = (Σ*·S·Σ*)·S
        //     is again of the form Σ*·S — so its Kleene star contributes
        //     nothing beyond the empty word. The star form is exponentially
        //     more expensive to determinize, so the flat form is kept.
        {
            expr_ref sigma_star(su.re.mk_full_seq(re_sort), m);
            expr_ref b_re(su.re.mk_to_re(su.str.mk_string(zstring('b'))), m);
            expr_ref star(su.re.mk_star(su.re.mk_concat(sigma_star, b_re)), m);
            expr_ref e(star);
            rw(e);
            std::cout << "(sigma* b)* flattened: " << mk_pp(e, m) << "\n";
            ENSURE(!su.re.is_star(e));

            // Semantics: L* = words ending in "b", plus the empty word.
            auto member = [&](char const* w) {
                smt_params sp;
                smt::context ctx(m, sp);
                ctx.assert_expr(su.re.mk_in_re(su.str.mk_string(w), star));
                return ctx.check();
            };
            ENSURE(member("ab") == l_true);
            ENSURE(member("") == l_true);
            ENSURE(member("ba") == l_false);
        }


        //     "2024-01-01" < x < "2024-12-31" and x < "2023-01-01".
        //     Since "2023-01-01" < "2024-01-01", no such x exists.
        if (false)
        {
            smt_params sp;
            smt::context ctx(m, sp);
            app_ref x(m.mk_fresh_const("x", str_sort), m);
            expr_ref b1(su.str.mk_string("2024-01-01"), m);
            expr_ref b2(su.str.mk_string("2024-12-31"), m);
            expr_ref b3(su.str.mk_string("2023-01-01"), m);
            ctx.assert_expr(su.str.mk_lex_lt(b1, x));
            ctx.assert_expr(su.str.mk_lex_lt(x, b2));
            ctx.assert_expr(su.str.mk_lex_lt(x, b3));
            lbool res = ctx.check();
            std::cout << "constant lexical bounds unsat: " << res << "\n";
            ENSURE(res == l_false);
        }
    }

    // -----------------------------------------------------------------------
    // 22. re.loop with the bounds given as arguments must be interpreted the
    //     same as the indexed form.  get_info used to read the bounds only
    //     from the decl parameters, which the argument form does not carry,
    //     so it silently fell back to lo = 0 and reported (ab){1,3} as
    //     nullable with min_length 0.  seq_rewriter normalizes the argument
    //     form, so this is only observable on paths that bypass it.
    // -----------------------------------------------------------------------
    {
        arith_util a_util(m);
        expr_ref ab(su.re.mk_to_re(su.str.mk_string("ab")), m);
        expr_ref indexed(su.re.mk_loop_proper(ab, 1, 3), m);
        expr* args[3] = { ab.get(), a_util.mk_int(1), a_util.mk_int(3) };
        expr_ref as_args(m.mk_app(su.get_family_id(), OP_RE_LOOP, 0, nullptr, 3, args), m);

        auto i1 = su.re.get_info(indexed);
        auto i2 = su.re.get_info(as_args);
        std::cout << "re.loop indexed:   " << mk_pp(indexed, m)
                  << " nullable=" << i1.nullable << " min_length=" << i1.min_length << "\n";
        std::cout << "re.loop arguments: " << mk_pp(as_args, m)
                  << " nullable=" << i2.nullable << " min_length=" << i2.min_length << "\n";
        ENSURE(i1.nullable == l_false && i1.min_length == 2);
        ENSURE(i2.nullable == l_false && i2.min_length == 2);
    }

    // -----------------------------------------------------------------------
    // 24. Regex info tracks inferred maximal lengths.
    // -----------------------------------------------------------------------
    {
        expr_ref empty(su.re.mk_empty(re_sort), m);
        expr_ref epsilon(su.re.mk_to_re(su.str.mk_empty(str_sort)), m);
        expr_ref ab(su.re.mk_to_re(su.str.mk_string("ab")), m);
        expr_ref abc(su.re.mk_to_re(su.str.mk_string("abc")), m);
        expr_ref intersection(su.re.mk_inter(ab, abc), m);
        expr_ref union_(su.re.mk_union(ab, abc), m);
        expr_ref complement(su.re.mk_complement(ab), m);
        expr_ref loop(su.re.mk_loop_proper(abc, 2, 4), m);

        ENSURE(su.re.get_info(empty).max_length == 0);
        ENSURE(su.re.get_info(epsilon).max_length == 0);
        ENSURE(su.re.get_info(intersection).max_length == 2);
        ENSURE(su.re.get_info(union_).max_length == 3);
        ENSURE(su.re.get_info(complement).max_length == UINT_MAX);
        ENSURE(su.re.get_info(loop).max_length == 12);

        seq_util::rex::info large(true, l_false, 1, UINT_MAX / 2 + 1, true);
        ENSURE(large.loop(1, 2).max_length == UINT_MAX);
        seq_util::rex::info almost_max(true, l_false, 1, UINT_MAX - 1, true);
        seq_util::rex::info two(true, l_false, 1, 2, true);
        ENSURE(almost_max.concat(two, false).max_length == UINT_MAX);
    }

    // -----------------------------------------------------------------------
    // 25. Semilinear length abstraction: Lambda(r) as an ultimately periodic set.
    //     The soundness contract is
    //        Lambda(r) subseteq { n : min_length <= n <= max_length, n mod period in residues }
    //     so the abstraction may be weakened but never sharpened.
    // -----------------------------------------------------------------------
    {
        expr_ref ab(su.re.mk_to_re(su.str.mk_string("ab")), m);
        expr_ref ba(su.re.mk_to_re(su.str.mk_string("ba")), m);
        expr_ref a(su.re.mk_to_re(su.str.mk_string("a")), m);
        expr_ref abc(su.re.mk_to_re(su.str.mk_string("abc")), m);

        // (ab)* has even lengths.
        expr_ref ab_star(su.re.mk_star(ab), m);
        auto i_ab_star = su.re.get_info(ab_star);
        std::cout << "(ab)*      " << i_ab_star.str() << "\n";
        ENSURE(i_ab_star.period == 2 && i_ab_star.residues == 0x1);

        // (abc)* has lengths 3k, recovering the period from the star rule.
        expr_ref abc_star(su.re.mk_star(abc), m);
        auto i_abc_star = su.re.get_info(abc_star);
        std::cout << "(abc)*     " << i_abc_star.str() << "\n";
        ENSURE(i_abc_star.period == 3 && i_abc_star.residues == 0x1);

        // a(ba)* has odd lengths: the singleton "a" shifts the residue by 1.
        expr_ref a_ba_star(su.re.mk_concat(a, su.re.mk_star(ba)), m);
        auto i_a_ba_star = su.re.get_info(a_ba_star);
        std::cout << "a(ba)*     " << i_a_ba_star.str() << "\n";
        ENSURE(i_a_ba_star.period == 2 && i_a_ba_star.residues == 0x2);

        // (ab)* & a(ba)* is empty by parity, even though the length interval [1, oo) is not.
        auto i_par = i_ab_star.conj(i_a_ba_star);
        std::cout << "(ab)*&a(ba)* " << i_par.str() << "\n";
        ENSURE(i_par.residues == 0 && i_par.length_is_empty());

        // (ab)*a is odd, which is the parity argument behind "xx in (ab)*a is unsat".
        auto i_ab_star_a = i_ab_star.concat(su.re.get_info(a), false);
        ENSURE(i_ab_star_a.period == 2 && i_ab_star_a.residues == 0x2);

        // Intersecting compatible periods must NOT report empty: (ab)* & (abc)* share length 6k.
        auto i_compat = i_ab_star.conj(i_abc_star);
        std::cout << "(ab)*&(abc)* " << i_compat.str() << "\n";
        ENSURE(!i_compat.length_is_empty());
        ENSURE(i_compat.period == 6 && i_compat.residues == 0x1);

        // Union takes the lcm and unions residues: (ab)* | (abc)* keeps 0 mod 2 and 0 mod 3.
        auto i_union = i_ab_star.disj(i_abc_star);
        ENSURE(i_union.period == 6);
        // residues mod 6 are {0,2,4} from (ab)* and {0,3} from (abc)*
        ENSURE(i_union.residues == ((1ull<<0)|(1ull<<2)|(1ull<<4)|(1ull<<3)));

        // Complement degrades to top: no periodic information may survive.
        auto i_compl = i_ab_star.complement();
        ENSURE(i_compl.period == 1 && i_compl.residues == 0x1 && !i_compl.length_is_empty());

        // Star of an odd-length language saturates to gcd 1, not to the odd residue.
        auto i_odd_star = i_a_ba_star.star();
        ENSURE(i_odd_star.period == 1 && !i_odd_star.length_is_empty());

        // A bounded loop sums residues: ((ab)*a){2,2} has even length (odd + odd).
        auto i_loop = i_ab_star_a.loop(2, 2);
        std::cout << "((ab)*a){2,2} " << i_loop.str() << "\n";
        ENSURE(i_loop.period == 2 && i_loop.residues == 0x1);

        // ((ab)*a){1,2} admits both parities.
        auto i_loop12 = i_ab_star_a.loop(1, 2);
        ENSURE(i_loop12.period == 2 && i_loop12.residues == 0x3);

        // opt adds length 0.
        auto i_opt = i_a_ba_star.opt();
        ENSURE(i_opt.period == 2 && i_opt.residues == 0x3);

        // diff keeps the lhs abstraction, which is the sound direction.
        auto i_diff = i_ab_star.diff(i_abc_star);
        ENSURE(i_diff.period == 2 && i_diff.residues == 0x1);

        // An empty residue set certifies emptiness only via length_is_empty, and the
        // interval test must still work on its own for re.empty.
        expr_ref empty2(su.re.mk_empty(re_sort), m);
        ENSURE(su.re.get_info(empty2).length_is_empty());

        // Unknown info must never claim emptiness.
        seq_util::rex::info unknown(l_false);
        ENSURE(!unknown.length_is_empty());
        ENSURE(!unknown.star().length_is_empty());

        // (a(ab)*bc)* : the inner language has odd lengths >= 3, whose gcd is 1, so the
        // star saturates to top. The exact set is nat \ {1,2,4}; the (min,max,p,R) form
        // cannot express holes above min, so this is a precision loss, not unsoundness.
        expr_ref bc(su.re.mk_to_re(su.str.mk_string("bc")), m);
        expr_ref inner(su.re.mk_concat(a, su.re.mk_concat(su.re.mk_star(ab), bc)), m);
        auto i_inner = su.re.get_info(inner);
        std::cout << "a(ab)*bc   " << i_inner.str() << "\n";
        ENSURE(i_inner.min_length == 3 && i_inner.period == 2 && i_inner.residues == 0x2);

        auto i_inner_star = su.re.get_info(su.re.mk_star(inner));
        std::cout << "(a(ab)*bc)* " << i_inner_star.str() << "\n";
        ENSURE(i_inner_star.period == 1 && i_inner_star.min_length == 0);
        // Soundness spot-check: every length actually in the language must be admitted.
        for (unsigned n : { 0u, 3u, 5u, 6u, 7u, 8u, 9u, 10u, 11u, 12u })
            ENSURE(!i_inner_star.length_is_empty() &&
                   n >= i_inner_star.min_length && n <= i_inner_star.max_length &&
                   (i_inner_star.residues & (1ull << (n % i_inner_star.period))));
    }

    // 26. seq_rewriter::mk_seq_reverse on concrete sequences.
    {
        seq_rewriter sr(m);
        expr_ref result(m);
        auto unit = [&](unsigned c) { return expr_ref(su.str.mk_unit(su.str.mk_char(c)), m); };
        auto cat = [&](expr_ref_vector const& es) {
            return expr_ref(su.str.mk_concat(es, str_sort), m);
        };

        // A string literal is a sequence of characters, not an opaque element: reversing
        // it has to reverse its characters.
        expr_ref abc_str(su.str.mk_string("abc"), m);
        expr_ref cba_str(su.str.mk_string("cba"), m);
        ENSURE(sr.mk_seq_reverse(abc_str, result));
        ENSURE(result == cba_str);

        // A concatenation of units comes back in the opposite order.
        expr_ref_vector abc(m);
        abc.push_back(unit('a')).push_back(unit('b')).push_back(unit('c'));
        expr_ref_vector cba(m);
        cba.push_back(unit('c')).push_back(unit('b')).push_back(unit('a'));
        ENSURE(sr.mk_seq_reverse(cat(abc), result));
        ENSURE(result == cat(cba));

        // Literals and units mix, and each literal is reversed in place.
        expr_ref_vector ab_c(m);
        ab_c.push_back(expr_ref(su.str.mk_string("ab"), m)).push_back(unit('c'));
        expr_ref_vector c_ba(m);
        c_ba.push_back(unit('c')).push_back(expr_ref(su.str.mk_string("ba"), m));
        ENSURE(sr.mk_seq_reverse(cat(ab_c), result));
        ENSURE(result == cat(c_ba));

        // Nesting on either side flattens to the same reversal.
        expr_ref_vector ab(m), inner(m);
        ab.push_back(unit('a')).push_back(unit('b'));
        inner.push_back(cat(ab)).push_back(unit('c'));
        ENSURE(sr.mk_seq_reverse(cat(inner), result));
        ENSURE(result == cat(cba));

        // The empty sequence and a single element are their own reverse.
        expr_ref empty_seq(su.str.mk_empty(str_sort), m);
        ENSURE(sr.mk_seq_reverse(empty_seq, result));
        ENSURE(result == empty_seq);
        ENSURE(sr.mk_seq_reverse(unit('a'), result));
        ENSURE(result == unit('a'));

        // Sequences have no reverse operator, so a non-concrete element has no reverse to
        // return. Reporting failure is the only sound answer; returning the element
        // unchanged would claim rev(x) = x.
        expr_ref x(m.mk_const(symbol("x"), str_sort), m);
        ENSURE(!sr.mk_seq_reverse(x, result));
        expr_ref_vector ax(m);
        ax.push_back(unit('a')).push_back(x);
        ENSURE(!sr.mk_seq_reverse(cat(ax), result));
    }

    // -----------------------------------------------------------------------
    // 27. Regression for a refutational soundness bug (issue #10621): a
    //     (Seq Int) equation whose right-hand side is
    //         seq.extract(seq.unit(seq.len y) ++ seq.unit(ite x 0 1) ++
    //                      seq.unit(1) ++ seq.unit(0), 2, 2)
    //     is satisfiable (e.g. x = true, y = seq.unit(1) ++ seq.unit(0)),
    //     because the extracted region never depends on the self-referential
    //     seq.len(y) unit. seq_rewriter::mk_seq_nth_i used to mis-track the
    //     character offset when a concat contains an ite-branch element
    //     whose length differs from 1 followed by further unit elements: it
    //     compared the absolute target offset against the loop index over
    //     "as" entries instead of the true cumulative character position,
    //     picking the wrong unit and asserting a false equality axiom, which
    //     made the (satisfiable) formula UNSAT.
    // -----------------------------------------------------------------------
    {
        arith_util a_util(m);
        sort* int_sort = a_util.mk_int();
        sort* seq_int_sort = su.str.mk_seq(int_sort);
        app_ref x(m.mk_fresh_const("x", m.mk_bool_sort()), m);
        app_ref y(m.mk_fresh_const("y", seq_int_sort), m);
        expr_ref len_y(su.str.mk_length(y), m);
        expr_ref unit_len_y(su.str.mk_unit(len_y), m);
        expr_ref then_value(a_util.mk_int(0), m);
        expr_ref else_value(a_util.mk_int(1), m);
        expr_ref unit_ite(su.str.mk_unit(m.mk_ite(x, then_value, else_value)), m);
        expr_ref unit_1(su.str.mk_unit(a_util.mk_int(1)), m);
        expr_ref unit_0(su.str.mk_unit(a_util.mk_int(0)), m);
        expr_ref_vector concat_args(m);
        concat_args.push_back(unit_len_y).push_back(unit_ite).push_back(unit_1).push_back(unit_0);
        expr_ref base(su.str.mk_concat(concat_args, seq_int_sort), m);
        expr_ref rhs6(a_util.mk_int(2), m);
        expr_ref third(a_util.mk_int(2), m);
        expr_ref extracted(su.str.mk_substr(base, rhs6, third), m);

        smt_params sp;
        smt::context ctx(m, sp);
        ctx.assert_expr(m.mk_eq(y, extracted));
        lbool res = ctx.check();
        std::cout << "self-referential seq.extract with ite branch sat: " << res << "\n";
        ENSURE(res == l_true);
    }

    // -----------------------------------------------------------------------
    // 28. A sequence-valued ite must participate in sequence equality
    //     propagation (issue #11268).
    // -----------------------------------------------------------------------
    for (char const* string_solver : {"seq", "nseq"}) {
        arith_util a_util(m);
        sort* int_sort = a_util.mk_int();
        sort* seq_int_sort = su.str.mk_seq(int_sort);
        app_ref h(m.mk_fresh_const("h", seq_int_sort), m);
        app_ref x(m.mk_fresh_const("x", seq_int_sort), m);
        app_ref k(m.mk_fresh_const("k", int_sort), m);
        expr_ref at(su.str.mk_at(x, k), m);
        expr_ref a(su.str.mk_concat(h, at), m);
        sort* domain[] = { seq_int_sort };
        func_decl_ref p(m.mk_func_decl(symbol("P"), 1, domain, m.mk_bool_sort()), m);
        expr_ref p_a(m.mk_app(p.get(), a.get()), m);
        expr_ref condition(a_util.mk_lt(k, a_util.mk_int(0)), m);
        expr_ref ite(m.mk_ite(condition, h, a), m);
        expr_ref not_p_ite(m.mk_not(m.mk_app(p.get(), ite.get())), m);

        smt_params sp;
        sp.m_string_solver = symbol(string_solver);
        smt::context ctx(m, sp);
        ctx.assert_expr(m.mk_and(p_a, not_p_ite));
        ENSURE(ctx.check() == l_false);
    }

    // 30. Regression for issue #11545: extracting the suffix after the first
    //     element of x ++ unit(empty) is satisfiable even when x is empty.
    {
        arith_util a_util(m);
        sort* seq_int_sort = su.str.mk_seq(a_util.mk_int());
        sort* element_sorts[] = { str_sort, seq_int_sort };
        expr_ref one(a_util.mk_int(1), m);
        expr_ref zero(a_util.mk_int(0), m);
        smt_params sp;

        for (sort* element_sort : element_sorts) {
            sort* sequence_sort = su.str.mk_seq(element_sort);
            expr_ref empty_element(su.str.mk_empty(element_sort), m);
            expr_ref empty_sequence(su.str.mk_empty(sequence_sort), m);
            app_ref a(m.mk_fresh_const("a", sequence_sort), m);
            app_ref b(m.mk_fresh_const("b", sequence_sort), m);
            app_ref c(m.mk_fresh_const("c", sequence_sort), m);

            auto t = [&](expr* x) {
                expr_ref base(su.str.mk_concat(x, su.str.mk_unit(empty_element)), m);
                return expr_ref(su.str.mk_substr(base, one, su.str.mk_length(x)), m);
            };

            expr_ref ta = t(a);
            expr_ref tb = t(b);
            expr_ref tc = t(c);
            smt::context ctx(m, sp);
            ctx.assert_expr(m.mk_eq(ta, empty_sequence));
            ctx.assert_expr(m.mk_eq(ta, tb));
            ctx.assert_expr(m.mk_eq(ta, tc));
            expr_ref nth_b(su.str.mk_nth(b, zero), m);
            expr_ref nth_c(su.str.mk_nth(c, zero), m);
            ctx.assert_expr(m.mk_eq(nth_b, nth_c));
            ENSURE(ctx.check() == l_true);
        }
    }

    // A sequence of length at most one contains only itself and the empty sequence.
    {
        arith_util a_util(m);
        app_ref x(m.mk_fresh_const("x", str_sort), m);
        app_ref y(m.mk_fresh_const("y", str_sort), m);
        expr_ref at(su.str.mk_at(x, a_util.mk_int(0)), m);
        expr_ref contains(su.str.mk_contains(at, y), m);
        expr_ref expected(
            m.mk_or(su.str.mk_is_empty(y), m.mk_eq(at, y)), m);
        rw(contains);
        rw(expected);
        ENSURE(contains == expected);
    }

    tst_nested_sequence_models();
    tst_nested_sequence_assumptions();
    std::cout << "tst_seq_rewriter: all tests passed\n";
}
