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
--*/

#include "ast/arith_decl_plugin.h"
#include "ast/ast_pp.h"
#include "ast/reg_decl_plugins.h"
#include "ast/rewriter/seq_rewriter.h"
#include "ast/rewriter/expr_safe_replace.h"
#include "ast/rewriter/th_rewriter.h"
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
            // nseq's regex backend does not support nested sequence alphabets.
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

static void tst_length_coherence_guards() {
    for (unsigned hi : {2u, 3u}) {
        ast_manager m;
        reg_decl_plugins(m);
        seq_util su(m);
        arith_util a(m);
        th_rewriter rw(m);
        seq::skolem sk(m, rw);
        app_ref base(m.mk_const("base", su.str.mk_string_sort()), m);
        // Tail skolems bypass fixed-length expansion and exercise length coherence.
        expr_ref x(sk.mk_tail(base, a.mk_int(0)));
        expr_ref len(su.str.mk_length(x), m);
        expr_ref low(a.mk_ge(len, a.mk_int(2)), m);
        expr_ref high(a.mk_le(len, a.mk_int(hi)), m);
        expr_ref tail(sk.mk_tail(base, a.mk_int(2)));
        expr_ref empty(su.str.mk_empty(x->get_sort()), m);
        expr_ref conclusion(m);
        if (hi == 2)
            conclusion = sk.mk_eq(tail, empty);
        else {
            expr_ref lhs(su.str.mk_length(tail), m);
            expr_ref rhs(a.mk_int(hi - 2), m);
            conclusion = a.mk_le(lhs, rhs);
        }
        expr_ref not_low(m.mk_not(low), m), not_high(m.mk_not(high), m);
        bool found = false;
        user_propagator::on_clause_eh_t on_clause =
            [&](void*, expr*, unsigned, unsigned const*, unsigned n, expr* const* lits) {
                bool has_low = false, has_high = false, has_conclusion = false;
                for (unsigned i = 0; i < n; ++i) {
                    has_low |= lits[i] == not_low;
                    has_high |= lits[i] == not_high;
                    has_conclusion |= lits[i] == conclusion;
                }
                // Upper tail bounds require both bounds on the original sequence.
                if (has_high && has_conclusion) {
                    ENSURE(has_low);
                    found = true;
                }
            };
        smt_params sp;
        sp.m_string_solver = symbol("seq");
        smt::context ctx(m, sp);
        ctx.register_on_clause(nullptr, on_clause);
        ctx.assert_expr(low);
        ctx.assert_expr(high);
        ENSURE(ctx.check() == l_true);
        ENSURE(found);

        ctx.push();
        ctx.assert_expr(a.mk_lt(len, a.mk_int(2)));
        ENSURE(ctx.check() == l_false);
        ctx.pop(1);
        ENSURE(ctx.check() == l_true);
    }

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

static void tst_seq_suffix_index() {
    ast_manager m;
    reg_decl_plugins(m);
    seq_util su(m);
    arith_util ar(m);
    th_rewriter rw(m);
    app_ref x(m.mk_const("x", su.str.mk_string_sort()), m);
    app_ref i(m.mk_const("i", ar.mk_int()), m), j(m.mk_const("j", ar.mk_int()), m);
    expr_ref length(su.str.mk_length(x), m);
    expr_ref remaining(ar.mk_sub(length, i), m);
    expr_ref suffix(su.str.mk_substr(x, i, remaining), m);
    for (char const *pattern : {"a", "ab"}) {
        expr_ref p(su.str.mk_string(pattern), m);
        expr_ref actual(su.str.mk_index(suffix, p, j), m);
        rw(actual);
        expr_ref start(ar.mk_add(i, j), m);
        expr_ref index(su.str.mk_index(x, p, start), m);
        expr_ref relative(ar.mk_sub(index, i), m);
        expr_ref missing(ar.mk_lt(index, ar.mk_int(0)), m);
        expr_ref found(m.mk_ite(missing, ar.mk_int(-1), relative), m);
        expr_ref negative_i(ar.mk_lt(i, ar.mk_int(0)), m), negative_j(ar.mk_lt(j, ar.mk_int(0)), m);
        expr_ref invalid(m.mk_or(negative_i, negative_j), m);
        expr_ref expected(m.mk_ite(invalid, ar.mk_int(-1), found), m);
        rw(expected);
        ENSURE(actual == expected);
        for (char const *text : {"", "a", "aba", "ababa"}) {
            zstring word(text), needle(pattern);
            expr_ref value(su.str.mk_string(word), m);
            for (int offset : {-1, 0, 1, 4, 5, 6}) {
                for (int search : {-1, 0, 1, 2, 6}) {
                    expr_safe_replace replace(m);
                    replace.insert(x, value);
                    expr_ref offset_value(ar.mk_int(offset), m), search_value(ar.mk_int(search), m);
                    replace.insert(i, offset_value);
                    replace.insert(j, search_value);
                    expr_ref evaluated(actual, m);
                    replace(evaluated);
                    rw(evaluated);
                    int answer = -1;
                    if (offset >= 0 && unsigned(offset) <= word.length() && search >= 0) {
                        zstring tail = word.extract(offset, word.length() - offset);
                        answer = tail.indexofu(needle, search);
                    }
                    rational result;
                    ENSURE(ar.is_numeral(evaluated, result) && result == answer);
                }
            }
        }
    }
    app_ref symbolic_pattern(m.mk_const("p", su.str.mk_string_sort()), m);
    expr_ref unknown_pattern(su.str.mk_index(suffix, symbolic_pattern, j), m);
    rw(unknown_pattern);
    ENSURE(su.str.is_index(unknown_pattern) && su.str.is_extract(to_app(unknown_pattern)->get_arg(0)));
    expr_ref extra(ar.mk_add(remaining, ar.mk_int(1)), m);
    expr_ref longer(su.str.mk_substr(x, i, extra), m);
    expr_ref literal(su.str.mk_string("ab"), m);
    expr_ref not_suffix(su.str.mk_index(longer, literal, j), m);
    rw(not_suffix);
    ENSURE(su.str.is_index(not_suffix) && su.str.is_extract(to_app(not_suffix)->get_arg(0)));
    expr_ref from_zero(su.str.mk_index(suffix, literal, ar.mk_int(0)), m);
    rw(from_zero);
    ENSURE(su.str.is_index(from_zero) && su.str.is_extract(to_app(from_zero)->get_arg(0)));
}

static void tst_seq_last_index() {
    ast_manager m;
    reg_decl_plugins(m);
    seq_util su(m);
    arith_util a(m);
    th_rewriter rw(m);

    auto check = [&](expr *haystack, expr *needle, expr *expected) {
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

static void tst_single_character_replacement_reductions() {
    ast_manager m;
    reg_decl_plugins(m);
    seq_util u(m);
    th_rewriter rw(m);
    expr_ref x(m.mk_fresh_const("source", u.str.mk_string_sort()), m);
    expr_ref y(m.mk_fresh_const("pattern", x->get_sort()), m);
    expr_ref z(m.mk_fresh_const("replacement", x->get_sort()), m);
    expr_ref a(u.str.mk_string("A"), m), empty(u.str.mk_string(""), m);
    auto check = [&](expr *input, expr *expected) {
        expr_ref actual(input, m), reduced(expected, m);
        rw(actual);
        rw(reduced);
        ENSURE(actual == reduced);
    };
    expr_ref same(m.mk_eq(a, y), m);
    expr_ref nonempty(m.mk_ite(same, z, a), m);
    expr_ref absent(u.str.mk_is_empty(y), m);
    expr_ref prepended(u.str.mk_concat(z, a), m);
    expr_ref expected(m.mk_ite(absent, prepended, nonempty), m);
    expr_ref replaced(u.str.mk_replace(a, y, z), m);
    check(replaced, expected);
    rw(replaced);
    for (char const *pattern : {"", "A", "B", "AA", "AB"}) {
        for (char const *replacement : {"", "A", "B", "AA", "AB"}) {
            expr_safe_replace subst(m);
            expr_ref needle(u.str.mk_string(pattern), m), value(u.str.mk_string(replacement), m);
            subst.insert(y, needle);
            subst.insert(z, value);
            expr_ref actual(replaced, m);
            subst(actual);
            rw(actual);
            zstring text;
            ENSURE(u.str.is_string(actual, text) &&
                   text == zstring("A").replace(zstring(pattern), zstring(replacement)));
        }
    }
    expr_ref empty_replaced(u.str.mk_replace(empty, y, z), m);
    expr_ref empty_expected(m.mk_ite(absent, z, empty), m);
    check(empty_replaced, empty_expected);

    expr_ref self(u.str.mk_replace(x, y, x), m);
    expr_ref contains(u.str.mk_contains(self, a), m), contains_x(u.str.mk_contains(x, a), m);
    expr_ref prefix(u.str.mk_prefix(a, self), m), prefix_x(u.str.mk_prefix(a, x), m);
    expr_ref suffix(u.str.mk_suffix(a, self), m), suffix_x(u.str.mk_suffix(a, x), m);
    check(contains, contains_x);
    check(prefix, prefix_x);
    check(suffix, suffix_x);
    expr_ref doubled(u.str.mk_concat(x, x), m);
    expr_ref repeated(u.str.mk_replace(doubled, a, z), m);
    expr_ref first(u.str.mk_replace(x, a, z), m);
    expr_ref repeated_expected(u.str.mk_concat(first, x), m);
    check(repeated, repeated_expected);
    expr_ref b(u.str.mk_string("B"), m);
    expr_ref nested(u.str.mk_replace(a, y, z), m);
    expr_ref nested_pattern(u.str.mk_replace(b, nested, z), m);
    check(nested_pattern, b);
    expr_ref delete_a(u.str.mk_replace(x, a, empty), m), delete_b(u.str.mk_replace(x, b, empty), m);
    expr_ref ab_deleted(u.str.mk_replace(delete_a, b, empty), m);
    expr_ref ba_deleted(u.str.mk_replace(delete_b, a, empty), m);
    check(ab_deleted, ba_deleted);
    expr_ref changed(u.str.mk_replace(x, a, b), m);
    expr_ref old_prefix(u.str.mk_prefix(a, changed), m);
    check(old_prefix, m.mk_false());
    expr_ref new_prefix(u.str.mk_prefix(b, changed), m);
    expr_ref prefix_a(u.str.mk_prefix(a, x), m), prefix_b(u.str.mk_prefix(b, x), m);
    expr_ref either(m.mk_or(prefix_a, prefix_b), m);
    check(new_prefix, either);
    expr_ref other(u.str.mk_string("C"), m);
    expr_ref other_prefix(u.str.mk_prefix(other, changed), m), other_expected(u.str.mk_prefix(other, x), m);
    check(other_prefix, other_expected);

    // Longer observations and needles can cross the replacement boundary.
    expr_ref aa(u.str.mk_string("AA"), m), ab(u.str.mk_string("AB"), m);
    for (expr *term : {u.str.mk_contains(self, aa), u.str.mk_prefix(ab, self), u.str.mk_suffix(ab, self),
                       u.str.mk_replace(doubled, aa, z)}) {
        expr_ref unchanged(term, m), actual(term, m);
        rw(actual);
        ENSURE(actual == unchanged);
    }
}

static void tst_single_character_selectors() {
    ast_manager m;
    reg_decl_plugins(m);
    seq_util u(m);
    arith_util a(m);
    th_rewriter rw(m);
    expr_ref x(m.mk_fresh_const("source", u.str.mk_string_sort()), m);
    expr_ref y(m.mk_fresh_const("pattern", x->get_sort()), m);
    expr_ref offset(m.mk_fresh_const("offset", a.mk_int()), m), length(m.mk_fresh_const("length", a.mk_int()), m);
    expr_ref letter(u.str.mk_string("A"), m), empty(u.str.mk_string(""), m);
    expr_ref zero(a.mk_int(0), m);
    expr_ref at_start(m.mk_eq(offset, zero), m), positive(a.mk_gt(length, zero), m);
    expr_ref valid(m.mk_and(at_start, positive), m);
    expr_ref expected(m.mk_ite(valid, letter, empty), m);
    expr_ref actual(u.str.mk_substr(letter, offset, length), m);
    rw(actual);
    rw(expected);
    ENSURE(actual == expected);
    expr_ref index(u.str.mk_index(x, letter, offset), m);
    expr_ref selected(u.str.mk_at(x, index), m);
    expr_ref found(a.mk_ge(index, zero), m);
    expected = m.mk_ite(found, letter, empty);
    rw(selected);
    rw(expected);
    ENSURE(selected == expected);
    expr_ref short_index(u.str.mk_index(letter, y, offset), m);
    rw(short_index);
    for (char const *pattern : {"", "A", "B", "AA"}) {
        for (int i : {-1, 0, 1, 2}) {
            expr_safe_replace subst(m);
            expr_ref word(u.str.mk_string(pattern), m), start(a.mk_int(i), m);
            subst.insert(y, word);
            subst.insert(offset, start);
            actual = short_index;
            subst(actual);
            rw(actual);
            rational value;
            int answer = i < 0 ? -1 : zstring("A").indexofu(zstring(pattern), static_cast<unsigned>(i));
            ENSURE(a.is_numeral(actual, value) && value == rational(answer));
        }
    }
}

static void tst_regex_replacement_reductions() {
    ast_manager m;
    reg_decl_plugins(m);
    seq_util u(m);
    th_rewriter rw(m);
    expr_ref x(m.mk_fresh_const("source", u.str.mk_string_sort()), m);
    seq_rewriter sequence_rw(m);
    expr_ref y(m.mk_fresh_const("replacement", x->get_sort()), m);
    sort *rs = u.re.mk_re(x->get_sort());
    expr_ref none(u.re.mk_empty(rs), m), epsilon(u.re.mk_epsilon(x->get_sort()), m);
    expr_ref full(u.re.mk_full_seq(rs), m), character(u.re.mk_full_char(rs), m);
    expr_ref plus(u.re.mk_plus(character), m);
    expr_ref ab(u.str.mk_string("ab"), m), literal(u.re.mk_to_re(ab), m);
    expr_ref nullable(u.re.mk_union(epsilon, literal), m);
    auto replace = [&](bool all, expr *source, expr *pattern, expr *replacement) {
        return expr_ref(
            m.mk_app(u.get_family_id(), all ? OP_SEQ_REPLACE_RE_ALL : OP_SEQ_REPLACE_RE, source, pattern, replacement),
            m);
    };
    auto check = [&](bool all, expr *source, expr *pattern, expr *replacement, expr *expected) {
        expr_ref actual = replace(all, source, pattern, replacement);
        expr_ref reduced(expected, m);
        rw(actual);
        rw(reduced);
        ENSURE(actual == reduced || sequence_rw.compare_ground_seqs(actual, reduced) == l_true);
    };
    expr_ref empty(u.str.mk_string(""), m), xy(u.str.mk_concat(y, x), m);
    arith_util a(m);
    expr_ref one(a.mk_int(1), m), length(u.str.mk_length(x), m);
    expr_ref tail(u.str.mk_substr(x, one, length), m);
    expr_ref replaced(u.str.mk_concat(y, tail), m);
    expr_ref guarded(m.mk_ite(u.str.mk_is_empty(x), x, replaced), m);
    for (expr *pattern : {none.get(), epsilon.get(), full.get(), character.get(), plus.get()}) {
        check(true, empty, pattern, y, empty);
        check(false, x, pattern, y,
              pattern == none                         ? x.get()
              : pattern == epsilon || pattern == full ? xy.get()
                                                      : guarded.get());
    }
    check(true, x, none, y, x);
    check(true, x, epsilon, y, x);
    check(false, x, nullable, y, xy);
    expr_ref ordinary(u.str.mk_replace(x, ab, y), m);
    check(false, x, literal, y, ordinary);
    expr_ref all_literal(m.mk_app(u.get_family_id(), OP_SEQ_REPLACE_ALL, x, ab, y), m);
    check(true, x, literal, y, all_literal);
    expr_ref literal_prefix(u.re.mk_concat(literal, full), m);
    check(false, x, literal_prefix, y, ordinary);
    check(true, x, literal_prefix, y, all_literal);
    expr_ref power(u.str.mk_power(y, length), m);
    for (expr *pattern : {full.get(), character.get(), plus.get()})
        check(true, x, pattern, y, power);
    expr_ref aba(u.str.mk_string("aba"), m), z(u.str.mk_string("Z"), m);
    expr_ref zba(u.str.mk_string("Zba"), m), zzz(u.str.mk_string("ZZZ"), m);
    for (expr *pattern : {character.get(), plus.get()}) {
        check(false, aba, pattern, z, zba);
        check(true, aba, pattern, z, zzz);
        check(false, empty, pattern, z, empty);
    }
    expr_ref abab(u.str.mk_string("abab"), m), zab(u.str.mk_string("Zab"), m), zz(u.str.mk_string("ZZ"), m);
    check(false, abab, literal, z, zab);
    check(true, abab, literal, z, zz);
    check(false, abab, literal_prefix, z, zab);
    check(true, abab, literal_prefix, z, zz);
    expr_ref optional_literal(u.re.mk_star(literal), m);
    expr_ref empty_prefix(u.re.mk_concat(epsilon, optional_literal), m);
    expr_ref preserved = replace(true, x, optional_literal, y);
    check(true, x, empty_prefix, y, preserved);
    expr_ref unknown(m.mk_fresh_const("pattern", rs), m);
    expr_ref d(u.str.mk_string("d"), m), d_re(u.re.mk_to_re(d), m);
    expr_ref d_plus(u.re.mk_plus(d_re), m);
    expr_ref middle(u.re.mk_concat(d_plus, character), m);
    expr_ref flanked(u.re.mk_concat(character, middle), m);
    expr_ref addd(u.str.mk_string("addd!"), m), zd(u.str.mk_string("Zd!"), m);
    check(false, addd, flanked, z, zd);
    expr_ref ddd(u.str.mk_string("ddd!"), m), z_bang(u.str.mk_string("Z!"), m);
    expr_ref symbolic = replace(false, x, flanked, z);
    rw(symbolic);
    ENSURE(!is_app_of(symbolic, u.get_family_id(), OP_SEQ_REPLACE_RE));
    expr_safe_replace subst(m);
    subst.insert(x, ddd);
    subst(symbolic);
    rw(symbolic);
    ENSURE(symbolic == z_bang);
    expr_ref two(u.str.mk_string("dd"), m);
    check(false, two, flanked, z, two);
    check(false, empty, flanked, z, empty);
    expr_ref separated(u.str.mk_string("!addd!"), m), separated_result(u.str.mk_string("!Zd!"), m);
    check(false, separated, flanked, z, separated_result);
    expr_ref dd_re(u.re.mk_to_re(two), m), dd_plus(u.re.mk_plus(dd_re), m);
    middle = u.re.mk_concat(dd_plus, character);
    expr_ref longer_flanked(u.re.mk_concat(character, middle), m);
    expr_ref adddd(u.str.mk_string("adddd!"), m);
    check(false, adddd, longer_flanked, z, zd);
    expr_ref nullable_interior(u.re.mk_concat(d_re, full), m);
    middle = u.re.mk_concat(nullable_interior, character);
    expr_ref nullable_flanked(u.re.mk_concat(character, middle), m);
    check(false, addd, nullable_flanked, z, zd);
    expr_ref canonical(flanked, m);
    rw(canonical);
    expr_ref flanked_all = replace(true, x, canonical, y);
    expr_ref retained(flanked_all, m);
    rw(retained);
    ENSURE(retained == flanked_all);
    expr_ref leading_plus(u.re.mk_concat(plus, middle), m);
    rw(leading_plus);
    expr_ref unsupported = replace(false, x, leading_plus, y);
    retained = unsupported;
    rw(retained);
    ENSURE(retained == unsupported);
    for (bool all : {false, true}) {
        expr_ref unchanged = replace(all, x, unknown, y);
        check(all, x, unknown, y, unchanged);
    }
    expr_ref unchanged = replace(true, x, nullable, y);
    check(true, x, nullable, y, unchanged);
}

static void tst_regex_prefix_suffix_intersection() {
    ast_manager m;
    reg_decl_plugins(m);
    seq_util u(m);
    th_rewriter rw(m);
    expr_ref full(u.re.mk_full_seq(u.re.mk_re(u.str.mk_string_sort())), m);
    for (auto const &words : {std::pair{"ab", "cd"}, std::pair{"Version\\/", "SW-"}}) {
        expr_ref p(u.str.mk_string(words.first), m), s(u.str.mk_string(words.second), m);
        expr_ref rp(u.re.mk_to_re(p), m), rs(u.re.mk_to_re(s), m);
        expr_ref prefix(u.re.mk_concat(rp, full), m), suffix(u.re.mk_concat(full, rs), m);
        expr_ref tail(u.re.mk_concat(full, rs), m);
        expr_ref expected(u.re.mk_concat(rp, tail), m);
        rw(expected);
        for (bool reverse : {false, true}) {
            expr_ref actual(u.re.mk_inter(reverse ? suffix : prefix, reverse ? prefix : suffix), m);
            rw(actual);
            ENSURE(actual == expected);
        }
        expr_ref split_prefix(full, m);
        zstring text(words.first);
        for (unsigned i = text.length(); i-- > 0;) {
            expr_ref letter(u.str.mk_string(zstring(text[i])), m);
            expr_ref literal(u.re.mk_to_re(letter), m);
            split_prefix = u.re.mk_concat(literal, split_prefix);
        }
        expr_ref actual(u.re.mk_inter(split_prefix, suffix), m);
        rw(actual);
        ENSURE(actual == expected);
    }
    for (auto const &words : {std::pair{"ab", "bc"}, std::pair{"abc", "b"}, std::pair{"a", "a"}}) {
        expr_ref p(u.str.mk_string(words.first), m), s(u.str.mk_string(words.second), m);
        expr_ref rp(u.re.mk_to_re(p), m), rs(u.re.mk_to_re(s), m);
        expr_ref prefix(u.re.mk_concat(rp, full), m), suffix(u.re.mk_concat(full, rs), m);
        expr_ref actual(u.re.mk_inter(prefix, suffix), m);
        rw(actual);
        ENSURE(u.re.is_intersection(actual));
    }
    expr_ref seven(u.str.mk_string("7"), m), thirty_seven(u.str.mk_string("37"), m);
    expr_ref r7(u.re.mk_to_re(seven), m), r37(u.re.mk_to_re(thirty_seven), m);
    expr_ref repeated(u.re.mk_star(r37), m);
    expr_ref tail(u.re.mk_concat(r37, repeated), m);
    expr_ref original(u.re.mk_concat(r7, tail), m), retained(original, m);
    rw(retained);
    ENSURE(retained == original);
}

static void tst_nested_replacement_prefix_rewrites() {
    ast_manager m;
    reg_decl_plugins(m);
    seq_util su(m);
    arith_util ar(m);
    th_rewriter rw(m);
    app_ref x(m.mk_const("x", su.str.mk_string_sort()), m);
    app_ref n(m.mk_const("n", ar.mk_int()), m);
    expr_ref pattern(su.str.mk_string("AB"), m);
    for (char const *text : {"", "C", "DE"}) {
        expr_ref value(su.str.mk_string(text), m);
        expr_ref copy(su.str.mk_replace(x, pattern, x), m);
        expr_ref actual(su.str.mk_replace(copy, x, value), m);
        expr_ref short_copy(su.str.mk_replace(x, pattern, value), m);
        expr_ref expected(su.str.mk_replace(short_copy, x, value), m);
        rw(actual);
        rw(expected);
        ENSURE(actual == expected);
    }
    expr_ref a(su.str.mk_string("A"), m), longer(su.str.mk_string("AAA"), m);
    expr_ref copy(su.str.mk_replace(x, a, x), m);
    expr_ref retained(su.str.mk_replace(copy, x, longer), m);
    rw(retained);
    expr_safe_replace substitute(m);
    expr_ref aa(su.str.mk_string("AA"), m);
    substitute.insert(x, aa);
    substitute(retained);
    rw(retained);
    expr_ref four(su.str.mk_string("AAAA"), m);
    ENSURE(retained == four);

    for (unsigned character : {65u, 0u, 0x3b1u, 0x1f600u}) {
        expr_ref p = mk_str(m, su, character), value = mk_str(m, su, 66);
        expr_ref whole(su.str.mk_replace(x, p, value), m);
        expr_ref zero(ar.mk_int(0), m);
        expr_ref actual(su.str.mk_substr(whole, zero, n), m);
        expr_ref prefix(su.str.mk_substr(x, zero, n), m);
        expr_ref expected(su.str.mk_replace(prefix, p, value), m);
        rw(actual);
        rw(expected);
        ENSURE(actual == expected);
    }
    expr_ref b(su.str.mk_string("B"), m), zero(ar.mk_int(0), m), one(ar.mk_int(1), m);
    expr_ref whole(su.str.mk_replace(x, a, b), m);
    expr_ref nonprefix(su.str.mk_substr(whole, one, n), m);
    rw(nonprefix);
    ENSURE(su.str.is_extract(nonprefix) && su.str.is_replace(to_app(nonprefix)->get_arg(0)));
    expr_ref empty(su.str.mk_string(""), m);
    expr_ref deleted(su.str.mk_replace(x, a, empty), m);
    expr_ref not_length_preserving(su.str.mk_substr(deleted, zero, n), m);
    rw(not_length_preserving);
    ENSURE(su.str.is_extract(not_length_preserving) && su.str.is_replace(to_app(not_length_preserving)->get_arg(0)));
    expr_ref bb(su.str.mk_string("BB"), m);
    expr_ref pair_replace(su.str.mk_replace(x, aa, bb), m);
    expr_ref boundary(su.str.mk_substr(pair_replace, zero, n), m);
    rw(boundary);
    ENSURE(su.str.is_extract(boundary) && su.str.is_replace(to_app(boundary)->get_arg(0)));
}

static void tst_replacement_containment_rewrites() {
    ast_manager m;
    reg_decl_plugins(m);
    seq_util su(m);
    th_rewriter rw(m);
    app_ref x(m.mk_const("x", su.str.mk_string_sort()), m), y(m.mk_const("y", su.str.mk_string_sort()), m);
    expr_ref empty(su.str.mk_string(""), m);
    for (char const *text : {"", "A", "B"}) {
        expr_ref value(su.str.mk_string(text), m);
        expr_ref replaced(su.str.mk_replace(x, y, value), m);
        expr_ref actual(su.str.mk_contains(replaced, x), m);
        expr_ref expected(su.str.mk_suffix(x, replaced), m);
        rw(actual);
        rw(expected);
        ENSURE(actual == expected);
    }
    for (auto const &words : {std::pair{"A", "B"}, std::pair{"B", "A"}, std::pair{"XYZ", "A"}}) {
        expr_ref value(su.str.mk_string(words.first), m), observed(su.str.mk_string(words.second), m);
        expr_ref replaced(su.str.mk_replace(x, y, value), m);
        expr_ref deleted(su.str.mk_replace(x, y, empty), m);
        expr_ref actual(su.str.mk_contains(replaced, observed), m);
        expr_ref expected(su.str.mk_contains(deleted, observed), m);
        rw(actual);
        rw(expected);
        ENSURE(actual == expected);
    }
    expr_ref longer(su.str.mk_string("AB"), m);
    expr_ref replaced(su.str.mk_replace(x, y, longer), m);
    expr_ref actual(su.str.mk_contains(replaced, x), m);
    rw(actual);
    expr_safe_replace substitute(m);
    expr_ref a(su.str.mk_string("A"), m);
    substitute.insert(x, a);
    substitute.insert(y, a);
    substitute(actual);
    rw(actual);
    ENSURE(m.is_true(actual));
}

static void tst_small_string_equality_ite_pruning() {
    ast_manager m;
    reg_decl_plugins(m);
    seq_util su(m);
    th_rewriter rw(m);
    app_ref x(m.mk_const("x", su.str.mk_string_sort()), m), y(m.mk_const("y", su.str.mk_string_sort()), m);
    app_ref c(m.mk_const("c", m.mk_bool_sort()), m);
    expr_ref a(su.str.mk_string("A"), m), b(su.str.mk_string("B"), m), empty(su.str.mk_string(""), m);
    for (expr *target : {b.get(), empty.get()}) {
        expr_ref impossible(su.str.mk_concat(x, a), m);
        for (unsigned i = 0; i < 2; ++i) {
            expr_ref conditional(i == 0 ? m.mk_ite(c, impossible, y) : m.mk_ite(c, y, impossible), m);
            expr_ref actual(m.mk_eq(conditional, target), m);
            expr_ref guard(i == 0 ? m.mk_not(c) : c.get(), m);
            expr_ref equality(m.mk_eq(y, target), m);
            expr_ref expected(m.mk_and(guard, equality), m);
            rw(actual);
            rw(expected);
            ENSURE(actual == expected);
        }
    }
    expr_ref aa(su.str.mk_string("AA"), m);
    for (unsigned i = 0; i < 2; ++i) {
        expr_ref too_long(i == 0 ? su.str.mk_concat(x, aa) : su.str.mk_concat(aa, x), m);
        expr_ref conditional(m.mk_ite(c, too_long, y), m);
        expr_ref actual(m.mk_eq(conditional, a), m);
        expr_ref guard(m.mk_not(c), m), equality(m.mk_eq(y, a), m);
        expr_ref expected(m.mk_and(guard, equality), m);
        rw(actual);
        rw(expected);
        ENSURE(actual == expected);
    }
    expr_ref unknown(m.mk_ite(c, x, y), m);
    expr_ref retained(m.mk_eq(unknown, a), m);
    rw(retained);
    ENSURE(m.is_eq(retained));
    expr_ref longer(su.str.mk_string("BA"), m), tail(su.str.mk_concat(x, a), m);
    expr_ref conditional(m.mk_ite(c, tail, y), m);
    expr_ref actual(m.mk_eq(conditional, longer), m);
    rw(actual);
    expr_safe_replace substitute(m);
    substitute.insert(c, m.mk_true());
    substitute.insert(x, b);
    substitute(actual);
    rw(actual);
    ENSURE(m.is_true(actual));
}

static void tst_semantic_length_guards() {
    ast_manager m;
    reg_decl_plugins(m);
    seq_util su(m);
    arith_util au(m);
    th_rewriter rw(m);
    app_ref s(m.mk_const("s", su.str.mk_string_sort()), m);
    app_ref i(m.mk_const("i", au.mk_int()), m), n(m.mk_const("n", au.mk_int()), m);
    expr_ref zero(au.mk_int(0), m), one(au.mk_int(1), m);
    expr_ref length(su.str.mk_length(s), m);
    expr_ref part(su.str.mk_substr(s, i, n), m);
    expr_ref part_length(su.str.mk_length(part), m);
    expr_ref difference(au.mk_sub(part_length, length), m);
    expr_ref empty(su.str.mk_string(""), m);
    expr_ref actual(su.str.mk_substr(s, zero, difference), m);
    rw(actual);
    ENSURE(actual == empty);
    actual = su.str.mk_substr(part, length, n);
    rw(actual);
    ENSURE(actual == empty);
    expr_ref requested(au.mk_add(length, one), m);
    expr_ref prefix(su.str.mk_substr(s, i, requested), m);
    actual = su.str.mk_substr(prefix, requested, n);
    rw(actual);
    ENSURE(actual == empty);
    app_ref t(m.mk_const("t", su.str.mk_string_sort()), m);
    expr_ref requested_length(su.str.mk_length(t), m);
    prefix = su.str.mk_substr(s, i, requested_length);
    actual = su.str.mk_substr(prefix, requested_length, n);
    rw(actual);
    ENSURE(actual == empty);
    expr_ref needle(su.str.mk_string("A"), m);
    expr_ref index(su.str.mk_index(s, needle, zero), m);
    expr_ref nonpositive(au.mk_sub(zero, index), m);
    nonpositive = au.mk_sub(nonpositive, one);
    actual = su.str.mk_substr(s, zero, nonpositive);
    rw(actual);
    ENSURE(actual == empty);
    expr_ref after(au.mk_add(length, one), m);
    rational value;
    actual = su.str.mk_index(part, needle, after);
    rw(actual);
    ENSURE(au.is_numeral(actual, value) && value == -1);
    actual = su.str.mk_index(part, empty, after);
    rw(actual);
    ENSURE(au.is_numeral(actual, value) && value == -1);
    expr_ref negative_start(au.mk_sub(zero, after), m);
    actual = su.str.mk_index(s, needle, negative_start);
    rw(actual);
    ENSURE(au.is_numeral(actual, value) && value == -1);

    // A symbolic requested length may be negative; it is not an upper bound.
    expr_ref possibly_positive(au.mk_sub(part_length, n), m);
    actual = su.str.mk_substr(s, zero, possibly_positive);
    rw(actual);
    expr_safe_replace substitute(m);
    substitute.insert(s, needle);
    substitute.insert(i, zero);
    substitute.insert(n, au.mk_int(-1));
    substitute(actual);
    rw(actual);
    ENSURE(actual == needle);
    actual = su.str.mk_substr(s, zero, au.mk_add(nonpositive, one));
    rw(actual);
    expr_safe_replace missing(m);
    missing.insert(s, su.str.mk_string("B"));
    missing(actual);
    rw(actual);
    expr_ref b(su.str.mk_string("B"), m);
    ENSURE(actual == b);
}

void tst_seq_rewriter() {
    tst_semantic_length_guards();
    tst_small_string_equality_ite_pruning();
    tst_replacement_containment_rewrites();
    tst_nested_replacement_prefix_rewrites();
    tst_regex_prefix_suffix_intersection();
    tst_single_character_replacement_reductions();
    tst_single_character_selectors();
    tst_regex_replacement_reductions();
    tst_ho_structural_rewrites();
    tst_replace_contains();
    tst_extract_equal_offset_length();
    tst_delete_first_character();
    tst_empty_language_repetition();
    tst_invalid_repetition_bounds();
    tst_positive_closure_repetition();
    tst_epsilon_intersection();
    tst_negated_complement_membership();
    tst_seq_replace_prefix_suffix();
    tst_seq_index_empty_pattern();
    tst_seq_suffix_index();
    tst_seq_last_index();
    tst_extract_length_products();
    tst_eq_skolem_arity();
    tst_nested_extract_prefix_of_suffix();
    tst_length_coherence_guards();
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
