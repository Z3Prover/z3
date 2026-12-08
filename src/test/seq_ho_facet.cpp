/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    seq_ho_facet.cpp

Abstract:

    Unit tests for seq::ho_facet.

--*/
#include "ast/ast.h"
#include "ast/arith_decl_plugin.h"
#include "ast/array_decl_plugin.h"
#include "ast/reg_decl_plugins.h"
#include "ast/rewriter/seq_rewriter.h"
#include "ast/rewriter/th_rewriter.h"
#include "ast/seq/seq_ho_facet.h"
#include <iostream>

static void tst_unfolded_obligations(bool proofs) {
    ast_manager m(ast_config{proofs ? PGM_ENABLED : PGM_DISABLED});
    reg_decl_plugins(m);
    trail_stack trail;
    seq_util seq(m);
    arith_util arith(m);
    array_util arrays(m);
    seq_rewriter rewriter(m);
    sort* integers = arith.mk_int();
    sort* booleans = m.mk_bool_sort();
    sort_ref function_sort(arrays.mk_array_sort(integers, booleans), m);
    sort_ref sequence_sort(seq.str.mk_seq(integers), m);
    expr_ref function(m.mk_fresh_const("f", function_sort), m);
    expr_ref sequence(m.mk_fresh_const("s", sequence_sort), m);
    expr_ref mapped(seq.str.mk_map(function, sequence), m);
    sort* indexed_domains[] = {integers, integers};
    sort_ref indexed_function_sort(arrays.mk_array_sort(2, indexed_domains, booleans), m);
    expr_ref indexed_function(m.mk_fresh_const("fi", indexed_function_sort), m);
    expr_ref zero(arith.mk_int(0), m);
    expr_ref indexed_map(seq.str.mk_mapi(indexed_function, zero, sequence), m);
    expr_ref unit(seq.str.mk_unit(zero), m);
    expr_ref_vector equalities(m);
    bool elaborate = false;
    seq::ho_facet facet(
        trail, m, seq, rewriter,
        [&](expr* lhs, expr* rhs, expr* premise, proof* pr) {
            expr_ref equality(m.mk_eq(lhs, rhs), m);
            if (premise)
                equality = m.mk_implies(premise, equality);
            if (proofs) {
                ENSURE(pr && m.get_fact(pr) == equality);
                ENSURE(seq.is_proof(pr));
                ENSURE(pr->get_decl()->get_parameter(0).get_symbol() ==
                       symbol(premise ? "seq-ho-elaborate" : "seq-ho-map-length"));
            }
            if (equalities.contains(equality))
                return false;
            equalities.push_back(equality);
            return true;
        },
        [&](expr* input, expr*& output) {
            output = elaborate && input == sequence ? unit.get() : nullptr;
            return output != nullptr;
        });
    facet.add_term(mapped);
    facet.add_term(indexed_map);
    ENSURE(facet.propagate_lengths());
    ENSURE(!facet.is_satisfied());
    trail.push_scope();
    elaborate = true;
    ENSURE(!facet.propagate_lengths());
    ENSURE(!facet.is_satisfied());
    ENSURE(facet.propagate());
    ENSURE(facet.is_satisfied());
    {
        trail_stack clone_trail;
        scoped_ptr<stx::facet_i> clone(facet.clone(clone_trail));
        ENSURE(clone->is_satisfied());
    }
    trail.pop_scope(1);
    elaborate = false;
    ENSURE(!facet.is_satisfied());
    ENSURE(!facet.propagate());
    elaborate = true;
    ENSURE(facet.propagate());
    ENSURE(facet.is_satisfied());
    ENSURE(!facet.propagate());

    expr_ref empty_map(seq.str.mk_map(function, seq.str.mk_empty(sequence_sort)), m);
    seq::ho_facet structural_facet(
        trail, m, seq, rewriter,
        [&](expr* lhs, expr* rhs, expr* premise, proof* pr) {
            ENSURE(!premise);
            if (proofs) {
                expr_ref equality(m.mk_eq(lhs, rhs), m);
                ENSURE(pr && m.get_fact(pr) == equality);
                ENSURE(seq.is_proof(pr));
                ENSURE(pr->get_decl()->get_parameter(0).get_symbol() ==
                       symbol(lhs == empty_map ? "seq-ho-rewrite" : "seq-ho-map-length"));
            }
            return true;
        },
        [](expr*, expr*&){ return false; });
    structural_facet.add_term(empty_map);
    ENSURE(structural_facet.propagate());
    ENSURE(structural_facet.is_satisfied());
}

// len(fold(f, b, s)) = len(b) + c * len(s) when each step adds c elements.
static void tst_fold_length_laws(bool proofs) {
    ast_manager m(ast_config{proofs ? PGM_ENABLED : PGM_DISABLED});
    reg_decl_plugins(m);
    seq_util seq(m);
    arith_util arith(m);
    seq_rewriter rewriter(m);
    th_rewriter rw(m);
    sort* integers = arith.mk_int();
    sort_ref sequence_sort(seq.str.mk_seq(integers), m);
    expr_ref s(m.mk_const("s", sequence_sort), m);
    expr_ref b(m.mk_const("b", sequence_sort), m);
    expr_ref offset(m.mk_const("offset", integers), m);
    expr_ref x(m.mk_var(0, integers), m);
    expr_ref acc(m.mk_var(1, sequence_sort), m);
    expr_ref index(m.mk_var(2, integers), m);
    expr_ref zero(arith.mk_int(0), m);
    expr_ref head(seq.str.mk_nth_i(acc, zero), m);
    expr_ref sum(arith.mk_add(head, x), m);
    expr_ref sum_unit(seq.str.mk_unit(sum), m);
    expr_ref prepend(seq.str.mk_concat(sum_unit, acc), m);
    expr_ref index_unit(seq.str.mk_unit(index), m);
    expr_ref element_unit(seq.str.mk_unit(x), m);
    expr_ref append(seq.str.mk_concat(acc, element_unit), m);
    expr_ref surround(seq.str.mk_concat(index_unit, append), m);
    expr_ref positive(arith.mk_gt(x, zero), m);
    expr_ref conditional(m.mk_ite(positive, prepend, acc), m);
    sort* sorts[] = {integers, sequence_sort, integers};
    symbol names[] = {symbol("i"), symbol("acc"), symbol("x")};
    auto check = [&](expr* body, bool indexed, int growth) {
        unsigned skip = indexed ? 0 : 1;
        expr_ref function(m.mk_lambda(indexed ? 3 : 2, sorts + skip, names + skip, body), m);
        expr_ref fold(indexed ? seq.str.mk_foldli(function, offset, b, s) : seq.str.mk_foldl(function, b, s), m);
        trail_stack trail;
        expr_ref_vector lhs(m), rhs(m);
        seq::ho_facet facet(
            trail, m, seq, rewriter,
            [&](expr* l, expr* r, expr* premise, proof* pr) {
                ENSURE(!premise);
                if (proofs) {
                    expr_ref fact(m.mk_eq(l, r), m);
                    ENSURE(pr && m.get_fact(pr) == fact);
                    ENSURE(seq.is_proof(pr) && pr->get_decl()->get_parameter(0).get_symbol() == symbol("seq-ho-fold-length"));
                }
                lhs.push_back(l);
                rhs.push_back(r);
                return true;
            },
            [](expr*, expr*&) { return false; });
        facet.add_term(fold);
        ENSURE(facet.propagate_lengths() == (growth >= 0));
        ENSURE(lhs.size() == (growth >= 0 ? 1u : 0u));
        if (growth < 0)
            return;
        expr_ref len_fold(seq.str.mk_length(fold), m);
        ENSURE(lhs.get(0) == len_fold);
        expr_ref len_b(seq.str.mk_length(b), m);
        expr_ref len_s(seq.str.mk_length(s), m);
        expr_ref c(arith.mk_int(growth), m);
        expr_ref steps(arith.mk_mul(c, len_s), m);
        expr_ref expected(arith.mk_add(len_b, steps), m);
        expr_ref difference(arith.mk_sub(rhs.get(0), expected), m);
        rw(difference);
        ENSURE(arith.is_zero(difference));
    };
    check(prepend, false, 1);
    check(surround, true, 2);
    // Step lengths that depend on the arguments admit no affine law.
    check(conditional, false, -1);
}

void tst_seq_ho_facet() {
    for (bool proofs : {false, true}) {
        tst_unfolded_obligations(proofs);
        tst_fold_length_laws(proofs);
    }
    ast_manager m;
    reg_decl_plugins(m);
    trail_stack trail;
    seq_util seq(m);
    seq_rewriter rewriter(m);
    seq::ho_facet facet(
        trail,
        m,
        seq,
        rewriter,
        [](expr*, expr*, expr*, proof*) { return false; },
        [](expr*, expr*&) { return false; });
    app* term = m.mk_true();

    trail.push_scope();
    facet.add_term(term);
    ENSURE(facet.terms().size() == 1);

    trail_stack clone_trail;
    scoped_ptr<stx::facet_i> clone(facet.clone(clone_trail));
    ENSURE(static_cast<seq::ho_facet*>(clone.get())->terms().size() == 1);

    trail.pop_scope(1);
    ENSURE(facet.terms().empty());
    facet.add_term(term);
    ENSURE(facet.terms().size() == 1);

    std::cout << "seq_ho_facet: all tests passed\n";
}
