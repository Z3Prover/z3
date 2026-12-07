/*++
Copyright (c) 2026 Microsoft Corporation

Regression tests for bounded sequence axiom expansion (issue #11271).
--*/

#include "ast/arith_decl_plugin.h"
#include "ast/array_decl_plugin.h"
#include "ast/ast_util.h"
#include "ast/for_each_expr.h"
#include "ast/reg_decl_plugins.h"
#include "ast/rewriter/expr_safe_replace.h"
#include "ast/rewriter/th_rewriter.h"
#include "ast/seq/seq_axioms.h"
#include "smt/smt_solver.h"
#include "solver/solver.h"

static void tst_ubv_preparation_cancellation() {
    ast_manager m;
    reg_decl_plugins(m);
    th_rewriter rw(m);
    bv_util bv(m);
    seq::axioms ax(rw);
    expr_ref b(m.mk_fresh_const("b", bv.mk_sort(64)), m);
    unsigned published = 0;
    std::function<void(expr_ref_vector const&)> add_clause = [&](expr_ref_vector const&) { ++published; };
    ax.set_add_clause(add_clause);
    bool canceled = false;
    {
        scoped_rlimit limit(m.limit(), 1);
        try {
            ax.ubv2s_axiom(b, 19);
        }
        catch (z3_exception const& ex) {
            ENSURE(std::string(ex.what()) == "max. resource limit exceeded");
            canceled = true;
        }
    }
    ENSURE(canceled && published == 0);
    ax.ubv2s_axiom(b, 19);
    ENSURE(published == 1);
}

static void tst_wide_conversion_axioms() {
    for (unsigned width : {32u, 64u}) {
        rational modulus = rational::power_of_two(width);
        rational midpoint = rational::power_of_two(width - 1);
        for (bool signed_conversion : {false, true}) {
            for (rational const& value : {rational(0), rational(1), rational(9), rational(10),
                                         rational(99), rational(100), midpoint - rational(1),
                                         midpoint, midpoint + rational(1), modulus - rational(2),
                                         modulus - rational(1)}) {
                ast_manager m;
                reg_decl_plugins(m);
                scoped_rlimit limit(m.limit(), 1000000);
                th_rewriter rw(m);
                seq_util seq(m);
                bv_util bv(m);
                seq::axioms ax(rw);
                expr_ref b(m.mk_fresh_const("b", bv.mk_sort(width)), m);
                expr_ref converted(signed_conversion ? seq.str.mk_sbv2s(b) : seq.str.mk_ubv2s(b), m);
                rw(converted);
                expr_ref_vector inputs(m), terms(m), clauses(m);
                for (expr* e : subterms::ground(converted)) {
                    expr* input = nullptr;
                    if (seq.str.is_ubv2s(e, input)) {
                        inputs.push_back(input);
                        terms.push_back(e);
                    }
                }
                ENSURE(!inputs.empty());
                expr_ref numeral(bv.mk_numeral(value, width), m);
                expr_safe_replace instantiate(m);
                instantiate.insert(b, numeral);
                for (expr* term : terms) {
                    expr_ref output(m.mk_fresh_const("digits", seq.str.mk_string_sort()), m);
                    instantiate.insert(term, output);
                }
                std::function<void(expr_ref_vector const&)> add_clause = [&](expr_ref_vector const& lits) {
                    expr_ref clause(mk_or(lits), m);
                    instantiate(clause);
                    rw(clause);
                    clauses.push_back(clause);
                };
                ax.set_add_clause(add_clause);
                ax.ubv2ch_axiom(b->get_sort());
                for (expr* input : inputs) {
                    expr_ref point(input, m);
                    instantiate(point);
                    rw(point);
                    rational magnitude;
                    ENSURE(bv.is_numeral(point, magnitude));
                    unsigned digits = static_cast<unsigned>(magnitude.to_string().size());
                    ax.ubv2s_axiom(input, digits - 1);
                    ax.ubv2s_len_axiom(input, digits);
                    ax.ubv2s_len_axiom(input);
                }
                instantiate(converted);
                rw(converted);
                rational decimal = signed_conversion && value >= midpoint ? value - modulus : value;
                expr_ref expected(seq.str.mk_string(decimal.to_string().c_str()), m);
                params_ref p;
                p.set_sym("string_solver", symbol("seq"));
                solver_ref checker = mk_smt_solver(m, p, symbol("ALL"));
                for (expr* clause : clauses) checker->assert_expr(clause);
                ENSURE(checker->check_sat(0, nullptr) == l_true);
                model_ref model;
                checker->get_model(model);
                ENSURE(model->are_equal(converted, expected));
                checker->push();
                checker->assert_expr(m.mk_not(m.mk_eq(converted, expected)));
                ENSURE(checker->check_sat(0, nullptr) == l_false);
                checker->pop(1);
                ENSURE(checker->check_sat(0, nullptr) == l_true);
            }
        }
    }
}

static void tst_reentrant_axiom_clauses() {
    ast_manager m;
    reg_decl_plugins(m);
    th_rewriter rw(m);
    seq_util seq(m);
    arith_util a(m);
    seq::axioms ax(rw);
    expr_ref s(m.mk_const("s", seq.str.mk_string_sort()), m);
    expr_ref code(seq.str.mk_to_code(s), m);
    expr_ref n(m.mk_const("n", a.mk_int()), m);
    expr_ref converted(seq.str.mk_from_code(n), m);
    unsigned outer_clauses = 0, nested_clauses = 0;
    bool nested = false;
    std::function<void(expr_ref_vector const&)> add_clause = [&](expr_ref_vector const& clause) {
        if (nested) {
            ++nested_clauses;
            return;
        }
        ++outer_clauses;
        expr_ref_vector saved(clause);
        nested = true;
        ax.str_from_code_axiom(converted);
        nested = false;
        ENSURE(clause.size() == saved.size());
        for (unsigned i = 0; i < saved.size(); ++i)
            ENSURE(clause.get(i) == saved.get(i));
    };
    ax.set_add_clause(add_clause);
    ax.str_to_code_axiom(code);
    ENSURE(outer_clauses > 0 && nested_clauses > 0);
}

static void tst_incremental_bv_replay() {
    {
        ast_manager m;
        reg_decl_plugins(m);
        seq_util seq(m);
        bv_util bv(m);
        params_ref p;
        p.set_sym("string_solver", symbol("nseq"));
        solver_ref s = mk_smt_solver(m, p, symbol("ALL"));
        s->push();
        expr_ref x(m.mk_const("x", seq.str.mk_string_sort()), m);
        expr_ref y(m.mk_const("y", seq.str.mk_string_sort()), m);
        s->assert_expr(m.mk_eq(x, seq.str.mk_empty(x->get_sort())));
        s->assert_expr(m.mk_eq(y, seq.str.mk_empty(y->get_sort())));
        for (unsigned i = 0; i < 50; ++i) {
            expr_ref b(m.mk_fresh_const("b", bv.mk_sort(256)), m);
            expr_ref value(bv.mk_numeral(rational(i + 1), 256), m);
            s->assert_expr(m.mk_eq(b, value));
        }
        uint64_t before = m.limit().count();
        ENSURE(s->check_sat(0, nullptr) == l_true);
        ENSURE(m.limit().count() - before < 60000);
        s->pop(1);
        s->push();
        s->assert_expr(m.mk_not(m.mk_eq(x, seq.str.mk_empty(x->get_sort()))));
        ENSURE(s->check_sat(0, nullptr) == l_true);
        s->pop(1);
    }
    {
        // Unrelated symbolic BV arithmetic + array assertions must also not be replayed.
        ast_manager m;
        reg_decl_plugins(m);
        seq_util seq(m);
        bv_util bv(m);
        array_util arr(m);
        params_ref p;
        p.set_sym("string_solver", symbol("nseq"));
        solver_ref s = mk_smt_solver(m, p, symbol("ALL"));
        s->push();
        expr_ref x(m.mk_const("x", seq.str.mk_string_sort()), m);
        s->assert_expr(m.mk_eq(x, seq.str.mk_empty(x->get_sort())));
        sort_ref bv256(bv.mk_sort(256), m);
        sort_ref mem_sort(arr.mk_array_sort(bv256, bv256), m);
        expr_ref mem(m.mk_const("mem", mem_sort), m);
        for (unsigned i = 0; i < 15; ++i) {
            expr_ref b(m.mk_fresh_const("b", bv256), m);
            expr_ref c(m.mk_fresh_const("c", bv256), m);
            expr_ref idx(bv.mk_numeral(rational(i), 256), m);
            expr_ref bound(bv.mk_numeral(rational(1000 + i), 256), m);
            expr_ref sum(bv.mk_bv_add(b, c), m);
            expr_ref elem(arr.mk_select(mem, idx), m);
            s->assert_expr(bv.mk_ule(b, bound));
            s->assert_expr(m.mk_eq(sum, elem));
        }
        uint64_t before = m.limit().count();
        ENSURE(s->check_sat(0, nullptr) == l_true);
        ENSURE(m.limit().count() - before < 250000);
        s->pop(1);
    }
}

static void tst_incremental_bv_sequence_bridge() {
    for (bool proofs : {false, true}) {
        ast_manager m(proofs ? PGM_ENABLED : PGM_DISABLED);
        reg_decl_plugins(m);
        seq_util seq(m);
        bv_util bv(m);
        params_ref p;
        p.set_sym("string_solver", symbol("nseq"));
        solver_ref s = mk_smt_solver(m, p, symbol("ALL"));
        expr_ref b(m.mk_const("b", bv.mk_sort(4)), m);
        expr_ref c(m.mk_const("c", bv.mk_sort(4)), m);
        expr_ref x(m.mk_const("x", seq.str.mk_string_sort()), m);
        expr_ref length(seq.str.mk_length(x), m);
        // Assert BV constraints before any connection to x exists (scope 0).
        s->assert_expr(m.mk_eq(c, bv.mk_numeral(rational(2), 4)));
        s->assert_expr(m.mk_eq(b, c));
        s->push();
        // Still disconnected from b/c: x = "a" is satisfiable.
        s->assert_expr(m.mk_eq(x, seq.str.mk_string("a")));
        ENSURE(s->check_sat(0, nullptr) == l_true);
        // Connect x to b in a nested scope: must wake scope-0 facts on b and c.
        s->push();
        s->assert_expr(m.mk_eq(length, bv.mk_ubv2int(b)));
        ENSURE(s->check_sat(0, nullptr) == l_false);
        s->pop(2);
        // After popping, re-connecting with a matching length must succeed, and
        // contradicting it must fail again.
        s->push();
        s->assert_expr(m.mk_eq(length, bv.mk_ubv2int(b)));
        s->assert_expr(m.mk_eq(x, seq.str.mk_string("ab")));
        ENSURE(s->check_sat(0, nullptr) == l_true);
        s->push();
        s->assert_expr(m.mk_not(m.mk_eq(x, seq.str.mk_string("ab"))));
        s->assert_expr(m.mk_eq(x, seq.str.mk_string("a")));
        ENSURE(s->check_sat(0, nullptr) == l_false);
        s->pop(2);
    }
}

static void tst_incremental_uf_array_sequence_bridge() {
    for (bool proofs : {false, true}) {
        ast_manager m(proofs ? PGM_ENABLED : PGM_DISABLED);
        reg_decl_plugins(m);
        seq_util seq(m);
        arith_util a(m);
        array_util arr(m);
        params_ref p;
        p.set_sym("string_solver", symbol("nseq"));
        solver_ref s = mk_smt_solver(m, p, symbol("ALL"));
        sort* int_s = a.mk_int();
        sort* str_s = seq.str.mk_string_sort();
        func_decl_ref f(m.mk_func_decl(symbol("f"), int_s, int_s), m);
        expr_ref k1(m.mk_const("k1", int_s), m);
        expr_ref k2(m.mk_const("k2", int_s), m);
        expr_ref x(m.mk_const("x", str_s), m);
        sort_ref arr_s(arr.mk_array_sort(int_s, str_s), m);
        expr_ref a1(m.mk_const("a1", arr_s), m);
        expr_ref a2(m.mk_const("a2", arr_s), m);
        // Reverse-order UF chain before linking to str.len(x).
        expr_ref fk1(m.mk_app(f.get(), k1.get()), m);
        expr_ref three(a.mk_int(3), m);
        s->assert_expr(m.mk_eq(fk1, three));
        s->assert_expr(m.mk_eq(k1, k2));
        s->push();
        expr_ref len_x(seq.str.mk_length(x), m);
        expr_ref fk2(m.mk_app(f.get(), k2.get()), m);
        s->assert_expr(m.mk_eq(len_x, fk2));
        s->assert_expr(m.mk_eq(x, seq.str.mk_string("a")));
        ENSURE(s->check_sat(0, nullptr) == l_false);
        s->pop(1);
        // Array of String chain.
        s->push();
        s->assert_expr(m.mk_eq(a1, a2));
        expr_ref sel1(arr.mk_select(a1, k1), m);
        expr_ref abc(seq.str.mk_string("abc"), m);
        s->assert_expr(m.mk_eq(sel1, abc));
        expr_ref sel2(arr.mk_select(a2, k2), m);
        s->assert_expr(m.mk_eq(sel2, x));
        expr_ref two(a.mk_int(2), m);
        s->assert_expr(m.mk_eq(len_x, two));
        ENSURE(s->check_sat(0, nullptr) == l_false);
        s->pop(1);
    }
}

void tst_seq_limits() {
    tst_ubv_preparation_cancellation();
    tst_reentrant_axiom_clauses();
    tst_incremental_bv_replay();
    tst_incremental_bv_sequence_bridge();
    tst_incremental_uf_array_sequence_bridge();
    tst_wide_conversion_axioms();
    for (char const* index : {"3", "1024", "1025", "1000000000", "4294967295", "4294967296"}) {
        ast_manager m;
        reg_decl_plugins(m);
        th_rewriter rw(m);
        seq_util seq(m);
        arith_util a(m);
        seq::axioms ax(rw);
        expr_ref_vector clauses(m);
        std::function<void(expr_ref_vector const&)> add_clause = [&](expr_ref_vector const& clause) {
            clauses.append(clause);
        };
        std::function<void(expr*)> set_phase = [](expr*) {};
        ax.set_add_clause(add_clause);
        ax.set_phase(set_phase);
        sort_ref seq_int(seq.str.mk_seq(a.mk_int()), m);
        expr_ref s(m.mk_const("s", seq_int), m);
        rational k(index);
        expr_ref at(seq.str.mk_at(s, a.mk_numeral(k, true)), m);
        ax.at_axiom(at);
        ENSURE(!clauses.empty());
        if (k > 1024) {
            ENSURE(m.get_num_asts() < 1000);
        }
        else if (k == 1024) {
            ENSURE(m.get_num_asts() > 1024);
        }
    }
}
