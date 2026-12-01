/*++
Copyright (c) 2026 Microsoft Corporation

Regression tests for bounded sequence axiom expansion (issue #11271).
--*/

#include "ast/arith_decl_plugin.h"
#include "ast/reg_decl_plugins.h"
#include "ast/rewriter/th_rewriter.h"
#include "ast/seq/seq_axioms.h"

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

void tst_seq_limits() {
    tst_reentrant_axiom_clauses();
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
