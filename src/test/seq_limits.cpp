/*++
Copyright (c) 2026 Microsoft Corporation

Regression tests for bounded sequence axiom expansion (issue #11271).
--*/

#include "ast/arith_decl_plugin.h"
#include "ast/reg_decl_plugins.h"
#include "ast/rewriter/th_rewriter.h"
#include "ast/seq/seq_axioms.h"

void tst_seq_limits() {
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
