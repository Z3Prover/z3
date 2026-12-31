/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    seq_solver_facet.cpp (test)

Abstract:

    Unit test for `seq::solver_facet` / `seq::arith_propagation`
    (smt/seq_solver_facet.h): a real incremental-SMT-backed length facet,
    push/pop synced to DFS backtracking via a `scope_trail` trail object
    registered on the shared `trail_stack` (see util/stx_search_tree.h),
    combined with `eq_facet` (ast/seq/seq_eq_facet.h).

Author:

    Nikolaj Bjorner (nbjorner) 2026

--*/
#include "ast/ast.h"
#include "ast/reg_decl_plugins.h"
#include "ast/seq_decl_plugin.h"
#include "ast/arith_decl_plugin.h"
#include "ast/seq/seq_eq_facet.h"
#include "ast/seq/seq_ho_facet.h"
#include "ast/array_decl_plugin.h"
#include "smt/seq_solver_facet.h"
#include "util/gparams.h"
#include "util/warning.h"
#include <iostream>
#include <sstream>

namespace {

    static void tst_ho_candidate_definitions(bool proofs, unsigned fail_at = 0, bool local_first = false) {
        ast_manager m(ast_config{proofs ? PGM_ENABLED : PGM_DISABLED});
        reg_decl_plugins(m);
        seq_util u(m);
        arith_util a(m);
        array_util arrays(m);
        seq_rewriter rw(m);
        trail_stack trail;
        seq::eq_tree tree(trail, m.limit());
        seq::sub_solver solver(m, a, tree.dep_mgr());
        seq::solver_facet sf(trail, m, u, solver);
        sort* domain[] = {a.mk_int(), a.mk_int()};
        func_decl_ref f(m.mk_func_decl(symbol("step"), 2, domain, a.mk_int()), m);
        expr_ref function(arrays.mk_as_array(f), m);
        expr_ref input(m.mk_fresh_const("s", u.str.mk_seq(a.mk_int())), m);
        expr_ref folded(u.str.mk_foldl(function, a.mk_int(0), input), m);
        expr_ref length(u.str.mk_length(input), m);
        sf.add_constraint(m.mk_eq(length, a.mk_int(1)));
        sf.add_constraint(m.mk_eq(folded, a.mk_int(5)));
        unsigned calls = 0;
        expr_ref_vector published(m);
        seq::ho_facet hf(trail, m, u, rw,
            [&](expr* lhs, expr* rhs, expr* premise, proof* pr) {
                if (++calls == fail_at)
                    throw default_exception("interrupted HO publication");
                expr_ref fact(m.mk_eq(lhs, rhs), m);
                if (premise)
                    fact = m.mk_implies(premise, fact);
                if (proofs) {
                    ENSURE(pr && m.get_fact(pr) == fact);
                    ENSURE(u.is_proof(pr));
                }
                ENSURE(!published.contains(fact));
                published.push_back(fact);
                return !local_first;
            },
            [](expr*, expr*&) { return false; });
        hf.add_term(folded);
        trail.push_scope();
        if (local_first) {
            ENSURE(hf.propagate_model(sf, false));
            ENSURE(published.empty());
            ENSURE(!hf.propagate_model(sf, false));
        }
        if (fail_at) {
            bool interrupted = false;
            try {
                hf.propagate_model(sf);
            }
            catch (default_exception const&) {
                interrupted = true;
            }
            ENSURE(interrupted);
        }
        ENSURE(hf.propagate_model(sf) == !local_first);
        ENSURE(published.size() == 2);
        ENSURE(!hf.propagate_model(sf));
        ENSURE(calls == (fail_at ? 3u : 2u));
        expr_ref element(u.str.mk_nth_i(input, a.mk_int(0)), m);
        expr_ref step(m.mk_app(f, a.mk_int(0), element), m);
        ENSURE(sf.is_satisfied());
        trail.push_scope();
        sf.add_constraint(m.mk_not(m.mk_eq(step, a.mk_int(5))));
        ENSURE(sf.has_conflict());
        trail.pop_scope(1);
        ENSURE(sf.is_satisfied());
        scoped_ptr<stx::facet_i> snapshot(sf.clone(trail));
        rational value;
        ENSURE(static_cast<seq::solver_facet*>(snapshot.get())->value(folded, value));
        ENSURE(value == rational(5));
        scoped_ptr<stx::facet_i> ho_snapshot(hf.clone(trail));
        ENSURE(!static_cast<seq::ho_facet*>(ho_snapshot.get())->propagate_model(sf));
        unsigned previous_calls = calls;
        trail.pop_scope(1);
        published.reset();
        ENSURE(hf.propagate_model(sf));
        ENSURE(published.size() == 2 && calls == previous_calls + 2);
        ENSURE(!hf.propagate_model(sf));
    }

    static void tst_sub_solver_string_terms_are_abstract() {
        ast_manager m;
        reg_decl_plugins(m);
        seq_util u(m);
        arith_util a(m);
        trail_stack tr;
        seq::eq_tree tree(tr, m.limit());
        seq::sub_solver solver(m, a, tree.dep_mgr());
        expr_ref s(m.mk_fresh_const("s", u.str.mk_string_sort()), m);
        expr_ref at(u.str.mk_at(s, a.mk_int(0)), m);
        expr_ref value(u.str.mk_stoi(at), m);
        expr_ref bound(m.mk_eq(value, a.mk_int(42)), m);
        // String-derived arithmetic terms are abstract in this backend.
        solver.assert_expr(bound);
        ENSURE(solver.check() == l_true);
        solver.push();
        solver.assert_expr(m.mk_not(bound));
        ENSURE(solver.check() == l_false);
        solver.pop(1);
        ENSURE(solver.check() == l_true);
    }

    // Issue #12040: the arithmetic backend picked up smt.case_split from the
    // global parameters and warned that it cannot be combined with automatic
    // configuration, once per backend, on problems without any sequences.
    static void tst_sub_solver_case_split_warning() {
        struct scoped_setup {
            std::string m_case_split = gparams::get_value("smt.case_split");
            std::ostream* m_stream = warning_stream();
            ~scoped_setup() {
                gparams::set("smt.case_split", m_case_split.c_str());
                set_warning_stream(m_stream);
            }
        };
        for (char const* case_split : { "3", "4", "5" }) {
            scoped_setup restore;
            std::ostringstream warnings;
            set_warning_stream(&warnings);
            gparams::set("smt.case_split", case_split);
            ast_manager m;
            reg_decl_plugins(m);
            arith_util a(m);
            trail_stack tr;
            seq::eq_tree tree(tr, m.limit());
            seq::sub_solver solver(m, a, tree.dep_mgr());
            expr_ref x(m.mk_fresh_const("x", a.mk_int()), m);
            solver.assert_expr(a.mk_ge(x, a.mk_int(1)));
            ENSURE(solver.check() == l_true);
            ENSURE(warnings.str().empty());
        }
    }

    static void tst_sub_solver_symbolic_division() {
        ast_manager m;
        reg_decl_plugins(m);
        arith_util a(m);
        trail_stack tr;
        seq::eq_tree tree(tr, m.limit());
        seq::sub_solver solver(m, a, tree.dep_mgr());
        expr_ref x(m.mk_fresh_const("x", a.mk_int()), m);
        expr_ref y(m.mk_fresh_const("y", a.mk_int()), m);
        expr_ref quotient(a.mk_idiv(x, y), m);
        expr_ref bound(a.mk_ge(x, quotient), m);
        solver.assert_expr(bound, tree.dep_mgr().mk_leaf(1));
        solver.assert_expr(m.mk_eq(y, a.mk_int(0)), tree.dep_mgr().mk_leaf(2));
        ENSURE(solver.check() == l_true);
        solver.push();
        solver.assert_expr(m.mk_not(bound), tree.dep_mgr().mk_leaf(3));
        ENSURE(solver.check() == l_false);
        ENSURE(solver.unsat_core());
        solver.pop(1);
        ENSURE(solver.check() == l_true);
    }

    // A conflicting explicit length constraint should be caught by the
    // arithmetic backend even when the equation itself is satisfiable.
    static void tst_arith_length_conflict() {
        ast_manager m;
        reg_decl_plugins(m);
        seq_util u(m);
        arith_util a(m);
        sort* s = u.str.mk_string_sort();

        expr_ref X(m.mk_fresh_const("X", s), m);
        expr_ref ab(u.str.mk_string(zstring("ab")), m);

        trail_stack tr;

        seq::eq_tree tree(tr, m.limit());
        auto* root = tree.mk_root();
        seq::sub_solver solver(m, a, tree.dep_mgr());
        stx::facet_id eq_id = tree.register_facet<seq::eq_facet>(*root, m, u, tree.dep_mgr());
        stx::facet_id arith_id = tree.register_facet<seq::solver_facet>(*root, m, u, solver);

        seq::null_ambient_context<seq::eq_tree::dep_tracker> ac(m, u, tr);
        ac.set_eq_id(eq_id);
        ac.set_arith_id(arith_id);
        tree.set_ambient_context(&ac);

        root->facet_as<seq::eq_facet>(eq_id).add_equation(X, ab);
        root->facet_as<seq::solver_facet>(arith_id).add_constraint(m.mk_eq(u.str.mk_length(X), a.mk_int(3)));

        tree.add_propagation_plugin(alloc(seq::eq_propagation, m, u));
        tree.add_propagation_plugin(alloc(seq::arith_propagation, m, u));
        tree.add_split_plugin(alloc(seq::word_eq_split, m, u));
        tree.set_max_search_depth(8);
        ENSURE(tree.solve() == stx::search_result::unsat);
    }

    // solver_facet must not interfere with an unsat equation already
    // detected by eq_facet.
    static void tst_solver_facet_does_not_break_eq_unsat() {
        ast_manager m;
        reg_decl_plugins(m);
        seq_util u(m);
        arith_util a(m);
        sort* s = u.str.mk_string_sort();

        expr_ref X(m.mk_fresh_const("X", s), m);
        expr_ref ca(u.str.mk_string(zstring("a")), m);
        expr_ref cb(u.str.mk_string(zstring("b")), m);
        expr_ref lhs(u.str.mk_concat(X, ca), m);
        expr_ref rhs(cb, m);

        trail_stack tr;

        seq::eq_tree tree(tr, m.limit());
        auto* root = tree.mk_root();
        seq::sub_solver solver(m, a, tree.dep_mgr());
        stx::facet_id eq_id = tree.register_facet<seq::eq_facet>(*root, m, u, tree.dep_mgr());
        stx::facet_id arith_id = tree.register_facet<seq::solver_facet>(*root, m, u, solver);

        seq::null_ambient_context<seq::eq_tree::dep_tracker> ac(m, u, tr);
        ac.set_eq_id(eq_id);
        ac.set_arith_id(arith_id);
        tree.set_ambient_context(&ac);

        root->facet_as<seq::eq_facet>(eq_id).add_equation(lhs, rhs);

        tree.add_propagation_plugin(alloc(seq::eq_propagation, m, u));
        tree.add_propagation_plugin(alloc(seq::arith_propagation, m, u));
        tree.add_split_plugin(alloc(seq::word_eq_split, m, u));
        tree.set_max_search_depth(8);
        ENSURE(tree.solve() == stx::search_result::unsat);
    }

    // A consistent explicit length constraint should preserve the sat
    // result.
    static void tst_solver_facet_consistent_sat() {
        ast_manager m;
        reg_decl_plugins(m);
        seq_util u(m);
        arith_util a(m);
        sort* s = u.str.mk_string_sort();

        expr_ref X(m.mk_fresh_const("X", s), m);
        expr_ref ab(u.str.mk_string(zstring("ab")), m);

        trail_stack tr;

        seq::eq_tree tree(tr, m.limit());
        auto* root = tree.mk_root();
        seq::sub_solver solver(m, a, tree.dep_mgr());
        stx::facet_id eq_id = tree.register_facet<seq::eq_facet>(*root, m, u, tree.dep_mgr());
        stx::facet_id arith_id = tree.register_facet<seq::solver_facet>(*root, m, u, solver);

        seq::null_ambient_context<seq::eq_tree::dep_tracker> ac(m, u, tr);
        ac.set_eq_id(eq_id);
        ac.set_arith_id(arith_id);
        tree.set_ambient_context(&ac);

        root->facet_as<seq::eq_facet>(eq_id).add_equation(X, ab);
        root->facet_as<seq::solver_facet>(arith_id).add_constraint(m.mk_eq(u.str.mk_length(X), a.mk_int(2)));

        tree.add_propagation_plugin(alloc(seq::eq_propagation, m, u));
        tree.add_propagation_plugin(alloc(seq::arith_propagation, m, u));
        tree.add_split_plugin(alloc(seq::word_eq_split, m, u));
        tree.set_max_search_depth(8);
        ENSURE(tree.solve() == stx::search_result::sat);
    }

} // namespace

void tst_seq_solver_facet() {
    tst_ho_candidate_definitions(false);
    tst_ho_candidate_definitions(true);
    tst_ho_candidate_definitions(false, 1);
    tst_ho_candidate_definitions(false, 2);
    tst_ho_candidate_definitions(true, 1);
    tst_ho_candidate_definitions(true, 2);
    tst_ho_candidate_definitions(false, 0, true);
    tst_ho_candidate_definitions(true, 0, true);
    tst_sub_solver_string_terms_are_abstract();
    tst_sub_solver_case_split_warning();
    tst_sub_solver_symbolic_division();
    tst_arith_length_conflict();
    tst_solver_facet_does_not_break_eq_unsat();
    tst_solver_facet_consistent_sat();
    std::cout << "seq_solver_facet: all tests passed\n";
}
