/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    seq_eq_facet.cpp (test)

Abstract:

    Unit test for `seq::eq_facet` / `seq::eq_propagation` / `seq::word_eq_split`
    (ast/seq/seq_eq_facet.h): word-equation solving via the Nielsen
    transformation, running on top of the generic `stx::search_tree` core
    (util/stx_search_tree.h).

Author:

    Nikolaj Bjorner (nbjorner) 2026

--*/
#include "ast/ast.h"
#include "ast/ast_translation.h"
#include "ast/reg_decl_plugins.h"
#include "ast/seq_decl_plugin.h"
#include "ast/arith_decl_plugin.h"
#include "ast/rewriter/th_rewriter.h"
#include "ast/seq/seq_eq_facet.h"
#include "ast/seq/seq_stoi_facet.h"
#include "ast/seq/seq_assumption_facet.h"
#include "ast/seq/seq_mem_facet.h"
#include "ast/seq/seq_ncontains_facet.h"
#include "ast/seq/seq_skolem.h"
#include "ast/seq/seq_proof.h"
#include "ast/proofs/proof_checker.h"
#include "smt/seq_solver_facet.h"
#include "smt/smt_context.h"
#include "smt/smt_solver.h"
#include "solver/solver.h"
#include "cmd_context/cmd_context.h"
#include "parsers/smt2/smt2parser.h"
#include "util/rlimit.h"
#include <iostream>
#include <sstream>

namespace {
    static unsigned count_seq_proofs(ast_manager& m, proof* root, symbol const& rule) {
        unsigned count = 0;
        seq_util u(m);
        ptr_vector<proof> todo;
        obj_hashtable<proof> seen;
        todo.push_back(root);
        while (!todo.empty()) {
            proof* pr = todo.back();
            todo.pop_back();
            if (seen.contains(pr))
                continue;
            seen.insert(pr);
            ENSURE(m.is_proof(pr));
            if (u.is_proof(pr) && pr->get_decl()->get_parameter(0).get_symbol() == rule)
                ++count;
            for (unsigned i = 0; i < m.get_num_parents(pr); ++i)
                todo.push_back(m.get_parent(pr, i));
        }
        return count;
    }

    static void tst_seq_proof_constructor() {
        ast_manager m(ast_config{PGM_ENABLED});
        reg_decl_plugins(m);
        seq_util u(m);
        expr_ref fact(m.mk_true(), m);
        proof_ref leaf(u.mk_proof(symbol("test-leaf"), 0, nullptr, fact), m);
        proof_ref_vector premises(m);
        premises.push_back(leaf);
        proof_ref step(u.mk_proof(symbol("test-step"), premises, fact), m);
        ENSURE(m.is_proof(step) && u.is_proof(step));
        ENSURE(m.get_fact(step) == fact && m.get_num_parents(step) == 1);
        ENSURE(m.get_parent(step, 0) == leaf);
        for (unsigned bad = 0; bad < 5; ++bad) {
            parameter param(bad == 0 ? parameter(1) : parameter(symbol("test")));
            sort* domain[] = { bad == 1 ? m.mk_bool_sort() : m.mk_proof_sort(),
                               bad == 2 ? m.mk_proof_sort() : m.mk_bool_sort() };
            bool rejected = false;
            try {
                func_decl* unexpected = m.mk_func_decl(u.get_family_id(), OP_SEQ_PROOF, 1, &param,
                                                      bad == 3 ? 0 : 2, domain, bad == 4 ? m.mk_bool_sort() : nullptr);
                (void)unexpected;
            }
            catch (z3_exception const&) {
                rejected = true;
            }
            ENSURE(rejected);
        }
    }

    static void tst_proof_source_growth() {
        ast_manager m(ast_config{PGM_ENABLED});
        reg_decl_plugins(m);
        seq::proof_manager dm;
        dm.set_manager(m);
        proof_ref_vector sources(m);
        expr_ref input(m.mk_const("input", m.mk_bool_sort()), m);
        sources.push_back(m.mk_hypothesis(input));
        dm.begin_rule(symbol("test-propagation"), false, sources);
        for (unsigned i = 0; i < 128; ++i) {
            expr_ref output(m.mk_fresh_const("output", m.mk_bool_sort()), m);
            expr_ref fact(m.mk_or(input, output), m);
            proof_ref pr(dm.mk_proof(symbol("test-output"), fact), m);
            ENSURE(m.get_num_parents(pr) == 1 && m.get_parent(pr, 0) == sources[0]);
        }
        dm.end_rule();
        dm.begin_rule(symbol("test-split"), true, sources);
        expr_ref choice(m.mk_const("choice", m.mk_bool_sort()), m);
        proof_ref chosen(dm.mk_proof(symbol("test-choice"), choice), m);
        proof_ref result(dm.mk_proof(symbol("test-consequence"), input, {sources.get(0)}), m);
        bool retained_choice = false;
        for (unsigned i = 0; i < m.get_num_parents(result); ++i) {
            proof* parent = m.get_parent(result, i);
            retained_choice |= m.is_hypothesis(parent) && m.get_fact(parent) == choice;
        }
        ENSURE(retained_choice);
        dm.end_rule();
    }

    static void tst_constraint_proofs() {
        ast_manager m(ast_config{PGM_ENABLED});
        reg_decl_plugins(m);
        seq_util u(m);
        arith_util au(m);
        trail_stack tr;
        seq::eq_tree tree(tr, m.limit());
        auto* root = tree.mk_root();
        seq::sub_solver solver(m, au, tree.dep_mgr());
        auto eq_id = tree.register_facet<seq::eq_facet>(*root, m, u, tree.dep_mgr());
        auto deq_id = tree.register_facet<seq::deq_facet>(*root, m, u, tree.dep_mgr());
        auto arith_id = tree.register_facet<seq::solver_facet>(*root, m, u, solver);
        seq::null_ambient_context<seq::eq_tree::dep_tracker> ac(m, u, tr);
        ac.set_eq_id(eq_id);
        ac.set_deq_id(deq_id);
        ac.set_arith_id(arith_id);
        tree.set_ambient_context(&ac);
        auto& eq = root->facet_as<seq::eq_facet>(eq_id);
        auto& deq = root->facet_as<seq::deq_facet>(deq_id);
        auto& arithmetic = root->facet_as<seq::solver_facet>(arith_id);
        expr_ref x(m.mk_const("fact-x", u.mk_string_sort()), m);
        expr_ref y(m.mk_const("fact-y", u.mk_string_sort()), m);
        expr_ref a(u.str.mk_string(zstring("a")), m);
        expr_ref b(u.str.mk_string(zstring("b")), m);
        expr_ref xa(u.str.mk_concat(x, a), m);
        eq.add_equation(xa, y);
        expr_ref_vector lhs(m), rhs(m);
        u.str.get_concat_units(xa, lhs);
        rhs.push_back(y);
        deq.add_disequation(lhs, rhs);
        proof_ref old_eq(eq.equations()[0].m_proof, m);
        proof_ref old_deq(deq.disequations()[0].m_proof, m);
        ENSURE(m.get_fact(old_eq) == eq.equations()[0].fact(u));
        ENSURE(m.get_fact(old_deq) == deq.disequations()[0].fact(u));
        proof_ref_vector sources(m);
        sources.push_back(old_eq);
        sources.push_back(old_deq);
        tr.push_scope();
        tree.dep_mgr().begin_rule(symbol("test-split"), true, sources);
        expr_ref_vector replacement(m);
        replacement.push_back(b);
        seq::broadcast_subst(*root, x, replacement, nullptr, nullptr, symbol("test-choice"));
        proof_ref choice(eq.substitutions().back().m_proof, m);
        bool has_local_hypothesis = false;
        for (unsigned i = 0; i < m.get_num_parents(choice); ++i) {
            proof* parent = m.get_parent(choice, i);
            if (m.is_hypothesis(parent) && m.get_fact(parent) == m.get_fact(choice))
                has_local_hypothesis = true;
        }
        ENSURE(has_local_hypothesis);
        auto check_update = [&](proof* updated, proof* previous, expr* fact) {
            ENSURE(updated != previous && m.get_fact(updated) == fact);
            bool has_previous = false, has_choice = false;
            for (unsigned i = 0; i < m.get_num_parents(updated); ++i) {
                has_previous |= m.get_parent(updated, i) == previous;
                has_choice |= m.get_parent(updated, i) == choice;
            }
            ENSURE(has_previous && has_choice);
        };
        check_update(eq.equations()[0].m_proof, old_eq, eq.equations()[0].fact(u));
        check_update(deq.disequations()[0].m_proof, old_deq, deq.disequations()[0].fact(u));
        ENSURE(!eq.equations()[0].m_dep && !deq.disequations()[0].m_dep);
        ENSURE(count_seq_proofs(m, eq.equations()[0].m_proof, symbol("seq-eq-substitute")) > 0);
        for (auto const& c : arithmetic.constraints())
            ENSURE(c.m_proof && m.get_fact(c.m_proof) == c.m_fact);
        ENSURE(!arithmetic.constraints().empty());
        tree.dep_mgr().end_rule();
        tr.pop_scope(1);
        ENSURE(eq.equations()[0].m_proof == old_eq && deq.disequations()[0].m_proof == old_deq);
        ENSURE(eq.substitutions().empty() && arithmetic.constraints().empty());
        ENSURE(m.get_fact(old_eq) == eq.equations()[0].fact(u));
        ENSURE(m.get_fact(old_deq) == deq.disequations()[0].fact(u));
        ENSURE(count_seq_proofs(m, choice, symbol("test-choice")) == 1);
    }

    // A step with a dependency lists its parents, the sources whose
    // dependency its dependency covers, and a hypothesis for the fact of
    // each external leaf. In a split, a step without parents is a choice
    // whose hypothesis later steps list when they depend on the choice.
    static void tst_projected_premises() {
        ast_manager m(ast_config{PGM_ENABLED});
        reg_decl_plugins(m);
        seq::proof_manager dm;
        dm.set_manager(m);
        auto mk_fact = [&](char const* name) { return expr_ref(m.mk_const(name, m.mk_bool_sort()), m); };
        expr_ref a = mk_fact("a"), b = mk_fact("b"), c = mk_fact("c"), d = mk_fact("d");
        expr_ref g = mk_fact("g"), h = mk_fact("h"), ext = mk_fact("ext"), out = mk_fact("out");
        expr_ref given = mk_fact("given"), choice = mk_fact("choice");
        proof_ref pa(m.mk_hypothesis(a), m), pb(m.mk_hypothesis(b), m), pc(m.mk_hypothesis(c), m);
        proof_ref pd(m.mk_hypothesis(d), m), pg(m.mk_hypothesis(g), m), pctx(m.mk_hypothesis(h), m);
        proof_ref parent(m.mk_hypothesis(given), m);
        auto* l1 = dm.mk_leaf(1);
        auto* l3 = dm.mk_leaf(3);
        auto* l4 = dm.mk_leaf(4);
        auto* l6 = dm.mk_leaf(6);
        dm.set_external_facts([&](unsigned v) -> expr* { return v == 4 ? ext.get() : nullptr; });
        auto has = [&](proof* pr, proof* p) {
            for (unsigned i = 0; i < m.get_num_parents(pr); ++i)
                if (m.get_parent(pr, i) == p)
                    return true;
            return false;
        };
        auto has_hypothesis = [&](proof* pr, expr* fact) {
            proof_ref hypothesis(m.mk_hypothesis(fact), m);
            return has(pr, hypothesis);
        };

        dm.begin_rule(symbol("test-propagation"), false);
        dm.add_source(pa, l1);
        dm.add_source(pb, dm.mk_join(l1, l3));
        dm.add_source(pc, l3);
        dm.add_source(pd, l3);
        dm.add_source(pd, dm.mk_join(l1, l4));
        dm.add_source(pg, nullptr);
        dm.add_context_source(pctx);
        auto before = dm.get_stats();
        proof_ref step(dm.mk_proof(symbol("test-step"), out, dm.mk_join(l1, l4), {parent, pa}), m);
        ENSURE(m.get_num_parents(step) == 5);
        ENSURE(has(step, parent) && has(step, pa) && has(step, pd) && has(step, pg) && has_hypothesis(step, ext));
        ENSURE(!has(step, pb) && !has(step, pc) && !has(step, pctx));
        auto after = dm.get_stats();
        ENSURE(after.m_projected == before.m_projected + 1);
        ENSURE(after.m_skipped_sources == before.m_skipped_sources + 2);
        ENSURE(after.m_leaf_hypotheses == before.m_leaf_hypotheses + 1);
        ENSURE(dm.cited_external_facts().size() == 1 && dm.cited_external_facts().get(0) == ext);
        // Without a dependency, a step lists every source.
        proof_ref full(dm.mk_proof(symbol("test-full"), out, {parent}), m);
        for (unsigned i = 0; i < m.get_num_parents(step); ++i)
            ENSURE(has(full, m.get_parent(step, i)) || m.get_fact(m.get_parent(step, i)) == ext);
        ENSURE(has(full, pb) && has(full, pc) && has(full, pctx));
        proof_ref joined(dm.mk_proof(symbol("test-joined"), out, dm.mk_join(l3, l1), {}), m);
        ENSURE(has(joined, pa) && has(joined, pb) && has(joined, pc) && has(joined, pd) && has(joined, pg));
        ENSURE(!has(joined, pctx) && m.get_num_parents(joined) == 5);
        proof_ref unconditional(dm.mk_proof(symbol("test-unconditional"), out, nullptr, {parent}), m);
        ENSURE(m.get_num_parents(unconditional) == 2 && has(unconditional, parent) && has(unconditional, pg));
        dm.end_rule();
        ENSURE(dm.cited_external_facts().empty());

        dm.begin_rule(symbol("test-split"), true);
        dm.add_source(pa, l1);
        proof_ref chosen(dm.mk_proof(symbol("test-choice"), choice, l6, {}), m);
        ENSURE(has_hypothesis(chosen, choice) && !has(chosen, pa));
        proof_ref dependent(dm.mk_proof(symbol("test-dependent"), out, dm.mk_join(l6, l1), {nullptr}), m);
        ENSURE(has_hypothesis(dependent, choice) && has(dependent, pa));
        proof_ref independent(dm.mk_proof(symbol("test-independent"), out, l1, {nullptr}), m);
        ENSURE(!has_hypothesis(independent, choice) && has(independent, pa));
        dm.end_rule();
    }

    static void tst_assumption_contexts() {
        for (bool external_first : {false, true}) {
            ast_manager m(ast_config{PGM_ENABLED});
            reg_decl_plugins(m);
            seq_util u(m);
            trail_stack trail;
            seq::eq_tree tree(trail, m.limit());
            struct ambient : seq::null_ambient_context<seq::eq_tree::dep_tracker> {
                seq::proof_manager& dm;
                ambient(ast_manager& m, seq_util& u, trail_stack& trail, seq::proof_manager& dm) :
                    null_ambient_context(m, u, trail), dm(dm) {}
                seq::eq_tree::dep_tracker mk_leaf_dep(unsigned idx) const override { return dm.mk_leaf(idx); }
            } ac(m, u, trail, tree.dep_mgr());
            auto* root = tree.mk_root();
            auto id = tree.register_facet<seq::assumption_facet>(*root, m, &tree.dep_mgr());
            tree.set_ambient_context(&ac);
            auto& assumptions = root->facet_as<seq::assumption_facet>(id);
            seq::proof_tracker proofs(m, tree.dep_mgr());
            proofs.set_context_facts([](expr_ref_vector&) {});
            proofs.begin(*root, "assumptions");
            expr_ref condition(m.mk_const("condition", m.mk_bool_sort()), m);
            auto first = assumptions.add_assumption(condition, ac, nullptr, symbol("test-choice"), external_first);
            auto second = assumptions.add_assumption(condition, ac, nullptr, symbol("test-choice"), !external_first);
            ENSURE(first != second);
            ENSURE(assumptions.add_assumption(condition, ac, nullptr, symbol("test-choice"), external_first) == first);
            root->set_conflict(stx::br_plugin_base, external_first ? first : second);
            proofs.propagate(*root, "test-conflict");
            proofs.end(*root, stx::search_result::unsat);
            expr_ref fact(proofs.get_fact(), m);
            ENSURE(any_of(subterms::ground(fact), [&](expr* e) { return e == condition; }));
        }
    }

    static void check_complete_seq_proof(ast_manager& m, proof* root) {
        proof_checker checker(m);
        expr_ref_vector conditions(m);
        ENSURE(checker.check(root, conditions));
        ENSURE(!conditions.empty());
        ast_manager independent;
        ast_translation translate(m, independent);
        scoped_rlimit limit(independent.limit(), 1000000);
        params_ref p;
        p.set_sym("string_solver", symbol("seq"));
        solver_ref s = mk_smt_solver(independent, p, symbol("ALL"));
        expr_ref obligations(mk_and(conditions), m);
        s->assert_expr(independent.mk_not(translate(obligations.get())));
        ENSURE(s->check_sat(0, nullptr) == l_false);
    }

    static void tst_seq_proof_checker() {
        ast_manager m(ast_config{PGM_ENABLED});
        reg_decl_plugins(m);
        seq_util u(m);
        proof_checker checker(m);
        expr_ref a(m.mk_const("a", m.mk_bool_sort()), m);
        expr_ref b(m.mk_const("b", m.mk_bool_sort()), m);
        proof_ref_vector parents(m);
        parents.push_back(m.mk_hypothesis(a));
        proof_ref invalid(u.mk_proof(symbol("seq-step"), parents, b), m);
        expr_ref_vector conditions(m);
        ENSURE(checker.check(invalid, conditions) && conditions.size() == 1);
        params_ref p;
        solver_ref s = mk_smt_solver(m, p, symbol("ALL"));
        s->push();
        s->assert_expr(m.mk_not(conditions.get(0)));
        ENSURE(s->check_sat(0, nullptr) == l_true);

        parents.reset();
        parents.push_back(m.mk_hypothesis(m.mk_false()));
        expr_ref closure_fact(m.mk_implies(a, m.mk_false()), m);
        proof_ref closure(u.mk_proof(symbol("seq-search"), parents, closure_fact), m);
        conditions.reset();
        ENSURE(checker.check(closure, conditions) && conditions.size() == 1);
        ENSURE(conditions[0] == closure_fact);
        s->pop(1);
        s->assert_expr(a);
        s->assert_expr(m.mk_not(conditions.get(0)));
        ENSURE(s->check_sat(0, nullptr) == l_true);

        closure_fact = m.mk_implies(m.mk_false(), m.mk_false());
        closure = u.mk_proof(symbol("seq-search"), parents, closure_fact);
        proof_ref asserted(m.mk_asserted(m.mk_false()), m);
        proof_ref contradiction(m.mk_modus_ponens(asserted, closure), m);
        proof_ref discharged(m.mk_lemma(contradiction, m.mk_false()), m);
        check_complete_seq_proof(m, discharged);

        proof_ref malformed(u.mk_proof(symbol("seq-split"), parents, a), m);
        conditions.reset();
        ENSURE(!checker.check(malformed, conditions));
    }

    static void check_seq_proof_bridges(ast_manager& m, proof* root, char const* rule,
                                       char const* string_solver = "nseq") {
        seq_util u(m);
        ptr_vector<proof> todo;
        obj_hashtable<proof> seen;
        todo.push_back(root);
        unsigned checked = 0;
        while (!todo.empty()) {
            proof* pr = todo.back();
            todo.pop_back();
            if (seen.contains(pr))
                continue;
            seen.insert(pr);
            for (unsigned i = 0; i < m.get_num_parents(pr); ++i)
                todo.push_back(m.get_parent(pr, i));
            if (!u.is_proof(pr) || pr->get_decl()->get_parameter(0).get_symbol() != symbol(rule))
                continue;
            expr_ref counterexample(m.mk_not(m.get_fact(pr)), m);
            if (symbol(rule) == symbol("seq-axiom-normalize")) {
                ENSURE(m.get_num_parents(pr) == 1);
                counterexample = m.mk_and(m.get_fact(m.get_parent(pr, 0)), counterexample);
            }
            ast_manager checker;
            ast_translation translate(m, checker);
            scoped_rlimit limit(checker.limit(), 1000000);
            params_ref p;
            p.set_sym("string_solver", symbol(string_solver));
            solver_ref s = mk_smt_solver(checker, p, symbol("ALL"));
            s->assert_expr(translate(counterexample.get()));
            ENSURE(s->check_sat(0, nullptr) == l_false);
            ++checked;
        }
        ENSURE(checked > 0);
    }

    static void tst_split_coverage() {
        for (unsigned kind = 0; kind < 5; ++kind) {
            ast_manager m(ast_config{PGM_ENABLED});
            reg_decl_plugins(m);
            scoped_rlimit limit(m.limit(), 1000000);
            seq_util u(m);
            arith_util a(m);
            trail_stack trail;
            seq::eq_tree tree(trail, m.limit());
            auto* root = tree.mk_root();
            seq::sub_solver backend(m, a, tree.dep_mgr());
            auto eq_id = tree.register_facet<seq::eq_facet>(*root, m, u, tree.dep_mgr());
            auto arith_id = tree.register_facet<seq::solver_facet>(*root, m, u, backend);
            seq::null_ambient_context<seq::eq_tree::dep_tracker> ac(m, u, trail);
            ac.set_eq_id(eq_id);
            ac.set_arith_id(arith_id);
            tree.set_ambient_context(&ac);
            auto& eq = root->facet_as<seq::eq_facet>(eq_id);
            auto& sf = root->facet_as<seq::solver_facet>(arith_id);
            expr_ref x(m.mk_fresh_const("x", u.str.mk_string_sort()), m);
            expr_ref y(m.mk_fresh_const("y", u.str.mk_string_sort()), m);
            expr_ref av(u.str.mk_string("a"), m), bv(u.str.mk_string("b"), m);
            expr_ref ab(u.str.mk_string("ab"), m);
            expr_ref lhs(u.str.mk_concat(x, kind == 1 || kind == 3 ? ab : bv), m);
            expr_ref rhs(u.str.mk_concat(kind < 2 ? ab : y, kind < 2 ? y : ab), m);
            if (kind == 3)
                rhs = u.str.mk_concat(y, bv);
            if (kind == 4) {
                lhs = u.str.mk_concat(av, x);
                rhs = u.str.mk_concat(ab, y);
            }
            expr_ref original(m.mk_eq(lhs, rhs), m);
            eq.add_equation(lhs, rhs);
            seq::word_eq_split split(m, u);
            seq::eq_tree::edge edge;
            bool has_more = false, committed = false;
            trail.push_scope();
            auto iter = split.split(*root, 0, edge, has_more, committed);
            ENSURE(committed && iter);
            expr_ref_vector alternatives(m);
            unsigned witnesses = 0;
            for (;;) {
                expr_ref_vector facts(m);
                expr_safe_replace instantiate(m);
                for (auto const& sub : eq.substitutions()) {
                    expr_ref replacement(u.str.mk_concat(sub.m_repl, sub.m_var->get_sort()), m);
                    facts.push_back(m.mk_eq(sub.m_var, replacement));
                    for (unsigned i = 0; i < sub.m_repl.size(); ++i) {
                        expr* fresh = sub.m_repl.get(i);
                        if (!is_uninterp_const(fresh) || fresh == x || fresh == y)
                            continue;
                        expr_ref prefix(a.mk_int(0), m), suffix(a.mk_int(0), m);
                        for (unsigned j = 0; j < sub.m_repl.size(); ++j) {
                            if (j == i) continue;
                            expr* token = sub.m_repl.get(j);
                            expr_ref length(u.str.is_unit(token) ? a.mk_int(1) : u.str.mk_length(token), m);
                            if (j < i) prefix = a.mk_add(prefix, length);
                            else suffix = a.mk_add(suffix, length);
                        }
                        expr_ref length(u.str.mk_length(sub.m_var), m);
                        expr_ref size(a.mk_sub(length, prefix), m);
                        size = a.mk_sub(size, suffix);
                        expr_ref witness(u.str.mk_substr(sub.m_var, prefix, size), m);
                        instantiate.insert(fresh, witness);
                        ++witnesses;
                    }
                }
                for (auto const& e : eq.equations())
                    if (e.active()) facts.push_back(e.fact(u));
                sf.append_proof_facts(facts);
                expr_ref alternative(mk_and(facts), m);
                // Explicit substring witnesses prove existential branch coverage.
                instantiate(alternative);
                for (expr* e : subterms::ground(alternative))
                    if (is_uninterp_const(e)) ENSURE(e == x || e == y);
                alternatives.push_back(alternative);
                trail.pop_scope(1);
                ENSURE(eq.substitutions().empty() && sf.constraints().empty());
                trail.push_scope();
                if (!iter->next(edge)) {
                    trail.pop_scope(1);
                    break;
                }
            }
            ENSURE(alternatives.size() == (kind == 0 ? 3u : kind == 1 ? 2u : 5u));
            ENSURE(witnesses > 0);
            params_ref p;
            p.set_sym("string_solver", symbol("seq"));
            solver_ref checker = mk_smt_solver(m, p, symbol("QF_SLIA"));
            checker->assert_expr(original);
            ENSURE(checker->check_sat(0, nullptr) == l_true);
            expr_ref covered(mk_or(alternatives), m);
            checker->assert_expr(m.mk_not(covered));
            ENSURE(checker->check_sat(0, nullptr) == l_false);
            if (kind == 0) {
                seq::proof_tracker proofs(m, tree.dep_mgr());
                proofs.set_context_facts([](expr_ref_vector&) {});
                tree.set_proof_tracker(&proofs);
                tree.add_propagation_plugin(alloc(seq::eq_propagation, m, u));
                tree.add_propagation_plugin(alloc(seq::arith_propagation, m, u));
                tree.add_split_plugin(alloc(seq::word_eq_split, m, u));
                tree.set_max_search_depth(0);
                ENSURE(tree.solve() == stx::search_result::depth_cutoff);
                ENSURE(!proofs.get_proof());
                tree.set_max_search_depth(12);
                ENSURE(tree.solve() == stx::search_result::sat);
                ENSURE(!proofs.get_proof());
                expr_ref fact(proofs.get_fact(), m);
                for (expr* e : subterms::ground(fact))
                    if (is_uninterp_const(e)) ENSURE(e == x || e == y);
                tree.set_proof_tracker(nullptr);
            }
        }
    }

    static void check_split_implication(ast_manager& m, expr* premise, expr* conclusion) {
        ast_manager independent;
        ast_translation translate(m, independent);
        scoped_rlimit limit(independent.limit(), 1000000);
        params_ref p;
        p.set_sym("string_solver", symbol("seq"));
        solver_ref checker = mk_smt2_solver(independent, p, symbol("QF_SLIA"));
        checker->assert_expr(translate(premise));
        expr_ref negated(m.mk_not(conclusion), m);
        checker->assert_expr(translate(negated.get()));
        ENSURE(checker->check_sat(0, nullptr) == l_false);
    }

    static void tst_balanced_split_coverage() {
        for (int kind : {-1, 0, 1}) {
            ast_manager m(ast_config{PGM_ENABLED});
            reg_decl_plugins(m);
            seq_util u(m);
            arith_util a(m);
            trail_stack trail;
            seq::eq_tree tree(trail, m.limit());
            auto* root = tree.mk_root();
            seq::sub_solver backend(m, a, tree.dep_mgr());
            auto eq_id = tree.register_facet<seq::eq_facet>(*root, m, u, tree.dep_mgr());
            auto arith_id = tree.register_facet<seq::solver_facet>(*root, m, u, backend);
            seq::null_ambient_context<seq::eq_tree::dep_tracker> ac(m, u, trail);
            ac.set_eq_id(eq_id);
            ac.set_arith_id(arith_id);
            tree.set_ambient_context(&ac);
            auto& eq = root->facet_as<seq::eq_facet>(eq_id);
            auto& sf = root->facet_as<seq::solver_facet>(arith_id);
            expr_ref x(m.mk_fresh_const("x", u.mk_string_sort()), m);
            expr_ref y(m.mk_fresh_const("y", u.mk_string_sort()), m);
            expr_ref ch(u.mk_char('a'), m);
            expr_ref unit(u.str.mk_unit(ch), m);
            expr_ref_vector lhs(m), rhs(m);
            lhs.push_back(unit); lhs.push_back(x); lhs.push_back(y);
            rhs.push_back(x);
            if (kind == 0) { rhs.push_back(unit); rhs.push_back(y); }
            else { rhs.push_back(y); rhs.push_back(unit); }
            if (kind < 0) lhs.swap(rhs);
            expr_ref original = seq::equation_fact(u, lhs, rhs);
            unsigned li = 0, ri = 0;
            int padding = 0;
            ENSURE(seq::eq_split::find_eq_split_point(u, lhs, rhs, li, ri, padding));
            ENSURE(padding == kind);
            eq.add_equation(lhs, rhs);
            seq::eq_split split(m, u);
            seq::eq_tree::edge edge;
            bool has_more = false, committed = false;
            trail.push_scope();
            auto iter = split.split(*root, 0, edge, has_more, committed);
            ENSURE(committed && has_more && !iter);
            expr_ref_vector facts(m);
            for (auto const& e : eq.equations())
                if (e.active()) facts.push_back(e.fact(u));
            sf.append_proof_facts(facts);
            expr_ref branch(mk_and(facts), m);
            check_split_implication(m, branch, original);
            if (padding != 0) {
                expr_ref_vector lp(m), rp(m);
                lp.append(li, lhs.data()); rp.append(ri, rhs.data());
                expr_ref longer(u.str.mk_concat(padding > 0 ? lp : rp, x->get_sort()), m);
                expr_ref shorter(u.str.mk_concat(padding > 0 ? rp : lp, x->get_sort()), m);
                expr_ref offset(u.str.mk_length(shorter), m);
                expr_ref length(a.mk_int(std::abs(padding)), m);
                expr_ref witness(u.str.mk_substr(longer, offset, length), m);
                expr_safe_replace instantiate(m);
                unsigned num_fresh = 0;
                for (expr* e : subterms::ground(branch))
                    if (is_uninterp_const(e) && e != x && e != y) {
                        instantiate.insert(e, witness);
                        ++num_fresh;
                    }
                ENSURE(num_fresh == 1);
                instantiate(branch);
            }
            check_split_implication(m, original, branch);
            trail.pop_scope(1);
            ENSURE(eq.equations().size() == 1 && eq.equations()[0].active());
            ENSURE(sf.constraints().empty());
        }
    }

    static void tst_diseq_split_coverage() {
        ast_manager m(ast_config{PGM_ENABLED});
        reg_decl_plugins(m);
        seq_util u(m);
        arith_util a(m);
        trail_stack trail;
        seq::eq_tree tree(trail, m.limit());
        auto* root = tree.mk_root();
        seq::sub_solver backend(m, a, tree.dep_mgr());
        auto eq_id = tree.register_facet<seq::eq_facet>(*root, m, u, tree.dep_mgr());
        auto deq_id = tree.register_facet<seq::deq_facet>(*root, m, u, tree.dep_mgr());
        auto arith_id = tree.register_facet<seq::solver_facet>(*root, m, u, backend);
        seq::null_ambient_context<seq::eq_tree::dep_tracker> ac(m, u, trail);
        ac.set_eq_id(eq_id); ac.set_deq_id(deq_id); ac.set_arith_id(arith_id);
        tree.set_ambient_context(&ac);
        auto& eq = root->facet_as<seq::eq_facet>(eq_id);
        auto& deq = root->facet_as<seq::deq_facet>(deq_id);
        auto& sf = root->facet_as<seq::solver_facet>(arith_id);
        expr_ref x(m.mk_fresh_const("x", u.mk_string_sort()), m);
        expr_ref y(m.mk_fresh_const("y", u.mk_string_sort()), m);
        expr_ref_vector lhs(m), rhs(m);
        lhs.push_back(x); rhs.push_back(y);
        deq.add_disequation(lhs, rhs);
        expr_ref original(m.mk_not(m.mk_eq(x, y)), m);
        seq::deq_split split(m, u);
        seq::eq_tree::edge edge;
        bool has_more = false, committed = false;
        trail.push_scope();
        auto iter = split.split(*root, 0, edge, has_more, committed);
        ENSURE(committed && has_more && iter);
        expr_ref_vector alternatives(m), fresh(m);
        for (;;) {
            expr_ref_vector facts(m);
            for (auto const& e : eq.equations()) {
                if (!e.active()) continue;
                facts.push_back(e.fact(u));
                ENSURE(e.m_rhs.size() == 3);
                expr* ch = nullptr;
                ENSURE(u.str.is_unit(e.m_rhs.get(1), ch));
                if (fresh.empty()) fresh.push_back(e.m_rhs.get(0));
                fresh.push_back(ch);
                fresh.push_back(e.m_rhs.get(2));
            }
            for (auto const& e : deq.disequations())
                if (e.active()) facts.push_back(e.fact(u));
            sf.append_proof_facts(facts);
            expr_ref branch(mk_and(facts), m);
            check_split_implication(m, branch, original);
            alternatives.push_back(branch);
            trail.pop_scope(1);
            ENSURE(eq.equations().empty() && sf.constraints().empty());
            ENSURE(deq.disequations().size() == 1 && deq.disequations()[0].active());
            trail.push_scope();
            if (!iter->next(edge)) { trail.pop_scope(1); break; }
        }
        ENSURE(alternatives.size() == 3 && fresh.size() == 5);
        for (char const* left : {"", "a", "b", "aa", "ab", "aba", "abb"}) {
            for (char const* right : {"", "a", "b", "aa", "ab", "aba", "abb"}) {
                zstring l(left), r(right);
                unsigned i = 0;
                while (i < l.length() && i < r.length() && l[i] == r[i]) ++i;
                bool differs = i < l.length() && i < r.length();
                expr_ref w(u.str.mk_string(l.extract(0, differs ? i : 0)), m);
                expr_ref lc(u.mk_char(differs ? l[i] : 'a'), m);
                expr_ref rc(u.mk_char(differs ? r[i] : 'a'), m);
                expr_ref lt(u.str.mk_string(differs ? l.extract(i + 1, l.length() - i - 1) : zstring()), m);
                expr_ref rt(u.str.mk_string(differs ? r.extract(i + 1, r.length() - i - 1) : zstring()), m);
                expr_safe_replace instantiate(m);
                instantiate.insert(fresh.get(0), w);
                instantiate.insert(fresh.get(1), lc); instantiate.insert(fresh.get(2), lt);
                instantiate.insert(fresh.get(3), rc); instantiate.insert(fresh.get(4), rt);
                expr_ref covered(mk_or(alternatives), m);
                instantiate(covered);
                expr_ref lvalue(u.str.mk_string(l), m), rvalue(u.str.mk_string(r), m);
                expr_ref lfix(m.mk_eq(x, lvalue), m), rfix(m.mk_eq(y, rvalue), m);
                expr_ref fixed(m.mk_and(lfix, rfix), m);
                expr_ref equivalent(m.mk_eq(original, covered), m);
                check_split_implication(m, fixed, equivalent);
            }
        }
    }

    static void tst_completion_fallback() {
        for (bool enabled : {false, true}) {
            ast_manager m(ast_config{enabled ? PGM_ENABLED : PGM_DISABLED});
            reg_decl_plugins(m);
            scoped_rlimit limit(m.limit(), 1000000);
            seq_util u(m);
            arith_util a(m);
            trail_stack trail;
            seq::eq_tree tree(trail, m.limit());
            auto* root = tree.mk_root();
            seq::sub_solver backend(m, a, tree.dep_mgr());
            seq::null_ambient_context<seq::eq_tree::dep_tracker> ac(m, u, trail);
            auto eq_id = tree.register_facet<seq::eq_facet>(*root, m, u, tree.dep_mgr());
            auto deq_id = tree.register_facet<seq::deq_facet>(*root, m, u, tree.dep_mgr());
            auto arith_id = tree.register_facet<seq::solver_facet>(*root, m, u, backend);
            auto nc_id = tree.register_facet<seq::ncontains_facet>(*root, m, u, tree.dep_mgr());
            auto assumption_id = tree.register_facet<seq::assumption_facet>(*root, m, &tree.dep_mgr());
            auto stoi_id = tree.register_facet<seq::stoi_facet>(*root, m, u, a);
            seq_rewriter rw(m);
            auto mem_id = tree.register_facet<seq::mem_facet>(*root, m, u, tree.dep_mgr(), rw, ac);
            ac.set_eq_id(eq_id); ac.set_deq_id(deq_id); ac.set_arith_id(arith_id);
            ac.set_ncontains_id(nc_id); ac.set_assumption_id(assumption_id);
            ac.set_stoi_id(stoi_id); ac.set_mem_id(mem_id);
            tree.set_ambient_context(&ac);
            auto& deq = root->facet_as<seq::deq_facet>(deq_id);
            auto& assumptions = root->facet_as<seq::assumption_facet>(assumption_id);
            expr_ref x(m.mk_fresh_const("x", u.mk_string_sort()), m);
            expr_ref y(m.mk_fresh_const("y", u.mk_string_sort()), m);
            expr_ref_vector lhs(m), rhs(m);
            lhs.push_back(x); rhs.push_back(y);
            deq.add_disequation(lhs, rhs);
            seq::proof_tracker proofs(m, tree.dep_mgr());
            proofs.set_context_facts([](expr_ref_vector&) {});
            if (enabled) tree.set_proof_tracker(&proofs);
            tree.add_propagation_plugin(alloc(seq::deq_propagation, m, u));
            tree.add_completion_plugin(alloc(seq::model_completion_split, m, u));
            ENSURE(tree.solve() == stx::search_result::unknown);
            ENSURE(tree.get_stats().m_num_dfs_nodes >= 3);
            ENSURE(!proofs.get_proof() && !assumptions.model_completion_blocked());
            ENSURE(assumptions.assumptions().empty() && deq.disequations()[0].active());

            seq::model_completion_split split(m, u);
            seq::eq_tree::edge edge;
            bool has_more = false, committed = false;
            trail.push_scope();
            auto iter = split.split(*root, 0, edge, has_more, committed);
            ENSURE(iter && committed && assumptions.assumptions().size() == 2);
            trail.pop_scope(1);
            trail.push_scope();
            ENSURE(iter->next(edge) && assumptions.model_completion_blocked());
            ENSURE(assumptions.assumptions().empty() && deq.disequations()[0].active());
            trail_stack clone_trail;
            scoped_ptr<stx::facet_i> clone(assumptions.clone(clone_trail));
            ENSURE(static_cast<seq::assumption_facet*>(clone.get())->model_completion_blocked());
            auto blocked = split.split(*root, 0, edge, has_more, committed);
            ENSURE(!blocked && !committed && !has_more && !iter->next(edge));
            trail.pop_scope(1);
            ENSURE(!assumptions.model_completion_blocked());
            tree.add_propagation_plugin(alloc(seq::arith_propagation, m, u));
            tree.add_split_plugin(alloc(seq::deq_split, m, u));
            ENSURE(tree.solve() == stx::search_result::sat);
            ENSURE(!proofs.get_proof());
        }
    }

    static void tst_nseq_proof() {
        ast_manager m(ast_config{PGM_ENABLED});
        reg_decl_plugins(m);
        seq_util u(m);
        params_ref p;
        p.set_sym("string_solver", symbol("nseq"));
        solver_ref s = mk_smt_solver(m, p, symbol("QF_SLIA"));
        expr_ref x(m.mk_const("proof-x", u.mk_string_sort()), m);
        expr_ref y(m.mk_const("proof-y", u.mk_string_sort()), m);
        expr_ref a(u.str.mk_string(zstring("a")), m);
        expr_ref b(u.str.mk_string(zstring("b")), m);
        expr_ref xa(u.str.mk_concat(x, a), m);
        expr_ref by(u.str.mk_concat(b, y), m);
        expr_ref equation(m.mk_eq(xa, by), m);
        arith_util arithmetic(m);
        expr_ref length(u.str.mk_length(x), m);
        expr_ref zero(arithmetic.mk_int(0), m);
        expr_ref empty_length(m.mk_eq(length, zero), m);
        s->push();
        s->assert_expr(equation);
        s->assert_expr(empty_length);
        ENSURE(s->check_sat(0, nullptr) == l_false);
        proof_ref retained(s->get_proof(), m);
        ENSURE(retained && m.is_false(m.get_fact(retained)));
        ENSURE(count_seq_proofs(m, retained, symbol("seq-conflict")) > 0);
        ENSURE(count_seq_proofs(m, retained, symbol("seq-eq-substitute")) > 0);
        ENSURE(count_seq_proofs(m, retained, symbol("v:=eps")) > 0);
        ENSURE(count_seq_proofs(m, retained, symbol("v:=c.v'")) > 0);
        ptr_vector<proof> todo;
        obj_hashtable<proof> seen;
        todo.push_back(retained);
        bool connected_inputs = false;
        while (!todo.empty()) {
            proof* pr = todo.back();
            todo.pop_back();
            if (seen.contains(pr)) continue;
            seen.insert(pr);
            // A bridge to a core closure needs no premises.
            if (u.is_proof(pr) && pr->get_decl()->get_parameter(0).get_symbol() == symbol("seq-input"))
                connected_inputs = true;
            for (unsigned i = 0; i < m.get_num_parents(pr); ++i)
                todo.push_back(m.get_parent(pr, i));
        }
        ENSURE(connected_inputs);
        statistics st;
        s->collect_statistics(st);
        unsigned core_closures = 0;
        for (unsigned i = 0; i < st.size(); ++i)
            if (std::string(st.get_key(i)) == "nseq proof core closures")
                core_closures = st.get_uint_value(i);
        ENSURE(core_closures > 0);
        check_seq_proof_bridges(m, retained, "seq-input");
        check_seq_proof_bridges(m, retained, "seq-search", "seq");
        check_seq_proof_bridges(m, retained, "seq-split", "seq");
        check_complete_seq_proof(m, retained);
        s->pop(1);
        ENSURE(s->check_sat(0, nullptr) == l_true);
        ENSURE(count_seq_proofs(m, retained, symbol("seq-conflict")) > 0);
        s->assert_expr(equation);
        s->assert_expr(empty_length);
        ENSURE(s->check_sat(0, nullptr) == l_false);
        ENSURE(count_seq_proofs(m, s->get_proof(), symbol("seq-conflict")) > 0);
    }

    static bool has_repeated_argument(ast_manager& m, expr* fact) {
        ptr_vector<expr> todo;
        ast_mark visited;
        todo.push_back(fact);
        while (!todo.empty()) {
            expr* e = todo.back();
            todo.pop_back();
            if (!is_app(e) || visited.is_marked(e))
                continue;
            visited.mark(e, true);
            app* a = to_app(e);
            if (m.is_and(a) || m.is_or(a)) {
                obj_hashtable<expr> args;
                for (expr* arg : *a) {
                    if (args.contains(arg))
                        return true;
                    args.insert(arg);
                }
            }
            for (expr* arg : *a)
                todo.push_back(arg);
        }
        return false;
    }

    // In "a" ++ y = x, x = "b" ++ z, y != z, the literals of x = "b" ++ z
    // and y = z reach the conflict clause twice, and y != z is in two
    // facets. Conflict facts, their bridges and the search states list
    // each literal or fact once.
    static void tst_nseq_proof_repeats() {
        ast_manager m(ast_config{PGM_ENABLED});
        reg_decl_plugins(m);
        seq_util u(m);
        params_ref p;
        p.set_sym("string_solver", symbol("nseq"));
        solver_ref s = mk_smt_solver(m, p, symbol("QF_SLIA"));
        expr_ref x(m.mk_const("repeats-x", u.mk_string_sort()), m);
        expr_ref y(m.mk_const("repeats-y", u.mk_string_sort()), m);
        expr_ref z(m.mk_const("repeats-z", u.mk_string_sort()), m);
        expr_ref a(u.str.mk_string(zstring("a")), m);
        expr_ref b(u.str.mk_string(zstring("b")), m);
        expr_ref ay(u.str.mk_concat(a, y), m);
        expr_ref bz(u.str.mk_concat(b, z), m);
        expr_ref ay_x(m.mk_eq(ay, x), m);
        expr_ref x_bz(m.mk_eq(x, bz), m);
        expr_ref y_z(m.mk_eq(y, z), m);
        expr_ref y_ne_z(m.mk_not(y_z), m);
        s->assert_expr(ay_x);
        s->assert_expr(x_bz);
        s->assert_expr(y_ne_z);
        ENSURE(s->check_sat(0, nullptr) == l_false);
        proof_ref retained(s->get_proof(), m);
        ENSURE(retained && m.is_false(m.get_fact(retained)));
        ENSURE(count_seq_proofs(m, retained, symbol("seq-conflict")) > 0);
        ENSURE(count_seq_proofs(m, retained, symbol("seq-search")) > 0);
        ptr_vector<proof> todo;
        obj_hashtable<proof> seen;
        todo.push_back(retained);
        while (!todo.empty()) {
            proof* pr = todo.back();
            todo.pop_back();
            if (seen.contains(pr))
                continue;
            seen.insert(pr);
            if (u.is_proof(pr))
                ENSURE(!has_repeated_argument(m, m.get_fact(pr)));
            for (unsigned i = 0; i < m.get_num_parents(pr); ++i)
                todo.push_back(m.get_parent(pr, i));
        }
    }

    // In the extract axiom of substr(x, 1, len(x)), the conditions
    // |s| <= 0 and l <= 0 both become len(x) <= 0. The axiom instance
    // keeps both copies; the normalized clause lists the literal once.
    static void tst_nseq_axiom_repeats() {
        ast_manager m(ast_config{PGM_ENABLED});
        reg_decl_plugins(m);
        seq_util u(m);
        arith_util a(m);
        params_ref p;
        p.set_sym("string_solver", symbol("nseq"));
        solver_ref s = mk_smt_solver(m, p, symbol("QF_SLIA"));
        expr_ref x(m.mk_const("axiom-repeats-x", u.mk_string_sort()), m);
        expr_ref y(m.mk_const("axiom-repeats-y", u.mk_string_sort()), m);
        expr_ref one(a.mk_int(1), m);
        expr_ref two(a.mk_int(2), m);
        expr_ref len_x(u.str.mk_length(x), m);
        expr_ref tail(u.str.mk_substr(x, one, len_x), m);
        expr_ref empty(u.str.mk_empty(u.mk_string_sort()), m);
        expr_ref y_tail(m.mk_eq(y, tail), m);
        expr_ref y_empty(m.mk_eq(y, empty), m);
        expr_ref len_ge_2(a.mk_ge(len_x, two), m);
        s->assert_expr(y_tail);
        s->assert_expr(y_empty);
        s->assert_expr(len_ge_2);
        ENSURE(s->check_sat(0, nullptr) == l_false);
        proof_ref retained(s->get_proof(), m);
        ENSURE(retained && m.is_false(m.get_fact(retained)));
        unsigned repeated_instances = 0, normalized_repeats = 0;
        ptr_vector<proof> todo;
        obj_hashtable<proof> seen;
        todo.push_back(retained);
        while (!todo.empty()) {
            proof* pr = todo.back();
            todo.pop_back();
            if (seen.contains(pr))
                continue;
            seen.insert(pr);
            for (unsigned i = 0; i < m.get_num_parents(pr); ++i)
                todo.push_back(m.get_parent(pr, i));
            if (!u.is_proof(pr) || pr->get_decl()->get_parameter(0).get_symbol() != symbol("seq-axiom-normalize"))
                continue;
            proof* instance = m.get_parent(pr, 0);
            if (u.is_proof(instance) && instance->get_decl()->get_parameter(0).get_symbol() == symbol("seq-extract") &&
                has_repeated_argument(m, m.get_fact(instance))) {
                ++repeated_instances;
                if (has_repeated_argument(m, m.get_fact(pr)))
                    ++normalized_repeats;
            }
        }
        ENSURE(repeated_instances > 0);
        ENSURE(normalized_repeats == 0);
    }

    static void tst_stoi_reentrant_axioms(bool proofs = false) {
        ast_manager m(ast_config{proofs ? PGM_ENABLED : PGM_DISABLED});
        reg_decl_plugins(m);
        seq_util u(m);
        arith_util a(m);
        trail_stack trail;
        struct ambient : seq::null_ambient_context<seq::eq_tree::dep_tracker> {
            expr_ref_vector axioms;
            ambient(ast_manager& m, seq_util& u, trail_stack& trail) :
                null_ambient_context(m, u, trail), axioms(m) {}
            void add_axiom(expr_ref_vector const& clause, proof* pr = nullptr) override {
                ENSURE(clause.size() == 3);
                axioms.push_back(mk_or(clause));
                if (m.proofs_enabled()) {
                    ENSURE(pr && m.get_fact(pr) == axioms.back());
                    ENSURE(u.is_proof(pr) && pr->get_decl()->get_parameter(0).get_symbol() == symbol("seq-stoi-upper-bound"));
                }
            }
        } ac(m, u, trail);
        seq::stoi_facet facet(trail, m, u, a);
        expr_ref s(m.mk_const("reentrant-s", u.str.mk_string_sort()), m);
        expr_ref t(m.mk_const("reentrant-t", u.str.mk_string_sort()), m);
        expr_ref i(m.mk_const("reentrant-i", a.mk_int()), m);
        expr_ref zero(a.mk_int(0), m), one(a.mk_int(1), m);
        expr_ref at(u.str.mk_at(s, i), m);
        expr_ref part(u.str.mk_substr(t, zero, one), m);
        expr_ref x(u.str.mk_stoi(at), m), y(u.str.mk_stoi(part), m);
        trail.push_scope();
        facet.add_term(x);
        facet.add_term(y);
        expr_ref_vector registered(m);
        unsigned positional = 0;
        facet.set_instantiate([&](expr*, unsigned depth) {
            ENSURE(depth == 1);
            if (++positional != 1)
                return;
            for (unsigned j = 0; j < 64; ++j) {
                expr_ref fresh(m.mk_fresh_const("registered", u.str.mk_string_sort()), m);
                registered.push_back(u.str.mk_stoi(fresh));
                facet.add_term(registered.back());
            }
        });
        ENSURE(!facet.check_stoi_coherence(ac, true));
        ENSURE(ac.axioms.size() == 2 && positional == 2);
        ENSURE(facet.terms().size() == 66);
        ENSURE(facet.terms()[0].first == x && facet.terms()[0].second == 1);
        ENSURE(facet.terms()[1].first == y && facet.terms()[1].second == 1);
        ENSURE(facet.check_stoi_coherence(ac, true));
        ENSURE(ac.axioms.size() == 2);
        {
            trail_stack copy_trail;
            scoped_ptr<stx::facet_i> copy(facet.clone(copy_trail));
            auto& cloned = static_cast<seq::stoi_facet&>(*copy);
            ENSURE(cloned.check_stoi_coherence(ac, true));
            ENSURE(ac.axioms.size() == 2);
        }
        trail.pop_scope(1);
        ac.axioms.reset();
        ENSURE(facet.check_stoi_coherence(ac, true));
        ENSURE(ac.axioms.empty());
        ENSURE(facet.terms().empty());
    }

    static void tst_stoi_scheduling_bounds() {
        ast_manager m;
        reg_decl_plugins(m);
        seq_util u(m);
        arith_util a(m);
        trail_stack trail;
        struct ambient : seq::null_ambient_context<seq::eq_tree::dep_tracker> {
            unsigned queries = 0;
            ambient(ast_manager& m, seq_util& u, trail_stack& trail) :
                null_ambient_context(m, u, trail) {}
            bool lower_bound(expr*, rational& value, seq::eq_tree::dep_tracker&, bool track) override {
                ENSURE(!track);
                ++queries;
                value = rational(17);
                return true;
            }
            bool upper_bound(expr* e, rational& value, seq::eq_tree::dep_tracker& dep, bool track) override {
                return lower_bound(e, value, dep, track);
            }
        } ac(m, u, trail);
        seq::stoi_facet facet(trail, m, u, a);
        expr_ref s(m.mk_fresh_const("s", u.str.mk_string_sort()), m);
        expr_ref zero(a.mk_int(0), m), one(a.mk_int(1), m);
        expr_ref first(u.str.mk_at(s, zero), m), second(u.str.mk_at(s, one), m);
        expr_ref pair(u.str.mk_concat(first, second), m);
        expr_ref conversion(u.str.mk_stoi(pair), m);
        unsigned instantiated = 0;
        facet.set_instantiate([&](expr* e, unsigned depth) {
            ENSURE(e == conversion && depth == 2);
            ++instantiated;
        });
        facet.add_term(conversion);
        ENSURE(!facet.check_stoi_coherence(ac, true));
        ENSURE(ac.queries == 2 && instantiated == 1);
        ENSURE(facet.check_stoi_coherence(ac, true));
        ENSURE(instantiated == 1);
    }

    static void tst_ambient_fresh_vars() {
        ast_manager m;
        reg_decl_plugins(m);
        seq_util u(m);
        arith_util a(m);
        trail_stack trail;
        seq::null_ambient_context<seq::eq_tree::dep_tracker> ac(m, u, trail);
        sort* s = u.str.mk_string_sort();
        expr_ref x(m.mk_fresh_const("x", s), m);
        expr_ref y(m.mk_fresh_const("y", s), m);
        expr* one = ac.mk_fresh_var("test-left", s, { x });
        expr* pair = ac.mk_fresh_var("test-left", s, { x, y });
        ENSURE(is_uninterp_const(one) && one->get_sort() == s);
        ENSURE(to_app(one)->get_decl()->get_name().str().starts_with("test-left"));
        ENSURE(one == ac.mk_fresh_var("test-left", s, { x }));
        ENSURE(pair == ac.mk_fresh_var("test-left", s, { x, y }));
        ENSURE(one != pair);
        ENSURE(pair != ac.mk_fresh_var("test-right", s, { x, y }));
        ENSURE(pair != ac.mk_fresh_var("test-left", s, { y, x }));
        ENSURE(pair != ac.mk_fresh_var("test-left", s, { x, x }));
        expr* integer = ac.mk_fresh_var("test-left", a.mk_int(), { x, y });
        ENSURE(pair != integer && integer->get_sort() == a.mk_int());

        trail.push_scope();
        expr* scoped = ac.mk_fresh_var("test-scoped", s, { x, y });
        trail.pop_scope(1);
        expr* x_ptr = x.get(), *y_ptr = y.get();
        x.reset();
        y.reset();
        ENSURE(scoped == ac.mk_fresh_var("test-scoped", s, { x_ptr, y_ptr }));
        ENSURE(pair == ac.mk_fresh_var("test-left", s, { x_ptr, y_ptr }));

        seq::eq_tree tree(trail, m.limit());
        auto* root = tree.mk_root();
        seq::ambient_ref<seq::eq_tree::node, seq::eq_tree::dep_tracker> ref(*root, ac);
        ENSURE(pair == ref.mk_fresh_var("test-left", s, { x_ptr, y_ptr }));
    }

    struct eq_approx_fixture {
        struct context : seq::null_ambient_context<seq::eq_tree::dep_tracker> {
            theory_seq_params params;
            context(ast_manager& m, seq_util& u, trail_stack& trail) :
                null_ambient_context(m, u, trail) {}
            theory_seq_params const& fparams() const override { return params; }
        };
        ast_manager m;
        seq_util u;
        arith_util a;
        seq_rewriter rw;
        trail_stack trail;
        context ac;
        seq::eq_tree tree;
        seq::eq_tree::node* root;
        stx::facet_id eq_id, mem_id;
        seq::eq_approx_split approx;

        static ast_manager& init(ast_manager& m) { reg_decl_plugins(m); return m; }
        eq_approx_fixture(unsigned max_states = 1u << 12) :
            u(init(m)), a(m), rw(m), ac(m, u, trail), tree(trail, m.limit()),
            root(tree.mk_root()),
            eq_id(tree.register_facet<seq::eq_facet>(*root, m, u, tree.dep_mgr())),
            mem_id(tree.register_facet<seq::mem_facet>(*root, m, u, tree.dep_mgr(), rw, ac)),
            approx(m, u, rw, max_states) {
            ac.set_eq_id(eq_id);
            ac.set_mem_id(mem_id);
            ac.params.m_seq_eq_approx = true;
            tree.set_ambient_context(&ac);
        }
        seq::eq_facet& eqs() { return root->facet_as<seq::eq_facet>(eq_id); }
        seq::mem_facet& mems() { return root->facet_as<seq::mem_facet>(mem_id); }
        expr_ref var(char const* name) {
            return expr_ref(m.mk_fresh_const(name, u.str.mk_string_sort()), m);
        }
        expr_ref word(char const* value) {
            return expr_ref(u.re.mk_to_re(u.str.mk_string(value)), m);
        }
        void add(expr* term, expr* regex, unsigned dep) {
            mems().add(seq::str_mem(m, term, seq::view::membership(regex, m), tree.dep_mgr().mk_leaf(dep)));
        }
        bool refuted() {
            root->clear_status();
            seq::eq_tree::edge edge;
            bool more = true, committed = true;
            ENSURE(!approx.split(*root, 0, edge, more, committed));
            ENSURE(!more && !committed);
            return root->is_conflict();
        }
    };

    static void tst_eq_approx_memberships() {
        eq_approx_fixture f;
        expr_ref x = f.var("x"), y = f.var("y"), p = f.var("p"), q = f.var("q"), z = f.var("z");
        expr_ref at(f.u.str.mk_string("@"), f.m), colon(f.u.str.mk_string(":"), f.m);
        expr* lhs_args[] = { x, at, y };
        expr* rhs_args[] = { p, colon, q };
        expr_ref lhs(f.u.str.mk_concat(3, lhs_args, x->get_sort()), f.m);
        expr_ref rhs(f.u.str.mk_concat(3, rhs_args, x->get_sort()), f.m);
        f.eqs().add_equation(lhs, rhs, f.tree.dep_mgr().mk_leaf(1));
        expr_ref a = f.word("a"), b = f.word("b"), c = f.word("c");
        expr_ref as(f.u.re.mk_star(a), f.m), bs(f.u.re.mk_star(b), f.m), cs(f.u.re.mk_star(c), f.m);
        f.add(x, as, 2);
        f.add(y, bs, 3);
        f.add(z, cs, 4);
        f.ac.params.m_seq_eq_approx = false;
        ENSURE(!f.refuted());
        f.ac.params.m_seq_eq_approx = true;
        ENSURE(f.refuted());
        auto& dm = f.tree.dep_mgr();
        for (unsigned dep : {1u, 2u, 3u})
            ENSURE(dm.contains(f.root->conflict_dep(), dep));
        ENSURE(!dm.contains(f.root->conflict_dep(), 4));
    }

    static void tst_eq_approx_conjunctive_views() {
        eq_approx_fixture f;
        expr_ref x = f.var("x"), y = f.var("y");
        expr_ref a = f.word("a"), b = f.word("b"), c = f.word("c");
        expr_ref ab(f.u.re.mk_union(a, b), f.m);
        expr_ref ac(f.u.re.mk_union(a, c), f.m);
        expr_ref bc(f.u.re.mk_union(b, c), f.m);
        f.eqs().add_equation(x, y, f.tree.dep_mgr().mk_leaf(1));
        f.add(x, ab, 2);
        f.add(y, bc, 3);
        ENSURE(!f.refuted());
        f.add(x, ac, 4);
        ENSURE(f.refuted());
        for (unsigned dep : {1u, 2u, 3u, 4u})
            ENSURE(f.tree.dep_mgr().contains(f.root->conflict_dep(), dep));
    }

    static void tst_eq_approx_scopes() {
        eq_approx_fixture f;
        expr_ref x = f.var("x"), b(f.u.str.mk_string("b"), f.m);
        expr_ref a = f.word("a");
        expr_ref as(f.u.re.mk_star(a), f.m);
        f.eqs().add_equation(x, b, f.tree.dep_mgr().mk_leaf(1));
        ENSURE(!f.refuted());
        f.trail.push_scope();
        f.add(x, as, 2);
        ENSURE(f.refuted());
        f.trail.pop_scope(1);
        ENSURE(!f.refuted());
        f.trail.push_scope();
        f.add(x, as, 3);
        f.mems().remove(f.mems().memberships().size() - 1);
        ENSURE(!f.refuted());
        f.trail.pop_scope(1);
        ENSURE(!f.refuted());
        f.trail.push_scope();
        f.add(x, as, 4);
        f.eqs().remove_equation_trailed(0);
        ENSURE(!f.refuted());
        f.trail.pop_scope(1);
        ENSURE(!f.refuted());
    }

    static void tst_eq_approx_unsupported_views() {
        eq_approx_fixture f;
        expr_ref x = f.var("x"), a(f.u.str.mk_string("a"), f.m);
        f.eqs().add_equation(x, a);
        expr_ref ab = f.word("ab"), b = f.word("b");
        f.mems().add(seq::str_mem(f.m, x, seq::view::reach(ab, b, f.m)));
        ENSURE(!f.refuted()); // The reach language is {"a"}, not {"ab"}.
        expr_ref r(f.m.mk_fresh_const("R", ab->get_sort()), f.m);
        ENSURE(!f.u.re.is_ground(r));
        f.add(x, r, 1);
        ENSURE(!f.refuted());
        expr_ref y = f.var("y");
        expr_ref symbolic(f.u.re.mk_to_re(y), f.m);
        ENSURE(!f.u.re.is_ground(symbolic));
        f.add(x, symbolic, 2);
        ENSURE(!f.refuted());
    }

    static void tst_eq_approx_generic_sequences() {
        eq_approx_fixture f;
        sort_ref seq_sort(f.u.str.mk_seq(f.a.mk_int()), f.m);
        expr_ref x(f.m.mk_fresh_const("x", seq_sort), f.m);
        expr_ref zero(f.u.str.mk_unit(f.a.mk_int(0)), f.m);
        expr_ref one(f.u.str.mk_unit(f.a.mk_int(1)), f.m);
        expr_ref regex(f.u.re.mk_to_re(zero), f.m);
        f.eqs().add_equation(x, one, f.tree.dep_mgr().mk_leaf(1));
        f.add(x, regex, 2);
        ENSURE(f.refuted());
        ENSURE(f.tree.dep_mgr().contains(f.root->conflict_dep(), 2));
        f.trail.push_scope();
        f.eqs().remove_equation_trailed(0);
        expr_ref empty(f.u.str.mk_empty(seq_sort), f.m);
        f.eqs().add_equation(empty, zero);
        ENSURE(f.refuted());
        f.trail.pop_scope(1);
    }

    static void tst_eq_approx_symbolic_predicate() {
        eq_approx_fixture f;
        sort* elem_sort = f.a.mk_int();
        sort_ref seq_sort(f.u.str.mk_seq(elem_sort), f.m);
        expr_ref x(f.m.mk_fresh_const("x", seq_sort), f.m);
        expr_ref p(f.m.mk_fresh_const("p", elem_sort), f.m);
        expr_ref q(f.m.mk_fresh_const("q", elem_sort), f.m);
        expr_ref v(f.m.mk_var(0, elem_sort), f.m);
        expr_ref vp(f.m.mk_eq(v, p), f.m), vq(f.m.mk_eq(v, q), f.m);
        expr_ref body(f.m.mk_and(vp, vq), f.m);
        symbol name("v");
        expr_ref pred(f.m.mk_lambda(1, &elem_sort, &name, body), f.m);
        expr_ref regex(f.u.re.mk_of_pred(pred), f.m);
        ENSURE(f.u.re.is_ground(regex)); // The regex-info flag does not inspect predicates.
        expr_ref zero(f.u.str.mk_unit(f.a.mk_int(0)), f.m);
        f.eqs().add_equation(x, zero);
        f.add(x, regex, 1);
        ENSURE(!f.refuted()); // p = q = 0 is consistent.
    }

    static void tst_eq_approx_budget() {
        eq_approx_fixture f(0);
        expr_ref x = f.var("x"), b(f.u.str.mk_string("b"), f.m);
        expr_ref a = f.word("a");
        f.eqs().add_equation(x, b);
        f.add(x, a, 1);
        ENSURE(!f.refuted());
    }

    static expr_ref mk_unit_char(ast_manager& m, seq_util& u, char ch) {
        return expr_ref(u.str.mk_unit(u.str.mk_char(static_cast<unsigned>(ch))), m);
    }

    // deq_facet::add_disequation only takes token vectors (no expr*/expr*
    // convenience overload); tests that build a disequation from whole
    // terms go through get_concat_units themselves.
    static expr_ref_vector mk_toks(seq_util& u, ast_manager& m, expr* e) {
        expr_ref_vector ts(m);
        u.str.get_concat_units(e, ts);
        return ts;
    }

    stx::search_result solve_eq(ast_manager& m, seq_util& u, expr* lhs, expr* rhs, unsigned max_depth = 12) {
        trail_stack tr;
        arith_util a(m);
        seq::eq_tree tree(tr, m.limit());
        auto* root = tree.mk_root();
        seq::sub_solver solver(m, a, tree.dep_mgr());
        stx::facet_id id = tree.register_facet<seq::eq_facet>(*root, m, u, tree.dep_mgr());
        stx::facet_id arith_id = tree.register_facet<seq::solver_facet>(*root, m, u, solver);
        stx::facet_id assumption_id = tree.register_facet<seq::assumption_facet>(*root, m);
        root->facet_as<seq::eq_facet>(id).add_equation(lhs, rhs);

        seq::null_ambient_context<seq::eq_tree::dep_tracker> ac(m, u, tr);
        ac.set_eq_id(id);
        ac.set_arith_id(arith_id);
        ac.set_assumption_id(assumption_id);
        tree.set_ambient_context(&ac);

        tree.add_propagation_plugin(alloc(seq::eq_propagation, m, u));
        tree.add_propagation_plugin(alloc(seq::arith_propagation, m, u));
        tree.add_split_plugin(alloc(seq::word_eq_split, m, u));

        tree.set_max_search_depth(max_depth);
        return tree.solve();
    }

    static void tst_element_equality_substitution() {
        ast_manager m;
        reg_decl_plugins(m);
        seq_util u(m);
        arith_util a(m);
        expr_ref_vector values(m), alternatives(m);
        values.push_back(a.mk_int(1));
        alternatives.push_back(a.mk_int(2));
        values.push_back(m.mk_true());
        alternatives.push_back(m.mk_false());
        values.push_back(u.str.mk_char('a'));
        alternatives.push_back(u.str.mk_char('b'));
        values.push_back(u.str.mk_string("US"));
        alternatives.push_back(u.str.mk_string("AE"));
        for (unsigned i = 0; i < values.size(); ++i) {
            trail_stack trail;
            seq::eq_tree tree(trail, m.limit());
            auto* root = tree.mk_root();
            seq::sub_solver solver(m, a, tree.dep_mgr());
            auto eq_id = tree.register_facet<seq::eq_facet>(*root, m, u, tree.dep_mgr());
            auto arith_id = tree.register_facet<seq::solver_facet>(*root, m, u, solver);
            auto assumption_id = tree.register_facet<seq::assumption_facet>(*root, m);
            seq::null_ambient_context<seq::eq_tree::dep_tracker> ac(m, u, trail);
            ac.set_eq_id(eq_id);
            ac.set_arith_id(arith_id);
            ac.set_assumption_id(assumption_id);
            seq_rewriter seq_rw(m);
            auto mem_id = tree.register_facet<seq::mem_facet>(*root, m, u, tree.dep_mgr(), seq_rw, ac);
            ac.set_mem_id(mem_id);
            tree.set_ambient_context(&ac);
            auto& ef = root->facet_as<seq::eq_facet>(eq_id);
            auto& mf = root->facet_as<seq::mem_facet>(mem_id);
            auto& dm = tree.dep_mgr();
            seq::eq_propagation propagation(m, u);
            expr_ref c(m.mk_fresh_const("c", values.get(i)->get_sort()), m);
            expr_ref d(m.mk_fresh_const("d", values.get(i)->get_sort()), m);
            expr_ref uc(u.str.mk_unit(c), m), ud(u.str.mk_unit(d), m);
            expr_ref unit(u.str.mk_unit(values.get(i)), m);
            expr_ref other(u.str.mk_unit(alternatives.get(i)), m);
            expr_ref x(m.mk_fresh_const("x", unit->get_sort()), m);
            expr_ref rhs(u.str.mk_concat(uc, unit), m);
            expr_ref expected(u.str.mk_concat(unit, unit), m);
            expr_ref regex(u.re.mk_to_re(expected), m);
            mf.add(seq::str_mem(m, x, seq::view::membership(regex, m), dm.mk_leaf(23)));
            ef.add_equation(x, rhs, dm.mk_leaf(11));
            trail.push_scope();
            ef.add_equation(uc, unit, dm.mk_leaf(7));
            ENSURE(propagation.propagate(*root) != stx::simplify_result::conflict);
            expr_ref_vector tokens(m);
            seq::eq_tree::dep_tracker dep = nullptr;
            ef.eliminate(mk_toks(u, m, x), tokens, &dep);
            expr_ref actual(u.str.mk_concat(tokens, x->get_sort()), m);
            expr_ref equal(m.mk_eq(actual, expected), m);
            th_rewriter rw(m);
            rw(equal);
            ENSURE(m.is_true(equal));
            ENSURE(dm.contains(dep, 7) && dm.contains(dep, 11));
            auto const& membership = mf.memberships().back();
            ENSURE(membership.active());
            actual = u.str.mk_concat(membership.m_str, x->get_sort());
            equal = m.mk_eq(actual, expected);
            rw(equal);
            ENSURE(m.is_true(equal));
            for (unsigned id : {7u, 11u, 23u})
                ENSURE(dm.contains(membership.m_dep, id));
            trail.pop_scope(1);
            ef.eliminate(x, tokens);
            ENSURE(tokens.size() == 1 && tokens[0] == x);
            ENSURE(mf.memberships()[0].m_str.size() == 1 && mf.memberships()[0].m_str.get(0) == x);

            trail.push_scope();
            expr_ref left(u.str.mk_concat(uc, ud), m);
            expr_ref right(u.str.mk_concat(ud, uc), m);
            ef.add_equation(left, right, dm.mk_leaf(13));
            ENSURE(propagation.propagate(*root) != stx::simplify_result::conflict);
            expr_ref_vector lhs(m), rhs_tokens(m);
            ef.eliminate(uc, lhs);
            ef.eliminate(ud, rhs_tokens);
            ENSURE(lhs == rhs_tokens);
            trail.pop_scope(1);

            trail.push_scope();
            left = u.str.mk_concat(uc, unit);
            right = u.str.mk_concat(other, uc);
            ef.add_equation(left, right, dm.mk_leaf(17));
            ENSURE(propagation.propagate(*root) == stx::simplify_result::conflict);
            ENSURE(dm.contains(root->conflict_dep(), 17));
            // The clash is between the split-off element equations, which
            // the equation at its index does not keep.
            ENSURE(root->is_uncacheable());
            trail.pop_scope(1);
            root->clear_status();
            expr_ref number(m.mk_fresh_const("number", a.mk_int()), m);
            expr_ref itos(u.str.mk_itos(number), m);
            expr_ref one(u.str.mk_string("1"), m);
            trail.push_scope();
            ef.add_equation(itos, one, dm.mk_leaf(19));
            stx::simplify_result result;
            do {
                result = propagation.propagate(*root);
                ENSURE(result != stx::simplify_result::conflict);
            }
            while (result == stx::simplify_result::proceed);
            ENSURE(ef.is_satisfied());
            expr_ref numeral(a.mk_int(1), m);
            expr_ref numeric_eq(m.mk_eq(number, numeral), m);
            ENSURE(root->facet_as<seq::solver_facet>(arith_id).implies(numeric_eq, &dep) == l_true);
            ENSURE(dm.contains(dep, 19));
            dep = nullptr;
            ENSURE(ef.get_subst(itos, tokens, &dep));
            ENSURE(tokens == mk_toks(u, m, one));
            ENSURE(dm.contains(dep, 19));
            trail.pop_scope(1);
            ENSURE(!ef.get_subst(itos, tokens));
        }
    }

    // A substitution recorded at an outer scope is not among the reading
    // node's equations: reading it counts as a hidden entailment.
    static void tst_subst_log_hidden_reads() {
        ast_manager m;
        reg_decl_plugins(m);
        seq_util u(m);
        trail_stack tr;
        seq::eq_tree tree(tr, m.limit());
        auto* root = tree.mk_root();
        auto eq_id = tree.register_facet<seq::eq_facet>(*root, m, u, tree.dep_mgr());
        auto& ef = root->facet_as<seq::eq_facet>(eq_id);
        seq::subst_sink_i& sink = ef;
        sort* s = u.str.mk_string_sort();
        expr_ref x(m.mk_fresh_const("x", s), m), y(m.mk_fresh_const("y", s), m);
        expr_ref_vector repl(m), out(m);
        repl.push_back(y);
        tr.push_scope();
        sink.apply_subst(x, repl, nullptr);
        ENSURE(ef.get_subst(x, out) && ef.num_hidden_entailments() == 0);
        tr.push_scope();
        ENSURE(ef.get_subst(x, out) && ef.num_hidden_entailments() == 1);
        ENSURE(!ef.get_subst(y, out) && ef.num_hidden_entailments() == 1);
        tr.pop_scope(2);
        ENSURE(!ef.get_subst(x, out));
    }

    static void tst_word_eq_positional_bound(bool overlap, bool symbolic = false, bool deferred = false) {
        ast_manager m;
        reg_decl_plugins(m);
        seq_util u(m);
        arith_util a(m);
        trail_stack tr;
        seq::eq_tree tree(tr, m.limit());
        auto* root = tree.mk_root();
        seq::sub_solver solver(m, a, tree.dep_mgr());
        auto eq_id = tree.register_facet<seq::eq_facet>(*root, m, u, tree.dep_mgr());
        auto arith_id = tree.register_facet<seq::solver_facet>(*root, m, u, solver);
        seq::null_ambient_context<seq::eq_tree::dep_tracker> ac(m, u, tr);
        ac.set_eq_id(eq_id);
        ac.set_arith_id(arith_id);
        tree.set_ambient_context(&ac);
        auto& ef = root->facet_as<seq::eq_facet>(eq_id);
        auto& sf = root->facet_as<seq::solver_facet>(arith_id);
        sort* s = u.str.mk_string_sort();
        expr_ref x(m.mk_fresh_const("x", s), m), y(m.mk_fresh_const("y", s), m);
        expr_ref z(m.mk_fresh_const("z", s), m), p(m.mk_fresh_const("p", s), m);
        expr_ref q(m.mk_fresh_const("q", s), m), r(m.mk_fresh_const("r", s), m);
        expr_ref decoy_l(u.str.mk_concat(p, q), m), decoy_r(u.str.mk_concat(r, z), m);
        expr_ref block(u.str.mk_string("a"), m);
        expr_ref delim(u.str.mk_string(overlap ? "a" : "b"), m);
        if (symbolic) {
            expr_ref c(m.mk_fresh_const("c", u.mk_char_sort()), m);
            delim = u.str.mk_unit(c);
        }
        expr_ref left_inner(u.str.mk_concat(x, block), m), right_inner(u.str.mk_concat(y, delim), m);
        expr_ref lhs(u.str.mk_concat(left_inner, z), m), rhs(u.str.mk_concat(right_inner, r), m);
        if (deferred)
            ef.add_equation(decoy_l, decoy_r, tree.dep_mgr().mk_leaf(3));
        ef.add_equation(lhs, rhs, tree.dep_mgr().mk_leaf(7));
        if (!deferred)
            ef.add_equation(decoy_l, decoy_r, tree.dep_mgr().mk_leaf(3));
        expr_ref ly(u.str.mk_length(y), m), lx(u.str.mk_length(x), m);
        expr_ref different(m.mk_not(m.mk_eq(lx, ly)), m);
        for (auto const& eq : ef.equations())
            sf.add_length_constraint(eq.m_lhs, eq.m_rhs, eq.m_dep);
        seq::eq_propagation prop(m, u);
        tr.push_scope();
        prop.propagate(*root);
        seq::eq_tree::dep_tracker dep = nullptr;
        if (overlap || symbolic || deferred) {
            ENSURE(sf.implies(different, &dep) != l_true);
        }
        else {
            ENSURE(sf.implies(different, &dep) == l_true);
            ENSURE(tree.dep_mgr().contains(dep, 7));
            ENSURE(!tree.dep_mgr().contains(dep, 3));
        }
        tr.pop_scope(1);
        ENSURE(sf.implies(different, &dep) != l_true);
    }

    static void tst_word_eq_proved_length_alignment(bool suffix = false, bool symbolic = false, bool compound = false, bool interpreted_tail = false) {
        ast_manager m;
        reg_decl_plugins(m);
        seq_util u(m);
        arith_util a(m);
        trail_stack tr;
        seq::eq_tree tree(tr, m.limit());
        auto* root = tree.mk_root();
        seq::sub_solver solver(m, a, tree.dep_mgr());
        auto eq_id = tree.register_facet<seq::eq_facet>(*root, m, u, tree.dep_mgr());
        auto arith_id = tree.register_facet<seq::solver_facet>(*root, m, u, solver);
        auto assumption_id = tree.register_facet<seq::assumption_facet>(*root, m);
        seq::null_ambient_context<seq::eq_tree::dep_tracker> ac(m, u, tr);
        ac.set_eq_id(eq_id);
        ac.set_arith_id(arith_id);
        ac.set_assumption_id(assumption_id);
        tree.set_ambient_context(&ac);
        auto& ef = root->facet_as<seq::eq_facet>(eq_id);
        auto& sf = root->facet_as<seq::solver_facet>(arith_id);
        sort* s = u.str.mk_string_sort();
        expr_ref x(m.mk_fresh_const("x", s), m), y = mk_unit_char(m, u, 'a');
        expr_ref p(m.mk_fresh_const("p", s), m), q(m.mk_fresh_const("q", s), m);
        if (interpreted_tail) {
            expr_ref source(m.mk_fresh_const("s", s), m);
            expr_ref one(a.mk_int(1), m), length(u.str.mk_length(source), m);
            expr_ref rest(a.mk_sub(length, one), m);
            p = u.str.mk_substr(source, one, rest);
        }
        if (compound) {
            expr* args[] = { p };
            x = u.mk_skolem(symbol("test.fragment"), 1, args, s);
        }
        if (symbolic) {
            expr* ch = nullptr;
            VERIFY(u.str.is_unit(y, ch));
            expr_ref value(m.mk_fresh_const("c", ch->get_sort()), m);
            y = u.str.mk_unit(value);
        }
        expr_ref lhs(u.str.mk_concat(x, p), m), rhs(u.str.mk_concat(y, q), m);
        if (suffix) {
            expr_ref k(m.mk_fresh_const("k", a.mk_int()), m);
            expr_ref ca(u.str.mk_string("a"), m), cb(u.str.mk_string("b"), m);
            expr_ref pa(u.str.mk_power(ca, k), m), pb(u.str.mk_power(cb, k), m);
            lhs = u.str.mk_concat(pa, x);
            rhs = u.str.mk_concat(pb, y);
        }
        ef.add_equation(lhs, rhs, tree.dep_mgr().mk_leaf(7));
        expr_ref lx(u.str.mk_length(x), m);
        expr_ref one(a.mk_int(1), m);
        sf.add_constraint(a.mk_ge(lx, one));
        seq::word_eq_split split(m, u);

        rational xv;
        ENSURE(sf.value(lx, xv) && xv.is_one());
        tr.push_scope();
        seq::eq_tree::edge model_edge;
        bool model_more = false, model_committed = false;
        auto model_it = split.split(*root, 0, model_edge, model_more, model_committed);
        ENSURE(model_it && model_committed);
        expr_ref_vector repl(m);
        ENSURE(ef.get_subst(x, repl) && repl.empty());
        tr.pop_scope(1);

        tr.push_scope();
        expr_ref c = mk_unit_char(m, u, 'a');
        expr_ref left_part(suffix ? ef.equations()[0].m_lhs[0] : p.get(), m);
        expr_ref right_part(suffix ? ef.equations()[0].m_rhs[0] : q.get(), m);
        expr_ref other_lhs(u.str.mk_concat(left_part, c), m), other_rhs(u.str.mk_concat(c, right_part), m);
        ef.add_equation(other_lhs, other_rhs, tree.dep_mgr().mk_leaf(9));
        auto const& first = ef.equations()[0];
        auto const& second = ef.equations()[1];
        sf.add_length_constraint(first.m_lhs, first.m_rhs, first.m_dep);
        sf.add_length_constraint(second.m_lhs, second.m_rhs, second.m_dep);
        seq::eq_tree::edge edge;
        bool more = false, committed = false;
        expr_ref length_one(m.mk_eq(lx, one), m);
        seq::eq_tree::dep_tracker dep = nullptr;
        ENSURE(sf.implies(length_one, &dep) == l_true);
        unsigned_vector deps;
        tree.dep_mgr().linearize(dep, deps);
        ENSURE(deps.contains(7) && deps.contains(9));
        tr.push_scope();
        auto it = split.split(*root, 0, edge, more, committed);
        if (compound || interpreted_tail) {
            ENSURE(it && committed);
            ENSURE(ef.get_subst(x, repl) && repl.empty());
            tr.pop_scope(2);
            return;
        }
        ENSURE(!it && more && committed);
        dep = nullptr;
        ENSURE(ef.get_subst(x, repl, &dep));
        ENSURE(repl.size() == 1 && repl[0] == y);
        deps.reset();
        tree.dep_mgr().linearize(dep, deps);
        ENSURE(deps.contains(7) && deps.contains(9));
        tr.pop_scope(1);
        repl.reset();
        ENSURE(!ef.get_subst(x, repl));
        ENSURE((suffix ? ef.equations()[0].m_lhs.back() : ef.equations()[0].m_lhs[0]) == x);

        tr.pop_scope(1);
        tr.push_scope();
        it = split.split(*root, 0, edge, more, committed);
        ENSURE(it && committed);
        repl.reset();
        ENSURE(ef.get_subst(x, repl) && repl.empty());
        ENSURE(sf.has_conflict());
        tr.pop_scope(1);
    }

    static void tst_word_eq_finite_priority(bool reverse = false) {
        ast_manager m;
        reg_decl_plugins(m);
        seq_util u(m);
        arith_util a(m);
        trail_stack tr;
        seq::eq_tree tree(tr, m.limit());
        auto* root = tree.mk_root();
        seq::sub_solver solver(m, a, tree.dep_mgr());
        auto eq_id = tree.register_facet<seq::eq_facet>(*root, m, u, tree.dep_mgr());
        auto arith_id = tree.register_facet<seq::solver_facet>(*root, m, u, solver);
        auto assumption_id = tree.register_facet<seq::assumption_facet>(*root, m);
        seq::null_ambient_context<seq::eq_tree::dep_tracker> ac(m, u, tr);
        ac.set_eq_id(eq_id);
        ac.set_arith_id(arith_id);
        ac.set_assumption_id(assumption_id);
        tree.set_ambient_context(&ac);
        auto& ef = root->facet_as<seq::eq_facet>(eq_id);
        auto& dm = tree.dep_mgr();
        sort* s = u.str.mk_string_sort();
        auto var = [&](char const* name) { return expr_ref(m.mk_fresh_const(name, s), m); };
        expr_ref p = var("p"), q = var("q"), r = var("r"), t = var("t");
        expr_ref x = var("x"), y = var("y"), z = var("z"), w = var("w");
        expr_ref v = var("v"), tail = var("tail");
        expr_ref pq(u.str.mk_concat(p, q), m), rt(u.str.mk_concat(r, t), m);
        expr_ref xy(u.str.mk_concat(x, y), m), zw(u.str.mk_concat(z, w), m);
        expr_ref vt(u.str.mk_concat(v, tail), m);
        expr_ref longer(u.str.mk_string("abc"), m), shorter(u.str.mk_string("ab"), m);
        ef.add_equation(pq, rt, dm.mk_leaf(3));
        ef.add_equation(reverse ? longer.get() : xy.get(), reverse ? xy.get() : longer.get(), dm.mk_leaf(7));
        tr.push_scope();
        ef.add_equation(reverse ? shorter.get() : zw.get(), reverse ? zw.get() : shorter.get(), dm.mk_leaf(9));
        ef.add_equation(vt, shorter, dm.mk_leaf(11));
        seq::word_eq_split split(m, u);
        seq::eq_tree::edge edge;
        bool more = false, committed = false;
        tr.push_scope();
        auto it = split.split(*root, 0, edge, more, committed);
        ENSURE(it && committed);
        unsigned sizes[] = { 0, 1, 3 };
        for (unsigned size : sizes) {
            expr_ref_vector repl(m);
            seq::eq_tree::dep_tracker dep = nullptr;
            ENSURE(ef.get_subst(z, repl, &dep) && repl.size() == size);
            ENSURE(dm.contains(dep, 9) && !dm.contains(dep, 3) && !dm.contains(dep, 7) && !dm.contains(dep, 11));
            ENSURE(!ef.get_subst(p, repl) && !ef.get_subst(x, repl) && !ef.get_subst(v, repl));
            tr.pop_scope(1);
            tr.push_scope();
            if (size != 3)
                ENSURE(it->next(edge));
        }
        ENSURE(!it->next(edge));
        tr.pop_scope(2);
        tr.push_scope();
        it = split.split(*root, 0, edge, more, committed);
        expr_ref_vector repl(m);
        seq::eq_tree::dep_tracker dep = nullptr;
        ENSURE(it && committed && ef.get_subst(x, repl, &dep) && repl.empty());
        ENSURE(dm.contains(dep, 7) && !dm.contains(dep, 9));
        ENSURE(!ef.get_subst(p, repl));
        tr.pop_scope(1);
    }

    static void tst_trivial_sat() {
        ast_manager m;
        reg_decl_plugins(m);
        seq_util u(m);
        sort* s = u.str.mk_string_sort();
        expr_ref lhs(u.str.mk_string(zstring("ab")), m);
        expr_ref rhs(u.str.mk_string(zstring("ab")), m);
        (void)s;
        ENSURE(solve_eq(m, u, lhs, rhs) == stx::search_result::sat);
    }

    static void tst_symbol_clash_unsat() {
        ast_manager m;
        reg_decl_plugins(m);
        seq_util u(m);
        expr_ref lhs(u.str.mk_string(zstring("ab")), m);
        expr_ref rhs(u.str.mk_string(zstring("ba")), m);
        ENSURE(solve_eq(m, u, lhs, rhs) == stx::search_result::unsat);
    }

    // X ++ "a" = "a" ++ X is satisfiable (e.g. X = epsilon), and reachable
    // via the Nielsen transformation in a single branch.
    static void tst_commute_sat() {
        ast_manager m;
        reg_decl_plugins(m);
        seq_util u(m);
        sort* s = u.str.mk_string_sort();
        expr_ref X(m.mk_fresh_const("X", s), m);
        expr_ref a(u.str.mk_string(zstring("a")), m);
        expr_ref lhs(u.str.mk_concat(X, a), m);
        expr_ref rhs(u.str.mk_concat(a, X), m);
        ENSURE(solve_eq(m, u, lhs, rhs) == stx::search_result::sat);
    }

    static void tst_model_completion_records_string_witness() {
        ast_manager m;
        reg_decl_plugins(m);
        scoped_rlimit limit(m.limit(), 1000000);
        seq_util u(m);
        arith_util a(m);
        sort* s = u.str.mk_string_sort();
        expr_ref X(m.mk_fresh_const("X", s), m);
        expr_ref T(m.mk_fresh_const("T", s), m);
        expr_ref K(m.mk_fresh_const("K", s), m);
        expr_ref nth0(u.str.mk_nth_i(X, a.mk_int(0)), m);
        expr_ref nth1(u.str.mk_nth_i(X, a.mk_int(1)), m);
        expr_ref unit0(u.str.mk_unit(nth0), m);
        expr_ref unit1(u.str.mk_unit(nth1), m);
        expr* rhs_args[3] = { unit0, unit1, T };
        expr_ref rhs(u.str.mk_concat(3, rhs_args, s), m);

        trail_stack tr;
        seq::eq_tree tree(tr, m.limit());
        auto* root = tree.mk_root();
        seq::sub_solver solver(m, a, tree.dep_mgr());
        stx::facet_id eq_id = tree.register_facet<seq::eq_facet>(*root, m, u, tree.dep_mgr());
        stx::facet_id deq_id = tree.register_facet<seq::deq_facet>(*root, m, u, tree.dep_mgr());
        stx::facet_id arith_id = tree.register_facet<seq::solver_facet>(*root, m, u, solver);
        stx::facet_id nc_id = tree.register_facet<seq::ncontains_facet>(*root, m, u, tree.dep_mgr());
        stx::facet_id assumption_id = tree.register_facet<seq::assumption_facet>(*root, m);
        stx::facet_id stoi_id = tree.register_facet<seq::stoi_facet>(*root, m, u, a);

        seq::null_ambient_context<seq::eq_tree::dep_tracker> ac(m, u, tr);
        seq_rewriter rw(m);
        stx::facet_id mem_id = tree.register_facet<seq::mem_facet>(*root, m, u, tree.dep_mgr(), rw, ac);
        ac.set_eq_id(eq_id);
        ac.set_deq_id(deq_id);
        ac.set_arith_id(arith_id);
        ac.set_ncontains_id(nc_id);
        ac.set_mem_id(mem_id);
        ac.set_assumption_id(assumption_id);
        ac.set_stoi_id(stoi_id);
        tree.set_ambient_context(&ac);

        auto& ef = root->facet_as<seq::eq_facet>(eq_id);
        auto& sf = root->facet_as<seq::solver_facet>(arith_id);
        auto& nf = root->facet_as<seq::ncontains_facet>(nc_id);
        auto& asf = root->facet_as<seq::assumption_facet>(assumption_id);
        ef.add_equation(X, rhs);
        sf.add_constraint(m.mk_eq(u.str.mk_length(X), a.mk_int(2)));
        sf.add_constraint(m.mk_eq(u.str.mk_length(T), a.mk_int(0)));
        expr_ref c0(u.str.mk_char('F'), m);
        expr_ref c1(u.str.mk_char(9), m);
        expr_ref e0(m.mk_eq(nth0, c0), m);
        expr_ref e1(m.mk_eq(nth1, c1), m);
        sf.add_constraint(e0);
        sf.add_constraint(e1);
        asf.add_assumption(e0, ac);
        asf.add_assumption(e1, ac);
        expr_ref comma(u.str.mk_string(zstring(",")), m);
        expr_ref equals(u.str.mk_string(zstring("=")), m);
        nf.add_ncontains(X, comma);
        nf.add_ncontains(K, equals);

        tree.add_propagation_plugin(alloc(seq::eq_propagation, m, u));
        tree.add_propagation_plugin(alloc(seq::arith_propagation, m, u));
        tree.add_propagation_plugin(alloc(seq::ncontains_propagation, m, u, a));
        tree.add_propagation_plugin(alloc(seq::mem_propagation, m, u, rw));
        tree.add_completion_plugin(alloc(seq::model_completion_split, m, u));

        ENSURE(tree.solve() == stx::search_result::sat);
        auto* snap = tree.sat_snapshot();
        ENSURE(snap != nullptr);
        auto const& assumptions = snap->facet_as<seq::assumption_facet>(assumption_id).assumptions();
        unsigned expected_codes[2] = { 'F', 9 };
        zstring expected(2, expected_codes);
        bool found = false;
        for (auto const& entry : assumptions) {
            expr* assumption = entry.first;
            expr* lhs = nullptr, *rhs_value = nullptr;
            zstring str;
            if (m.is_eq(assumption, lhs, rhs_value) && lhs == X && u.str.is_string(rhs_value, str) && str == expected) {
                found = true;
                break;
            }
        }
        ENSURE(found);
    }

    // Shared variable forced equal to two different constants.
    // Exercises Nielsen splitting and backtracking before reporting unsat.
    static void tst_branch_then_unsat(bool track_proofs = false) {
        ast_manager m(ast_config{track_proofs ? PGM_ENABLED : PGM_DISABLED});
        reg_decl_plugins(m);
        seq_util u(m);
        sort* s = u.str.mk_string_sort();
        expr_ref X(m.mk_fresh_const("X", s), m);
        expr_ref a(u.str.mk_string(zstring("a")), m);
        expr_ref b(u.str.mk_string(zstring("b")), m);

        trail_stack tr;
        arith_util au(m);

        seq::eq_tree tree(tr, m.limit());
        seq::proof_tracker proofs(m, tree.dep_mgr());
        proofs.set_context_facts([](expr_ref_vector&) {});
        if (track_proofs)
            tree.set_proof_tracker(&proofs);
        auto* root = tree.mk_root();
        seq::sub_solver solver(m, au, tree.dep_mgr());
        stx::facet_id id = tree.register_facet<seq::eq_facet>(*root, m, u, tree.dep_mgr());
        stx::facet_id arith_id = tree.register_facet<seq::solver_facet>(*root, m, u, solver);
        auto& f = root->facet_as<seq::eq_facet>(id);
        f.add_equation(X, a);
        f.add_equation(X, b);

        seq::null_ambient_context<seq::eq_tree::dep_tracker> ac(m, u, tr);
        ac.set_eq_id(id);
        ac.set_arith_id(arith_id);
        tree.set_ambient_context(&ac);

        tree.add_propagation_plugin(alloc(seq::eq_propagation, m, u));
        tree.add_propagation_plugin(alloc(seq::arith_propagation, m, u));
        tree.add_split_plugin(alloc(seq::word_eq_split, m, u));
        tree.set_max_search_depth(12);
        ENSURE(tree.solve() == stx::search_result::unsat);
        if (track_proofs) {
            proof_ref retained(proofs.get_proof(), m);
            ENSURE(retained);
            ENSURE(count_seq_proofs(m, retained, symbol("seq-eq-substitute")) > 0);
            ENSURE(count_seq_proofs(m, retained, symbol("seq-search")) > 0);
            ENSURE(tree.solve() == stx::search_result::unsat);
            ENSURE(count_seq_proofs(m, retained, symbol("seq-eq-substitute")) > 0);
        }
    }

    static void tst_depth_cutoff() {
        ast_manager m;
        reg_decl_plugins(m);
        seq_util u(m);
        sort* s = u.str.mk_string_sort();
        expr_ref X(m.mk_fresh_const("X", s), m);
        expr_ref Y(m.mk_fresh_const("Y", s), m);
        expr_ref lhs(u.str.mk_concat(X, Y), m);
        expr_ref rhs(u.str.mk_string(zstring("abc")), m);
        ENSURE(solve_eq(m, u, lhs, rhs, 0) == stx::search_result::depth_cutoff);
    }

    // A disequation between two distinct constants is immediately
    // discharged (proved satisfiable-distinct) with no branching needed.
    static void tst_deq_trivial_sat() {
        ast_manager m;
        reg_decl_plugins(m);
        seq_util u(m);
        expr_ref a(u.str.mk_string(zstring("a")), m);
        expr_ref b(u.str.mk_string(zstring("b")), m);

        trail_stack tr;

        seq::eq_tree tree(tr, m.limit());
        auto* root = tree.mk_root();
        stx::facet_id id = tree.register_facet<seq::deq_facet>(*root, m, u, tree.dep_mgr());
        root->facet_as<seq::deq_facet>(id).add_disequation(mk_toks(u, m, a), mk_toks(u, m, b));

        seq::null_ambient_context<seq::eq_tree::dep_tracker> ac(m, u, tr);
        ac.set_deq_id(id);
        tree.set_ambient_context(&ac);

        tree.add_propagation_plugin(alloc(seq::deq_propagation, m, u));
        tree.set_max_search_depth(4);
        ENSURE(tree.solve() == stx::search_result::sat);
    }

    static void tst_deq_unit_nonempty_sat() {
        ast_manager m;
        reg_decl_plugins(m);
        seq_util u(m);
        expr_ref a(u.str.mk_char('a'), m);
        expr_ref unit(u.str.mk_unit(a), m);
        expr_ref empty(u.str.mk_empty(u.str.mk_string_sort()), m);

        trail_stack tr;
        seq::eq_tree tree(tr, m.limit());
        auto* root = tree.mk_root();
        stx::facet_id id = tree.register_facet<seq::deq_facet>(*root, m, u, tree.dep_mgr());
        root->facet_as<seq::deq_facet>(id).add_disequation(mk_toks(u, m, unit), mk_toks(u, m, empty));

        seq::null_ambient_context<seq::eq_tree::dep_tracker> ac(m, u, tr);
        ac.set_deq_id(id);
        tree.set_ambient_context(&ac);
        tree.add_propagation_plugin(alloc(seq::deq_propagation, m, u));
        ENSURE(tree.solve() == stx::search_result::sat);
    }

    static void check_deq_empty_length(bool reverse, unsigned form) {
        ast_manager m;
        reg_decl_plugins(m);
        seq_util u(m);
        arith_util a(m);
        expr_ref x(m.mk_fresh_const("x", u.str.mk_string_sort()), m);
        expr_ref y(m.mk_fresh_const("y", u.str.mk_string_sort()), m);
        expr_ref len_y(u.str.mk_length(y), m);
        expr_ref prefix(mk_unit_char(m, u, 'a'));
        expr_ref_vector lhs(m), rhs(m), empty(m);
        if (form == 1 || form == 4) {
            lhs.push_back(prefix);
            rhs.push_back(prefix);
        }
        if (form == 2)
            lhs.push_back(x);
        rhs.push_back(y);
        if (form >= 3) {
            lhs.push_back(x);
            rhs.push_back(x);
        }

        trail_stack tr;
        seq::eq_tree tree(tr, m.limit());
        auto* root = tree.mk_root();
        seq::sub_solver solver(m, a, tree.dep_mgr());
        auto eq_id = tree.register_facet<seq::eq_facet>(*root, m, u, tree.dep_mgr());
        auto deq_id = tree.register_facet<seq::deq_facet>(*root, m, u, tree.dep_mgr());
        auto arith_id = tree.register_facet<seq::solver_facet>(*root, m, u, solver);
        seq::null_ambient_context<seq::eq_tree::dep_tracker> ac(m, u, tr);
        ac.set_eq_id(eq_id);
        ac.set_deq_id(deq_id);
        ac.set_arith_id(arith_id);
        tree.set_ambient_context(&ac);
        auto& df = root->facet_as<seq::deq_facet>(deq_id);
        auto& sf = root->facet_as<seq::solver_facet>(arith_id);
        auto const& original_lhs = reverse ? rhs : lhs;
        auto const& original_rhs = reverse ? lhs : rhs;
        df.add_disequation(original_lhs, original_rhs, tree.dep_mgr().mk_leaf(7));
        seq::deq_propagation prop(m, u);
        for (unsigned length : { 0u, 2u }) {
            tr.push_scope();
            expr_ref length_value(a.mk_int(length), m);
            sf.add_constraint(m.mk_eq(len_y, length_value), tree.dep_mgr().mk_leaf(9));
            if (form == 2)
                seq::broadcast_subst(*root, x, empty, tree.dep_mgr().mk_leaf(11));
            prop.propagate(*root);
            ENSURE(df.is_satisfied());
            if (length == 0) {
                ENSURE(sf.has_conflict());
                vector<unsigned, false> deps;
                tree.dep_mgr().linearize(sf.conflict_dep(), deps);
                ENSURE(std::find(deps.begin(), deps.end(), 7u) != deps.end());
                ENSURE(std::find(deps.begin(), deps.end(), 9u) != deps.end());
                if (form == 2)
                    ENSURE(std::find(deps.begin(), deps.end(), 11u) != deps.end());
            }
            else
                ENSURE(sf.is_satisfied());
            tr.pop_scope(1);
            auto const& dq = df.disequations()[0];
            ENSURE(dq.active());
            ENSURE(std::equal(dq.m_lhs.begin(), dq.m_lhs.end(), original_lhs.begin(), original_lhs.end()));
            ENSURE(std::equal(dq.m_rhs.begin(), dq.m_rhs.end(), original_rhs.begin(), original_rhs.end()));
            ENSURE(sf.is_satisfied());
        }
    }

    static void tst_deq_empty_length() {
        for (bool reverse : { false, true })
            for (unsigned form : { 0u, 1u, 2u, 3u, 4u })
                check_deq_empty_length(reverse, form);
    }

    static void tst_deq_disjoint_stars() {
        for (bool disjoint : { false, true }) {
            eq_approx_fixture f;
            expr_ref x = f.var("x"), y = f.var("y");
            expr_ref left = f.word("a"), right = f.word(disjoint ? "b" : "a");
            left = f.u.re.mk_star(left);
            right = f.u.re.mk_star(right);
            f.add(x, left, 11);
            f.add(y, right, 13);
            auto deq_id = f.tree.register_facet<seq::deq_facet>(*f.root, f.m, f.u, f.tree.dep_mgr());
            seq::sub_solver solver(f.m, f.a, f.tree.dep_mgr());
            auto arith_id = f.tree.register_facet<seq::solver_facet>(*f.root, f.m, f.u, solver);
            f.ac.set_deq_id(deq_id);
            f.ac.set_arith_id(arith_id);
            auto& df = f.root->facet_as<seq::deq_facet>(deq_id);
            auto& sf = f.root->facet_as<seq::solver_facet>(arith_id);
            df.add_disequation(mk_toks(f.u, f.m, x), mk_toks(f.u, f.m, y),
                              f.tree.dep_mgr().mk_leaf(7));
            f.trail.push_scope();
            expr_ref len_x(f.u.str.mk_length(x), f.m), len_y(f.u.str.mk_length(y), f.m);
            expr_ref zero(f.a.mk_int(0), f.m);
            sf.add_constraint(f.m.mk_eq(len_x, zero), f.tree.dep_mgr().mk_leaf(17));
            sf.add_constraint(f.m.mk_eq(len_y, zero), f.tree.dep_mgr().mk_leaf(19));
            seq::mem_propagation prop(f.m, f.u, f.rw);
            auto result = prop.propagate(*f.root);
            if (disjoint) {
                ENSURE(result == stx::simplify_result::conflict);
                ENSURE(df.is_satisfied());
                vector<unsigned, false> deps;
                f.tree.dep_mgr().linearize(sf.conflict_dep(), deps);
                for (unsigned dep : { 7u, 11u, 13u, 17u, 19u })
                    ENSURE(std::find(deps.begin(), deps.end(), dep) != deps.end());
            }
            else
                ENSURE(df.disequations()[0].active());
            f.trail.pop_scope(1);
            f.root->clear_status();
            ENSURE(df.disequations()[0].active());
            ENSURE(sf.is_satisfied());
        }
    }

    // A disequation between a constant and itself is an immediate
    // conflict (both sides prefix-strip to empty: forced equal).
    static void tst_deq_trivial_unsat() {
        ast_manager m;
        reg_decl_plugins(m);
        seq_util u(m);
        expr_ref a1(u.str.mk_string(zstring("a")), m);
        expr_ref a2(u.str.mk_string(zstring("a")), m);

        trail_stack tr;

        seq::eq_tree tree(tr, m.limit());
        auto* root = tree.mk_root();
        stx::facet_id id = tree.register_facet<seq::deq_facet>(*root, m, u, tree.dep_mgr());
        root->facet_as<seq::deq_facet>(id).add_disequation(mk_toks(u, m, a1), mk_toks(u, m, a2));

        seq::null_ambient_context<seq::eq_tree::dep_tracker> ac(m, u, tr);
        ac.set_deq_id(id);
        tree.set_ambient_context(&ac);

        tree.add_propagation_plugin(alloc(seq::deq_propagation, m, u));
        tree.set_max_search_depth(4);
        ENSURE(tree.solve() == stx::search_result::unsat);
    }

    // A substitution produced by eq_facet must propagate to deq_facet so
    // `X != "b"` is discharged after solving `X = "a"`.
    static void tst_deq_reacts_to_eq_branch_sat() {
        ast_manager m;
        reg_decl_plugins(m);
        seq_util u(m);
        sort* s = u.str.mk_string_sort();
        expr_ref X(m.mk_fresh_const("X", s), m);
        expr_ref a(u.str.mk_string(zstring("a")), m);
        expr_ref b(u.str.mk_string(zstring("b")), m);

        trail_stack tr;
        arith_util au(m);

        seq::eq_tree tree(tr, m.limit());
        auto* root = tree.mk_root();
        seq::sub_solver solver(m, au, tree.dep_mgr());
        stx::facet_id eq_id = tree.register_facet<seq::eq_facet>(*root, m, u, tree.dep_mgr());
        stx::facet_id deq_id = tree.register_facet<seq::deq_facet>(*root, m, u, tree.dep_mgr());
        stx::facet_id arith_id = tree.register_facet<seq::solver_facet>(*root, m, u, solver);
        root->facet_as<seq::eq_facet>(eq_id).add_equation(X, a);
        root->facet_as<seq::deq_facet>(deq_id).add_disequation(mk_toks(u, m, X), mk_toks(u, m, b));

        seq::null_ambient_context<seq::eq_tree::dep_tracker> ac(m, u, tr);
        ac.set_eq_id(eq_id);
        ac.set_deq_id(deq_id);
        ac.set_arith_id(arith_id);
        tree.set_ambient_context(&ac);

        tree.add_propagation_plugin(alloc(seq::eq_propagation, m, u));
        tree.add_propagation_plugin(alloc(seq::deq_propagation, m, u));
        tree.add_propagation_plugin(alloc(seq::arith_propagation, m, u));
        tree.add_split_plugin(alloc(seq::word_eq_split, m, u));
        tree.set_max_search_depth(12);
        ENSURE(tree.solve() == stx::search_result::sat);
    }

    // Symbolic char equality must substitute `c := 'a'`, reducing the
    // equation to `X = X`.
    static void tst_word_eq_split_char_eq_sat() {
        ast_manager m;
        reg_decl_plugins(m);
        seq_util u(m);
        sort* char_s = u.mk_char_sort();
        sort* s = u.str.mk_string_sort();
        expr_ref c(m.mk_fresh_const("c", char_s), m);
        expr_ref X(m.mk_fresh_const("X", s), m);
        expr_ref ca(u.mk_char('a'), m);
        expr_ref lhs(u.str.mk_concat(u.str.mk_unit(c), X), m);
        expr_ref rhs(u.str.mk_concat(u.str.mk_unit(ca), X), m);
        ENSURE(solve_eq(m, u, lhs, rhs) == stx::search_result::sat);
    }

    // Check that find_eq_split_point chooses the balanced interior split
    // for `[a, X, Y] = [X, a, Y]`, with zero padding.
    static void tst_eq_split_find_point() {
        ast_manager m;
        reg_decl_plugins(m);
        seq_util u(m);
        sort* s = u.str.mk_string_sort();
        expr_ref X(m.mk_fresh_const("X", s), m);
        expr_ref Y(m.mk_fresh_const("Y", s), m);
        expr_ref a(u.str.mk_string(zstring("a")), m);

        expr_ref_vector lhs(m), rhs(m);
        lhs.push_back(mk_unit_char(m, u, 'a')); lhs.push_back(X); lhs.push_back(Y);
        rhs.push_back(X); rhs.push_back(mk_unit_char(m, u, 'a')); rhs.push_back(Y);

        unsigned split_lhs = 0, split_rhs = 0;
        int padding = 0;
        bool found = seq::eq_split::find_eq_split_point(u, lhs, rhs, split_lhs, split_rhs, padding);
        ENSURE(found);
        ENSURE(split_lhs == 2);
        ENSURE(split_rhs == 2);
        ENSURE(padding == 0);
    }

    // No interior split exists for `[X] = [a]`.
    static void tst_eq_split_find_point_none() {
        ast_manager m;
        reg_decl_plugins(m);
        seq_util u(m);
        sort* s = u.str.mk_string_sort();
        expr_ref X(m.mk_fresh_const("X", s), m);
        expr_ref a(u.str.mk_string(zstring("a")), m);

        expr_ref_vector lhs(m), rhs(m);
        lhs.push_back(X);
        rhs.push_back(mk_unit_char(m, u, 'a'));

        unsigned split_lhs = 0, split_rhs = 0;
        int padding = 0;
        ENSURE(!seq::eq_split::find_eq_split_point(u, lhs, rhs, split_lhs, split_rhs, padding));
    }

    // Balanced interior split on `X ++ a ++ Y = Y ++ a ++ X` should make
    // progress and preserve satisfiability.
    static void tst_eq_split_progress_sat() {
        ast_manager m;
        reg_decl_plugins(m);
        seq_util u(m);
        arith_util a(m);
        sort* s = u.str.mk_string_sort();
        expr_ref X(m.mk_fresh_const("X", s), m);
        expr_ref Y(m.mk_fresh_const("Y", s), m);
        expr_ref ch(u.str.mk_string(zstring("a")), m);
        expr_ref lhs(u.str.mk_concat(u.str.mk_concat(X, ch), Y), m);
        expr_ref rhs(u.str.mk_concat(u.str.mk_concat(Y, ch), X), m);

        trail_stack tr;

        seq::eq_tree tree(tr, m.limit());
        auto* root = tree.mk_root();
        seq::sub_solver solver(m, a, tree.dep_mgr());
        stx::facet_id eq_id = tree.register_facet<seq::eq_facet>(*root, m, u, tree.dep_mgr());
        stx::facet_id arith_id = tree.register_facet<seq::solver_facet>(*root, m, u, solver);
        root->facet_as<seq::eq_facet>(eq_id).add_equation(lhs, rhs);

        seq::null_ambient_context<seq::eq_tree::dep_tracker> ac(m, u, tr);
        ac.set_eq_id(eq_id);
        ac.set_arith_id(arith_id);
        tree.set_ambient_context(&ac);

        tree.add_propagation_plugin(alloc(seq::eq_propagation, m, u));
        tree.add_propagation_plugin(alloc(seq::arith_propagation, m, u));
        tree.add_split_plugin(alloc(seq::word_eq_split, m, u));
        tree.add_split_plugin(alloc(seq::eq_split, m, u));
        tree.set_max_search_depth(20);
        ENSURE(tree.solve() == stx::search_result::sat);
    }

    // `X != Y` over two unconstrained variables should be discharged by
    // deq_split rather than getting stuck as unknown.
    static void tst_deq_split_free_vars_sat() {
        ast_manager m;
        reg_decl_plugins(m);
        seq_util u(m);
        arith_util a(m);
        sort* s = u.str.mk_string_sort();
        expr_ref X(m.mk_fresh_const("X", s), m);
        expr_ref Y(m.mk_fresh_const("Y", s), m);

        trail_stack tr;

        seq::eq_tree tree(tr, m.limit());
        auto* root = tree.mk_root();
        seq::sub_solver solver(m, a, tree.dep_mgr());
        stx::facet_id eq_id = tree.register_facet<seq::eq_facet>(*root, m, u, tree.dep_mgr());
        stx::facet_id arith_id = tree.register_facet<seq::solver_facet>(*root, m, u, solver);
        stx::facet_id deq_id = tree.register_facet<seq::deq_facet>(*root, m, u, tree.dep_mgr());
        root->facet_as<seq::deq_facet>(deq_id).add_disequation(mk_toks(u, m, X), mk_toks(u, m, Y));

        seq::null_ambient_context<seq::eq_tree::dep_tracker> ac(m, u, tr);
        ac.set_eq_id(eq_id);
        ac.set_arith_id(arith_id);
        ac.set_deq_id(deq_id);
        tree.set_ambient_context(&ac);

        tree.add_propagation_plugin(alloc(seq::eq_propagation, m, u));
        tree.add_propagation_plugin(alloc(seq::arith_propagation, m, u));
        tree.add_propagation_plugin(alloc(seq::deq_propagation, m, u));
        tree.add_split_plugin(alloc(seq::word_eq_split, m, u));
        tree.add_split_plugin(alloc(seq::eq_split, m, u));
        tree.add_split_plugin(alloc(seq::deq_split, m, u));
        tree.set_max_search_depth(20);
        ENSURE(tree.solve() == stx::search_result::sat);
    }

    // `a != a` should remain an immediate conflict even when deq_split is
    // enabled.
    static void tst_deq_split_equal_consts_unsat() {
        ast_manager m;
        reg_decl_plugins(m);
        seq_util u(m);
        arith_util a(m);
        expr_ref ca(mk_unit_char(m, u, 'a'));

        trail_stack tr;

        seq::eq_tree tree(tr, m.limit());
        auto* root = tree.mk_root();
        seq::sub_solver solver(m, a, tree.dep_mgr());
        stx::facet_id eq_id = tree.register_facet<seq::eq_facet>(*root, m, u, tree.dep_mgr());
        stx::facet_id arith_id = tree.register_facet<seq::solver_facet>(*root, m, u, solver);
        stx::facet_id deq_id = tree.register_facet<seq::deq_facet>(*root, m, u, tree.dep_mgr());
        root->facet_as<seq::deq_facet>(deq_id).add_disequation(mk_toks(u, m, ca), mk_toks(u, m, ca));

        seq::null_ambient_context<seq::eq_tree::dep_tracker> ac(m, u, tr);
        ac.set_eq_id(eq_id);
        ac.set_arith_id(arith_id);
        ac.set_deq_id(deq_id);
        tree.set_ambient_context(&ac);

        tree.add_propagation_plugin(alloc(seq::eq_propagation, m, u));
        tree.add_propagation_plugin(alloc(seq::arith_propagation, m, u));
        tree.add_propagation_plugin(alloc(seq::deq_propagation, m, u));
        tree.add_split_plugin(alloc(seq::word_eq_split, m, u));
        tree.add_split_plugin(alloc(seq::eq_split, m, u));
        tree.add_split_plugin(alloc(seq::deq_split, m, u));
        tree.set_max_search_depth(20);
        ENSURE(tree.solve() == stx::search_result::unsat);
    }

    static void tst_deq_split_multiple_units_sat() {
        ast_manager m;
        reg_decl_plugins(m);
        seq_util u(m);
        arith_util a(m);
        trail_stack tr;
        seq::eq_tree tree(tr, m.limit());
        auto* root = tree.mk_root();
        seq::sub_solver solver(m, a, tree.dep_mgr());
        auto eq_id = tree.register_facet<seq::eq_facet>(*root, m, u, tree.dep_mgr());
        auto deq_id = tree.register_facet<seq::deq_facet>(*root, m, u, tree.dep_mgr());
        auto arith_id = tree.register_facet<seq::solver_facet>(*root, m, u, solver);
        auto assumption_id = tree.register_facet<seq::assumption_facet>(*root, m);
        seq::null_ambient_context<seq::eq_tree::dep_tracker> ac(m, u, tr);
        ac.set_eq_id(eq_id);
        ac.set_deq_id(deq_id);
        ac.set_arith_id(arith_id);
        ac.set_assumption_id(assumption_id);
        tree.set_ambient_context(&ac);

        expr_ref x(m.mk_const("x", a.mk_int()), m);
        expr_ref y(m.mk_const("y", a.mk_int()), m);
        expr_ref z(m.mk_const("z", a.mk_int()), m);
        expr_ref ux(u.str.mk_unit(x), m), uy(u.str.mk_unit(y), m), uz(u.str.mk_unit(z), m);
        auto& df = root->facet_as<seq::deq_facet>(deq_id);
        df.add_disequation(mk_toks(u, m, ux), mk_toks(u, m, uy));
        df.add_disequation(mk_toks(u, m, uy), mk_toks(u, m, uz));
        tree.add_propagation_plugin(alloc(seq::deq_propagation, m, u));
        tree.add_propagation_plugin(alloc(seq::arith_propagation, m, u));
        tree.add_split_plugin(alloc(seq::deq_split, m, u));
        tree.set_max_nodes(32);
        ENSURE(tree.solve() == stx::search_result::sat);
        ENSURE(df.disequations()[0].active() && df.disequations()[1].active());
        ENSURE(root->facet_as<seq::assumption_facet>(assumption_id).assumptions().empty());
    }

    static void tst_nseq_index_suffix_axiom(bool compound = false, bool selector = false, unsigned ch = '=',
                                           bool indirect = false, bool length_only = false) {
        struct propagation_context : smt::context {
            using smt::context::context;
            using smt::context::propagate;
        };
        ast_manager m;
        reg_decl_plugins(m);
        seq_util u(m);
        arith_util a(m);
        th_rewriter rw(m);
        seq::skolem sk(m, rw);
        smt_params params;
        params.m_string_solver = symbol("nseq");
        propagation_context ctx(m, params);
        expr_ref s(m.mk_const("source", u.str.mk_string_sort()), m);
        if (compound) {
            expr_ref prefix(m.mk_const("prefix", s->get_sort()), m);
            s = u.str.mk_concat(prefix, s);
        }
        expr_ref needle(u.str.mk_string(zstring(1, &ch)), m);
        expr_ref zero(a.mk_int(0), m), one(a.mk_int(1), m);
        expr_ref index(u.str.mk_index(s, needle, zero), m);
        expr_ref start(a.mk_add(one, index), m);
        expr_ref len(u.str.mk_length(s), m);
        expr_ref remaining(a.mk_sub(len, start), m);
        expr_ref suffix(u.str.mk_substr(s, start, remaining), m);
        rw(suffix);
        expr_ref right = sk.mk_indexof_right(s, needle);
        expr_ref found(u.str.mk_contains(s, needle), m);
        for (bool present : {false, true, false}) {
            if (!present && (compound || selector || length_only))
                continue;
            ctx.push();
            ctx.internalize(found, false);
            ctx.mark_as_relevant(found.get());
            smt::literal lit = ctx.get_literal(found);
            ctx.assign(present ? lit : ~lit, smt::b_justification::mk_axiom());
            ctx.internalize(suffix, false);
            ctx.mark_as_relevant(suffix.get());
            expr_ref consumer(u.str.mk_length(suffix), m);
            if (!length_only)
                consumer = u.str.mk_contains(suffix, u.str.mk_string("x"));
            ctx.internalize(consumer, false);
            ctx.mark_as_relevant(consumer.get());
            if (selector) {
                expr_ref selected(suffix, m);
                if (indirect)
                    selected = u.str.mk_concat(needle, suffix);
                expr_ref at(u.str.mk_at(selected, zero), m);
                ctx.internalize(at, false);
                ctx.mark_as_relevant(at.get());
            }
            ENSURE(ctx.propagate());
            if (present) {
                ENSURE(ctx.e_internalized(right));
                bool same = ctx.get_enode(suffix)->get_root() == ctx.get_enode(right)->get_root();
                ENSURE(same == (!compound && !selector && !length_only));
            }
            else {
                ENSURE(ctx.get_enode(suffix)->get_root() == ctx.get_enode(s)->get_root());
            }
            ctx.pop(1);
        }
    }

    static void check_length_model(ast_manager& m, expr* element, unsigned length, bool word_equation) {
        seq_util u(m);
        arith_util a(m);
        params_ref p;
        p.set_sym("string_solver", symbol("nseq"));
        p.set_bool("model", true);
        ref<solver> s = mk_smt_solver(m, p, symbol("ALL"));
        sort_ref seq_sort(u.str.mk_seq(element->get_sort()), m);
        expr_ref x(m.mk_const("x", seq_sort), m), y(m.mk_const("y", seq_sort), m);
        expr_ref_vector assertions(m);
        assertions.push_back(m.mk_eq(u.str.mk_length(x), a.mk_int(length)));
        if (word_equation) {
            expr_ref unit(u.str.mk_unit(element), m);
            assertions.push_back(m.mk_eq(u.str.mk_concat(x, unit), u.str.mk_concat(unit, y)));
        }
        for (expr* assertion : assertions)
            s->assert_expr(assertion);
        ENSURE(s->check_sat(0, nullptr) == l_true);
        model_ref md;
        s->get_model(md);
        ENSURE(md);
        for (expr* assertion : assertions)
            ENSURE(md->is_true(assertion));
    }

    static void tst_nseq_length_model() {
        ast_manager m;
        reg_decl_plugins(m);
        arith_util a(m);
        seq_util u(m);
        expr_ref_vector elements(m);
        elements.push_back(a.mk_int(1));
        elements.push_back(m.mk_true());
        elements.push_back(u.str.mk_char('a'));
        for (expr* element : elements)
            for (unsigned length : { 0u, 1u, 3u })
                for (bool word_equation : { false, true })
                    check_length_model(m, element, length, word_equation);
    }

    static void tst_nseq_empty_diseq() {
        ast_manager m;
        reg_decl_plugins(m);
        seq_util u(m);
        arith_util a(m);
        expr_ref x(m.mk_fresh_const("x", u.str.mk_string_sort()), m);
        expr_ref z(m.mk_fresh_const("z", a.mk_int()), m);
        expr_ref text(u.str.mk_string("A"), m);
        expr_ref part(u.str.mk_substr(text, z, z), m);
        expr_ref empty(u.str.mk_empty(x->get_sort()), m);
        expr_ref eq_part(m.mk_eq(x, part), m);
        expr_ref eq_empty(m.mk_eq(x, empty), m);
        expr_ref assertion(m.mk_not(m.mk_eq(eq_part, eq_empty)), m);
        params_ref p;
        p.set_sym("string_solver", symbol("nseq"));
        ref<solver> s = mk_smt2_solver(m, p, symbol("QF_SLIA"));
        s->assert_expr(assertion);
        ENSURE(s->check_sat(0, nullptr) == l_false);
    }

    static void tst_nseq_split_identity() {
        for (bool generic : {false, true}) {
            ast_manager m;
            reg_decl_plugins(m);
            seq_util u(m);
            arith_util a(m);
            scoped_rlimit limit(m.limit(), 1000000);
            sort_ref sequence(generic ? u.str.mk_seq(a.mk_int()) : u.str.mk_string_sort(), m);
            expr_ref x(m.mk_const("x", sequence), m);
            expr_ref i(m.mk_const("i", a.mk_int()), m);
            expr_ref zero(a.mk_int(0), m);
            expr_ref len(u.str.mk_length(x), m);
            expr_ref remaining(a.mk_sub(len, i), m);
            expr_ref empty(u.str.mk_empty(sequence), m);
            expr_ref nonpositive(a.mk_le(i, zero), m);
            expr_ref past_end(a.mk_ge(i, len), m);
            expr_ref prefix(u.str.mk_substr(x, zero, i), m);
            expr_ref suffix(u.str.mk_substr(x, i, remaining), m);
            prefix = m.mk_ite(past_end, x, prefix);
            prefix = m.mk_ite(nonpositive, empty, prefix);
            suffix = m.mk_ite(nonpositive, x, suffix);
            suffix = m.mk_ite(past_end, empty, suffix);
            expr_ref joined(u.str.mk_concat(prefix, suffix), m);
            expr_ref different(m.mk_not(m.mk_eq(x, joined)), m);
            params_ref p;
            p.set_sym("string_solver", symbol("nseq"));
            ref<solver> s = mk_smt_solver(m, p, symbol("ALL"));
            s->assert_expr(different);
            ENSURE(s->check_sat(0, nullptr) == l_false);
        }
    }

    static void tst_nseq_regex_bounds() {
        char const* cases[] = {
            R"(
                (declare-const x String)
                (assert (str.in_re x (re.* (str.to_re "a"))))
                (assert (= (str.len x) 3))
                (assert (not (= x "abb")))
                (assert (not (= "bab" x)))
                (assert (not (= x "aab")))
                (assert (not (= x "aaa")))
            )",
            R"(
                (declare-const x String)
                (assert (not (= "abb" x)))
                (assert (not (= x "bab")))
                (assert (not (= x "aab")))
                (assert (= (str.len x) 3))
                (assert (str.in_re x (re.* (str.to_re "a"))))
                (assert (not (= "aaa" x)))
            )",
            R"(
                (declare-const x String)
                (assert (str.in_re x (re.union (str.to_re "a") (str.to_re "b"))))
                (assert (not (= (str.++ x "b") "bb")))
                (assert (not (= x "a")))
            )",
            R"(
                (declare-const x String)
                (assert (str.in_re x (re.union (str.to_re "a")
                    (re.++ (str.to_re "b") (re.* re.allchar)))))
                (assert (not (str.in_re x (re.++ re.all (str.to_re "b") re.all))))
                (assert (>= (str.len x) 2))
            )",
            R"(
                (declare-const x String)
                (assert (str.in_re x (re.union (str.to_re "aaaa")
                    (re.++ (str.to_re "b") (re.* re.allchar)))))
                (assert (not (str.in_re x (re.++ re.all (str.to_re "b") re.all))))
                (assert (<= (str.len x) 3))
            )",
            R"(
                (declare-const x String)
                (declare-const y String)
                (assert (str.in_re (str.++ x "z" y) (re.* (str.to_re "z"))))
                (assert (str.in_re x (re.* (re.range "a" "u"))))
                (assert (str.in_re y (re.* (re.range "a" "u"))))
                (assert (>= (str.len x) 0))
                (assert (not (= x "")))
            )"
        };
        for (char const* input : cases) {
            ast_manager m;
            reg_decl_plugins(m);
            scoped_rlimit limit(m.limit(), 100000);
            cmd_context cmd(false, &m);
            std::istringstream is(input);
            ENSURE(parse_smt2_commands(cmd, is));
            params_ref p;
            p.set_sym("string_solver", symbol("nseq"));
            p.set_bool("model", true);
            p.set_bool("unsat_core", true);
            ref<solver> s = mk_smt2_solver(m, p, symbol("QF_SLIA"));
            unsigned last = cmd.assertions().size() - 1;
            for (unsigned i = 0; i < last; ++i)
                s->assert_expr(cmd.assertions().get(i));
            s->push();
            expr_ref guard(m.mk_fresh_const("guard", m.mk_bool_sort()), m);
            s->assert_expr(m.mk_implies(guard, cmd.assertions().get(last)));
            expr* assumptions[] = {guard};
            ENSURE(s->check_sat(1, assumptions) == l_false);
            expr_ref_vector core(m);
            s->get_unsat_core(core);
            ENSURE(core.size() == 1 && core.get(0) == guard);
            s->pop(1);
            ENSURE(s->check_sat(0, nullptr) == l_true);
            model_ref md;
            s->get_model(md);
            ENSURE(md);
            for (unsigned i = 0; i < last; ++i)
                ENSURE(md->is_true(cmd.assertions().get(i)));
        }
    }

    static void check_nseq_candidate_model(char const* input, bool require_sat = true, char const* scoped_integer = nullptr,
                                          unsigned budget = 1000000, char const* logic = "QF_SLIA", bool proofs = false,
                                          unsigned seed = 0) {
        ast_manager m(ast_config{proofs ? PGM_ENABLED : PGM_DISABLED});
        reg_decl_plugins(m);
        scoped_rlimit limit(m.limit(), budget);
        cmd_context cmd(false, &m);
        std::istringstream is(input);
        ENSURE(parse_smt2_commands(cmd, is));
        params_ref p;
        p.set_sym("string_solver", symbol("nseq"));
        p.set_bool("model", true);
        p.set_uint("random_seed", seed);
        ref<solver> s = mk_smt2_solver(m, p, symbol(logic));
        for (expr* assertion : cmd.assertions())
            s->assert_expr(assertion);
        auto check_model = [&]() {
            lbool result = s->check_sat(0, nullptr);
            if (require_sat && result != l_true)
                std::cerr << "nseq candidate failed: " << input << "\n";
            ENSURE(result == l_true || (!require_sat && result == l_undef));
            if (result != l_true)
                return;
            model_ref md;
            s->get_model(md);
            ENSURE(md);
            for (expr* assertion : cmd.assertions()) {
                bool valid = md->is_true(assertion);
                if (!valid)
                    std::cerr << "nseq candidate model did not validate: " << input << "\n"
                              << mk_pp(assertion, m) << "\n";
                ENSURE(valid);
            }
        };
        check_model();
        if (scoped_integer) {
            arith_util a(m);
            expr_ref v(m.mk_const(cmd.find_func_decl(symbol(scoped_integer))), m);
            expr_ref rejected(m.mk_eq(v, a.mk_int(1)), m);
            s->push();
            s->assert_expr(rejected);
            ENSURE(s->check_sat(0, nullptr) == l_false);
            s->pop(1);
            check_model();
        }
    }

    static void check_nseq_unsat(char const* input, unsigned budget = 1000000,
                                 std::initializer_list<char const*> proof_rules = {}) {
        ast_manager m(ast_config{proof_rules.size() ? PGM_ENABLED : PGM_DISABLED});
        reg_decl_plugins(m);
        scoped_rlimit limit(m.limit(), budget);
        cmd_context cmd(false, &m);
        std::istringstream is(input);
        ENSURE(parse_smt2_commands(cmd, is));
        params_ref p;
        p.set_sym("string_solver", symbol("nseq"));
        ref<solver> s = mk_smt2_solver(m, p, symbol("ALL"));
        for (expr* assertion : cmd.assertions())
            s->assert_expr(assertion);
        lbool result = s->check_sat(0, nullptr);
        if (result != l_false)
            std::cerr << "nseq expected unsat: " << input << "\nresult " << result << " " << s->reason_unknown() << "\n";
        ENSURE(result == l_false);
        if (proof_rules.size()) {
            proof_ref pr(s->get_proof(), m);
            ENSURE(pr && m.is_false(m.get_fact(pr)));
            for (char const* rule : proof_rules) {
                unsigned count = count_seq_proofs(m, pr, symbol(rule));
                if (!count)
                    std::cerr << "nseq proof is missing " << rule << ": " << input << "\n";
                ENSURE(count > 0);
                if (!strcmp(rule, "seq-axiom-normalize"))
                    check_seq_proof_bridges(m, pr, rule);
            }
        }
    }

    static void tst_nseq_axiom_provenance() {
        check_nseq_unsat(R"(
            (declare-const s (Seq Int))
            (declare-const p (Seq Int))
            (declare-const f (Array Int Bool))
            (assert (seq.prefixof p s))
            (assert (not (seq.prefixof (seq.map f p) (seq.map f s))))
        )", 1000000, {"seq-ho-predicate"});
        check_nseq_unsat(R"(
            (declare-const s (Seq Int))
            (assert (<= (seq.len (seq.foldl
                (lambda ((acc (Seq Int)) (x Int)) (seq.++ (seq.unit x) acc))
                (seq.unit 0) s)) 0))
        )", 1000000, {"seq-ho-fold-length", "seq-axiom-normalize"});
        check_nseq_unsat(R"(
            (declare-const s String)
            (assert (= (str.to_int s) 0))
            (assert (not (str.in_re s (re.* (re.range "0" "9")))))
        )", 1000000, {"seq-stoi-language"});
        check_nseq_unsat(R"(
            (declare-const s String)
            (assert (str.prefixof "7" s))
            (assert (= (str.len s) 1))
            (assert (= (str.to_int s) 8))
        )", 1000000, {"seq-stoi-unfold", "seq-digit-to-int"});
        check_nseq_unsat(R"(
            (declare-const n Int)
            (assert (str.prefixof "a" (str.from_int n)))
        )", 1000000, {"seq-itos", "seq-itos-unfold"});
        // The bounds fix n, and the coherence clause gives its digits.
        check_nseq_unsat(R"(
            (declare-const n Int)
            (assert (>= n 12))
            (assert (<= n 12))
            (assert (str.prefixof "2" (str.from_int n)))
        )", 1000000, {"seq-itos-coherence"});
        check_nseq_unsat(R"(
            (declare-const b (_ BitVec 8))
            (assert (> (str.len (str.from_ubv b)) 3))
        )", 1000000, {"seq-ubv2s-length"});
        check_nseq_unsat(R"(
            (declare-const b (_ BitVec 4))
            (assert (bvule b #x1))
            (assert (= (str.from_ubv b) "7"))
        )", 1000000, {"seq-ubv2s", "seq-ubv2ch"});
        check_nseq_unsat(R"(
            (declare-const s String)
            (assert (distinct (str.len s) 1))
            (assert (distinct (str.to_code s) (- 1)))
        )", 1000000, {"seq-to-code"});
        check_nseq_unsat(R"(
            (declare-const n Int)
            (assert (< n 0))
            (assert (distinct (str.from_code n) ""))
        )", 1000000, {"seq-from-code"});
        check_nseq_unsat(R"(
            (declare-const s String)
            (assert (str.is_digit s))
            (assert (> (str.to_code s) 57))
        )", 1000000, {"seq-is-digit"});
        check_nseq_unsat(R"(
            (declare-const s String)
            (declare-const p String)
            (declare-const n Int)
            (assert (>= n 0))
            (assert (= (str.substr s 0 n) p))
            (assert (not (str.prefixof p s)))
        )", 1000000, {"seq-extract", "seq-prefix"});
        check_nseq_unsat(R"(
            (declare-const s String)
            (assert (not (str.contains s "a")))
            (assert (distinct (str.replace s "a" "b") s))
        )", 1000000, {"seq-replace"});
        check_nseq_unsat(R"(
            (declare-const s String)
            (assert (> (str.len (str.replace_all s "a" "")) (str.len s)))
        )", 1000000, {"seq-replace-all-length"});
    }

    static void tst_nseq_nth_models() {
        char const* cases[] = {
            R"(
                (declare-const s (Seq (Seq Int)))
                (assert (= (seq.len (seq.nth s 0)) 3))
            )",
            R"(
                (declare-const s (Seq (Seq Bool)))
                (assert (seq.nth (seq.nth s 0) 1))
            )",
            R"(
                (declare-const y Int)
                (declare-const b (Seq Int))
                (declare-const c (Seq Int))
                (assert (> y 0))
                (assert (distinct (seq.nth b 1) (seq.nth c y)))
            )",
            R"(
                (declare-const s (Seq Int))
                (assert (= (seq.len s) 0))
                (assert (distinct (seq.nth s 0) (seq.nth s 1)))
            )",
            R"(
                (declare-const b (Seq Int))
                (declare-const c (Seq Int))
                (assert (distinct (seq.nth b (- 1)) (seq.nth c (- 1))))
            )",
            R"(
                (declare-const a (Seq Int))
                (declare-const b (Seq Int))
                (declare-const c (Seq Int))
                (declare-const x Int)
                (declare-const y Int)
                (assert (or (= b c) (= a c)))
                (assert (= (seq.nth c 0) (seq.nth c x)))
                (assert (distinct (seq.nth b y) (seq.nth c y)))
            )"
        };
        for (char const* input : cases)
            check_nseq_candidate_model(input, true, nullptr, 1000000, "ALL");
    }

    static void tst_nseq_symbolic_ncontains_models() {
        check_nseq_candidate_model(R"(
            (declare-const x String)
            (declare-const y String)
            (assert (not (str.contains x y)))
        )");
        check_nseq_candidate_model(R"(
            (declare-const b Bool)
            (declare-const x String)
            (declare-const y String)
            (declare-const z String)
            (assert (or b (str.contains (str.++ x z) (str.++ y z))))
        )");
        check_nseq_candidate_model(R"(
            (declare-const a (Seq Int))
            (declare-const b (Seq Int))
            (declare-const c (Seq Int))
            (declare-const d (Seq Int))
            (declare-const e (Seq Int))
            (declare-const f (Seq Int))
            (assert (or (seq.contains c (seq.++ d f)) (seq.contains (seq.++ a b) e)))
        )", true, nullptr, 1000000, "ALL");
    }

    static void tst_nseq_qfs_character_models() {
        check_nseq_candidate_model(R"(
            (declare-const x String)
            (assert (str.is_digit (str.at x 1)))
            (assert (str.is_digit (str.at x 2)))
        )", true, nullptr, 1000000, "QF_S");
    }

    static void tst_nseq_large_membership_models() {
        check_nseq_candidate_model(R"(
            (declare-const x String)
            (assert (>= (str.len x) 3))
            (assert (<= (str.len x) 4294967296))
            (assert (str.in_re x (re.* (str.to_re "aa"))))
        )");
        check_nseq_candidate_model(R"(
            (declare-const x String)
            (assert (<= (str.len x) 4294967296))
            (assert (str.in_re x (re.+ (str.to_re "aa"))))
        )");
        // mem_monadic_split meets x's satisfying live state (|x| = 1) only
        // after 255 failing ones, each costing 782 budget units: more than
        // one shared budget allows. The disequation keeps mem_leaf_split
        // from deciding the memberships first.
        std::string input = "(declare-const x String)(declare-const y String)(declare-const z String)"
                            "(assert (str.in_re (str.++ x \"" + std::string(781, 'a') + "\" y)"
                            " (re.* ((_ re.loop 256 256) (re.union (str.to_re \"a\") (str.to_re \"b\"))))))"
                            "(assert (str.in_re x ((_ re.loop 1 1) (re.union (str.to_re \"a\") (str.to_re \"b\")))))"
                            "(assert (not (= z \"c\")))";
        check_nseq_candidate_model(input.c_str(), true, nullptr, 10000000);
    }

    static void tst_nseq_large_witness_models() {
        check_nseq_candidate_model(R"(
            (declare-const x String)
            (assert (>= (str.len x) 4294967296))
            (assert (not (str.contains x "ABCD")))
        )", false);
        check_nseq_candidate_model(R"(
            (declare-const x String)
            (assert (>= (str.len x) 4294967296))
        )");
    }

    static void tst_nseq_ho_lengths() {
        char const* cases[] = {
            R"(
                (declare-const s (Seq Int))
                (assert (= (seq.map (lambda ((x Int)) (- x 5)) s) (seq.unit (- 10))))
                (assert (not (= s (seq.unit (- 5)))))
            )",
            R"(
                (declare-const s (Seq Int))
                (assert (= (seq.unit (- 16))
                    (seq.mapi (lambda ((i Int) (x Int)) (+ x (- 5) i)) (- 6) s)))
                (assert (not (= s (seq.unit (- 5)))))
            )",
            R"(
                (declare-const s (Seq Int))
                (declare-fun f (Int) Bool)
                (assert (= (seq.map f s) (seq.++ (seq.unit true) (seq.unit false))))
                (assert (not (= (seq.len s) 2)))
            )",
            R"(
                (declare-const s (Seq Int))
                (declare-const f (Array Int Int Bool))
                (assert (= (seq.++ (seq.unit true) (seq.unit false)) (seq.mapi f 3 s)))
                (assert (not (= (seq.len s) 2)))
            )"
        };
        for (bool proofs : {false, true}) {
            for (char const* input : cases) {
                ast_manager m(ast_config{proofs ? PGM_ENABLED : PGM_DISABLED});
                reg_decl_plugins(m);
                scoped_rlimit limit(m.limit(), 100000);
                cmd_context cmd(false, &m);
                std::istringstream is(input);
                ENSURE(parse_smt2_commands(cmd, is));
                params_ref p;
                p.set_sym("string_solver", symbol("nseq"));
                p.set_bool("model", true);
                ref<solver> s = mk_smt2_solver(m, p, symbol("ALL"));
                unsigned last = cmd.assertions().size() - 1;
                for (unsigned i = 0; i < last; ++i)
                    s->assert_expr(cmd.assertions().get(i));
                s->push();
                s->assert_expr(cmd.assertions().get(last));
                ENSURE(s->check_sat(0, nullptr) == l_false);
                s->pop(1);
                ENSURE(s->check_sat(0, nullptr) == l_true);
                model_ref md;
                s->get_model(md);
                ENSURE(md);
                for (unsigned i = 0; i < last; ++i)
                    ENSURE(md->is_true(cmd.assertions().get(i)));
            }
        }
    }

    static void tst_nseq_map_predicates() {
        for (bool proofs : {false, true}) {
            for (bool indexed : {false, true}) {
                for (unsigned kind = 0; kind < 3; ++kind) {
                    std::string input = "(declare-const p (Seq Int))(declare-const s (Seq Int))";
                    input += indexed ? "(declare-const F (Array Int Int Bool))" : "(declare-const F (Array Int Bool))";
                    input += "(assert (not (= (seq.at p 0) (as seq.empty (Seq Int)))))(assert (= (seq.nth p 0) 2))";
                    if (kind == 2 && indexed)
                        input += "(assert (= p (seq.extract s 2 (seq.len p))))(assert (<= (+ 2 (seq.len p)) (seq.len s)))";
                    else if (kind == 2)
                        input += "(assert (seq.contains s p))";
                    else
                        input += kind == 0 ? "(assert (seq.prefixof p s))" : "(assert (seq.suffixof p s))";
                    std::string mapped_s = indexed ? "(seq.mapi F (- 3) s)" : "(seq.map F s)";
                    std::string mapped_p = "(seq.map F p)";
                    if (indexed) {
                        std::string offset = kind == 0 ? "(- 3)" : kind == 1 ?
                            "(+ (- 3) (- (seq.len s) (seq.len p)))" : "(- 1)";
                        mapped_p = "(seq.mapi F " + offset + " p)";
                    }
                    std::string predicate = kind == 0 ? "(seq.prefixof " : kind == 1 ? "(seq.suffixof " : "(seq.contains ";
                    predicate += kind == 2 ? mapped_s + " " + mapped_p : mapped_p + " " + mapped_s;
                    predicate += ")";
                    input += "(assert (not " + predicate + "))";
                    ast_manager m(ast_config{proofs ? PGM_ENABLED : PGM_DISABLED});
                    reg_decl_plugins(m);
                    scoped_rlimit limit(m.limit(), 4000000);
                    cmd_context cmd(false, &m);
                    std::istringstream is(input);
                    ENSURE(parse_smt2_commands(cmd, is));
                    params_ref params;
                    params.set_sym("string_solver", symbol("nseq"));
                    params.set_bool("model", true);
                    params.set_bool("unsat_core", true);
                    ref<solver> solver = mk_smt2_solver(m, params, symbol("ALL"));
                    unsigned last = cmd.assertions().size() - 1;
                    for (unsigned j = 0; j < last; ++j)
                        solver->assert_expr(cmd.assertions().get(j));
                    for (unsigned cycle = 0; cycle < 2; ++cycle) {
                        solver->push();
                        expr_ref guard(m.mk_fresh_const("denied", m.mk_bool_sort()), m);
                        solver->assert_expr(m.mk_implies(guard, cmd.assertions().get(last)));
                        expr* assumptions[] = {guard};
                        lbool denied_result = solver->check_sat(1, assumptions);
                        if (denied_result != l_false)
                            std::cerr << "map predicate denial: " << proofs << " " << indexed << " " << kind << " " << cycle
                                      << " result " << denied_result << " " << solver->reason_unknown()
                                      << " count " << m.limit().count() << "\n" << input << "\n";
                        ENSURE(denied_result == l_false);
                        expr_ref_vector core(m);
                        solver->get_unsat_core(core);
                        ENSURE(core.size() == 1 && core.get(0) == guard);
                        solver->pop(1);
                        solver->push();
                        expr_ref positive(m.mk_not(cmd.assertions().get(last)), m);
                        solver->assert_expr(positive);
                        lbool result = solver->check_sat(0, nullptr);
                        if (result != l_true)
                            std::cerr << "map predicate model: " << proofs << " " << indexed << " " << kind << " " << cycle
                                      << " result " << result << "\n" << input << "\n";
                        ENSURE(result == l_true);
                        model_ref md;
                        solver->get_model(md);
                        ENSURE(md && md->is_true(positive));
                        for (unsigned j = 0; j < last; ++j)
                            ENSURE(md->is_true(cmd.assertions().get(j)));
                        solver->pop(1);
                    }
                }
            }
            char const* counterexamples[] = {
                R"(
                    (declare-const p (Seq Int))(declare-const s (Seq Int))
                    (assert (= p (seq.unit 0)))
                    (assert (= s (seq.++ (seq.unit 1) p)))
                    (assert (seq.suffixof p s))
                    (assert (not (seq.suffixof
                        (seq.mapi (lambda ((i Int)(x Int)) (= i 0)) 0 p)
                        (seq.mapi (lambda ((i Int)(x Int)) (= i 0)) 0 s))))
                )",
                R"(
                    (declare-const p (Seq Int))(declare-const s (Seq Int))
                    (assert (= p (seq.unit 0)))(assert (= s p))
                    (assert (seq.prefixof p s))
                    (assert (not (seq.prefixof
                        (seq.mapi (lambda ((i Int)(x Int)) (= i 0)) 0 p)
                        (seq.mapi (lambda ((i Int)(x Int)) (= i 0)) 1 s))))
                )",
                R"(
                    (declare-const p (Seq Int))(declare-const s (Seq Int))
                    (assert (= p (seq.unit 0)))(assert (= s p))
                    (assert (seq.contains s p))
                    (assert (not (seq.contains
                        (seq.mapi (lambda ((i Int)(x Int)) (= i 0)) 0 s)
                        (seq.mapi (lambda ((i Int)(x Int)) (= i 0)) 1 p))))
                )",
                R"(
                    (declare-const p (Seq Int))(declare-const s (Seq Int))
                    (assert (= p (seq.unit 0)))(assert (= s p))
                    (assert (seq.prefixof p s))
                    (assert (not (seq.prefixof
                        (seq.map (lambda ((x Int)) true) p)
                        (seq.map (lambda ((x Int)) false) s))))
                )",
                R"(
                    (declare-const p (Seq Int))(declare-const s (Seq Int))
                    (assert (= p (seq.unit 0)))(assert (= s (seq.unit 1)))
                    (assert (not (seq.prefixof p s)))
                    (assert (seq.prefixof
                        (seq.map (lambda ((x Int)) false) p)
                        (seq.map (lambda ((x Int)) false) s)))
                )"
            };
            for (char const* input : counterexamples)
                check_nseq_candidate_model(input, true, nullptr, 1000000, "ALL", proofs);
        }
    }

    static void tst_nseq_array_map_models() {
        check_nseq_candidate_model(R"(
            (declare-const f (Array Int Int Bool))
            (declare-const s (Seq Int))
            (assert (= (seq.mapi f 0 s)
                       (seq.++ (seq.unit false) (seq.unit true) (seq.unit false))))
        )", true, nullptr, 1000000, "ALL", true);
        for (bool bounded : {false, true}) {
            std::string input = R"(
                (declare-const elements (Seq Int))
                (define-fun step ((sums (Seq Int)) (element Int)) (Seq Int)
                    (seq.++ (seq.unit (+ (seq.nth sums 0) element)) sums))
                (assert (= (seq.nth (seq.foldl step (seq.unit 0) elements) 0) 6))
            )";
            if (bounded)
                input += "(assert (= (seq.len elements) 1))";
            // Keep the unbounded higher-order witness search within the test budget.
            check_nseq_candidate_model(input.c_str(), true, nullptr, 30000000, "ALL", false, 1);
        }
        // Only an inductive fold length law refutes these; length-guarded
        // unfoldings refute one candidate length of the input at a time.
        check_nseq_unsat(R"(
            (declare-const elements (Seq Int))
            (define-fun step ((sums (Seq Int)) (element Int)) (Seq Int)
                (seq.++ (seq.unit (+ (seq.nth sums 0) element)) sums))
            (assert (= (seq.nth (seq.foldl step (seq.unit 0) elements) 0) 6))
            (assert (<= (seq.len (seq.foldl step (seq.unit 0) elements)) 0))
        )");
        check_nseq_unsat(R"(
            (declare-const elements (Seq Int))
            (assert (distinct (seq.len (seq.foldli (lambda ((i Int) (acc (Seq Int)) (x Int))
                                                       (seq.++ (seq.unit i) acc (seq.unit x)))
                                                   0 (as seq.empty (Seq Int)) elements))
                              (* 2 (seq.len elements))))
        )");
        check_nseq_candidate_model(R"(
            (declare-fun f (Int Int) Int)
            (declare-const s (Seq Int))
            (assert (= (seq.foldl f 0 s) 5))
        )", true, nullptr, 1000000, "ALL");
        check_nseq_candidate_model(R"(
            (declare-fun f (Int) Bool)
            (declare-fun p ((Seq Bool)) Bool)
            (declare-const s (Seq Int))
            (assert (p (seq.map f s)))
            (assert (not (p (seq.unit false))))
            (assert (not (p (seq.unit true))))
            (assert (not (= s (as seq.empty (Seq Int)))))
        )", true, nullptr, 1000000, "ALL");
        check_nseq_candidate_model(R"(
            (declare-fun f (Int) Bool)
            (declare-const s (Seq Int))
            (declare-const b (Seq Bool))
            (assert (= (seq.map f s) b))
            (assert (> (seq.len s) 1))
        )", true, nullptr, 1000000, "ALL");
        check_nseq_candidate_model(R"(
            (declare-fun f (Int Int) Bool)
            (declare-const s (Seq Int))
            (declare-const b (Seq Bool))
            (assert (= (seq.mapi f 1 s) b))
            (assert (> (seq.len s) 1))
        )", true, nullptr, 1000000, "ALL");
        check_nseq_candidate_model(R"(
            (declare-const f (Array Int Bool))
            (declare-const s (Seq Int))
            (assert (= (seq.map f s)
                       (seq.++ (seq.unit false) (seq.unit true) (seq.unit false))))
        )", false, nullptr, 1000000, "ALL");
        check_nseq_candidate_model(R"(
            (declare-const f (Array Int Int Bool))
            (declare-const s (Seq Int))
            (assert (= (seq.mapi f 0 s)
                       (seq.++ (seq.unit false) (seq.unit true) (seq.unit false))))
        )", false, nullptr, 1000000, "ALL");
        check_nseq_candidate_model(R"(
            (declare-const f (Array Int Bool))
            (declare-const s (Seq Int))
            (assert (= s (seq.++ (seq.unit 0) (seq.unit 1) (seq.unit 0))))
            (assert (= (seq.map f s)
                       (seq.++ (seq.unit false) (seq.unit true) (seq.unit false))))
        )", true, nullptr, 1000000, "ALL");
    }

    static void tst_nseq_incremental_array_map_models() {
        ast_manager m;
        reg_decl_plugins(m);
        scoped_rlimit limit(m.limit(), 1000000);
        cmd_context cmd(false, &m);
        std::istringstream input(R"(
            (declare-const f (Array Int Bool))
            (declare-const s (Seq Int))
            (assert (= (seq.map f s) (seq.unit true)))
        )");
        ENSURE(parse_smt2_commands(cmd, input));
        params_ref p;
        p.set_sym("string_solver", symbol("nseq"));
        p.set_bool("model", true);
        ref<solver> solver = mk_smt2_solver(m, p, symbol("ALL"));
        for (expr* assertion : cmd.assertions())
            solver->assert_expr(assertion);
        arith_util arith(m);
        seq_util seq(m);
        expr_ref sequence(m.mk_const(cmd.find_func_decl(symbol("s"))), m);
        expr_ref zero(arith.mk_int(0), m);
        expr_ref unit(seq.str.mk_unit(zero), m);
        expr_ref elaboration(m.mk_eq(sequence, unit), m);
        auto check_model = [&](bool elaborated) {
            lbool result = solver->check_sat(0, nullptr);
            ENSURE(result == l_true || (!elaborated && result == l_undef));
            if (result != l_true)
                return;
            model_ref model;
            solver->get_model(model);
            ENSURE(model);
            for (expr* assertion : cmd.assertions())
                ENSURE(model->is_true(assertion));
            if (elaborated)
                ENSURE(model->is_true(elaboration));
        };
        for (unsigned i = 0; i < 2; ++i) {
            check_model(false);
            solver->push();
            solver->assert_expr(elaboration);
            check_model(true);
            solver->pop(1);
        }
        check_model(false);
    }

    static void tst_nseq_epsilon_intersection_models() {
        check_nseq_candidate_model(R"(
            (declare-const x String)
            (declare-const y String)
            (assert (str.in_re x
                (re.inter (re.union (str.to_re "hcoyHvwKX") (str.to_re x) (str.to_re y))
                          (re.* (str.to_re "")))))
        )");
        check_nseq_candidate_model(R"(
            (declare-const x String)
            (declare-const y String)
            (assert (str.in_re x (re.inter (str.to_re y) (str.to_re ""))))
        )");
        check_nseq_candidate_model(R"(
            (declare-const x String)
            (assert (= (re.inter (str.to_re x) (str.to_re "")) (str.to_re "")))
        )");
    }

    static void tst_nseq_stoi_model_completion() {
        check_nseq_candidate_model(R"(
            (declare-const x String)
            (declare-const y String)
            (declare-const m String)
            (declare-const n String)
            (declare-const v Int)
            (assert (= v 2))
            (assert (= (str.++ x y) (str.++ m n)))
            (assert (str.in_re n (re.* (str.to_re "q"))))
            (assert (= (str.len m) 2))
            (assert (= (str.to_int m) 1))
            (assert (= x ""))
            (assert (= n ""))
            (assert (< (str.len x) (str.to_int m)))
        )", true, "v", 2000000);
    }

    static void tst_nseq_disjoint_stars() {
        check_nseq_candidate_model(R"(
            (declare-const x String)
            (declare-const y String)
            (assert (str.in_re x (re.* (str.to_re "d"))))
            (assert (str.in_re y (re.* (str.to_re "["))))
            (assert (= (str.len x) (str.len y)))
            (assert (not (= x y)))
            (assert (= 7 (str.len x)))
        )");
    }

    static void tst_nseq_regex_diseq_completion() {
        check_nseq_candidate_model(R"(
            (declare-const x String)
            (declare-const y String)
            (declare-const v Int)
            (assert (= v 2))
            (assert (str.in_re x (re.* (re.++ (re.* (str.to_re "ww")) (str.to_re "++")))))
            (assert (str.in_re y (re.* (re.++ (re.* (str.to_re "ww")) (str.to_re "++")))))
            (assert (= (str.len x) (str.len y)))
            (assert (not (= x y)))
        )", true, "v");
        check_nseq_candidate_model(R"(
            (declare-const x String)
            (declare-const y String)
            (assert (str.in_re x (re.* (re.++ (str.to_re "ff") (re.* (str.to_re "||"))))))
            (assert (str.in_re y (re.* (re.++ (str.to_re "ff") (re.* (str.to_re "||"))))))
            (assert (= (str.len x) (str.len y)))
            (assert (not (= x y)))
        )");
        check_nseq_candidate_model(R"(
            (declare-const x String)
            (declare-const y String)
            (declare-const v Int)
            (assert (= v 2))
            (assert (str.in_re x (re.* (re.++ (str.to_re "I") (re.* (str.to_re "&"))))))
            (assert (str.in_re y (re.* (str.to_re "I"))))
            (assert (= (str.len x) (str.len y)))
            (assert (not (= x y)))
        )", true, "v");
        check_nseq_candidate_model(R"(
            (declare-const x String)
            (declare-const y String)
            (assert (str.in_re x (re.* (re.++ (re.* (str.to_re "aaaa")) (str.to_re "bbbb")))))
            (assert (str.in_re y (re.* (str.to_re "bbbb"))))
            (assert (= (str.len x) (str.len y)))
            (assert (not (= x y)))
        )");
        check_nseq_candidate_model(R"(
            (declare-const x String)
            (declare-const y String)
            (declare-const v Int)
            (assert (= v 2))
            (assert (str.in_re x (re.* (re.++ (str.to_re "b") (re.* (str.to_re "a"))))))
            (assert (str.in_re y (re.* (re.++ (str.to_re "b") (re.* (str.to_re "a"))))))
            (assert (= (str.len x) 7))
            (assert (= (str.len y) 7))
            (assert (not (= x y)))
        )", true, "v");
        check_nseq_candidate_model(R"(
            (declare-const x String)
            (declare-const y String)
            (assert (str.in_re x (re.union (str.to_re "a") (str.to_re "b"))))
            (assert (str.in_re y (re.union (str.to_re "a") (str.to_re "b"))))
            (assert (= (str.len x) 1))
            (assert (= (str.len y) 1))
            (assert (not (= x y)))
        )");
        check_nseq_candidate_model(R"(
            (declare-const x String)
            (declare-const y String)
            (assert (str.in_re x (re.* (re.range "0" "9"))))
            (assert (str.in_re y (re.* (re.range "0" "9"))))
            (assert (= (str.len x) 7))
            (assert (= (str.len y) 7))
            (assert (not (= x y)))
            (assert (= (str.to_int x) 1234567))
        )", false);
    }

    static void tst_nseq_contains_index() {
        std::ostringstream input;
        input << R"(
            (declare-const key1 String)
            (declare-const key2 String)
            (define-fun i1 () Int (str.indexof key1 "A" 0))
            (define-fun i2 () Int (str.indexof key2 "O" 0))
            (define-fun tail1 () String (str.substr key1 (+ i1 1) (- (str.len key1) (+ i1 1))))
            (define-fun tail2 () String (str.substr key2 (+ i2 1) (- (str.len key2) (+ i2 1))))
            (define-fun folded () String
                (str.++ (str.replace (str.substr key2 0 (+ i2 1)) "O" "o") tail2))
            (assert (str.contains tail1 "A"))
            (assert (str.contains key1 "A"))
        )";
        for (char c = 'Z'; c > 'O'; --c)
            input << "(assert (not (str.contains folded \"" << c << "\")))\n";
        input << R"(
            (assert (not (str.contains tail2 "O")))
            (assert (str.contains key2 "O"))
        )";
        for (char c = 'N'; c >= 'A'; --c)
            input << "(assert (not (str.contains key2 \"" << c << "\")))\n";
        input << R"(
            (assert (>= i1 (- 1)))
            (assert (>= (- (str.len key1) i1) 1))
            (assert (>= i2 (- 1)))
            (assert (>= (- (str.len key2) i2) 1))
        )";
        check_nseq_candidate_model(input.str().c_str());
        check_nseq_candidate_model(R"(
            (declare-const s String)
            (declare-const v Int)
            (assert (= v 2))
            (assert (str.contains s "aa"))
            (assert (= (str.indexof s "aa" 0) 1))
            (assert (= (str.len s) 5))
            (assert (str.contains (str.substr s 3 2) "aa"))
        )", true, "v", 2000000);
        check_nseq_candidate_model(R"(
            (declare-const s String)
            (assert (str.contains s "aa"))
            (assert (= (str.indexof s "aa" 0) 0))
            (assert (= (str.indexof s "aa" 1) 1))
            (assert (= (str.len s) 3))
        )");
    }

    static void tst_nseq_fixed_lengths() {
        char const* input = R"(
            (declare-const s String)
            (assert (not (str.contains s "A")))
            (assert (= (str.indexof s ":" 0) (- 1)))
            (assert (not (= (str.at s 0) "[")))
            (assert (not (= (str.len s) 0)))
            (assert (not (str.contains s ",")))
            (assert (not (str.contains s "://")))
        )";
        ast_manager m;
        reg_decl_plugins(m);
        scoped_rlimit limit(m.limit(), 1000000);
        cmd_context cmd(false, &m);
        std::istringstream is(input);
        ENSURE(parse_smt2_commands(cmd, is));
        params_ref p;
        p.set_sym("string_solver", symbol("nseq"));
        p.set_bool("model", true);
        ref<solver> slv = mk_smt2_solver(m, p, symbol("QF_SLIA"));
        for (expr* assertion : cmd.assertions())
            slv->assert_expr(assertion);
        auto check = [&]() {
            ENSURE(slv->check_sat(0, nullptr) == l_true);
            model_ref md;
            slv->get_model(md);
            ENSURE(md);
            for (expr* assertion : cmd.assertions())
                ENSURE(md->is_true(assertion));
        };
        check();
        seq_util u(m);
        arith_util a(m);
        expr_ref s(m.mk_const(cmd.find_func_decl(symbol("s"))), m);
        expr_ref length_two(m.mk_eq(u.str.mk_length(s), a.mk_int(2)), m);
        slv->push();
        slv->assert_expr(length_two);
        check();
        model_ref md;
        slv->get_model(md);
        ENSURE(md->is_true(length_two));
        slv->pop(1);
        check();
        check_nseq_candidate_model(R"(
            (declare-const s String)
            (define-fun t () String (str.substr s 1 (- (str.len s) 1)))
            (assert (= (str.at s 0) " "))
            (assert (= (str.at t (- (str.len t) 1)) " "))
            (assert (not (= (str.at t 0) " ")))
            (assert (not (= (str.len t) 0)))
            (assert (= (str.indexof s "=" 0) (- 1)))
            (assert (not (str.contains s ",")))
        )", true, nullptr, 10000000);
    }

    static void tst_nseq_rejected_completion() {
        // Reduced PyEx HTTP-disposition case (Reynolds et al., CC BY 4.0).
        check_nseq_candidate_model(R"(
            (declare-const value1 String)
            (define-fun suffix () String
                (str.substr value1 (+ (str.indexof value1 "=" 0) 1)
                    (- (str.len value1) (+ (str.indexof value1 "=" 0) 1))))
            (define-fun trimmed () String
                (str.substr suffix 0 (- (str.len suffix) 1)))
            (assert (= (str.at trimmed (- (str.len trimmed) 1)) "\u{c}"))
            (assert (not (= (str.at trimmed 0) "\u{c}")))
            (assert (not (= (str.at (str.substr value1 0 (str.indexof value1 "=" 0)) 0) "\u{c}")))
            (assert (not (str.contains value1 ",")))
        )", true, nullptr, 2000000);
    }

    static void tst_nseq_conversion_completion_feedback() {
        // Reduced Py-Conbyte addStrings case (Wu, CC BY 4.0).
        check_nseq_candidate_model(R"(
            (declare-const num1 String)
            (declare-const num2 String)
            (define-fun signed ((s String)) Int
                (ite (str.prefixof "-" s)
                    (- (str.to_int (str.substr s 1 (- (str.len s) 1))))
                    (str.to_int s)))
            (define-fun valid ((s String)) Bool
                (ite (str.prefixof "-" s)
                    (and (not (= (- 1) (str.to_int (str.substr s 1 (- (str.len s) 1)))))
                         (> (str.len s) 1))
                    (not (= (- 1) (str.to_int s)))))
            (assert (>= (+ (signed (str.at num1 (+ (str.len num1) (- 3)))) 1) 10))
            (assert (valid (str.at num1 (+ (str.len num1) (- 3)))))
            (assert (>= (+ (- (- (- 1) 1) 1) (str.len num1)) 0))
            (assert (>= (+ (signed (str.at num1 (+ (str.len num1) (- 2)))) 1) 10))
            (assert (valid (str.at num1 (+ (str.len num1) (- 2)))))
            (assert (>= (+ (- (- 1) 1) (str.len num1)) 0))
            (assert (not (>= (+ (- (- 1) 1)
                (ite (< (str.len num1) (str.len num2)) (str.len num1) (str.len num2))) 0)))
            (assert (>= (+ (+ (signed (str.at num1 (+ (str.len num1) (- 1))))
                             (signed (str.at num2 (+ (str.len num2) (- 1))))) 0) 10))
            (assert (valid (str.at num2 (+ (str.len num2) (- 1)))))
            (assert (valid (str.at num1 (+ (str.len num1) (- 1)))))
            (assert (>= (+ (- 1)
                (ite (< (str.len num1) (str.len num2)) (str.len num1) (str.len num2))) 0))
            (assert (not (<= (signed num2) 0)))
            (assert (valid num2))
            (assert (not (= (str.len num2) 0)))
            (assert (not (<= (signed num1) 0)))
            (assert (valid num1))
            (assert (not (= (str.len num1) 0)))
            (assert (not (>= (+ (- (- (- (- 1) 1) 1) 1) (str.len num1)) 0)))
        )", true, nullptr, 10000000);
    }

    static void tst_nseq_short_stoi_bounds() {
        ast_manager m;
        reg_decl_plugins(m);
        seq_util u(m);
        arith_util a(m);
        expr_ref s(m.mk_fresh_const("s", u.str.mk_string_sort()), m);
        expr_ref i(m.mk_fresh_const("i", a.mk_int()), m);
        expr_ref zero(a.mk_int(0), m), one(a.mk_int(1), m);
        expr_ref_vector arguments(m);
        arguments.push_back(u.str.mk_at(s, i));
        arguments.push_back(u.str.mk_substr(s, i, one));
        arguments.push_back(u.str.mk_substr(s, i, zero));
        int upper_bounds[] = { 9, 9, -1 };
        params_ref p;
        p.set_sym("string_solver", symbol("nseq"));
        p.set_uint("max_conflicts", 0);
        // Exercise the conversion axioms rather than regular-language preprocessing.
        p.set_bool("seq.regular", false);
        for (unsigned j = 0; j < arguments.size(); ++j) {
            expr_ref conversion(u.str.mk_stoi(arguments.get(j)), m);
            expr_ref upper(a.mk_int(upper_bounds[j]), m);
            ref<solver> slv = mk_smt2_solver(m, p, symbol("QF_SLIA"));
            slv->assert_expr(a.mk_gt(conversion, upper));
            ENSURE(slv->check_sat(0, nullptr) == l_false);
        }
        check_nseq_candidate_model(R"(
            (declare-const s String)
            (assert (= (str.len s) 1))
            (assert (= (str.to_int (str.at s 0)) (- 1)))
            (assert (= (str.to_int (str.at s (- 1))) (- 1)))
            (assert (= (str.to_int (str.at s 1)) (- 1)))
        )");
        check_nseq_candidate_model(R"(
            (declare-const s String)
            (declare-const i Int)
            (assert (= (str.to_int (str.at s i)) 9))
        )");
        check_nseq_candidate_model(R"(
            (declare-const s String)
            (assert (= (str.to_int (str.++ (str.at s 0) (str.at s 1))) 42))
        )");
        check_nseq_candidate_model(R"(
            (declare-const s String)
            (assert (= (str.to_int (str.++ "0" (str.at s 0))) 7))
        )");
    }

    static void tst_nseq_narrow_ubv_conversion() {
        for (bool proofs : {false, true}) {
            ast_manager m(ast_config{proofs ? PGM_ENABLED : PGM_DISABLED});
            reg_decl_plugins(m);
            seq_util u(m);
            bv_util bv(m);
            params_ref p;
            p.set_sym("string_solver", symbol("nseq"));
            for (unsigned width : {1u, 2u, 3u}) {
                sort_ref domain(bv.mk_sort(width), m);
                expr_ref b(m.mk_fresh_const("b", domain), m);
                expr_ref converted(u.str.mk_ubv2s(b), m);
                for (unsigned digit : {0u, (1u << width) - 1}) {
                    scoped_rlimit limit(m.limit(), 2000000);
                    expr_ref numeral(bv.mk_numeral(digit, width), m);
                    expr_ref word(u.str.mk_string(std::to_string(digit).c_str()), m);
                    ref<solver> s = mk_smt2_solver(m, p, symbol("ALL"));
                    // Retain one alternative so the conversion must determine the value.
                    expr_ref adjacent(bv.mk_numeral(digit == 0 ? 1 : digit - 1, width), m);
                    s->assert_expr(digit == 0 ? bv.mk_ule(b, adjacent) : bv.mk_ule(adjacent, b));
                    s->assert_expr(m.mk_eq(converted, word));
                    ENSURE(s->check_sat(0, nullptr) == l_true);
                    model_ref model;
                    s->get_model(model);
                    expr_ref value(m);
                    ENSURE(model.get() && model->eval(to_app(b)->get_decl(), value) && value == numeral);
                    s->push();
                    s->assert_expr(m.mk_not(m.mk_eq(b, numeral)));
                    ENSURE(s->check_sat(0, nullptr) == l_false);
                    if (proofs)
                        ENSURE(count_seq_proofs(m, s->get_proof(), symbol("seq-ubv2s")) > 0);
                    s->pop(1);
                    ENSURE(s->check_sat(0, nullptr) == l_true);
                }
            }
        }
    }

    static void tst_nseq_ubv_cancellation() {
        for (bool proofs : {false, true}) {
            for (unsigned budget : {256u, 512u, 1024u, 2048u, 4096u}) {
                ast_manager m(ast_config{proofs ? PGM_ENABLED : PGM_DISABLED});
                reg_decl_plugins(m);
                seq_util u(m);
                bv_util bv(m);
                params_ref p;
                p.set_sym("string_solver", symbol("nseq"));
                solver_ref s = mk_smt_solver(m, p, symbol("ALL"));
                expr_ref b(m.mk_const("b", bv.mk_sort(8)), m);
                for (unsigned i = 0; i < 8; ++i) {
                    expr_ref bit(bv.mk_extract(i, i, b), m);
                    expr_ref value(bv.mk_numeral((37u >> i) & 1u, 1), m);
                    s->assert_expr(m.mk_eq(bit, value));
                }
                expr_ref converted(u.str.mk_ubv2s(b), m);
                expr_ref word(u.str.mk_string("38"), m);
                s->push();
                s->assert_expr(m.mk_eq(converted, word));
                {
                    scoped_rlimit limit(m.limit(), budget);
                    try {
                        ENSURE(s->check_sat(0, nullptr) != l_true);
                    }
                    catch (z3_exception const& ex) {
                        ENSURE(std::string(ex.what()) == "max. resource limit exceeded" ||
                               std::string(ex.what()) == "canceled" ||
                               std::string(ex.what()) == "push canceled");
                    }
                }
                {
                    scoped_rlimit limit(m.limit(), 2000000);
                    ENSURE(s->check_sat(0, nullptr) == l_false);
                }
                {
                    scoped_rlimit limit(m.limit(), 2000000);
                    s->pop(1);
                    word = u.str.mk_string("37");
                    s->assert_expr(m.mk_eq(converted, word));
                    lbool result = s->check_sat(0, nullptr);
                    if (result != l_true)
                        std::cerr << "UBV SAT recovery: proofs=" << proofs << " budget=" << budget
                                  << " result=" << result << " reason=" << s->reason_unknown() << '\n';
                    ENSURE(result == l_true);
                    model_ref model;
                    s->get_model(model);
                    ENSURE(model && model->are_equal(converted, word));
                }
            }
        }
    }

    static void tst_nseq_axiom_cancellation() {
        char const* inputs[] = {
            R"(
                (declare-const s String)
                (assert (= (str.to_int (str.at s 0)) 17))
            )",
            R"(
                (declare-const s String)
                (assert (= (str.substr s 1 2) "ab"))
                (assert (= (str.len s) 3))
                (assert (distinct (str.indexof s "ab" 0) 1))
            )",
            R"(
                (declare-fun f (Int Int) Int)
                (declare-const s (Seq Int))
                (assert (= (seq.len s) 1))
                (assert (= (seq.foldl f 0 s) 5))
                (assert (distinct (f 0 (seq.nth s 0)) 5))
            )"
        };
        for (char const* input : inputs) {
            for (bool proofs : {false, true}) {
                unsigned interruptions = 0;
                for (unsigned budget : {16u, 64u, 256u, 1024u, 4096u}) {
                    ast_manager m(ast_config{proofs ? PGM_ENABLED : PGM_DISABLED});
                    reg_decl_plugins(m);
                    cmd_context cmd(false, &m);
                    std::istringstream is(input);
                    ENSURE(parse_smt2_commands(cmd, is));
                    params_ref p;
                    p.set_sym("string_solver", symbol("nseq"));
                    p.set_bool("seq.regular", false);
                    solver_ref s = mk_smt_solver(m, p, symbol("ALL"));
                    s->push();
                    for (expr* assertion : cmd.assertions()) s->assert_expr(assertion);
                    {
                        scoped_rlimit limit(m.limit(), budget);
                        try {
                            lbool result = s->check_sat(0, nullptr);
                            interruptions += result == l_undef;
                            ENSURE(result != l_true);
                        }
                        catch (z3_exception const& ex) {
                            ENSURE(std::string(ex.what()) == "max. resource limit exceeded" ||
                                   std::string(ex.what()) == "canceled" ||
                                   std::string(ex.what()) == "push canceled");
                            ++interruptions;
                        }
                    }
                    {
                        scoped_rlimit limit(m.limit(), 2000000);
                        lbool result = s->check_sat(0, nullptr);
                        if (result != l_false)
                            std::cerr << "axiom recovery: proofs=" << proofs << " budget=" << budget
                                      << " result=" << result << '\n' << input << '\n';
                        ENSURE(result == l_false);
                        if (proofs) ENSURE(s->get_proof());
                        s->pop(1);
                        ENSURE(s->check_sat(0, nullptr) == l_true);
                        s->push();
                        for (expr* assertion : cmd.assertions()) s->assert_expr(assertion);
                        ENSURE(s->check_sat(0, nullptr) == l_false);
                        s->pop(1);
                    }
                }
                ENSURE(interruptions > 0);
            }
        }
    }

    static void tst_nseq_small_itos_bounds() {
        char const* inputs[] = {
            R"(
                (declare-const n Int)
                (assert (<= n 9))
                (assert (> (str.len (str.from_int n)) 1))
            )",
            R"(
                (declare-const a Int)
                (declare-const b Int)
                (declare-const c Int)
                (declare-const d Int)
                (assert (and (<= a 9) (<= b 9) (<= c 9) (<= d 9)))
                (assert (> (str.len (str.++ (str.from_int a) (str.from_int b)
                                          (str.from_int c) (str.from_int d))) 4))
            )"
        };
        for (char const* input : inputs) {
            ast_manager m;
            reg_decl_plugins(m);
            scoped_rlimit limit(m.limit(), 100000);
            cmd_context cmd(false, &m);
            std::istringstream is(input);
            ENSURE(parse_smt2_commands(cmd, is));
            params_ref p;
            p.set_sym("string_solver", symbol("nseq"));
            p.set_uint("max_conflicts", 0);
            ref<solver> slv = mk_smt2_solver(m, p, symbol("QF_SLIA"));
            for (expr* assertion : cmd.assertions())
                slv->assert_expr(assertion);
            ENSURE(slv->check_sat(0, nullptr) == l_false);
        }
        check_nseq_candidate_model(R"(
            (declare-const n Int)
            (assert (>= n 10))
            (assert (= (str.from_int n) "10"))
        )");
    }

    static void tst_nseq_single_char_stoi_digit() {
        ast_manager m;
        reg_decl_plugins(m);
        scoped_rlimit limit(m.limit(), 1000000);
        seq_util u(m);
        arith_util a(m);
        expr_ref s(m.mk_fresh_const("s", u.str.mk_string_sort()), m);
        expr_ref i(m.mk_fresh_const("i", a.mk_int()), m);
        expr_ref one(a.mk_int(1), m);
        expr_ref_vector arguments(m);
        arguments.push_back(u.str.mk_at(s, i));
        arguments.push_back(u.str.mk_substr(s, i, one));
        for (expr* arg : arguments) {
            for (unsigned digit : {0u, 3u}) {
                params_ref p;
                p.set_sym("string_solver", symbol("nseq"));
                p.set_bool("model", true);
                ref<solver> slv = mk_smt2_solver(m, p, symbol("QF_SLIA"));
                expr_ref conversion(u.str.mk_stoi(arg), m);
                expr_ref value(m.mk_eq(conversion, a.mk_int(digit)), m);
                char text[] = {static_cast<char>('0' + digit), 0};
                expr_ref word(u.str.mk_string(text), m);
                expr_ref concrete(m.mk_eq(arg, word), m);
                slv->assert_expr(value);
                slv->push();
                slv->assert_expr(m.mk_not(concrete));
                ENSURE(slv->check_sat(0, nullptr) == l_false);
                slv->pop(1);
                slv->assert_expr(concrete);
                ENSURE(slv->check_sat(0, nullptr) == l_true);
                model_ref md;
                slv->get_model(md);
                ENSURE(md && md->is_true(value) && md->is_true(concrete));
            }
        }
        for (expr* arg : arguments) {
            params_ref p;
            p.set_sym("string_solver", symbol("nseq"));
            ref<solver> slv = mk_smt2_solver(m, p, symbol("QF_SLIA"));
            expr_ref condition(m.mk_fresh_const("condition", m.mk_bool_sort()), m);
            expr_ref conversion(u.str.mk_stoi(arg), m);
            expr_ref seven(a.mk_int(7), m);
            expr_ref selected(m.mk_ite(condition, seven, conversion), m);
            expr_ref zero(a.mk_int(0), m);
            expr_ref word(u.str.mk_string("0"), m);
            slv->assert_expr(m.mk_eq(selected, zero));
            slv->assert_expr(m.mk_not(m.mk_eq(arg, word)));
            ENSURE(slv->check_sat(0, nullptr) == l_false);
        }
        check_nseq_candidate_model(R"(
            (declare-const s String)
            (declare-const c Bool)
            (assert (= (str.to_int (str.at s 0)) 1))
            (assert (= (ite c (str.to_int (str.at s 0)) 0) 0))
        )");
        check_nseq_candidate_model(R"(
            (declare-const s String)
            (assert (= (str.len s) 1))
            (assert (= (str.to_int (str.at s 0)) (- 1)))
            (assert (not (= (str.to_int (str.at s 0)) 0)))
        )");
        check_nseq_candidate_model(R"(
            (declare-const s String)
            (assert (= (str.len s) 1))
            (assert (= (str.to_int (str.++ "0" (str.at s 0))) 0))
        )");
    }

    static void tst_nseq_stoi_sat_reconciliation() {
        auto signed_value = [](std::string const& s) {
            return "(ite (str.prefixof \"-\" " + s + ") (- (str.to_int (str.substr " + s +
                " 1 (- (str.len " + s + ") 1)))) (str.to_int " + s + "))";
        };
        auto valid = [](std::string const& s) {
            return "(ite (str.prefixof \"-\" " + s +
                ") (and (ite (= (- 1) (str.to_int (str.substr " + s + " 1 (- (str.len " + s +
                ") 1)))) false true) (> (str.len " + s +
                ") 1)) (ite (= (- 1) (str.to_int " + s + ")) false true))";
        };
        std::string digit = "(str.at abbr 2)";
        std::string decimal = "(str.++ (str.from_int 0) (str.from_int " + signed_value(digit) + "))";
        std::ostringstream input;
        input << "(declare-const word String)\n(declare-const abbr String)\n"
              << "(assert (not (>= (+ 2 " << signed_value(decimal) << ") (str.len word))))\n"
              << "(assert (not (str.in_re (str.at abbr 3) (re.+ (re.range \"0\" \"9\")))))\n"
              << "(assert " << valid(decimal) << ")\n"
              << "(assert (not (= " << signed_value(digit) << " 0)))\n"
              << "(assert " << valid(digit) << ")\n"
              << "(assert (str.in_re " << digit << " (re.+ (re.range \"0\" \"9\"))))\n"
              << "(assert (= (str.at word 1) (str.at abbr 1)))\n"
              << "(assert (not (>= 1 (str.len word))))\n"
              << "(assert (not (str.in_re (str.at abbr 1) (re.+ (re.range \"0\" \"9\")))))\n"
              << "(assert (= (str.at word 0) (str.at abbr 0)))\n"
              << "(assert (not (>= 0 (str.len word))))\n"
              << "(assert (not (str.in_re (str.at abbr 0) (re.+ (re.range \"0\" \"9\")))))\n"
              << "(assert (= (str.at word 4) (str.at abbr 3)))\n";
        check_nseq_candidate_model(input.str().c_str(), true, nullptr, 6000000);
    }

    static void tst_nseq_candidate_model() {
        check_nseq_candidate_model(R"(
            (declare-const s String)
            (assert (>= (str.len s) 2))
            (assert (not (str.contains s ",")))
            (assert (not (str.contains s "=")))
        )");
        check_nseq_candidate_model(R"(
            (declare-const x String)
            (declare-const v Int)
            (assert (str.in_re x (re.++ (re.* (str.to_re "a")) (re.+ (str.to_re "b")))))
            (assert (str.in_re x (re.++ (str.to_re "a") (re.* (str.to_re "b")))))
            (assert (str.in_re x (re.* (re.range "a" "u"))))
            (assert (str.in_re x (re.++ (re.* (str.to_re "a")) (str.to_re "b"))))
            (assert (not (str.in_re (str.++ "a" x "b") (re.++ (re.* (str.to_re "a")) (str.to_re "b")))))
            (assert (= (* v 2) (+ (str.len x) 2)))
        )", true, "v");
        check_nseq_candidate_model(R"(
            (declare-const x String)
            (declare-const z Int)
            (assert (not (= (str.contains (str.substr x z z) "A")
                            (str.prefixof "A" (str.substr x z z)))))
        )");
        check_nseq_candidate_model(R"(
            (declare-const x String)
            (define-fun i () Int (+ (str.indexof x " " 0) 1))
            (define-fun y () String (str.substr x i (- (str.len x) i)))
            (define-fun j () Int (+ (str.indexof y "." 0) 1))
            (define-fun z () String (str.substr y j (- (str.len y) j)))
            (assert (= (str.len z) 0))
            (assert (str.contains y "."))
            (assert (> (str.len y) 0))
            (assert (not (str.contains y " ")))
            (assert (str.contains x " "))
            (assert (> (str.len x) 0))
            (assert (>= i 0))
            (assert (>= (- (str.len x) i) 0))
            (assert (>= j 0))
            (assert (>= (- (str.len y) j) 0))
        )");
        check_nseq_candidate_model(R"(
            (declare-const x String)
            (declare-const y String)
            (declare-const t String)
            (declare-const n String)
            (assert (= (str.++ x y) (str.++ t n)))
            (assert (str.in_re n (re.* (str.to_re ""))))
            (assert (< (str.len x) (str.to_int t)))
        )", false);
    }

} // namespace

    // Block compression should solve `X.a.Y = aaaa.b` within depth 1.
    static void tst_block_compression_sat() {
        ast_manager m;
        reg_decl_plugins(m);
        seq_util u(m);
        sort* s = u.str.mk_string_sort();
        expr_ref X(m.mk_fresh_const("X", s), m), Y(m.mk_fresh_const("Y", s), m);
        expr_ref lhs(u.str.mk_concat(X, u.str.mk_concat(u.str.mk_string(zstring("a")), Y)), m);
        expr_ref rhs(u.str.mk_string(zstring("aaaab")), m);
        ENSURE(solve_eq(m, u, lhs, rhs, 1) == stx::search_result::sat);
    }

void tst_seq_proof() {
    tst_seq_proof_constructor();
    tst_proof_source_growth();
    tst_seq_proof_checker();
    tst_constraint_proofs();
    tst_projected_premises();
    tst_assumption_contexts();
    tst_split_coverage();
    tst_balanced_split_coverage();
    tst_diseq_split_coverage();
    tst_completion_fallback();
    tst_nseq_proof();
    tst_nseq_proof_repeats();
    tst_nseq_axiom_repeats();
    tst_branch_then_unsat(true);
}

void tst_seq_eq_facet_long() {
    tst_nseq_narrow_ubv_conversion();
    tst_nseq_ubv_cancellation();
}

void tst_seq_eq_facet() {
    tst_stoi_reentrant_axioms();
    tst_stoi_reentrant_axioms(true);
    tst_stoi_scheduling_bounds();
    tst_nseq_axiom_cancellation();
    tst_nseq_axiom_provenance();
    tst_ambient_fresh_vars();
    tst_element_equality_substitution();
    tst_subst_log_hidden_reads();
    tst_word_eq_finite_priority();
    tst_word_eq_finite_priority(true);
    tst_eq_approx_memberships();
    tst_eq_approx_conjunctive_views();
    tst_eq_approx_scopes();
    tst_eq_approx_unsupported_views();
    tst_eq_approx_generic_sequences();
    tst_eq_approx_symbolic_predicate();
    tst_eq_approx_budget();
    tst_word_eq_positional_bound(false);
    tst_word_eq_positional_bound(true);
    tst_word_eq_positional_bound(false, true);
    tst_word_eq_positional_bound(false, false, true);
    tst_word_eq_proved_length_alignment();
    tst_word_eq_proved_length_alignment(true);
    tst_word_eq_proved_length_alignment(false, true);
    tst_word_eq_proved_length_alignment(false, false, true);
    tst_word_eq_proved_length_alignment(false, false, false, true);
    tst_trivial_sat();
    tst_symbol_clash_unsat();
    tst_commute_sat();
    tst_model_completion_records_string_witness();
    tst_branch_then_unsat();
    tst_depth_cutoff();
    tst_deq_trivial_sat();
    tst_deq_unit_nonempty_sat();
    tst_deq_empty_length();
    tst_deq_disjoint_stars();
    tst_deq_trivial_unsat();
    tst_deq_reacts_to_eq_branch_sat();
    tst_eq_split_find_point();
    tst_eq_split_find_point_none();
    tst_eq_split_progress_sat();
    tst_deq_split_free_vars_sat();
    tst_deq_split_equal_consts_unsat();
    tst_deq_split_multiple_units_sat();
    tst_word_eq_split_char_eq_sat();
    tst_block_compression_sat();
    tst_nseq_index_suffix_axiom();
    tst_nseq_index_suffix_axiom(true);
    tst_nseq_index_suffix_axiom(false, true);
    tst_nseq_index_suffix_axiom(false, false, 0x1f642);
    tst_nseq_index_suffix_axiom(false, true, '=', true);
    tst_nseq_index_suffix_axiom(false, false, '=', false, true);
    tst_nseq_length_model();
    tst_nseq_empty_diseq();
    tst_nseq_split_identity();
    tst_nseq_regex_bounds();
    tst_nseq_candidate_model();
    tst_nseq_nth_models();
    tst_nseq_symbolic_ncontains_models();
    tst_nseq_qfs_character_models();
    tst_nseq_large_membership_models();
    tst_nseq_large_witness_models();
    tst_nseq_ho_lengths();
    tst_nseq_map_predicates();
    tst_nseq_array_map_models();
    tst_nseq_incremental_array_map_models();
    tst_nseq_epsilon_intersection_models();
    tst_nseq_stoi_model_completion();
    tst_nseq_disjoint_stars();
    tst_nseq_regex_diseq_completion();
    tst_nseq_contains_index();
    tst_nseq_fixed_lengths();
    tst_nseq_rejected_completion();
    tst_nseq_conversion_completion_feedback();
    tst_nseq_short_stoi_bounds();
    tst_nseq_small_itos_bounds();
    tst_nseq_single_char_stoi_digit();
    tst_nseq_stoi_sat_reconciliation();
    std::cout << "seq_eq_facet: all tests passed\n";
}
