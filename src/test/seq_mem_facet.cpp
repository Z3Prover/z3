/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    seq_mem_facet.cpp (test)

Abstract:

    Unit tests for `seq::mem_facet`.

--*/
#include "ast/ast.h"
#include "ast/reg_decl_plugins.h"
#include "ast/seq_decl_plugin.h"
#include "ast/arith_decl_plugin.h"
#include "ast/bv_decl_plugin.h"
#include "ast/for_each_expr.h"
#include "ast/datatype_decl_plugin.h"
#include "ast/rewriter/seq_regex_witness.h"
#include "ast/seq/seq_mem_facet.h"
#include "ast/seq/seq_assumption_facet.h"
#include "ast/seq/seq_proof.h"
#include "smt/seq_solver_facet.h"
#include "util/rlimit.h"
#include "util/z3_exception.h"
#include <iostream>
#include <string>

namespace {

    static void tst_predicate_algebra() {
        ast_manager m;
        reg_decl_plugins(m);
        seq_util u(m);
        bv_util bv(m);
        datatype_util dt(m);

        auto check_domain = [&](sort* s, expr_ref_vector const& values) {
            expr_ref v0(m.mk_var(0, s), m);
            seq::predicate_algebra algebra(m, u, s, v0);
            expr_ref raw_exhausted(m.mk_true(), m);
            for (expr* value : values) {
                expr_ref atom(m.mk_eq(v0, value), m);
                expr_ref neg(m.mk_not(atom), m);
                raw_exhausted = m.mk_and(raw_exhausted, neg);
            }
            ENSURE(algebra.eval(raw_exhausted) == l_false);
            ENSURE(algebra.normalize(raw_exhausted) == algebra.mk_bottom());
            unsigned end = 1u << values.size();
            for (unsigned mask = 0; mask < end; ++mask) {
                expr_ref p = algebra.mk_bottom();
                for (unsigned i = 0; i < values.size(); ++i)
                    if (mask & (1u << i)) {
                        expr_ref atom(m.mk_eq(v0, values[i]), m);
                        p = algebra.mk_or(p, atom);
                    }
                expr_ref neg = algebra.mk_not(p);
                expr_ref other = algebra.mk_top();
                for (unsigned i = values.size(); i-- > 0;)
                    if (!(mask & (1u << i))) {
                        expr_ref atom(m.mk_eq(values[i], v0), m);
                        expr_ref excluded(m.mk_not(atom), m);
                        other = m.mk_and(other, excluded);
                    }
                ENSURE(p == algebra.normalize(other));
                ENSURE(algebra.normalize(p) == p);
                ENSURE(algebra.mk_not(neg) == p);
                for (bool complement : {false, true}) {
                    expr_ref witness(m);
                    unsigned expected = complement ? (end - 1) ^ mask : mask;
                    expr* predicate = complement ? neg.get() : p.get();
                    ENSURE(algebra.eval(predicate, &witness) == (expected ? l_true : l_false));
                    if (expected) {
                        bool valid = false;
                        for (unsigned i = 0; i < values.size(); ++i)
                            valid |= (expected & (1u << i)) && m.are_equal(witness, values[i]);
                        ENSURE(valid);
                    }
                }
                expr_ref empty = algebra.mk_and(p, neg);
                expr_ref full = algebra.mk_or(p, neg);
                ENSURE(algebra.eval(empty) == l_false);
                ENSURE(algebra.eval(full) == l_true);
                ENSURE(!algebra.less(p, p));
                ENSURE(algebra.less(p, neg) == (p->get_id() < neg->get_id()));
                ENSURE(algebra.less(p, neg) != algebra.less(neg, p));

                guard_set accumulated(m, u, s, v0);
                accumulated.conjoin(p);
                guard_set branch = accumulated;
                branch.conjoin(neg);
                ENSURE(branch.eval(nullptr) == l_false);
                ENSURE(accumulated.eval(nullptr) == (mask ? l_true : l_false));
            }
            sort_ref seq_sort(u.str.mk_seq(s), m);
            sort_ref re_sort(u.re.mk_re(seq_sort), m);
            expr_ref all(u.re.mk_empty(re_sort), m), partial(all, m);
            expr_ref last_word(m);
            for (expr* value : values) {
                last_word = u.str.mk_unit(value);
                expr_ref singleton(u.re.mk_to_re(last_word), m);
                partial = all;
                all = u.re.mk_union(all, singleton);
            }
            expr_ref full_char(u.re.mk_full_char(re_sort), m);
            expr_ref not_partial(u.re.mk_complement(partial), m);
            expr_ref remaining(u.re.mk_inter(full_char, not_partial), m);
            expr_ref star(u.re.mk_star(all), m);
            expr_ref exhausted(u.re.mk_complement(star), m);
            seq_rewriter rw(m);
            for (auto mode : {seq::transition_mode::brzozowski_tm,
                              seq::transition_mode::light_antimirov_tm}) {
                seq::regex_witness finder(rw, mode);
                expr_ref word(m);
                ENSURE(finder.get_witness(remaining, word) == l_true);
                ENSURE(word == last_word);
                ENSURE(finder.nonempty(exhausted) == l_false);
            }
        };

        expr_ref_vector booleans(m);
        booleans.push_back(m.mk_false());
        booleans.push_back(m.mk_true());
        check_domain(m.mk_bool_sort(), booleans);
        expr_ref b0(m.mk_var(0, m.mk_bool_sort()), m), witness(m);
        seq::predicate_algebra bools(m, u, m.mk_bool_sort(), b0);
        ENSURE(bools.eval(b0, &witness) == l_true && m.is_true(witness));
        expr_ref not_b0 = bools.mk_not(b0);
        ENSURE(bools.eval(not_b0, &witness) == l_true && m.is_false(witness));
        expr_ref parameter(m.mk_const("guard-bool-parameter", m.mk_bool_sort()), m);
        expr_ref symbolic(m.mk_eq(b0, parameter), m);
        ENSURE(bools.eval(symbolic) == l_undef);

        for (unsigned width : {1u, 2u, 3u}) {
            sort_ref s(bv.mk_sort(width), m);
            expr_ref_vector values(m);
            for (unsigned i = 0; i < (1u << width); ++i)
                values.push_back(bv.mk_numeral(rational(i), width));
            check_domain(s, values);
        }
        for (unsigned width : {31u, 32u, 33u, 64u, 257u}) {
            sort_ref s(bv.mk_sort(width), m);
            expr_ref v0(m.mk_var(0, s), m);
            seq::predicate_algebra algebra(m, u, s, v0);
            expr_ref p = algebra.mk_top();
            for (unsigned i : {0u, 1u}) {
                expr_ref value(bv.mk_numeral(rational(i), width), m);
                expr_ref eq(m.mk_eq(v0, value), m);
                expr_ref neg = algebra.mk_not(eq);
                p = algebra.mk_and(p, neg);
            }
            ENSURE(algebra.eval(p, &witness) == l_true);
            rational value;
            ENSURE(bv.is_numeral(witness, value) && value == rational(2));
            expr_ref a(m.mk_const("guard-a", s), m), b(m.mk_const("guard-b", s), m);
            expr_ref eq_a(m.mk_eq(v0, a), m), eq_b(m.mk_eq(v0, b), m);
            expr_ref not_b = algebra.mk_not(eq_b);
            p = algebra.mk_and(eq_a, not_b);
            ENSURE(algebra.eval(p) == l_undef);
            expr_ref one(bv.mk_numeral(rational(1), width), m);
            expr_ref successor(bv.mk_bv_add(v0, one), m);
            p = m.mk_eq(v0, successor);
            ENSURE(algebra.eval(p) == l_undef);
            expr_ref zero(bv.mk_numeral(rational(0), width), m);
            expr_ref eq_zero(m.mk_eq(v0, zero), m), eq_one(m.mk_eq(v0, one), m);
            p = m.mk_eq(eq_zero, eq_one);
            ENSURE(algebra.eval(p, &witness) == l_true);
            ENSURE(bv.is_numeral(witness, value) && value == rational(2));
        }

        for (unsigned size : {1u, 2u, 3u}) {
            ptr_vector<constructor_decl> constructors;
            for (unsigned i = 0; i < size; ++i)
                constructors.push_back(mk_constructor_decl(symbol(i), symbol(i + size), 0, nullptr));
            datatype_decl* decl = mk_datatype_decl(dt, symbol(size), 0, nullptr,
                                                  size, constructors.data());
            sort_ref_vector sorts(m);
            ENSURE(dt.plugin().mk_datatypes(1, &decl, 0, nullptr, sorts));
            sort* s = sorts.get(0);
            expr_ref_vector values(m);
            for (func_decl* c : *dt.get_datatype_constructors(s))
                values.push_back(m.mk_const(c));
            check_domain(s, values);
            expr_ref v0(m.mk_var(0, s), m);
            seq::predicate_algebra algebra(m, u, s, v0);
            expr_ref parameter(m.mk_const("guard-enum-parameter", s), m);
            expr_ref eq(m.mk_eq(v0, parameter), m);
            ENSURE(algebra.eval(eq) == l_undef);
        }

        {
            sort_ref strings(u.str.mk_string_sort(), m);
            expr_ref s0(m.mk_var(0, strings), m);
            seq::predicate_algebra algebra(m, u, strings, s0);
            expr_ref_vector excluded(m);
            excluded.push_back(u.str.mk_string(zstring("")));
            unsigned zero = 0;
            excluded.push_back(u.str.mk_string(zstring(1, &zero)));
            excluded.push_back(u.str.mk_string(zstring("US")));
            excluded.push_back(u.str.mk_string(zstring("AE")));
            expr_ref predicate(m.mk_true(), m);
            for (expr* value : excluded) {
                expr_ref eq(m.mk_eq(s0, value), m);
                predicate = algebra.mk_and(predicate, algebra.mk_not(eq));
            }
            ENSURE(algebra.eval(predicate, &witness) == l_true);
            for (expr* value : excluded)
                ENSURE(m.are_distinct(witness, value));
            expr_ref eq(m.mk_eq(s0, excluded.get(2)), m);
            expr_ref contradiction = algebra.mk_and(eq, algebra.mk_not(eq));
            ENSURE(algebra.eval(contradiction) == l_false);
            expr_ref parameter(m.mk_const("guard-string-parameter", strings), m);
            expr_ref other(m.mk_const("guard-string-other", strings), m);
            expr_ref eq_parameter(m.mk_eq(s0, parameter), m);
            expr_ref eq_other(m.mk_eq(s0, other), m);
            expr_ref symbolic = algebra.mk_and(eq_parameter, algebra.mk_not(eq_other));
            ENSURE(algebra.eval(symbolic) == l_undef);

            sort* element_sort = strings;
            symbol name("x");
            expr_ref body_u(m.mk_eq(s0, excluded.get(2)), m);
            expr_ref body_a(m.mk_eq(s0, excluded.get(3)), m);
            expr_ref lambda_u(m.mk_lambda(1, &element_sort, &name, body_u), m);
            expr_ref lambda_a(m.mk_lambda(1, &element_sort, &name, body_a), m);
            expr_ref regex_u(u.re.mk_of_pred(lambda_u), m);
            expr_ref regex_a(u.re.mk_of_pred(lambda_a), m);
            sort_ref words(u.str.mk_seq(strings), m);
            expr_ref all(u.re.mk_full_seq(u.re.mk_re(words)), m);
            expr_ref prefix_u(u.re.mk_concat(all, regex_u), m);
            expr_ref prefix_a(u.re.mk_concat(all, regex_a), m);
            expr_ref contains_u(u.re.mk_concat(prefix_u, all), m);
            expr_ref contains_a(u.re.mk_concat(prefix_a, all), m);
            expr_ref avoiding_a(u.re.mk_complement(contains_a), m);
            expr_ref language(u.re.mk_inter(contains_u, avoiding_a), m);
            expr_ref conflict(u.re.mk_inter(language, contains_a), m);
            seq_rewriter rw(m);
            for (auto mode : {seq::transition_mode::brzozowski_tm,
                              seq::transition_mode::light_antimirov_tm}) {
                seq::regex_witness finder(rw, mode);
                expr_ref word(m);
                ENSURE(finder.get_witness(language, word) == l_true);
                expr_ref_vector tokens(m);
                u.str.get_concat_units(word, tokens);
                expr* element = nullptr;
                ENSURE(tokens.size() == 1 && u.str.is_unit(tokens.get(0), element));
                ENSURE(m.are_equal(element, excluded.get(2)));
                ENSURE(finder.nonempty(conflict) == l_false);
            }
        }

        sort_ref chars(u.mk_char_sort(), m);
        expr_ref c0(m.mk_var(0, chars), m);
        seq::predicate_algebra::cache cache(m);
        seq::predicate_algebra characters(m, u, chars, c0, &cache);
        expr_ref ch(u.mk_char('a'), m);
        expr_ref eq(m.mk_eq(c0, ch), m);
        ENSURE(characters.eval(eq, &witness) == l_true && witness == ch);
        expr_ref neg = characters.mk_not(eq);
        expr_ref lo(u.mk_le(ch, c0), m), hi(u.mk_le(c0, ch), m);
        expr_ref bounded(m.mk_and(lo, hi), m);
        ENSURE(characters.normalize(bounded) == characters.normalize(eq));
        expr_ref next(u.mk_char('b'), m);
        expr_ref eq_next(m.mk_eq(c0, next), m);
        expr_ref adjacent(m.mk_or(eq_next, eq), m);
        expr_ref upper(u.mk_le(c0, next), m);
        expr_ref interval(m.mk_and(upper, lo), m);
        ENSURE(characters.normalize(adjacent) == characters.normalize(interval));
        expr_ref double_neg(m.mk_not(neg), m);
        ENSURE(characters.normalize(double_neg) == characters.normalize(eq));
        seq_rewriter rw(m);
        expr_ref unit(u.str.mk_unit(ch), m);
        expr_ref singleton(u.re.mk_to_re(unit), m);
        expr_ref range(u.re.mk_range(unit, unit), m);
        auto& derive = rw.get_derive();
        expr_ref d1 = derive(seq::derivative_kind::brzozowski_t, singleton);
        expr_ref d2 = derive(seq::derivative_kind::brzozowski_t, range);
        ENSURE(d1 == d2);
        guard_set accumulated(m, u, chars, c0, &cache);
        accumulated.conjoin(eq);
        accumulated.conjoin(neg);
        ENSURE(accumulated.eval(nullptr) == l_false);
    }

    struct fixture {
        struct ambient_context : seq::null_ambient_context<seq::eq_tree::dep_tracker> {
            using null_ambient_context::null_ambient_context;
            theory_seq_params params;
            theory_seq_params const& fparams() const override { return params; }
        };
        ast_manager      m;
        seq_util         u;
        arith_util       a;
        seq_rewriter     rw;
        trail_stack      trail;
        ambient_context  ac;
        seq::eq_tree     tree;
        seq::eq_tree::node* root;
        seq::sub_solver  solver;
        stx::facet_id    eq_id;
        stx::facet_id    deq_id;
        stx::facet_id    mem_id;
        stx::facet_id    arith_id;
        stx::facet_id    assumption_id;

        static ast_manager& init_plugins(ast_manager& m) { reg_decl_plugins(m); return m; }

        fixture(bool extract_witness = true, bool proofs = false) :
            m(ast_config{proofs ? PGM_ENABLED : PGM_DISABLED}),
            u((init_plugins(m), m)), a(m), rw(m),
            ac(m, u, trail),
            tree(trail, m.limit()),
            root(tree.mk_root()),
            solver(m, a, tree.dep_mgr()),
            eq_id(tree.register_facet<seq::eq_facet>(*root, m, u, tree.dep_mgr())),
            deq_id(tree.register_facet<seq::deq_facet>(*root, m, u, tree.dep_mgr())),
            mem_id(tree.register_facet<seq::mem_facet>(*root, m, u, tree.dep_mgr(), rw, ac)),
            arith_id(tree.register_facet<seq::solver_facet>(*root, m, u, solver)),
            assumption_id(tree.register_facet<seq::assumption_facet>(*root, m, &tree.dep_mgr()))
        {
            ac.set_eq_id(eq_id);
            ac.set_deq_id(deq_id);
            ac.set_mem_id(mem_id);
            ac.set_arith_id(arith_id);
            ac.set_assumption_id(assumption_id);
            tree.set_ambient_context(&ac);
            tree.add_propagation_plugin(alloc(seq::eq_propagation, m, u));
            tree.add_propagation_plugin(alloc(seq::mem_propagation, m, u, rw, extract_witness));
            tree.add_propagation_plugin(alloc(seq::arith_propagation, m, u));
            tree.add_split_plugin(alloc(seq::mem_monadic_split, m, u, rw, ac));
            tree.add_split_plugin(alloc(seq::word_eq_split, m, u));
            tree.set_max_search_depth(12);
        }
    };

    stx::search_result solve_mem(fixture& f, std::function<void(seq::eq_tree::node*)> init, unsigned depth = 12) {
        init(f.root);
        f.tree.set_max_search_depth(depth);
        return f.tree.solve();
    }

    static void tst_symbolic_unit_reach(bool accepting) {
        fixture f;
        expr_ref ch(f.m.mk_fresh_const("ch", f.u.mk_char_sort()), f.m);
        expr_ref word(f.u.str.mk_unit(ch), f.m);
        expr_ref letter(f.u.str.mk_string("a"), f.m);
        expr_ref state(f.u.re.mk_to_re(letter), f.m);
        expr_ref empty(f.u.str.mk_string(""), f.m);
        expr_ref target(accepting ? f.u.re.mk_to_re(empty) : state.get(), f.m);
        f.tree.add_split_plugin(alloc(seq::mem_char_split, f.m, f.u, f.rw));
        auto result = solve_mem(f, [&](seq::eq_tree::node* root) {
            f.ac.mem_facet(*root).add(seq::str_mem(f.m, word, seq::view::reach(state, target, f.m), nullptr));
        });
        ENSURE(result == (accepting ? stx::search_result::sat : stx::search_result::unsat));
    }

    // mem_facet updates append new entries and deactivate old ones, so
    // tests must look for the single active membership.
    static seq::str_mem const& only_active_membership(seq::mem_facet const& mf) {
        seq::str_mem const* found = nullptr;
        for (auto const& sm : mf.memberships()) {
            if (!sm.active())
                continue;
            ENSURE(!found);   // exactly one active membership expected
            found = &sm;
        }
        ENSURE(found);
        return *found;
    }

    // All words over {a,b,c} with #letter == residue (mod modulus).
    static expr_ref count_regex(fixture& f, char letter, unsigned modulus, unsigned residue) {
        expr_ref other(f.u.re.mk_empty(f.u.re.mk_re(f.u.str.mk_string_sort())), f.m);
        for (char c : {'a', 'b', 'c'})
            if (c != letter) {
                char text[] = {c, 0};
                expr_ref r(f.u.re.mk_to_re(f.u.str.mk_string(text)), f.m);
                other = f.u.re.mk_union(other, r);
            }
        other = f.u.re.mk_star(other);
        char text[] = {letter, 0};
        expr_ref one(f.u.re.mk_to_re(f.u.str.mk_string(text)), f.m);
        one = f.u.re.mk_concat(one, other);
        expr_ref period(f.u.re.mk_loop(one, modulus, modulus), f.m);
        period = f.u.re.mk_star(period);
        expr_ref re(f.u.re.mk_concat(other, period), f.m);
        for (unsigned i = 0; i < residue; ++i)
            re = f.u.re.mk_concat(re, one);
        return re;
    }

    static void tst_letter_count_benchmark(bool mod5) {
        fixture f;
        expr_ref_vector x(f.m);
        for (unsigned i = 0; i < 3; ++i)
            x.push_back(f.m.mk_fresh_const("x", f.u.str.mk_string_sort()));
        auto& mf = f.root->facet_as<seq::mem_facet>(f.mem_id);
        auto& ef = f.root->facet_as<seq::eq_facet>(f.eq_id);
        auto& dm = f.tree.dep_mgr();
        auto add = [&](std::initializer_list<unsigned> ids, char const* constant, unsigned residue, unsigned dep) {
            expr_ref_vector ts(f.m);
            for (unsigned i : ids)
                ts.push_back(x.get(i));
            // Keep a concrete string token as well as the usual exploded units.
            ts.push_back(f.u.str.mk_string(constant));
            expr_ref re = count_regex(f, mod5 ? 'b' : 'a', mod5 ? 5 : 3, residue);
            mf.add(seq::str_mem(f.m, ts, seq::view::membership(re, f.m), dm.mk_leaf(dep)));
        };
        if (mod5) {
            // Reduced easy_unsat0026, including its constant offsets.
            add({0, 1, 2}, "cabcc", 3, 1);
            add({2, 2, 0}, "bbb", 4, 2);
            add({0, 0, 1, 2}, "aa", 0, 3);
            add({0, 2}, "c", 1, 4);
        }
        else {
            // Reduced medium_unsat0057: four cross-subject membership rows.
            add({1, 1, 2}, "", 1, 1);
            add({1, 2}, "", 1, 2);
            add({0, 1, 2, 2}, "", 1, 3);
            add({0, 2, 2}, "", 0, 4);
        }
        seq::eq_tree::dep_tracker dep = nullptr;
        ENSURE(mf.check_letter_conflict(ef, dep));
        for (unsigned i = 1; i <= 4; ++i)
            ENSURE(dm.contains(dep, i));
        // Also exercise production branch propagation, before witness search.
        seq::mem_propagation propagation(f.m, f.u, f.rw);
        ENSURE(propagation.propagate(*f.root) == stx::simplify_result::conflict);
        ENSURE(!mf.witness_extracted());
    }

    static void tst_letter_count_equations_scopes() {
        fixture f;
        expr_ref x(f.m.mk_fresh_const("x", f.u.str.mk_string_sort()), f.m);
        expr_ref y(f.m.mk_fresh_const("y", f.u.str.mk_string_sort()), f.m);
        expr_ref even = count_regex(f, 'a', 2, 0);
        expr_ref odd = count_regex(f, 'a', 2, 1);
        auto& mf = f.root->facet_as<seq::mem_facet>(f.mem_id);
        auto& ef = f.root->facet_as<seq::eq_facet>(f.eq_id);
        auto& dm = f.tree.dep_mgr();
        mf.add(seq::str_mem(f.m, x, seq::view::membership(even, f.m), dm.mk_leaf(1)));
        mf.add(seq::str_mem(f.m, y, seq::view::membership(odd, f.m), dm.mk_leaf(2)));
        seq::eq_tree::dep_tracker dep = nullptr;
        // A previously materialized epsilon witness must NOT fix a free count.
        mf.set_witness(y, f.u.str.mk_string(""));
        ENSURE(!mf.check_letter_conflict(ef, dep) && !dep);
        f.trail.push_scope();
        ef.add_equation(x, y, dm.mk_leaf(3));
        ENSURE(mf.check_letter_conflict(ef, dep));
        for (unsigned i : {1u, 2u, 3u})
            ENSURE(dm.contains(dep, i));
        ef.remove_equation_trailed(0);
        ENSURE(!mf.check_letter_conflict(ef, dep));
        f.trail.pop_scope(1);
        ENSURE(!mf.check_letter_conflict(ef, dep));
        f.trail.push_scope();
        expr_ref_vector repl(f.m);
        repl.push_back(y);
        mf.apply_subst(x, repl, dm.mk_leaf(4));
        ENSURE(mf.check_letter_conflict(ef, dep));
        ENSURE(dm.contains(dep, 1) && dm.contains(dep, 2) && dm.contains(dep, 4));
        // apply_subst leaves the original membership inactive.
        mf.remove(2);
        ENSURE(!mf.check_letter_conflict(ef, dep));
        f.trail.pop_scope(1);
        ENSURE(!mf.check_letter_conflict(ef, dep));
    }

    static void tst_letter_count_constants() {
        fixture f;
        auto& mf = f.root->facet_as<seq::mem_facet>(f.mem_id);
        auto& ef = f.root->facet_as<seq::eq_facet>(f.eq_id);
        auto& dm = f.tree.dep_mgr();
        expr_ref even = count_regex(f, 'a', 2, 0);
        expr_ref odd = count_regex(f, 'a', 2, 1);
        expr_ref x(f.m.mk_fresh_const("x", f.u.str.mk_string_sort()), f.m);
        mf.add(seq::str_mem(f.m, x, seq::view::membership(even, f.m), dm.mk_leaf(1)));
        expr_ref unit(f.u.str.mk_unit(f.u.mk_char('a')), f.m);
        expr_ref rhs(f.u.str.mk_concat(f.u.str.mk_string("aa"), unit), f.m);
        ef.add_equation(x, rhs, dm.mk_leaf(2));
        seq::eq_tree::dep_tracker dep = nullptr;
        ENSURE(mf.check_letter_conflict(ef, dep));
        ENSURE(dm.contains(dep, 1) && dm.contains(dep, 2));
        // Negative equation constants and a closed zero-variable row.
        f.trail.push_scope();
        ef.remove_equation_trailed(0);
        mf.remove(0);
        mf.add(seq::str_mem(f.m, f.u.str.mk_string("aa"), seq::view::membership(odd, f.m), dm.mk_leaf(3)));
        ENSURE(mf.check_letter_conflict(ef, dep) && dm.contains(dep, 3));
        f.trail.pop_scope(1);
    }

    static void tst_letter_count_opaque_tokens() {
        fixture f;
        expr_ref x(f.m.mk_fresh_const("x", f.u.str.mk_string_sort()), f.m);
        expr_ref y(f.m.mk_fresh_const("y", f.u.str.mk_string_sort()), f.m);
        expr_ref zero(f.a.mk_int(0), f.m);
        expr_ref opaque(f.u.str.mk_at(x, zero), f.m);
        expr_ref symbol(f.m.mk_fresh_const("ch", f.u.mk_char_sort()), f.m);
        expr_ref unit(f.u.str.mk_unit(symbol), f.m);
        expr_ref odd = count_regex(f, 'a', 2, 1);
        auto& mf = f.root->facet_as<seq::mem_facet>(f.mem_id);
        auto& ef = f.root->facet_as<seq::eq_facet>(f.eq_id);
        auto& dm = f.tree.dep_mgr();
        mf.add(seq::str_mem(f.m, opaque, seq::view::membership(odd, f.m), dm.mk_leaf(1)));
        mf.add(seq::str_mem(f.m, unit, seq::view::membership(odd, f.m), dm.mk_leaf(2)));
        mf.set_witness(opaque, f.u.str.mk_string(""));
        mf.set_witness(unit, f.u.str.mk_string(""));
        seq::eq_tree::dep_tracker dep = nullptr;
        ENSURE(!mf.check_letter_conflict(ef, dep));
        // The shared opaque token has coefficient two across the subject.
        expr_ref doubled(f.u.str.mk_concat(opaque, opaque), f.m);
        expr_ref term(f.u.str.mk_concat(doubled, y), f.m);
        mf.add(seq::str_mem(f.m, term, seq::view::membership(odd, f.m), dm.mk_leaf(3)));
        ENSURE(!mf.check_letter_conflict(ef, dep));
        ef.add_equation(y, unit, dm.mk_leaf(4));
        ENSURE(!mf.check_letter_conflict(ef, dep)); // 2*odd + odd remains odd.
        expr_ref even = count_regex(f, 'a', 2, 0);
        f.trail.push_scope();
        mf.remove(2);
        mf.add(seq::str_mem(f.m, term, seq::view::membership(even, f.m), dm.mk_leaf(5)));
        ENSURE(mf.check_letter_conflict(ef, dep));
        ENSURE(dm.contains(dep, 2) && dm.contains(dep, 4) && dm.contains(dep, 5));
        f.trail.pop_scope(1);
        ENSURE(!mf.check_letter_conflict(ef, dep));
    }

    static void tst_letter_count_fallbacks() {
        fixture f;
        auto& mf = f.root->facet_as<seq::mem_facet>(f.mem_id);
        auto& ef = f.root->facet_as<seq::eq_facet>(f.eq_id);
        seq::eq_tree::dep_tracker dep = nullptr;
        expr_ref a(f.u.str.mk_string("a"), f.m);
        sort_ref re_sort(f.u.re.mk_re(a->get_sort()), f.m);
        expr_ref empty(f.u.re.mk_empty(re_sort), f.m);
        expr_ref target(f.u.re.mk_to_re(a), f.m);
        mf.add(seq::str_mem(f.m, a, seq::view::reach(empty, target, f.m)));
        ENSURE(!mf.check_letter_conflict(ef, dep));
        expr_ref unknown(f.m.mk_fresh_const("R", re_sort), f.m);
        mf.add(seq::str_mem(f.m, a, seq::view::membership(unknown, f.m)));
        ENSURE(!mf.check_letter_conflict(ef, dep));
        sort_ref ints(f.u.str.mk_seq(f.a.mk_int()), f.m);
        sort_ref int_re(f.u.re.mk_re(ints), f.m);
        expr_ref i(f.u.str.mk_unit(f.a.mk_int(97)), f.m);
        expr_ref int_empty(f.u.re.mk_empty(int_re), f.m);
        mf.add(seq::str_mem(f.m, i, seq::view::membership(int_empty, f.m)));
        ef.add_equation(i, f.u.str.mk_empty(ints));
        ENSURE(!mf.check_letter_conflict(ef, dep) && !dep);
        expr_ref_vector ts(f.m);
        for (unsigned j = 0; j < 20; ++j)
            ts.push_back(f.m.mk_fresh_const("x", a->get_sort()));
        expr_ref even = count_regex(f, 'a', 2, 0);
        expr_ref odd = count_regex(f, 'a', 2, 1);
        mf.add(seq::str_mem(f.m, ts, seq::view::membership(even, f.m)));
        mf.add(seq::str_mem(f.m, ts, seq::view::membership(odd, f.m)));
        // 2^20 exceeds the assignment budget; decline, not refute.
        ENSURE(!mf.check_letter_conflict(ef, dep) && !dep);
        bool canceled = false;
        {
            scoped_rlimit limit(f.m.limit(), 1);
            try { mf.check_letter_conflict(ef, dep); }
            catch (default_exception const&) { canceled = true; }
        }
        ENSURE(canceled);
    }

    static void tst_letter_count_regex_depth() {
        for (unsigned nesting : {254u, 256u, 16384u}) {
            fixture f;
            auto& mf = f.root->facet_as<seq::mem_facet>(f.mem_id);
            auto& ef = f.root->facet_as<seq::eq_facet>(f.eq_id);
            expr_ref a(f.u.str.mk_string("a"), f.m);
            expr_ref re(f.u.re.mk_empty(f.u.re.mk_re(a->get_sort())), f.m);
            for (unsigned i = 0; i < nesting; ++i)
                re = f.u.re.mk_complement(re);
            ENSURE(get_depth(re) == nesting + 1);
            mf.add(seq::str_mem(f.m, a, seq::view::membership(re, f.m)));
            seq::eq_tree::dep_tracker dep = nullptr;
            // An even number of complements of empty remains empty, but the
            // consumer must decline deep regexes before the recursive abstraction.
            ENSURE(mf.check_letter_conflict(ef, dep) == (nesting == 254));
        }
    }

    static void tst_trivial_sat() {
        fixture f;
        expr_ref word(f.u.str.mk_string(zstring("ab")), f.m);
        expr_ref a(f.u.re.mk_to_re(f.u.str.mk_string(zstring("a"))), f.m);
        expr_ref b(f.u.re.mk_to_re(f.u.str.mk_string(zstring("b"))), f.m);
        expr_ref re(f.u.re.mk_concat(a, b), f.m);
        ENSURE(solve_mem(f, [&](seq::eq_tree::node* root) {
            root->facet_as<seq::mem_facet>(f.mem_id).add(seq::str_mem(f.m, word, seq::view::membership(re, f.m)));
        }) == stx::search_result::sat);
    }

    static void tst_dead_unsat() {
        fixture f;
        expr_ref word(f.u.str.mk_string(zstring("a")), f.m);
        expr_ref re(f.u.re.mk_to_re(f.u.str.mk_string(zstring("a"))), f.m);
        ENSURE(solve_mem(f, [&](seq::eq_tree::node* root) {
            root->facet_as<seq::mem_facet>(f.mem_id).add(seq::str_mem(f.m, word, seq::view::membership(re, f.m)));
        }) == stx::search_result::sat);
    }

    static void tst_single_var_sat() {
        fixture f;
        sort* s = f.u.str.mk_string_sort();
        expr_ref X(f.m.mk_fresh_const("X", s), f.m);
        expr_ref a(f.u.str.mk_string(zstring("a")), f.m);
        expr_ref star_a(f.u.re.mk_star(f.u.re.mk_to_re(a)), f.m);
        ENSURE(solve_mem(f, [&](seq::eq_tree::node* root) {
            root->facet_as<seq::eq_facet>(f.eq_id).add_equation(X, a);
            root->facet_as<seq::mem_facet>(f.mem_id).add(seq::str_mem(f.m, X, seq::view::membership(star_a, f.m)));
        }) == stx::search_result::sat);
    }

    static void tst_clone_active_memberships() {
        fixture f;
        expr_ref x(f.m.mk_fresh_const("x", f.u.str.mk_string_sort()), f.m);
        expr_ref a(f.u.str.mk_string("a"), f.m), b(f.u.str.mk_string("b"), f.m);
        expr_ref re_a(f.u.re.mk_to_re(a), f.m), re_b(f.u.re.mk_to_re(b), f.m);
        auto& mf = f.root->facet_as<seq::mem_facet>(f.mem_id);
        mf.add(seq::str_mem(f.m, x, seq::view::membership(re_a, f.m)));
        mf.remove(0);
        mf.add(seq::str_mem(f.m, x, seq::view::membership(re_b, f.m)));
        trail_stack clone_trail;
        scoped_ptr<stx::facet_i> copy(mf.clone(clone_trail));
        auto& cloned = static_cast<seq::mem_facet&>(*copy);
        cloned.vw().set_enable_witness(true);
        ENSURE(cloned.vw().check() == l_true);
        expr_ref value = cloned.vw().materialize_witness(x);
        th_rewriter normalize(f.m);
        normalize(value);
        ENSURE(value == b);
    }

    // Removing a membership leaves its view in vw(), so a core may rest on
    // a membership the node no longer stores. The node is then marked
    // uncacheable, and if the removal happened in an ancestor, the
    // conflict also counts as a hidden entailment.
    static void tst_stale_view_conflict() {
        fixture f;
        expr_ref x(f.m.mk_fresh_const("x", f.u.str.mk_string_sort()), f.m);
        expr_ref a(f.u.str.mk_string("a"), f.m), b(f.u.str.mk_string("b"), f.m);
        expr_ref re_a(f.u.re.mk_to_re(a), f.m), re_b(f.u.re.mk_to_re(b), f.m);
        auto& mf = f.root->facet_as<seq::mem_facet>(f.mem_id);
        auto& dm = f.tree.dep_mgr();
        mf.add(seq::str_mem(f.m, x, seq::view::membership(re_a, f.m), dm.mk_leaf(1)));
        f.trail.push_scope();
        mf.add(seq::str_mem(f.m, x, seq::view::membership(re_b, f.m), dm.mk_leaf(2)));
        ENSURE(mf.vw().check() == l_false);
        mf.account_stale_views(*f.root);
        ENSURE(!f.root->is_uncacheable() && mf.num_hidden_entailments() == 0);
        mf.remove(0);
        ENSURE(mf.vw().check() == l_false);
        mf.account_stale_views(*f.root);
        ENSURE(f.root->is_uncacheable() && mf.num_hidden_entailments() == 0);
        f.trail.push_scope();
        f.root->clear_status();
        ENSURE(mf.vw().check() == l_false);
        mf.account_stale_views(*f.root);
        ENSURE(f.root->is_uncacheable() && mf.num_hidden_entailments() == 1);
        f.trail.pop_scope(2);
        f.root->clear_status();
        ENSURE(mf.memberships().size() == 1 && mf.memberships()[0].active());
        ENSURE(mf.vw().size() == 1);
    }

    static void tst_two_var_monadic_sat() {
        fixture f;
        sort* s = f.u.str.mk_string_sort();
        expr_ref X(f.m.mk_fresh_const("X", s), f.m);
        expr_ref Y(f.m.mk_fresh_const("Y", s), f.m);
        expr_ref term(f.u.str.mk_concat(X, Y), f.m);
        expr_ref a(f.u.re.mk_star(f.u.re.mk_to_re(f.u.str.mk_string(zstring("a")))), f.m);
        expr_ref b(f.u.re.mk_star(f.u.re.mk_to_re(f.u.str.mk_string(zstring("b")))), f.m);
        expr_ref re(f.u.re.mk_concat(a, b), f.m);
        ENSURE(solve_mem(f, [&](seq::eq_tree::node* root) {
            root->facet_as<seq::mem_facet>(f.mem_id).add(seq::str_mem(f.m, term, seq::view::membership(re, f.m)));
        }, 16) == stx::search_result::sat);
    }

    // x . a^L . y in ((a|b)^N)* has one branch per live state of x, each
    // costing L+1 budget units. The budget bounds the search for one branch,
    // so all N branches are enumerated although they do not fit into a
    // single budget, and the enumeration then ends exhausted, not given up.
    static void tst_mem_split_budget_per_branch() {
        fixture f;
        unsigned const N = 8, L = 10;
        auto& mf = f.root->facet_as<seq::mem_facet>(f.mem_id);
        expr_ref a(f.u.re.mk_to_re(f.u.str.mk_string(zstring("a"))), f.m);
        expr_ref b(f.u.re.mk_to_re(f.u.str.mk_string(zstring("b"))), f.m);
        expr_ref ab(f.u.re.mk_union(a, b), f.m);
        expr_ref block(f.u.re.mk_loop(ab, N, N), f.m);
        expr_ref re(f.u.re.mk_star(block), f.m);
        sort* s = f.u.str.mk_string_sort();
        expr_ref_vector str(f.m);
        str.push_back(f.m.mk_fresh_const("x", s));
        for (unsigned i = 0; i < L; ++i)
            str.push_back(f.u.str.mk_unit(f.u.mk_char('a')));
        str.push_back(f.m.mk_fresh_const("y", s));
        seq::mem_split split(f.m, f.u, f.rw, mf.live());
        split.set_budget(2 * (L + 1));
        auto it = split.iterate(str, seq::view::membership(re, f.m));
        seq::mem_split::branch br;
        unsigned branches = 0;
        while (it.next(br))
            ++branches;
        ENSURE(branches == N && !it.gave_up());
    }

    static void tst_root_refute_before_equation_substitution() {
        fixture f;
        sort* s = f.u.str.mk_string_sort();
        expr_ref X(f.m.mk_fresh_const("X", s), f.m);
        expr_ref Y(f.m.mk_fresh_const("Y", s), f.m);
        expr_ref A(f.m.mk_fresh_const("A", s), f.m);
        expr_ref B(f.m.mk_fresh_const("B", s), f.m);
        expr_ref term(f.u.str.mk_concat(X, Y), f.m);
        expr_ref a(f.u.str.mk_string(zstring("a")), f.m);
        expr_ref b(f.u.str.mk_string(zstring("b")), f.m);
        expr_ref re_a(f.u.re.mk_to_re(a), f.m);
        expr_ref re_b(f.u.re.mk_to_re(b), f.m);
        auto& ef = f.root->facet_as<seq::eq_facet>(f.eq_id);
        auto& mf = f.root->facet_as<seq::mem_facet>(f.mem_id);
        ef.add_equation(X, f.u.str.mk_concat(A, B));
        mf.add(seq::str_mem(f.m, term, seq::view::membership(re_a, f.m)));
        mf.add(seq::str_mem(f.m, term, seq::view::membership(re_b, f.m)));

        seq::mem_leaf_split precheck(f.m, f.u, f.rw, f.ac);
        seq::eq_tree::dep_tracker dep = nullptr;
        bool checked = false;
        ENSURE(precheck.root_refute(mf, dep, checked) == l_false);
        ENSURE(checked);
    }

    static unsigned leaf_stat(seq::mem_leaf_split const& leaf, char const* key) {
        statistics st;
        leaf.collect_statistics(st);
        for (unsigned i = 0; i < st.size(); ++i)
            if (std::string(st.get_key(i)) == key)
                return st.get_uint_value(i);
        return 0;
    }

    static void tst_large_length_witness_fallback(bool compatible) {
        fixture f;
        expr_ref x(f.m.mk_fresh_const("x", f.u.str.mk_string_sort()), f.m);
        expr_ref a(f.u.str.mk_string("a"), f.m);
        expr_ref letter(f.u.re.mk_to_re(a), f.m);
        expr_ref language(f.u.re.mk_star(letter), f.m);
        expr_ref length(f.u.str.mk_length(x), f.m);
        unsigned required = compatible ? 1 : 257;
        auto& mf = f.root->facet_as<seq::mem_facet>(f.mem_id);
        auto& sf = f.root->facet_as<seq::solver_facet>(f.arith_id);
        auto& af = f.root->facet_as<seq::assumption_facet>(f.assumption_id);
        seq::mem_propagation propagation(f.m, f.u, f.rw);
        seq::mem_leaf_split leaf(f.m, f.u, f.rw, f.ac);
        f.trail.push_scope();
        mf.add(seq::str_mem(f.m, x, seq::view::membership(language, f.m), f.tree.dep_mgr().mk_leaf(11)));
        sf.add_constraint(f.m.mk_eq(length, f.a.mk_int(required)), f.tree.dep_mgr().mk_leaf(12));
        ENSURE(f.solver.check() == l_true);
        if (compatible)
            mf.prefer_short_witness(true);
        else
            ENSURE(propagation.propagate(*f.root) != stx::simplify_result::conflict);
        ENSURE(mf.short_witness_pending() && !mf.witness_extracted());
        f.trail.push_scope();
        seq::eq_tree::edge edge;
        bool more = false, committed = false;
        auto it = leaf.split(*f.root, 0, edge, more, committed);
        ENSURE(it && more && committed && !mf.short_witness_pending());
        ENSURE(sf.has_conflict() == !compatible);
        if (compatible) {
            ENSURE(propagation.propagate(*f.root) != stx::simplify_result::conflict);
            ENSURE(mf.witness_extracted());
        }
        f.trail.pop_scope(1);
        ENSURE(mf.short_witness_pending() && !mf.witness_extracted() && af.assumptions().empty());
        f.trail.push_scope();
        ENSURE(it->next(edge));
        ENSURE(mf.model_witness_fallback() && !sf.has_conflict());
        ENSURE(propagation.propagate(*f.root) != stx::simplify_result::conflict);
        expr_ref word(f.m);
        zstring str;
        ENSURE(mf.get_witness(x, word));
        th_rewriter normalize(f.m);
        normalize(word);
        ENSURE(f.u.str.is_string(word, str));
        ENSURE(str == zstring(std::string(required, 'a').c_str()));
        f.trail.pop_scope(1);
        f.trail.pop_scope(1);
        ENSURE(!mf.short_witness_pending() && !mf.model_witness_fallback());
        ENSURE(!mf.witness_extracted() && mf.memberships().empty() && af.assumptions().empty());
    }

    static void tst_completion_short_length_progress() {
        fixture f(false);
        scoped_rlimit limit(f.m.limit(), 1000000);
        f.ac.params.m_seq_monadic_leaf = true;
        expr_ref x(f.m.mk_fresh_const("x", f.u.str.mk_string_sort()), f.m);
        expr_ref a(f.u.str.mk_string("a"), f.m);
        expr_ref language(f.u.re.mk_to_re(a), f.m);
        language = f.u.re.mk_star(language);
        expr_ref length(f.u.str.mk_length(x), f.m);
        auto& mf = f.root->facet_as<seq::mem_facet>(f.mem_id);
        auto& sf = f.root->facet_as<seq::solver_facet>(f.arith_id);
        f.tree.add_split_plugin(alloc(seq::mem_leaf_split, f.m, f.u, f.rw, f.ac));
        f.tree.add_completion_plugin(alloc(seq::mem_witness_split, f.m, f.u, f.rw));
        for (unsigned required : {257u, 300u}) {
            f.trail.push_scope();
            // Reach views bypass the monadic leaf's ordinary witness branch.
            mf.add(seq::str_mem(f.m, x, seq::view::reach(language, language, f.m)));
            sf.add_constraint(f.m.mk_eq(length, f.a.mk_int(required)));
            ENSURE(f.tree.solve() == stx::search_result::sat);
            auto* snapshot = f.tree.sat_snapshot();
            ENSURE(snapshot);
            auto& witnesses = snapshot->facet_as<seq::mem_facet>(f.mem_id);
            expr_ref word(f.m);
            ENSURE(witnesses.get_witness(x, word));
            th_rewriter normalize(f.m);
            normalize(word);
            zstring str;
            ENSURE(f.u.str.is_string(word, str));
            ENSURE(str == zstring(std::string(required, 'a').c_str()));
            f.trail.pop_scope(1);
            f.root->clear_status();
            ENSURE(!mf.short_witness_pending() && !mf.model_witness_fallback());
            ENSURE(!mf.witness_extracted() && mf.memberships().empty() && !sf.has_conflict());
        }
    }

    static void tst_root_witness_retention(bool disequation) {
        fixture f;
        f.ac.params.m_seq_monadic_leaf = true;
        f.ac.params.m_seq_monadic_leaf_budget = 0;
        expr_ref x(f.m.mk_fresh_const("x", f.u.str.mk_string_sort()), f.m);
        expr_ref y(f.m.mk_fresh_const("y", x->get_sort()), f.m);
        expr_ref z(f.m.mk_fresh_const("z", x->get_sort()), f.m);
        expr_ref term(f.u.str.mk_concat(x, y), f.m);
        expr_ref a(f.u.str.mk_string("a"), f.m), b(f.u.str.mk_string("b"), f.m);
        expr_ref ab(f.u.str.mk_string("ab"), f.m), ba(f.u.str.mk_string("ba"), f.m);
        expr_ref re_a(f.u.re.mk_to_re(a), f.m);
        expr_ref re_ab(f.u.re.mk_to_re(ab), f.m), re_ba(f.u.re.mk_to_re(ba), f.m);
        auto& ef = f.root->facet_as<seq::eq_facet>(f.eq_id);
        auto& df = f.root->facet_as<seq::deq_facet>(f.deq_id);
        auto& mf = f.root->facet_as<seq::mem_facet>(f.mem_id);
        auto& af = f.root->facet_as<seq::assumption_facet>(f.assumption_id);
        auto& dm = f.tree.dep_mgr();
        seq::mem_leaf_split leaf(f.m, f.u, f.rw, f.ac);
        auto settle = [&]() {
            if (disequation)
                df.remove_disequation_trailed(0);
            else
                ef.remove_equation_trailed(0);
        };
        for (unsigned round = 0; round < 2; ++round) {
            f.trail.push_scope();
            term = f.u.str.mk_concat(x, y);
            seq::str_mem joint(f.m, term, seq::view::membership(re_ab, f.m), dm.mk_leaf(10 * round + 1));
            seq::str_mem single(f.m, x, seq::view::membership(re_a, f.m), dm.mk_leaf(10 * round + 2));
            mf.add(round ? single : joint);
            mf.add(round ? joint : single);
            term = nullptr;
            if (disequation) {
                expr_ref_vector lhs(f.m), rhs(f.m);
                lhs.push_back(x);
                rhs.push_back(z);
                df.add_disequation(lhs, rhs);
            }
            else
                ef.add_equation(x, z);
            seq::eq_tree::dep_tracker dep = nullptr;
            bool checked = false;
            ENSURE(leaf.root_refute(mf, dep, checked) == l_undef && checked);
            ENSURE(dm.contains(dep, 10 * round + 1) && dm.contains(dep, 10 * round + 2));
            ENSURE(leaf_stat(leaf, "seq-mem-leaf num asked") == 1);
            ENSURE(!mf.witness_extracted() && af.assumptions().empty());
            seq::eq_tree::edge out;
            bool has_more = false, committed = false;
            auto pending = leaf.split(*f.root, 0, out, has_more, committed);
            ENSURE(!pending && !committed);
            ENSURE(ef.equations().size() == (disequation ? 0u : 1u));

            f.trail.push_scope();
            settle();
            auto it = leaf.split(*f.root, 0, out, has_more, committed);
            ENSURE(it && committed && has_more);
            ENSURE(leaf_stat(leaf, "seq-mem-leaf num asked") == 1);
            unsigned assignments = 0;
            for (auto const& eq : ef.equations()) {
                if (!eq.active())
                    continue;
                ENSURE(eq.m_lhs.size() == 1);
                expr_ref word(f.u.str.mk_concat(eq.m_rhs.size(), eq.m_rhs.data(), x->get_sort()), f.m);
                th_rewriter normalize(f.m);
                normalize(word);
                ENSURE((eq.m_lhs[0] == x && word == a) || (eq.m_lhs[0] == y && word == b));
                ENSURE(dm.contains(eq.m_dep, 10 * round + 1) && dm.contains(eq.m_dep, 10 * round + 2));
                if (round)
                    ENSURE(!dm.contains(eq.m_dep, 1) && !dm.contains(eq.m_dep, 2));
                ++assignments;
            }
            ENSURE(assignments == 2);
            f.trail.pop_scope(1);
            ENSURE(ef.equations().size() == (disequation ? 0u : 1u));
            ENSURE(disequation ? !df.is_satisfied() : !ef.is_satisfied());

            f.trail.push_scope();
            settle();
            ENSURE(it->next(out));
            auto declined = leaf.split(*f.root, 0, out, has_more, committed);
            ENSURE(!declined && !committed && ef.is_satisfied());
            f.trail.pop_scope(1);
            f.trail.pop_scope(1);
            ENSURE(mf.memberships().empty() && ef.is_satisfied() && df.is_satisfied());
            ENSURE(!mf.witness_extracted() && af.assumptions().empty());
        }
        ENSURE(leaf_stat(leaf, "seq-mem-leaf num committed") == 2);
        ENSURE(leaf_stat(leaf, "seq-mem-leaf num cache hits") >= 3);

        for (unsigned round = 0; round < 2; ++round) {
            f.trail.push_scope();
            term = f.u.str.mk_concat(x, y);
            mf.add(seq::str_mem(f.m, term, seq::view::membership(re_ba, f.m), dm.mk_leaf(10 * round + 21)));
            mf.add(seq::str_mem(f.m, x, seq::view::membership(re_a, f.m), dm.mk_leaf(10 * round + 22)));
            seq::eq_tree::dep_tracker dep = nullptr;
            bool checked = false;
            unsigned cache_hits = leaf_stat(leaf, "seq-mem-leaf num cache hits");
            ENSURE(leaf.root_refute(mf, dep, checked) == l_false && checked);
            ENSURE(dm.contains(dep, 10 * round + 21) && dm.contains(dep, 10 * round + 22));
            ENSURE(leaf_stat(leaf, "seq-mem-leaf num asked") == 2);
            if (round) {
                ENSURE(!dm.contains(dep, 21) && !dm.contains(dep, 22));
                ENSURE(leaf_stat(leaf, "seq-mem-leaf num cache hits") == cache_hits + 1);
            }
            f.trail.pop_scope(1);
        }
    }

    static void tst_leaf_ground_prefix_cache(bool integers) {
        fixture f;
        f.ac.params.m_seq_monadic_leaf = true;
        f.ac.params.m_seq_monadic_leaf_budget = 0;
        f.ac.params.m_seq_monadic_leaf_budget_root = 50000;
        sort_ref s(integers ? f.u.str.mk_seq(f.a.mk_int()) : f.u.str.mk_string_sort(), f.m);
        auto word = [&](char const* text) -> expr_ref {
            if (!integers)
                return expr_ref(f.u.str.mk_string(text), f.m);
            expr_ref_vector units(f.m);
            for (char const* p = text; *p; ++p) {
                expr_ref value(f.a.mk_int(*p), f.m);
                units.push_back(f.u.str.mk_unit(value));
            }
            return expr_ref(f.u.str.mk_concat(units, s), f.m);
        };
        expr_ref x(f.m.mk_fresh_const("x", s), f.m);
        expr_ref c = word("c"), d = word("d");
        auto& ef = f.root->facet_as<seq::eq_facet>(f.eq_id);
        auto& mf = f.root->facet_as<seq::mem_facet>(f.mem_id);
        auto& dm = f.tree.dep_mgr();
        seq::mem_leaf_split leaf(f.m, f.u, f.rw, f.ac);
        unsigned dep_id = 0;
        for (char const* prefix : {"", "ab", "z"}) {
            f.trail.push_scope();
            ++dep_id;
            expr_ref fixed = word(prefix);
            expr_ref_vector tokens(f.m);
            tokens.push_back(fixed).push_back(x).push_back(c).push_back(x);
            expr_ref term(f.u.str.mk_concat(tokens, s), f.m);
            expr_ref full = word((std::string(prefix) + "dcd").c_str());
            expr_ref re(f.u.re.mk_to_re(full), f.m);
            mf.add(seq::str_mem(f.m, term, seq::view::membership(re, f.m), dm.mk_leaf(dep_id)));
            seq::eq_tree::dep_tracker dep = nullptr;
            bool checked = false;
            if (dep_id == 1) {
                ENSURE(leaf.root_refute(mf, dep, checked) == l_undef && checked);
                ENSURE(dm.contains(dep, dep_id));
                ENSURE(ef.is_satisfied() && ef.equations().empty());
            }
            seq::eq_tree::edge out;
            bool has_more = false, committed = false;
            auto it = leaf.split(*f.root, 0, out, has_more, committed);
            ENSURE(it && committed && has_more);
            ENSURE(leaf_stat(leaf, "seq-mem-leaf num asked") == dep_id);
            ENSURE(ef.equations().size() == 1);
            auto const& eq = ef.equations()[0];
            ENSURE(eq.active() && eq.m_lhs.size() == 1 && eq.m_lhs[0] == x);
            expr_ref actual(f.u.str.mk_concat(eq.m_rhs, s), f.m);
            th_rewriter normalize(f.m);
            normalize(actual);
            ENSURE(actual == d);
            ENSURE(dm.contains(eq.m_dep, dep_id));
            if (dep_id > 1)
                ENSURE(!dm.contains(eq.m_dep, dep_id - 1));
            ENSURE(mf.memberships()[0].m_view.m_state == re);
            f.trail.pop_scope(1);
            ENSURE(mf.memberships().empty() && ef.equations().empty());
        }
        f.trail.push_scope();
        expr_ref empty(f.u.re.mk_empty(f.u.re.mk_re(s)), f.m);
        mf.add(seq::str_mem(f.m, x, seq::view::membership(empty, f.m), dm.mk_leaf(7)));
        seq::eq_tree::dep_tracker seed_dep = nullptr;
        bool checked = false;
        ENSURE(leaf.root_refute(mf, seed_dep, checked) == l_false && checked);
        ENSURE(leaf_stat(leaf, "seq-mem-leaf num refuted") == 1);
        f.trail.pop_scope(1);
        f.root->clear_status();
        for (unsigned round = 0; round < 2; ++round) {
            f.trail.push_scope();
            expr_ref fixed = word(round ? "b" : "a");
            expr_ref other = word(round ? "a" : "b");
            expr_ref term(f.u.str.mk_concat(fixed, x), f.m);
            expr_ref re(f.u.re.mk_to_re(other), f.m);
            unsigned id = 10 + round;
            mf.add(seq::str_mem(f.m, term, seq::view::membership(re, f.m), dm.mk_leaf(id)));
            seq::eq_tree::edge out;
            bool has_more = false, committed = false;
            auto it = leaf.split(*f.root, 0, out, has_more, committed);
            ENSURE(!it && !committed);
            auto dep = f.root->conflict_dep();
            ENSURE(dm.contains(dep, id) && !dm.contains(dep, id - 1));
            ENSURE(leaf_stat(leaf, "seq-mem-leaf num asked") == 5 + round);
            f.trail.pop_scope(1);
            f.root->clear_status();
        }
    }

    static void tst_leaf_order_retry(bool union_word, bool fits_budget) {
        fixture f;
        f.ac.params.m_seq_monadic_leaf = true;
        f.ac.params.m_seq_monadic_leaf_budget = 1000;
        f.ac.params.m_seq_monadic_leaf_budget_root = 0;
        unsigned n = fits_budget ? 16 : 32;
        expr_ref x(f.m.mk_fresh_const("x", f.u.str.mk_string_sort()), f.m);
        expr_ref y(f.m.mk_fresh_const("y", x->get_sort()), f.m);
        expr_ref a(f.u.str.mk_string(std::string(n, 'a').c_str()), f.m);
        expr_ref b(f.u.str.mk_string("b"), f.m);
        expr_ref word(f.u.str.mk_string((std::string(n, 'a') + "b" + std::string(n, 'a')).c_str()), f.m);
        expr_ref re_word(f.u.re.mk_to_re(word), f.m);
        expr_ref re_x(f.u.re.mk_to_re(a), f.m);
        if (union_word) {
            expr_ref other(f.u.str.mk_string(std::string(n, 'b').c_str()), f.m);
            expr_ref re_other(f.u.re.mk_to_re(other), f.m);
            re_x = f.u.re.mk_union(re_x, re_other);
        }
        expr_ref xy(f.u.str.mk_concat(x, y), f.m);
        expr_ref term(f.u.str.mk_concat(xy, x), f.m);
        auto& ef = f.root->facet_as<seq::eq_facet>(f.eq_id);
        auto& mf = f.root->facet_as<seq::mem_facet>(f.mem_id);
        auto& dm = f.tree.dep_mgr();
        seq::mem_leaf_split leaf(f.m, f.u, f.rw, f.ac);
        for (unsigned round = 0; round < (fits_budget ? 2u : 1u); ++round) {
            f.trail.push_scope();
            unsigned id = 10 * round + 1;
            seq::str_mem joint(f.m, term, seq::view::membership(re_word, f.m), dm.mk_leaf(id));
            seq::str_mem single(f.m, x, seq::view::membership(re_x, f.m), dm.mk_leaf(id + 1));
            mf.add(round ? single : joint);
            mf.add(round ? joint : single);
            seq::eq_tree::dep_tracker dep = nullptr;
            bool checked = false;
            ENSURE(leaf.root_refute(mf, dep, checked) == l_undef && checked);
            ENSURE(leaf_stat(leaf, "seq-mem-leaf num ordered asked") == round);
            ENSURE(ef.equations().empty());
            seq::eq_tree::edge edge;
            bool more = false, committed = false;
            auto it = leaf.split(*f.root, 0, edge, more, committed);
            ENSURE(leaf_stat(leaf, "seq-mem-leaf num ordered asked") == 1);
            ENSURE(leaf_stat(leaf, "seq-mem-leaf num asked") == 3);
            ENSURE(static_cast<bool>(it) == fits_budget && committed == fits_budget);
            ENSURE(ef.equations().size() == (fits_budget ? 2u : 0u));
            for (auto const& eq : ef.equations()) {
                ENSURE(eq.active() && eq.m_lhs.size() == 1);
                expr_ref actual(f.u.str.mk_concat(eq.m_rhs, x->get_sort()), f.m);
                th_rewriter normalize(f.m);
                normalize(actual);
                ENSURE((eq.m_lhs[0] == x && actual == a) || (eq.m_lhs[0] == y && actual == b));
                ENSURE(dm.contains(eq.m_dep, id) && dm.contains(eq.m_dep, id + 1));
                if (round)
                    ENSURE(!dm.contains(eq.m_dep, 1) && !dm.contains(eq.m_dep, 2));
            }
            f.trail.pop_scope(1);
            ENSURE(mf.memberships().empty() && ef.equations().empty());
        }
    }

    static void tst_leaf_ground_word() {
        fixture f;
        expr_ref word(f.u.str.mk_string("ab"), f.m);
        expr_ref a(f.u.str.mk_string("a"), f.m);
        auto& mf = f.root->facet_as<seq::mem_facet>(f.mem_id);
        auto& dm = f.tree.dep_mgr();
        seq::mem_leaf_split leaf(f.m, f.u, f.rw, f.ac);
        for (bool complement : {false, true})
            for (bool match : {false, true}) {
                f.trail.push_scope();
                expr_ref re(f.u.re.mk_to_re(match ? word : a), f.m);
                if (complement)
                    re = f.u.re.mk_complement(re);
                mf.add(seq::str_mem(f.m, word, seq::view::membership(re, f.m), dm.mk_leaf(1)));
                seq::eq_tree::dep_tracker dep = nullptr;
                bool checked = false;
                ENSURE(leaf.root_refute(mf, dep, checked) == (match != complement ? l_undef : l_false));
                ENSURE(checked && dm.contains(dep, 1));
                ENSURE(!mf.witness_extracted());
                f.trail.pop_scope(1);
            }
    }

    static void tst_leaf_prefix_symbolic_and_cancelled() {
        fixture f;
        sort_ref s(f.u.str.mk_seq(f.a.mk_int()), f.m);
        expr_ref value(f.a.mk_int(1), f.m);
        expr_ref one(f.u.str.mk_unit(value), f.m);
        expr_ref n(f.m.mk_fresh_const("n", f.a.mk_int()), f.m);
        expr_ref symbolic(f.u.str.mk_unit(n), f.m);
        expr_ref x(f.m.mk_fresh_const("x", s), f.m);
        expr_ref re(f.u.re.mk_to_re(one), f.m);
        auto& mf = f.root->facet_as<seq::mem_facet>(f.mem_id);
        auto& dm = f.tree.dep_mgr();
        seq::mem_leaf_split leaf(f.m, f.u, f.rw, f.ac);
        f.trail.push_scope();
        expr_ref term(f.u.str.mk_concat(one, symbolic), f.m);
        mf.add(seq::str_mem(f.m, term, seq::view::membership(re, f.m), dm.mk_leaf(1)));
        seq::eq_tree::dep_tracker dep = nullptr;
        bool checked = false;
        ENSURE(leaf.root_refute(mf, dep, checked) == l_undef && !checked);
        f.trail.pop_scope(1);
        term = f.u.str.mk_concat(one, x);
        mf.add(seq::str_mem(f.m, term, seq::view::membership(re, f.m), dm.mk_leaf(2)));
        {
            scoped_rlimit limit(f.m.limit(), 0);
            f.m.limit().cancel();
            ENSURE(leaf.root_refute(mf, dep, checked) == l_undef);
        }
        ENSURE(leaf.root_refute(mf, dep, checked) == l_undef && checked);
        ENSURE(dm.contains(dep, 2));
    }

    static void tst_symbolic_unit_derivative_not_rejected() {
        fixture f;
        sort* s = f.u.str.mk_string_sort();
        expr_ref X(f.m.mk_fresh_const("X", s), f.m);
        expr_ref zero(f.a.mk_int(0), f.m);
        expr_ref nth(f.u.str.mk_nth_i(X, zero), f.m);
        expr_ref unit(f.u.str.mk_unit(nth), f.m);
        expr_ref lo(f.u.str.mk_string("0"), f.m), hi(f.u.str.mk_string("9"), f.m);
        expr_ref digit(f.u.re.mk_range(lo, hi), f.m);
        expr_ref digits(f.u.re.mk_plus(digit), f.m);
        ENSURE(solve_mem(f, [&](seq::eq_tree::node* root) {
            root->facet_as<seq::mem_facet>(f.mem_id).add(
                seq::str_mem(f.m, unit, seq::view::membership(digits, f.m)));
        }) == stx::search_result::sat);
    }

    static void tst_symbolic_unit_no_cost_retry() {
        fixture f;
        expr_ref x(f.m.mk_fresh_const("x", f.u.str.mk_string_sort()), f.m);
        expr_ref y(f.m.mk_fresh_const("y", x->get_sort()), f.m);
        expr_ref zero(f.a.mk_int(0), f.m);
        expr_ref ch(f.u.str.mk_nth_i(x, zero), f.m);
        expr_ref unit(f.u.str.mk_unit(ch), f.m);
        expr_ref str(f.u.str.mk_concat(unit, y), f.m);
        expr_ref a(f.u.str.mk_string("a"), f.m);
        expr_ref re(f.u.re.mk_to_re(a), f.m);
        re = f.u.re.mk_star(re);
        f.root->facet_as<seq::mem_facet>(f.mem_id).add(
            seq::str_mem(f.m, str, seq::view::membership(re, f.m)));
        ENSURE(f.tree.solve() == stx::search_result::unknown);
        ENSURE(f.tree.get_stats().m_split_counts.at("mem-monadic") == 1);
    }

    static void tst_medium_repetition_witness() {
        fixture f;
        expr_ref x(f.m.mk_fresh_const("x", f.u.str.mk_string_sort()), f.m);
        expr_ref lo(f.u.str.mk_string("0"), f.m);
        expr_ref hi(f.u.str.mk_string("9"), f.m);
        expr_ref digit(f.u.re.mk_range(lo, hi), f.m);
        expr_ref prefix(f.u.re.mk_plus(digit), f.m);
        expr_ref zero(f.u.str.mk_string("0"), f.m);
        expr_ref block(f.u.re.mk_to_re(zero), f.m);
        block = f.u.re.mk_loop_proper(block, 512, 512);
        expr_ref suffix(f.u.re.mk_to_re(f.u.str.mk_string("x")), f.m);
        expr_ref regex(f.u.re.mk_concat(prefix, block), f.m);
        regex = f.u.re.mk_concat(regex, suffix);
        expr_ref full_char(f.u.re.mk_full_char(f.u.re.mk_re(x->get_sort())), f.m);
        expr_ref exact_length(f.u.re.mk_loop_proper(full_char, 514, 514), f.m);
        auto& mf = f.root->facet_as<seq::mem_facet>(f.mem_id);
        seq::view_witness vw(f.trail, f.rw, mf.live());
        unsigned checkpoints = 0;
        vw.set_checkpoint([&]() {
            return ++checkpoints <= 4 ? seq::view_failure_reason::none : seq::view_failure_reason::budget;
        });
        seq::view_vector views;
        views.push_back(seq::view::membership(regex, f.m));
        views.push_back(seq::view::membership(exact_length, f.m));
        expr_ref word(f.m);
        ENSURE(vw.product_nonempty(x, views, &word) == l_true);
        seq::regex_witness checker(f.rw);
        ENSURE(checker.accepts(word, regex) == l_true);
        ENSURE(checker.accepts(word, exact_length) == l_true);
    }

    static void tst_long_flat_ground_membership(bool accepted) {
        fixture f;
        expr_ref lo(f.u.str.mk_string("0"), f.m);
        expr_ref hi(f.u.str.mk_string("9"), f.m);
        expr_ref digit(f.u.re.mk_range(lo, hi), f.m);
        expr_ref prefix(f.u.re.mk_plus(digit), f.m);
        expr_ref zero(f.u.str.mk_string("0"), f.m);
        expr_ref block(f.u.re.mk_to_re(zero), f.m);
        block = f.u.re.mk_loop_proper(block, 512, 512);
        expr_ref suffix(f.u.re.mk_to_re(f.u.str.mk_string("x")), f.m);
        expr_ref regex(f.u.re.mk_concat(prefix, block), f.m);
        regex = f.u.re.mk_concat(regex, suffix);
        std::string text = accepted ? std::string(513, '0') + "x" : "x" + std::string(513, '0');
        expr_ref word(f.u.str.mk_string(text.c_str()), f.m);
        expr_ref_vector tokens(f.m);
        f.u.str.get_concat_units(word, tokens);
        auto& mf = f.root->facet_as<seq::mem_facet>(f.mem_id);
        auto dep = f.tree.dep_mgr().mk_leaf(11);
        mf.add(seq::str_mem(f.m, tokens, seq::view::membership(regex, f.m), dep));
        scoped_rlimit limit(f.m.limit(), 100000);
        seq::mem_propagation propagation(f.m, f.u, f.rw);
        auto result = propagation.propagate(*f.root);
        ENSURE((result == stx::simplify_result::conflict) == !accepted);
        if (accepted) {
            ENSURE(mf.is_satisfied());
        }
        else {
            ENSURE(f.tree.dep_mgr().contains(f.root->conflict_dep(), 11));
        }
    }

    static void tst_witness_checkpoint_accounting() {
        fixture f;
        expr_ref x(f.m.mk_fresh_const("x", f.u.str.mk_string_sort()), f.m);
        expr_ref a(f.u.str.mk_string("a"), f.m);
        expr_ref regex(f.u.re.mk_to_re(a), f.m);
        regex = f.u.re.mk_star(regex);
        auto& vw = f.root->facet_as<seq::mem_facet>(f.mem_id).vw();
        unsigned checkpoints = 0;
        vw.set_checkpoint([&]() {
            ++checkpoints;
            return seq::view_failure_reason::none;
        });
        seq::view_vector views;
        views.push_back(seq::view::membership(regex, f.m));
        expr_ref word(f.m);
        ENSURE(vw.product_nonempty(x, views, &word) == l_true);
        ENSURE(checkpoints == 1 && f.u.str.is_empty(word));

        regex = f.u.re.mk_to_re(a);
        regex = f.u.re.mk_loop_proper(regex, 5000, 5000);
        views.reset();
        views.push_back(seq::view::membership(regex, f.m));
        vw.set_checkpoint([]() { return seq::view_failure_reason::budget; });
        ENSURE(vw.product_nonempty(x, views, &word) == l_undef);
        ENSURE(vw.get_failure_reason() == seq::view_failure_reason::budget);
    }

    static void tst_model_length_conflict(bool monadic, bool proofs) {
        fixture f(true, proofs);
        struct context : fixture::ambient_context {
            seq::eq_tree::dep_manager_t& dm;
            context(fixture& f) : ambient_context(f.m, f.u, f.trail), dm(f.tree.dep_mgr()) {}
            seq::eq_tree::dep_tracker mk_leaf_dep(unsigned idx) const override { return dm.mk_leaf(idx); }
        } ac(f);
        ac.set_eq_id(f.eq_id);
        ac.set_deq_id(f.deq_id);
        ac.set_mem_id(f.mem_id);
        ac.set_arith_id(f.arith_id);
        ac.set_assumption_id(f.assumption_id);
        ac.params.m_seq_mem_monadic_endgame = monadic;
        f.tree.set_ambient_context(&ac);
        auto& dm = f.tree.dep_mgr();
        auto& mf = f.root->facet_as<seq::mem_facet>(f.mem_id);
        auto& sf = f.root->facet_as<seq::solver_facet>(f.arith_id);
        expr_ref x(f.m.mk_fresh_const("x", f.u.str.mk_string_sort()), f.m);
        expr_ref a(f.u.re.mk_to_re(f.u.str.mk_string("a")), f.m);
        expr_ref star(f.u.re.mk_star(a), f.m), not_a(f.u.re.mk_complement(a), f.m);
        expr_ref regex(f.u.re.mk_inter(star, not_a), f.m);
        expr_ref len(f.u.str.mk_length(x), f.m), one(f.a.mk_int(1), f.m);
        expr_ref chosen(f.m.mk_eq(len, one), f.m);
        mf.add(seq::str_mem(f.m, x, seq::view::membership(regex, f.m), dm.mk_leaf(1)));
        f.trail.push_scope();
        sf.add_constraint(f.a.mk_ge(len, one), dm.mk_leaf(3));
        ENSURE(f.solver.check() == l_true);
        rational value;
        ENSURE(sf.value(len, value) && value == rational(1));
        seq::proof_tracker tracker(f.m, dm);
        tracker.set_context_facts([](expr_ref_vector&) {});
        if (proofs) {
            tracker.begin(*f.root, "model-length");
            tracker.start_step(*f.root, "mem-propagate", false);
        }
        seq::mem_propagation propagation(f.m, f.u, f.rw);
        ENSURE(propagation.propagate(*f.root) == stx::simplify_result::conflict);
        ENSURE(dm.contains(f.root->conflict_dep(), 0));
        ENSURE(dm.contains(f.root->conflict_dep(), 1));
        ENSURE(ac.conditional_dep_expr(0) == chosen);
        if (proofs) {
            tracker.propagate(*f.root, "mem-propagate");
            tracker.end(*f.root, stx::search_result::unsat);
            ENSURE(tracker.get_proof());
            expr_ref fact(tracker.get_fact(), f.m);
            ENSURE(any_of(subterms::ground(fact), [&](expr* e) { return e == chosen; }));
            expr_ref pr(tracker.get_proof(), f.m);
            ENSURE(any_of(subterms::ground(pr), [&](expr* e) {
                return f.m.is_proof(e) && f.m.is_hypothesis(to_app(e)) && f.m.get_fact(to_app(e)) == chosen;
            }));
        }
        f.trail.pop_scope(1);
        f.root->clear_status();
        f.trail.push_scope();
        expr_ref two(f.a.mk_int(2), f.m);
        sf.add_constraint(f.a.mk_ge(len, two), dm.mk_leaf(5));
        ENSURE(f.solver.check() == l_true);
        ENSURE(sf.value(len, value) && value == rational(2));
        if (proofs) {
            tracker.begin(*f.root, "model-length-retry");
            tracker.start_step(*f.root, "mem-propagate", false);
        }
        ENSURE(propagation.propagate(*f.root) != stx::simplify_result::conflict);
        ENSURE(mf.witness_extracted());
        if (proofs) {
            tracker.finish_step(*f.root, "mem-propagate", true);
            tracker.end(*f.root, stx::search_result::sat);
            ENSURE(!tracker.get_proof());
            expr_ref fact(tracker.get_fact(), f.m);
            ENSURE(!any_of(subterms::ground(fact), [&](expr* e) { return e == chosen; }));
        }
        f.trail.pop_scope(1);
        f.tree.set_ambient_context(&f.ac);
    }

    static void tst_monadic_endgame_exception_recovery() {
        fixture f;
        struct context : fixture::ambient_context {
            seq::eq_tree::dep_manager_t& dm;
            mutable bool inject = true;
            context(fixture& f) : ambient_context(f.m, f.u, f.trail), dm(f.tree.dep_mgr()) {
                set_eq_id(f.eq_id);
                set_deq_id(f.deq_id);
                set_mem_id(f.mem_id);
                set_arith_id(f.arith_id);
                set_assumption_id(f.assumption_id);
                params.m_seq_mem_monadic_endgame = true;
            }
            seq::eq_tree::dep_tracker mk_leaf_dep(unsigned idx) const override {
                if (inject) {
                    inject = false;
                    throw default_exception("monadic scratch recovery");
                }
                return dm.mk_leaf(idx);
            }
        } ac(f);
        f.tree.set_ambient_context(&ac);
        auto& mf = f.root->facet_as<seq::mem_facet>(f.mem_id);
        auto& sf = f.root->facet_as<seq::solver_facet>(f.arith_id);
        expr_ref x(f.m.mk_fresh_const("x", f.u.str.mk_string_sort()), f.m);
        expr_ref len(f.u.str.mk_length(x), f.m);
        seq::mem_propagation propagation(f.m, f.u, f.rw);
        for (unsigned round = 0; round < 2; ++round) {
            f.trail.push_scope();
            expr_ref word(f.u.str.mk_string(round == 0 ? "a" : "b"), f.m);
            expr_ref singleton(f.u.re.mk_to_re(word), f.m);
            expr_ref star(f.u.re.mk_star(singleton), f.m);
            expr_ref excluded(f.u.re.mk_complement(singleton), f.m);
            expr_ref regex(f.u.re.mk_inter(star, excluded), f.m);
            mf.add(seq::str_mem(f.m, x, seq::view::membership(regex, f.m)));
            expr_ref value(f.a.mk_int(round + 1), f.m);
            sf.add_constraint(f.a.mk_ge(len, value));
            ENSURE(f.solver.check() == l_true);
            if (round == 0) {
                bool threw = false;
                try { propagation.propagate(*f.root); }
                catch (default_exception const&) { threw = true; }
                ENSURE(threw && !ac.inject);
            }
            else {
                ENSURE(propagation.propagate(*f.root) != stx::simplify_result::conflict);
                ENSURE(mf.witness_extracted());
            }
            f.trail.pop_scope(1);
            f.root->clear_status();
        }
        f.tree.set_ambient_context(&f.ac);
    }

    static void tst_witness_budget_not_sat() {
        fixture f;
        expr_ref x(f.m.mk_fresh_const("x", f.u.str.mk_string_sort()), f.m);
        expr_ref a(f.u.str.mk_string("a"), f.m);
        expr_ref re(f.u.re.mk_to_re(a), f.m);
        re = f.u.re.mk_star(re);
        auto& mf = f.root->facet_as<seq::mem_facet>(f.mem_id);
        mf.add(seq::str_mem(f.m, x, seq::view::membership(re, f.m)));
        mf.vw().set_checkpoint([]() { return seq::view_failure_reason::budget; });
        seq::mem_propagation propagation(f.m, f.u, f.rw);
        ENSURE(propagation.propagate(*f.root) != stx::simplify_result::conflict);
        ENSURE(mf.is_structurally_satisfied());
        ENSURE(!mf.is_satisfied() && !mf.witness_extracted());
        ENSURE(mf.vw().get_failure_reason() == seq::view_failure_reason::budget);
    }

    static void tst_witness_waits_for_word_constraints(bool disequation) {
        fixture f;
        expr_ref x(f.m.mk_fresh_const("x", f.u.str.mk_string_sort()), f.m);
        expr_ref y(f.m.mk_fresh_const("y", x->get_sort()), f.m);
        expr_ref a(f.u.str.mk_string("a"), f.m);
        expr_ref re(f.u.re.mk_to_re(a), f.m);
        re = f.u.re.mk_star(re);
        auto& mf = f.root->facet_as<seq::mem_facet>(f.mem_id);
        auto& ef = f.root->facet_as<seq::eq_facet>(f.eq_id);
        auto& df = f.root->facet_as<seq::deq_facet>(f.deq_id);
        auto& sf = f.root->facet_as<seq::solver_facet>(f.arith_id);
        auto& af = f.root->facet_as<seq::assumption_facet>(f.assumption_id);
        seq::mem_propagation propagation(f.m, f.u, f.rw);
        for (unsigned len : {2u, 3u}) {
            f.trail.push_scope();
            mf.add(seq::str_mem(f.m, x, seq::view::membership(re, f.m)));
            expr_ref length(f.u.str.mk_length(x), f.m);
            expr_ref value(f.a.mk_int(len), f.m);
            sf.add_constraint(f.m.mk_eq(length, value));
            if (disequation) {
                expr_ref_vector lhs(f.m), rhs(f.m);
                lhs.push_back(x);
                rhs.push_back(y);
                df.add_disequation(lhs, rhs);
            }
            else
                ef.add_equation(x, y);
            ENSURE(mf.is_structurally_satisfied() && !mf.is_satisfied());
            ENSURE(propagation.propagate(*f.root) != stx::simplify_result::conflict);
            ENSURE(!mf.witness_extracted() && af.assumptions().empty());
            unsigned num_views = mf.vw().size();
            f.trail.push_scope();
            if (disequation)
                df.remove_disequation_trailed(0);
            else
                ef.remove_equation_trailed(0);
            ENSURE(propagation.propagate(*f.root) != stx::simplify_result::conflict);
            ENSURE(mf.witness_extracted() && af.assumptions().size() == 1);
            expr_ref word(f.m);
            ENSURE(mf.get_witness(x, word));
            th_rewriter normalize(f.m);
            normalize(word);
            zstring s;
            ENSURE(f.u.str.is_string(word, s) && s.length() == len);
            for (unsigned i = 0; i < len; ++i)
                ENSURE(s[i] == 'a');
            f.trail.pop_scope(1);
            ENSURE(!mf.witness_extracted() && af.assumptions().empty());
            ENSURE(!mf.get_witness(x, word) && mf.vw().size() == num_views);
            ENSURE(disequation ? !df.is_satisfied() : !ef.is_satisfied());
            ENSURE(propagation.propagate(*f.root) != stx::simplify_result::conflict);
            ENSURE(!mf.witness_extracted() && af.assumptions().empty());
            f.trail.pop_scope(1);
            f.root->clear_status();
            ENSURE(mf.memberships().empty() && mf.qhead() == 0);
            ENSURE(ef.is_satisfied() && df.is_satisfied());
            ENSURE(!sf.has_conflict() && mf.vw().size() == 0);
        }
    }

    static void tst_var_bounds_mark_scopes() {
        struct bounded_context : seq::null_ambient_context<seq::eq_tree::dep_tracker> {
            expr* m_length;
            bounded_context(ast_manager& m, seq_util& u, trail_stack& trail, expr* length) :
                null_ambient_context(m, u, trail), m_length(length) {}
            bool lower_bound(expr* e, rational& lo, seq::eq_tree::dep_tracker& dep, bool = true) override {
                if (e != m_length)
                    return false;
                lo = rational(2);
                dep = nullptr;
                return true;
            }
        };
        fixture f;
        expr_ref x(f.m.mk_fresh_const("x", f.u.str.mk_string_sort()), f.m);
        expr_ref length(f.u.str.mk_length(x), f.m);
        bounded_context ac(f.m, f.u, f.trail, length);
        ac.set_mem_id(f.mem_id);
        f.tree.set_ambient_context(&ac);
        seq::mem_var_bounds_propagation propagation(f.m, f.u, f.a, ac);
        auto& mf = f.root->facet_as<seq::mem_facet>(f.mem_id);
        expr_ref regex(f.u.re.mk_full_seq(f.u.re.mk_re(x->get_sort())), f.m);
        mf.add(seq::str_mem(f.m, x, seq::view::membership(regex, f.m), nullptr));
        for (unsigned i = 0; i < 2; ++i) {
            f.trail.push_scope();
            ENSURE(propagation.propagate(*f.root) == stx::simplify_result::proceed);
            propagation.propagate(*f.root);
            ENSURE(mf.memberships().size() == 2);
            ENSURE(propagation.propagate(*f.root) == stx::simplify_result::noop);
            f.trail.pop_scope(1);
            ENSURE(mf.memberships().size() == 1);
        }
        f.tree.set_ambient_context(&f.ac);
    }

    static void tst_pending_equation_membership_refutation() {
        fixture f;
        expr_ref x(f.m.mk_fresh_const("x", f.u.str.mk_string_sort()), f.m);
        expr_ref y(f.m.mk_fresh_const("y", x->get_sort()), f.m);
        expr_ref ab(f.u.str.mk_string("ab"), f.m);
        expr_ref ba(f.u.str.mk_string("ba"), f.m);
        expr_ref r1(f.u.re.mk_to_re(ab), f.m), r2(f.u.re.mk_to_re(ba), f.m);
        auto& mf = f.root->facet_as<seq::mem_facet>(f.mem_id);
        auto& ef = f.root->facet_as<seq::eq_facet>(f.eq_id);
        auto& dm = f.tree.dep_mgr();
        ef.add_equation(x, y);
        mf.add(seq::str_mem(f.m, x, seq::view::membership(r1, f.m), dm.mk_leaf(1)));
        mf.add(seq::str_mem(f.m, x, seq::view::membership(r2, f.m), dm.mk_leaf(2)));
        seq::mem_propagation propagation(f.m, f.u, f.rw);
        ENSURE(propagation.propagate(*f.root) == stx::simplify_result::conflict);
        ENSURE(dm.contains(f.root->conflict_dep(), 1) && dm.contains(f.root->conflict_dep(), 2));
        ENSURE(!mf.witness_extracted());
    }

    static void tst_regex_length_refutation(bool concat, bool generic = false) {
        fixture f;
        scoped_rlimit limit(f.m.limit(), 10000);
        sort_ref seq_sort(generic ? f.u.str.mk_seq(f.a.mk_int()) : f.u.str.mk_string_sort(), f.m);
        expr_ref x(f.m.mk_fresh_const("x", seq_sort), f.m);
        expr_ref y(f.m.mk_fresh_const("y", x->get_sort()), f.m);
        expr_ref term(concat ? f.u.str.mk_concat(x, y) : x.get(), f.m);
        expr_ref re(f.m);
        if (generic) {
            sort_ref re_sort(f.u.re.mk_re(seq_sort), f.m);
            expr_ref full_char(f.u.re.mk_full_char(re_sort), f.m);
            re = f.u.re.mk_concat(full_char, full_char);
            re = f.u.re.mk_concat(re, full_char);
        }
        else {
            expr_ref abc(f.u.str.mk_string("abc"), f.m);
            re = f.u.re.mk_to_re(abc);
        }
        re = f.u.re.mk_star(re);
        auto& dm = f.tree.dep_mgr();
        auto& mf = f.root->facet_as<seq::mem_facet>(f.mem_id);
        auto& sf = f.root->facet_as<seq::solver_facet>(f.arith_id);
        mf.add(seq::str_mem(f.m, term, seq::view::membership(re, f.m), dm.mk_leaf(1)));
        expr_ref len_x(f.u.str.mk_length(x), f.m);
        expr_ref bound(f.a.mk_int(concat ? 150000001 : 300000002), f.m);
        sf.add_constraint(f.m.mk_eq(len_x, bound), dm.mk_leaf(2));
        if (concat) {
            expr_ref len_y(f.u.str.mk_length(y), f.m);
            sf.add_constraint(f.m.mk_eq(len_y, bound), dm.mk_leaf(3));
        }
        seq::mem_propagation propagation(f.m, f.u, f.rw);
        ENSURE(propagation.propagate(*f.root) == stx::simplify_result::conflict);
        ENSURE(dm.contains(f.root->conflict_dep(), 1));
        ENSURE(dm.contains(f.root->conflict_dep(), 2));
        ENSURE(!concat || dm.contains(f.root->conflict_dep(), 3));
        ENSURE(!mf.witness_extracted());
    }

    static void tst_regex_length_union() {
        for (unsigned len : {0u, 2u, 3u, 4u, 5u, 6u, 7u}) {
            fixture f;
            expr_ref x(f.m.mk_fresh_const("x", f.u.str.mk_string_sort()), f.m);
            expr_ref aa(f.u.str.mk_string("aa"), f.m);
            expr_ref bbb(f.u.str.mk_string("bbb"), f.m);
            expr_ref r1(f.u.re.mk_to_re(aa), f.m), r2(f.u.re.mk_to_re(bbb), f.m);
            r1 = f.u.re.mk_star(r1);
            r2 = f.u.re.mk_star(r2);
            expr_ref re(f.u.re.mk_union(r1, r2), f.m);
            auto& mf = f.root->facet_as<seq::mem_facet>(f.mem_id);
            auto& sf = f.root->facet_as<seq::solver_facet>(f.arith_id);
            mf.add(seq::str_mem(f.m, x, seq::view::membership(re, f.m)));
            expr_ref length(f.u.str.mk_length(x), f.m);
            expr_ref value(f.a.mk_int(len), f.m);
            sf.add_constraint(f.m.mk_eq(length, value));
            seq::mem_propagation propagation(f.m, f.u, f.rw);
            bool unsat = len == 5 || len == 7;
            ENSURE((propagation.propagate(*f.root) == stx::simplify_result::conflict) == unsat);
            ENSURE(sf.has_conflict() == unsat);
            if (!unsat) {
                expr_ref word(f.m);
                ENSURE(mf.get_witness(x, word));
                th_rewriter normalize(f.m);
                normalize(word);
                zstring s;
                ENSURE(f.u.str.is_string(word, s) && s.length() == len);
            }
        }
    }

    static void tst_regex_length_scopes() {
        fixture f;
        expr_ref x(f.m.mk_fresh_const("x", f.u.str.mk_string_sort()), f.m);
        expr_ref abc(f.u.str.mk_string("abc"), f.m);
        expr_ref re(f.u.re.mk_to_re(abc), f.m);
        re = f.u.re.mk_star(re);
        seq::mem_propagation propagation(f.m, f.u, f.rw);
        auto& mf = f.root->facet_as<seq::mem_facet>(f.mem_id);
        auto& sf = f.root->facet_as<seq::solver_facet>(f.arith_id);
        for (unsigned len : {3u, 2u, 6u}) {
            f.trail.push_scope();
            mf.add(seq::str_mem(f.m, x, seq::view::membership(re, f.m)));
            expr_ref length(f.u.str.mk_length(x), f.m);
            expr_ref value(f.a.mk_int(len), f.m);
            sf.add_constraint(f.m.mk_eq(length, value));
            ENSURE((propagation.propagate(*f.root) == stx::simplify_result::conflict) == (len == 2));
            ENSURE(sf.has_conflict() == (len == 2));
            f.trail.pop_scope(1);
            f.root->clear_status();
            ENSURE(mf.memberships().empty() && mf.qhead() == 0);
            ENSURE(!sf.has_conflict());
        }
    }

    static void tst_regex_length_reach_view() {
        fixture f;
        expr_ref x(f.m.mk_fresh_const("x", f.u.str.mk_string_sort()), f.m);
        expr_ref abc(f.u.str.mk_string("abc"), f.m);
        expr_ref bc(f.u.str.mk_string("bc"), f.m);
        expr_ref start(f.u.re.mk_to_re(abc), f.m);
        expr_ref target(f.u.re.mk_to_re(bc), f.m);
        auto& mf = f.root->facet_as<seq::mem_facet>(f.mem_id);
        auto& sf = f.root->facet_as<seq::solver_facet>(f.arith_id);
        mf.add(seq::str_mem(f.m, x, seq::view::reach(start, target, f.m)));
        expr_ref length(f.u.str.mk_length(x), f.m);
        expr_ref one(f.a.mk_int(1), f.m);
        sf.add_constraint(f.m.mk_eq(length, one));
        seq::mem_propagation propagation(f.m, f.u, f.rw);
        ENSURE(propagation.propagate(*f.root) != stx::simplify_result::conflict);
        ENSURE(!sf.has_conflict());
        expr_ref word(f.m);
        ENSURE(mf.get_witness(x, word));
        th_rewriter normalize(f.m);
        normalize(word);
        zstring s;
        ENSURE(f.u.str.is_string(word, s) && s == zstring("a"));
    }

    static void tst_regex_length_large_loop() {
        fixture f;
        expr_ref x(f.m.mk_fresh_const("x", f.u.str.mk_string_sort()), f.m);
        expr_ref a(f.u.str.mk_string("a"), f.m);
        expr_ref re(f.u.re.mk_to_re(a), f.m);
        re = f.u.re.mk_loop_proper(re, 0, 0x80000000u);
        auto& mf = f.root->facet_as<seq::mem_facet>(f.mem_id);
        auto& sf = f.root->facet_as<seq::solver_facet>(f.arith_id);
        mf.add(seq::str_mem(f.m, x, seq::view::membership(re, f.m)));
        expr_ref length(f.u.str.mk_length(x), f.m);
        expr_ref zero(f.a.mk_int(0), f.m);
        sf.add_constraint(f.m.mk_eq(length, zero));
        seq::mem_propagation propagation(f.m, f.u, f.rw);
        ENSURE(propagation.propagate(*f.root) != stx::simplify_result::conflict);
        ENSURE(!sf.has_conflict());
    }

    static void tst_regex_length_extended() {
        for (unsigned len : {1u, 6u}) {
            fixture f;
            expr_ref x(f.m.mk_fresh_const("x", f.u.str.mk_string_sort()), f.m);
            expr_ref aa(f.u.str.mk_string("aa"), f.m);
            expr_ref aaa(f.u.str.mk_string("aaa"), f.m);
            expr_ref r1(f.u.re.mk_to_re(aa), f.m), r2(f.u.re.mk_to_re(aaa), f.m);
            r1 = f.u.re.mk_star(r1);
            r2 = f.u.re.mk_star(r2);
            expr_ref re(f.u.re.mk_inter(r1, r2), f.m);
            re = f.u.re.mk_concat(r1, re);
            auto& mf = f.root->facet_as<seq::mem_facet>(f.mem_id);
            auto& sf = f.root->facet_as<seq::solver_facet>(f.arith_id);
            mf.add(seq::str_mem(f.m, x, seq::view::membership(re, f.m)));
            expr_ref length(f.u.str.mk_length(x), f.m);
            expr_ref value(f.a.mk_int(len), f.m);
            sf.add_constraint(f.m.mk_eq(length, value));
            seq::mem_propagation propagation(f.m, f.u, f.rw);
            ENSURE((propagation.propagate(*f.root) == stx::simplify_result::conflict) == (len == 1));
            ENSURE(!sf.has_conflict());
            if (len == 6)
                ENSURE(mf.witness_extracted());
        }
    }

    static void tst_regex_length_equivalent_keys() {
        fixture f;
        expr_ref x(f.m.mk_fresh_const("x", f.u.str.mk_string_sort()), f.m);
        expr_ref aa(f.u.str.mk_string("aa"), f.m);
        expr_ref re(f.u.re.mk_to_re(aa), f.m);
        re = f.u.re.mk_star(re);
        expr_ref duplicate(f.u.re.mk_union(re, re), f.m);
        auto& mf = f.root->facet_as<seq::mem_facet>(f.mem_id);
        auto& sf = f.root->facet_as<seq::solver_facet>(f.arith_id);
        mf.add(seq::str_mem(f.m, x, seq::view::membership(re, f.m)));
        mf.add(seq::str_mem(f.m, x, seq::view::membership(duplicate, f.m)));
        expr_ref length(f.u.str.mk_length(x), f.m);
        expr_ref four(f.a.mk_int(4), f.m);
        sf.add_constraint(f.m.mk_eq(length, four));
        seq::mem_propagation propagation(f.m, f.u, f.rw);
        ENSURE(propagation.propagate(*f.root) != stx::simplify_result::conflict);
        ENSURE(!sf.has_conflict());
    }

    // theory_nseq copies assigned regex equalities into the arithmetic
    // backend, where they merge the regex terms by congruence. Counters of
    // two equated terms must stay apart: A* and (AA)* | A(AA)* denote the
    // same language, but their encodings use the first counter for a star
    // and for a union branch. Both memberships hold for x = AAAA.
    static void tst_regex_length_equated_keys() {
        for (bool symbolic : {true, false}) {
            fixture f;
            expr_ref x(f.m.mk_fresh_const("x", f.u.str.mk_string_sort()), f.m);
            expr_ref letter(f.m), pair(f.m);
            if (symbolic) {
                // Bisimulation leaves equalities of symbolic regexes undecided.
                expr_ref c(f.m.mk_fresh_const("c", f.u.str.mk_string_sort()), f.m);
                letter = f.u.re.mk_range(c, c);
                pair = f.u.re.mk_concat(letter, letter);
            }
            else {
                expr_ref a(f.u.str.mk_string("a"), f.m);
                expr_ref aa(f.u.str.mk_string("aa"), f.m);
                letter = f.u.re.mk_to_re(a);
                pair = f.u.re.mk_to_re(aa);
            }
            expr_ref pairs(f.u.re.mk_star(pair), f.m);
            expr_ref odd(f.u.re.mk_concat(letter, pairs), f.m);
            expr_ref r1(f.u.re.mk_star(letter), f.m);
            expr_ref r2(f.u.re.mk_union(pairs, odd), f.m);
            auto& dm = f.tree.dep_mgr();
            auto& mf = f.root->facet_as<seq::mem_facet>(f.mem_id);
            auto& sf = f.root->facet_as<seq::solver_facet>(f.arith_id);
            mf.add(seq::str_mem(f.m, x, seq::view::membership(r1, f.m), dm.mk_leaf(1)));
            mf.add(seq::str_mem(f.m, x, seq::view::membership(r2, f.m), dm.mk_leaf(2)));
            expr_ref length(f.u.str.mk_length(x), f.m);
            expr_ref four(f.a.mk_int(4), f.m);
            sf.add_constraint(f.m.mk_eq(length, four), dm.mk_leaf(3));
            if (symbolic)
                sf.add_constraint(f.m.mk_eq(r1, r2), dm.mk_leaf(4));
            else {
                // The backend decides r1 = r2 for ground terms, so equate them
                // through an uninterpreted regex.
                expr_ref re(f.m.mk_fresh_const("R", r1->get_sort()), f.m);
                sf.add_constraint(f.m.mk_eq(re, r1), dm.mk_leaf(4));
                sf.add_constraint(f.m.mk_eq(re, r2), dm.mk_leaf(5));
            }
            seq::mem_propagation propagation(f.m, f.u, f.rw);
            ENSURE(propagation.propagate(*f.root) != stx::simplify_result::conflict);
            ENSURE(!sf.has_conflict());
        }
    }

    // power_peel_mem should first try the `n = 0` branch, then peel one
    // copy for the `n >= 1` branch. This test drives the split iterator
    // directly to inspect both rewrites.
    static void tst_power_peel_mem_split() {
        ast_manager m;
        reg_decl_plugins(m);
        seq_util u(m);
        arith_util a(m);
        expr_ref one_a(u.str.mk_string(zstring("a")), m);
        expr_ref b(u.str.mk_string(zstring("b")), m);
        expr_ref re(u.re.mk_star(u.re.mk_to_re(one_a)), m);
        seq_rewriter rw(m);

        // n = 0 branch: split() commits it immediately.
        {
        trail_stack tr;
        seq::eq_tree tree(tr, m.limit());
        auto* root = tree.mk_root();
        seq::sub_solver solver(m, a, tree.dep_mgr());
        seq::null_ambient_context<seq::eq_tree::dep_tracker> ac(m, u, tr);
        stx::facet_id arith_id = tree.register_facet<seq::solver_facet>(*root, m, u, solver);
        stx::facet_id pow_id = tree.register_facet<seq::power_facet>(*root, m, u, a, tree.dep_mgr());
        stx::facet_id mem_id = tree.register_facet<seq::mem_facet>(*root, m, u, tree.dep_mgr(), rw, ac);
        stx::facet_id assumption_id = tree.register_facet<seq::assumption_facet>(*root, m);
        ac.set_arith_id(arith_id);
        ac.set_pow_id(pow_id);
        ac.set_mem_id(mem_id);
        ac.set_assumption_id(assumption_id);
        tree.set_ambient_context(&ac);
        expr_ref N(m.mk_fresh_const("N", a.mk_int()), m);
        expr_ref pow(u.str.mk_power(one_a, N), m);
        expr_ref term(u.str.mk_concat(pow, b), m);
        root->facet_as<seq::power_facet>(pow_id).add_power(pow, one_a, N);
        root->facet_as<seq::mem_facet>(mem_id).add(seq::str_mem(m, term, seq::view::membership(re, m)));

        tree.trail().push_scope();
        seq::eq_tree::edge out;
        bool has_more = false, committed = false;
        seq::power_peel_mem pvpm(m, u, a);
        auto it = pvpm.split(*root, 0, out, has_more, committed);
        ENSURE(committed && has_more && it.get() != nullptr);

        auto& mf = root->facet_as<seq::mem_facet>(mem_id);
        expr_ref_vector const& ts = only_active_membership(mf).m_str;
        expr_ref_vector expect(m);
        u.str.get_concat_units(b.get(), expect);
        ENSURE(ts.size() == expect.size());
        for (unsigned i = 0; i < ts.size(); ++i)
            ENSURE(ts.get(i) == expect.get(i)); // pow spliced out, only "b" left
        auto& pf = root->facet_as<seq::power_facet>(pow_id);
        ENSURE(std::all_of(pf.powers().begin(), pf.powers().end(), [](seq::str_power const& p) { return !p.active(); })); // obligation discharged for n=0 branch
        }

        // n >= 1 branch: from a fresh setup, drive split() (which
        // commits branch 1) then iterator::next() (branch 2), and check
        // branch 2's own splice result independently.
        {
        trail_stack tr;
        seq::eq_tree tree(tr, m.limit());
        auto* root = tree.mk_root();
        seq::sub_solver solver(m, a, tree.dep_mgr());
        seq::null_ambient_context<seq::eq_tree::dep_tracker> ac(m, u, tr);
        stx::facet_id arith_id = tree.register_facet<seq::solver_facet>(*root, m, u, solver);
        stx::facet_id pow_id = tree.register_facet<seq::power_facet>(*root, m, u, a, tree.dep_mgr());
        stx::facet_id mem_id = tree.register_facet<seq::mem_facet>(*root, m, u, tree.dep_mgr(), rw, ac);
        stx::facet_id assumption_id = tree.register_facet<seq::assumption_facet>(*root, m);
        ac.set_arith_id(arith_id);
        ac.set_pow_id(pow_id);
        ac.set_mem_id(mem_id);
        ac.set_assumption_id(assumption_id);
        tree.set_ambient_context(&ac);
        expr_ref N(m.mk_fresh_const("N", a.mk_int()), m);
        expr_ref pow(u.str.mk_power(one_a, N), m);
        expr_ref term(u.str.mk_concat(pow, b), m);
        root->facet_as<seq::power_facet>(pow_id).add_power(pow, one_a, N);
        root->facet_as<seq::mem_facet>(mem_id).add(seq::str_mem(m, term, seq::view::membership(re, m)));

        tree.trail().push_scope();
        seq::eq_tree::edge out;
        bool has_more = false, committed = false;
        seq::power_peel_mem pvpm(m, u, a);
        auto it = pvpm.split(*root, 0, out, has_more, committed);
        ENSURE(committed && it.get() != nullptr);
        tree.trail().pop_scope(1);
        root->pop_facets();

        // Restore the original obligation, then drive the iterator's
        // second branch independently.
        tree.trail().push_scope();
        root->facet_as<seq::power_facet>(pow_id).add_power(pow, one_a, N);
        seq::eq_tree::edge out2;
        ENSURE(it->next(out2));

        auto& mf = root->facet_as<seq::mem_facet>(mem_id);
        expr_ref_vector const& ts = only_active_membership(mf).m_str;
        expr_ref_vector expect_a(m), expect_b(m);
        u.str.get_concat_units(one_a.get(), expect_a);
        u.str.get_concat_units(b.get(), expect_b);
        ENSURE(ts.size() == expect_a.size() + 1 + expect_b.size()); // "a", nested pow, "b"
        for (unsigned i = 0; i < expect_a.size(); ++i)
            ENSURE(ts.get(i) == expect_a.get(i));
        ENSURE(u.str.is_power(ts.get(expect_a.size())));
        for (unsigned i = 0; i < expect_b.size(); ++i)
            ENSURE(ts.get(expect_a.size() + 1 + i) == expect_b.get(i));
        }
    }
}

void tst_seq_mem_facet() {
    tst_predicate_algebra();
    tst_letter_count_benchmark(false);
    tst_letter_count_benchmark(true);
    tst_letter_count_equations_scopes();
    tst_letter_count_constants();
    tst_letter_count_opaque_tokens();
    tst_letter_count_fallbacks();
    tst_letter_count_regex_depth();
    tst_trivial_sat();
    tst_dead_unsat();
    tst_single_var_sat();
    tst_clone_active_memberships();
    tst_stale_view_conflict();
    tst_two_var_monadic_sat();
    tst_mem_split_budget_per_branch();
    tst_symbolic_unit_reach(false);
    tst_symbolic_unit_reach(true);
    tst_root_refute_before_equation_substitution();
    tst_large_length_witness_fallback(false);
    tst_large_length_witness_fallback(true);
    tst_completion_short_length_progress();
    tst_root_witness_retention(false);
    tst_root_witness_retention(true);
    tst_leaf_ground_prefix_cache(false);
    tst_leaf_ground_prefix_cache(true);
    for (bool union_word : {false, true})
        for (bool fits_budget : {false, true})
            tst_leaf_order_retry(union_word, fits_budget);
    tst_leaf_ground_word();
    tst_leaf_prefix_symbolic_and_cancelled();
    tst_symbolic_unit_derivative_not_rejected();
    tst_symbolic_unit_no_cost_retry();
    tst_medium_repetition_witness();
    tst_long_flat_ground_membership(false);
    tst_long_flat_ground_membership(true);
    tst_witness_checkpoint_accounting();
    tst_monadic_endgame_exception_recovery();
    for (bool monadic : {false, true})
        for (bool proofs : {false, true})
            tst_model_length_conflict(monadic, proofs);
    tst_witness_budget_not_sat();
    tst_witness_waits_for_word_constraints(false);
    tst_witness_waits_for_word_constraints(true);
    tst_var_bounds_mark_scopes();
    tst_pending_equation_membership_refutation();
    tst_regex_length_refutation(false);
    tst_regex_length_refutation(true);
    tst_regex_length_refutation(false, true);
    tst_regex_length_union();
    tst_regex_length_scopes();
    tst_regex_length_reach_view();
    tst_regex_length_large_loop();
    tst_regex_length_extended();
    tst_regex_length_equivalent_keys();
    tst_regex_length_equated_keys();
    tst_power_peel_mem_split();
    std::cout << "seq_mem_facet: all tests passed\n";
}
