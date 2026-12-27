/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    rewrite_arena2.cpp

Abstract:

    arena2::rewrite_arena: ported rewrite_arena cases and a randomized differential
    test against arena::rewrite_arena (ARENA2_PLAN.md 7.2).

--*/
#include "ast/arena2/rewrite_arena2.h"
#include "ast/arena2/arena2_proof.h"
#include "ast/arena/rewrite_arena.h"
#include "ast/arena/rewrite_arena_bridge.h"
#include "ast/proofs/proof_checker.h"
#include "ast/reg_decl_plugins.h"
#include "ast/rewriter/th_rewriter.h"
#include "util/map.h"
#include "util/rlimit.h"
#include "util/util.h"
#include <iostream>
#include <random>
#include <sstream>
#include <stdexcept>

using arena2::rewrite_arena;
using arena2::rewrite_arena_bridge;
using node_id = rewrite_arena::node_id;

template<typename F> static void rejects(F&& f) {
    bool rejected = false;
    try { f(); }
    catch (std::invalid_argument const&) { rejected = true; }
    ENSURE(rejected);
}

static void test_tables_and_rollback() {
    ast_manager m;
    sort_ref s(m.mk_uninterpreted_sort(symbol("S")), m);
    rewrite_arena a(m);
    a.push();
    node_id x = a.mk_var(0, s);
    node_id y = a.mk_var(1, s);
    vector<node_id> parents;
    func_decl_ref_vector decls(m);
    for (unsigned arity = 0; arity <= 8; ++arity) {
        ptr_vector<sort> domain(arity, s);
        decls.push_back(m.mk_func_decl(symbol(arity), arity, domain.data(), s));
        auto p = a.mk_app(decls.back(), vector<node_id>(arity, x));
        parents.push_back(p);
        ENSURE(a.num_args(p) == arity);
        for (unsigned i = 0; i < arity; ++i) ENSURE(a.arg(p, i) == x);
    }
    ENSURE(a.parents(x).size() == 36);
    a.push();
    a.replace(x, y);
    ENSURE(a.find(x) == y && a.parents(y).size() == 36);
    ENSURE(a.has_ge_parents(y, 36) && !a.has_ge_parents(y, 37) && a.has_ge2_parent(x) && !a.has_eq1_parent(y));
    for (node_id p : parents)
        for (unsigned i = 0; i < a.num_args(p); ++i) ENSURE(a.arg(p, i) == y);
    ENSURE(a.check_invariant());
    a.pop();
    ENSURE(a.find(x) == x && a.parents(x).size() == 36 && a.parents(y).empty());
    ENSURE(a.has_ge_parents(y, 0) && !a.has_ge_parents(y, 1));
    ENSURE(a.check_invariant());
    a.pop();
    ENSURE(a.num_nodes() == 0 && a.num_undo_records() == 0 && !a.contains(x) && a.check_invariant());
}

static void test_rewrite_records() {
    ast_manager m;
    sort_ref s(m.mk_uninterpreted_sort(symbol("S")), m);
    func_decl_ref f(m.mk_func_decl(symbol("f"), s, s), m);
    rewrite_arena a(m);
    node_id x = a.mk_var(0, s), y = a.mk_var(1, s);
    node_id fx = a.mk_app(f, {x});
    rewrite_arena::rewrite_record r;
    ENSURE(!a.is_processed(x) && !a.find_rewrite(x, r) && a.find(x) == x);
    auto outer = a.mark();
    ENSURE(a.record_rewrite(y, {y, 3}));
    ENSURE(a.is_processed(y) && a.find_rewrite(y, r) && r.result == y && r.proof == 3 && a.find(y) == y);
    auto inner = a.mark();
    ENSURE(a.record_rewrite(x, {y, 7}));
    ENSURE(a.find_rewrite(x, r) && r.result == y && r.proof == 7);
    // Recording does not merge classes: parents keep the recorded node as argument.
    ENSURE(a.find(x) == y && a.arg(fx, 0) == x && a.parents(y).empty());
    ENSURE(!a.record_rewrite(x, {x}) && a.find(x) == y);
    ENSURE(a.check_invariant());
    a.rollback(inner);
    ENSURE(!a.is_processed(x) && a.find(x) == x && a.arg(fx, 0) == x && a.parents(x).size() == 1);
    a.rollback(outer);
    ENSURE(!a.is_processed(x) && !a.is_processed(y) && a.check_invariant());
}

static void test_forwarding() {
    ast_manager m;
    sort_ref s(m.mk_uninterpreted_sort(symbol("S")), m);
    func_decl_ref f(m.mk_func_decl(symbol("f"), s, s), m);
    rewrite_arena a(m);
    rewrite_arena::statistics stats;
    a.set_statistics(&stats);
    auto x = a.mk_var(0, s), y = a.mk_var(1, s), z = a.mk_var(2, s);
    auto p = a.mk_app(f, {x});
    auto q = a.mk_app(f, {p});
    a.push();
    a.replace(x, y);
    ENSURE(a.arg(p, 0) == y && a.arg(q, 0) == p && a.find(x) == y);
    a.push();
    a.replace(y, z);
    // The whole class {x, y} is relabeled: find takes no recorded-link hops.
    auto hops = stats.representative_hops;
    ENSURE(a.find(x) == z && a.arg(p, 0) == z && a.parents(z).size() == 1);
    ENSURE(stats.representative_hops == hops && stats.class_updates == 3);
    ENSURE(a.check_invariant());
    a.pop(2);
    ENSURE(a.find(x) == x && a.find(y) == y && a.arg(p, 0) == x && a.arg(q, 0) == p);
    ENSURE(a.check_invariant());

    a.push();
    auto replacement = a.mk_app(f, {z});
    a.replace(p, replacement);
    ENSURE(a.arg(q, 0) == replacement);
    a.push();
    a.replace(z, y);
    ENSURE(a.arg(replacement, 0) == y && a.arg(q, 0) == replacement);
    a.pop();
    ENSURE(a.arg(replacement, 0) == z && a.arg(q, 0) == replacement);
    a.pop();
    ENSURE(a.arg(q, 0) == p && a.find(p) == p && !a.contains(replacement));
    ENSURE(a.check_invariant());
}

static void test_cycles_sorts_and_removed_handles() {
    ast_manager m;
    sort_ref s(m.mk_uninterpreted_sort(symbol("S")), m);
    func_decl_ref f(m.mk_func_decl(symbol("f"), s, s), m);
    rewrite_arena a(m);
    auto x = a.mk_var(0, s);
    auto p = a.mk_app(f, {x});
    auto q = a.mk_app(f, {p});
    auto b = a.mk_var(0, m.mk_bool_sort());
    size_t records = a.num_undo_records(), nodes = a.num_nodes();
    a.push();
    rejects([&] { a.replace(x, b); });
    rejects([&] { a.mk_app(f, {b}); });
    rejects([&] { a.find_app(f, {b}); });
    ENSURE(a.num_undo_records() == records && a.num_nodes() == nodes && a.num_scopes() == 1);
    a.pop();
    a.push();
    auto stale = a.mk_var(10, s);
    a.pop();
    ENSURE(!a.contains(stale));
    rejects([&] { a.find(stale); });
    a.push();
    a.replace(q, x);
    ENSURE(a.find(q) == x && a.parents(p).empty() && a.check_invariant());
    a.pop();
    ENSURE(a.parents(p).size() == 1 && a.has_eq1_parent(p) && a.check_invariant());
}

static void test_checkpoint_suffix() {
    ast_manager m;
    sort_ref s(m.mk_uninterpreted_sort(symbol("S")), m);
    func_decl_ref f(m.mk_func_decl(symbol("f"), s, s), m);
    rewrite_arena a(m), other(m);
    auto x = a.mk_var(0, s), y = a.mk_var(1, s), z = a.mk_var(2, s);
    auto p = a.mk_app(f, {x});
    auto q = a.mk_app(f, {p});
    size_t records = a.num_undo_records();
    auto base = a.mark();
    a.replace(x, y);
    auto first = a.mark();
    a.push();
    rejects([&] { a.rollback(first); });
    auto temporary = a.mk_app(f, {q});
    a.push();
    auto local = a.mark();
    a.replace(y, z);
    a.rollback(local);
    ENSURE(a.contains(temporary) && a.find(x) == y && a.arg(p, 0) == y && a.check_invariant());
    a.replace(y, z);
    a.pop();
    ENSURE(a.arg(p, 0) == y && a.contains(temporary));
    a.pop();
    ENSURE(a.arg(p, 0) == y && !a.contains(temporary));
    a.rollback(base);
    ENSURE(a.find(x) == x && a.arg(p, 0) == x && a.check_invariant());
    a.replace(x, z);
    rejects([&] { a.rollback(first); });
    rejects([&] { a.rollback(other.mark()); });
    a.rollback(base);
    ENSURE(a.num_undo_records() == records && a.check_invariant());
}

// Hash-consing: building an existing expression returns its node, even if replaced.
static void test_hashcons_semantics() {
    ast_manager m;
    sort_ref s(m.mk_uninterpreted_sort(symbol("S")), m);
    func_decl_ref f(m.mk_func_decl(symbol("f"), s, s), m), g(m.mk_func_decl(symbol("g"), s, s), m);
    rewrite_arena a(m);
    rewrite_arena::statistics stats;
    a.set_statistics(&stats);
    auto x = a.mk_var(0, s), y = a.mk_var(1, s);
    auto fx = a.mk_app(f, {x});
    ENSURE(a.mk_app(f, {x}) == fx && stats.shared_hits == 1);
    ENSURE(a.find_app(f, {x}) == fx && a.find_app(g, {x}) == node_id{} && a.find_var(1, s) == y);
    {
        // A lookup over a replaced argument finds the node built over the original one,
        // through the use lists and without building a probe term.
        auto lookups = stats.lookup_allocations;
        auto mark = a.mark();
        auto z = a.mk_var(7, s);
        a.replace(x, z);
        ENSURE(a.find_app(f, {z}) == fx && a.find_app(f, {a.find(x)}) == fx && stats.lookup_allocations == lookups);
        a.rollback(mark);
        ENSURE(a.find_app(f, {x}) == fx);
    }
    a.replace(fx, y);
    ENSURE(a.mk_app(f, {x}) == fx && a.find(a.mk_app(f, {x})) == y);
    // Building over a recorded node uses the recorded result as the argument.
    auto gy = a.mk_app(g, {y});
    ENSURE(a.record_rewrite(x, {gy}));
    auto fgy = a.mk_app(f, {x});
    ENSURE(a.get_expr(fgy) == m.mk_app(f, a.get_expr(gy)) && a.arg(fgy, 0) == gy);
    ENSURE(a.check_invariant());
}

static void test_random_undo() {
    ast_manager m;
    sort_ref s(m.mk_uninterpreted_sort(symbol("S")), m);
    func_decl_ref f(m.mk_func_decl(symbol("f"), s, s), m);
    rewrite_arena a(m);
    vector<node_id> leaves, parents;
    for (unsigned i = 0; i < 12; ++i) leaves.push_back(a.mk_var(i, s));
    for (node_id leaf : leaves) parents.push_back(a.mk_app(f, {leaf}));
    for (auto parent : parents) a.add_root(parent);
    auto check_query = [&] {
        u_map<unsigned> counts;
        vector<node_id> todo;
        for (unsigned r = 0; r < a.num_root_slots(); ++r)
            if (a.root(r) != node_id{}) todo.push_back(a.root(r));
        while (!todo.empty()) {
            auto n = todo.back(); todo.pop_back();
            if (counts.insert_if_not_there(n.index, 0)++ == 0)
                for (unsigned j = 0; j < a.num_args(n); ++j) todo.push_back(a.arg(n, j));
        }
        ENSURE(counts.size() == a.query_nodes().size());
        for (auto const& entry : counts) ENSURE(a.query_uses({entry.m_key}) == entry.m_value);
        ENSURE(a.check_query_state());
    };
    std::mt19937 random(17);
    for (unsigned i = 0; i < 120; ++i) {
        unsigned p = random() % parents.size(), x = random() % leaves.size(), y = random() % leaves.size();
        a.push();
        switch (i % 4) {
        case 0: {
            auto replacement = a.mk_app(f, {leaves[x]});
            if (a.find(replacement) != a.find(parents[p]) && !a.reaches(replacement, a.find(parents[p])))
                a.replace(parents[p], replacement);
            break;
        }
        case 1: a.replace(leaves[x], leaves[y]); break;
        case 2: a.remove_root(random() % a.num_root_slots()); break;
        default: a.add_root(parents[p]); break;
        }
        ENSURE(a.check_invariant());
        check_query();
    }
    while (a.num_scopes() > 0) {
        a.pop();
        ENSURE(a.check_invariant());
        check_query();
    }
    for (unsigned i = 0; i < leaves.size(); ++i)
        ENSURE(a.find(leaves[i]) == leaves[i] && a.arg(parents[i], 0) == leaves[i] && a.parents(leaves[i]).size() == 1);
}

static void test_query_roots() {
    ast_manager m;
    auto* s = m.mk_bool_sort();
    sort* domain[] = {s, s};
    func_decl_ref f(m.mk_func_decl(symbol("f"), 2, domain, s), m);
    rewrite_arena a(m);
    auto x = a.mk_var(0, s), y = a.mk_var(1, s);
    auto parent = a.mk_app(f, {x, x});
    auto dormant = a.mk_app(f, {x, y});
    auto base = a.mark();
    auto r0 = a.add_root(parent), r1 = a.add_root(parent), r2 = a.add_root(x);
    ENSURE(a.query_nodes().size() == 2 && a.query_uses(x) == 3 && a.query_uses(parent) == 2);
    ENSURE(a.query_uses(dormant) == 0 && a.query_uses(y) == 0);
    unsigned seen = 0;
    for (auto u : a.uses(x)) {
        ENSURE(a.arg(u.parent, u.index) == x);
        ++seen;
    }
    ENSURE(seen == 3);
    a.push();
    a.replace(x, y);
    ENSURE(a.root(r2) == y && a.root_origin(r2) == x && a.query_uses(y) == 3 && a.query_nodes().size() == 2);
    seen = 0;
    for (auto u : a.uses(y)) { ENSURE(a.arg(u.parent, u.index) == y); ++seen; }
    ENSURE(seen == 4);
    a.remove_root(r0);
    a.remove_root(r1);
    ENSURE(a.query_uses(y) == 1 && a.query_uses(parent) == 0);
    a.remove_root(r2);
    ENSURE(a.query_nodes().empty());
    a.pop();
    ENSURE(a.root(r0) == parent && a.root(r2) == x && a.query_uses(x) == 3);
    a.rollback(base);
    ENSURE(a.num_root_slots() == 0 && a.query_nodes().empty());
    ENSURE(a.add_root(y) == r0 && a.query_uses(y) == 1 && a.check_invariant());
}

static void test_recorded_root_query_state() {
    ast_manager m;
    auto* s = m.mk_bool_sort();
    func_decl_ref f(m.mk_func_decl(symbol("f"), s, s), m), g(m.mk_func_decl(symbol("g"), s, s), m);
    func_decl_ref a0(m.mk_const_decl(symbol("a"), s), m);
    rewrite_arena a(m);
    auto x = a.mk_app(a0, {});
    auto r = a.mk_app(f, {x});
    auto c = a.mk_app(g, {x});
    a.add_root(r);
    ENSURE(a.check_query_state());
    auto mark = a.mark();
    ENSURE(a.record_rewrite(r, {c}));
    ENSURE(a.find(r) == c && a.check_query_state());
    a.rollback(mark);
    ENSURE(a.find(r) == r && a.check_query_state());
}

static void test_query_cancellation() {
    ast_manager m;
    auto* s = m.mk_bool_sort();
    sort* domain[] = {s, s};
    func_decl_ref f(m.mk_func_decl(symbol("f"), 2, domain, s), m);
    rewrite_arena a(m);
    auto x = a.mk_var(0, s), y = a.mk_var(1, s), top = x;
    for (unsigned i = 0; i < 8; ++i) top = a.mk_app(f, {top, x});
    auto interrupted = [&](auto&& change) {
        auto records = a.num_undo_records();
        bool canceled = false;
        {
            scoped_rlimit limit(m.limit(), 2);
            try { change(); }
            catch (rewriter_exception const&) { canceled = true; }
        }
        ENSURE(canceled && a.num_undo_records() == records && a.check_invariant());
    };
    interrupted([&] { a.add_root(top); });
    ENSURE(a.num_root_slots() == 0 && a.query_nodes().empty());
    auto root = a.add_root(top);
    interrupted([&] { a.remove_root(root); });
    interrupted([&] { a.replace(top, y); });
    ENSURE(a.root(root) == top && a.query_uses(x) == 9 && a.query_uses(y) == 0);
}

static void test_bridge() {
    ast_manager m;
    sort_ref s(m.mk_uninterpreted_sort(symbol("S")), m);
    func_decl_ref f(m.mk_func_decl(symbol("f"), s, s), m);
    expr_ref x(m.mk_var(0, s), m), y(m.mk_var(1, s), m);
    expr_ref root(m.mk_app(f, x.get()), m), changed(m.mk_app(f, y.get()), m);
    rewrite_arena a(m);
    rewrite_arena::statistics stats;
    a.set_statistics(&stats);
    rewrite_arena_bridge bridge(a);
    unsigned asts = m.get_num_asts();
    auto n = bridge.import_expr(root);
    // Import and export of an unchanged term build no AST.
    ENSURE(m.get_num_asts() == asts && bridge.original(n) == root && bridge.export_expr(n) == root);
    ENSURE(stats.materializations == 0);
    auto leaf = a.arg(n, 0);
    auto mark = a.mark();
    auto replacement = bridge.import_expr(y);
    a.replace(leaf, replacement);
    ENSURE(bridge.export_expr(n) == changed && bridge.export_expr(leaf) == y);
    a.rollback(mark);
    ENSURE(bridge.export_expr(n) == root && !bridge.original(replacement));
    rejects([&] { bridge.export_expr(replacement); });
    rejects([&] { bridge.import_expr(nullptr); });

    // A deep DAG does not consume the C++ call stack.
    expr_ref_vector chain(m);
    chain.push_back(x);
    for (unsigned i = 0; i < 4000; ++i) chain.push_back(m.mk_app(f, chain.back()));
    auto deep = bridge.import_expr(chain.back());
    ENSURE(bridge.export_expr(deep) == chain.back());
    a.replace(bridge.import_expr(x), bridge.import_expr(y));
    ENSURE(a.check_query_state());
}

static void test_bridge_quantifiers() {
    ast_manager m;
    reg_decl_plugins(m);
    sort_ref s(m.mk_bool_sort(), m);
    symbol name("x");
    sort* binder_sort = s.get();
    expr_ref body(m.mk_var(0, s), m), alternate(m.mk_var(1, s), m);
    func_decl_ref pred(m.mk_func_decl(symbol("p"), s, s), m);
    app_ref pattern_term(m.mk_app(pred, body.get()), m), pattern(m.mk_pattern(pattern_term.get()), m);
    expr* patterns[] = {pattern.get()};
    quantifier_ref q(m.mk_forall(1, &binder_sort, &name, body, 7, symbol("qid"), symbol("skid"), 1, patterns), m);
    quantifier_ref no_pattern(m.mk_exists(1, &binder_sort, &name, body, 9, symbol("exists"), symbol::null, 0, nullptr, 1, &patterns[0]), m);
    quantifier_ref lambda(m.mk_lambda(1, &binder_sort, &name, body), m);
    rewrite_arena a(m);
    rewrite_arena_bridge bridge(a);
    for (quantifier* source : {q.get(), no_pattern.get(), lambda.get()}) {
        auto n = bridge.import_expr(source);
        ENSURE(bridge.export_expr(n) == source && a.num_args(n) == source->get_num_children());
        auto mark = a.mark();
        auto modified = a.mk_quantifier(source, bridge.import_expr(alternate));
        a.replace(n, modified);
        quantifier_ref expected(m.update_quantifier(source, alternate), m);
        ENSURE(bridge.export_expr(n) == expected);
        a.rollback(mark);
        ENSURE(bridge.export_expr(n) == source && a.check_invariant());
    }
    // Retaining a subset of declarations builds a quantifier over that subset.
    sort* two[] = {binder_sort, binder_sort};
    symbol names[] = {symbol("a"), symbol("b")};
    quantifier_ref q2(m.mk_forall(2, two, names, body), m);
    auto n2 = bridge.import_expr(q2);
    unsigned keep[] = {1};
    node_id args[] = {a.arg(n2, 0)};
    auto rebuilt = a.rebuild_quantifier(n2, 1, args, 0, 1, keep);
    ENSURE(a.num_decls(rebuilt) == 1 && a.get_quantifier_template(rebuilt)->get_decl_name(0) == symbol("b"));
    unsigned bad[] = {2};
    rejects([&] { a.rebuild_quantifier(n2, 1, args, 0, 1, bad); });
}

static void check_arena_proof(ast_manager& m, proof* p, expr* before, expr* after) {
    ENSURE(p && m.is_proof(p));
    expr* fact = m.get_fact(p);
    ENSURE(m.is_eq(fact) && to_app(fact)->get_arg(0) == before && to_app(fact)->get_arg(1) == after);
    proof_checker checker(m);
    expr_ref_vector side_conditions(m);
    ENSURE(checker.check(p, side_conditions));
    th_rewriter simplify(m);
    for (expr* condition : side_conditions) {
        expr_ref simplified(m);
        simplify(condition, simplified);
        ENSURE(m.is_true(simplified));
    }
}

static void test_proof_journal() {
    ast_manager m(ast_config{PGM_ENABLED});
    reg_decl_plugins(m);
    expr_ref x(m.mk_const(symbol("x"), m.mk_bool_sort()), m), truth(m.mk_true(), m);
    expr_ref middle(m.mk_and(truth, x), m), negated(m.mk_not(middle), m), source(m.mk_not(negated), m);
    expr_ref shared(m.mk_and(source, source), m), root(m.mk_or(source, shared), m);
    expr_ref final_shared(m.mk_and(x, x), m), result(m.mk_or(x, final_shared), m);
    rewrite_arena a(m);
    rewrite_arena_bridge bridge(a);
    auto n = bridge.import_expr(root);
    auto from = bridge.import_expr(source), to = bridge.import_expr(middle), leaf = bridge.import_expr(x);
    auto base = a.mark();
    unsigned records = a.num_proof_records();
    symbol annotation("basic:not");
    a.replace(from, to, annotation);
    auto first = a.get_proof_record(records);
    ENSURE(first.tag == rewrite_arena::proof_record::kind::replacement && first.node == from && first.target == to);
    ENSURE(first.before == source && first.after == middle && first.rule == annotation);
    a.replace(to, leaf);
    ENSURE(bridge.export_expr(n) == result);
    proof_ref parent_proof = a.extract_proof(n);
    check_arena_proof(m, parent_proof, root, result);
    check_arena_proof(m, arena2::rewrite_arena_proof_extractor(a).extract(from), source, x);
    proof_ref middle_proof = a.extract_proof(to);
    ENSURE(m.get_rewrite_rule(middle_proof).is_null());
    check_arena_proof(m, middle_proof, middle, x);
    auto labels = a.explain(n);
    ENSURE(labels.size() == 1 && labels[0] == annotation);
    ENSURE(a.check_invariant());
    a.rollback(base);
    ENSURE(a.num_proof_records() == records);
    check_arena_proof(m, a.extract_proof(n), root, root);
    a.push();
    a.replace(to, leaf);
    a.replace(from, to);
    check_arena_proof(m, a.extract_proof(from), source, x);
    a.pop();
    a.push();
    auto shared_node = a.arg(n, 1);
    auto modified = a.mk_app(a.get_decl(n), {leaf, shared_node});
    a.replace(n, modified);
    expr_ref partial(m.mk_or(x, shared), m);
    check_arena_proof(m, a.extract_proof(n), root, partial);
    check_arena_proof(m, a.extract_proof(leaf), x, x);
    a.pop();
    check_arena_proof(m, a.extract_proof(n), root, root);
    ENSURE(a.num_proof_records() == records && a.check_invariant());
}

static void test_quantifier_proofs() {
    ast_manager m(ast_config{PGM_ENABLED});
    reg_decl_plugins(m);
    sort_ref s(m.mk_bool_sort(), m);
    sort* binder_sort = s.get();
    symbol name("x");
    expr_ref x(m.mk_var(0, s), m), negated(m.mk_not(x), m), body(m.mk_not(negated), m);
    func_decl_ref pred(m.mk_func_decl(symbol("p"), s, s), m);
    app_ref pattern_term(m.mk_app(pred, x.get()), m), pattern(m.mk_pattern(pattern_term.get()), m);
    expr* patterns[] = {pattern.get()};
    quantifier_ref forall(m.mk_forall(1, &binder_sort, &name, body, 7, symbol("qid"), symbol("skid"), 1, patterns), m);
    quantifier_ref exists(m.mk_exists(1, &binder_sort, &name, body), m);
    quantifier_ref lambda(m.mk_lambda(1, &binder_sort, &name, body), m);
    for (quantifier* source : {forall.get(), exists.get(), lambda.get()}) {
        rewrite_arena a(m);
        rewrite_arena_bridge bridge(a);
        auto n = bridge.import_expr(source);
        auto from = bridge.import_expr(body), to = bridge.import_expr(x);
        auto mark = a.mark();
        a.replace(from, to);
        quantifier_ref expected(m.update_quantifier(source, x), m);
        check_arena_proof(m, a.extract_proof(n), source, expected);
        a.rollback(mark);
        check_arena_proof(m, a.extract_proof(n), source, source);
        ENSURE(a.check_invariant());
    }
}

static void test_deep_proof_context() {
    ast_manager m(ast_config{PGM_ENABLED});
    reg_decl_plugins(m);
    expr_ref x(m.mk_const(symbol("x"), m.mk_bool_sort()), m), negated(m.mk_not(x), m), source(m.mk_not(negated), m);
    func_decl_ref f(m.mk_func_decl(symbol("f"), m.mk_bool_sort(), m.mk_bool_sort()), m);
    expr_ref_vector before(m), after(m);
    before.push_back(source);
    after.push_back(x);
    for (unsigned i = 0; i < 512; ++i) {
        before.push_back(m.mk_app(f, before.back()));
        after.push_back(m.mk_app(f, after.back()));
    }
    rewrite_arena a(m);
    rewrite_arena_bridge bridge(a);
    auto root = bridge.import_expr(before.back());
    a.replace(bridge.import_expr(source), bridge.import_expr(x));
    check_arena_proof(m, a.extract_proof(root), before.back(), after.back());
    ENSURE(a.check_invariant());
    ast_manager disabled;
    rewrite_arena unproved(disabled);
    auto v = unproved.mk_var(0, disabled.mk_bool_sort());
    rejects([&] { unproved.extract_proof(v); });
}

static void test_admission_export() {
    ast_manager m;
    reg_decl_plugins(m);
    rewrite_arena a(m);
    a.enable_admission_log();
    expr_ref p(m.mk_const(symbol("p"), m.mk_bool_sort()), m), np(m.mk_not(p), m), nnp(m.mk_not(np), m);
    auto n = a.import_expr(nnp);
    a.add_root(n);
    auto mark = a.mark();
    a.replace(n, a.import_expr(p));
    std::ostringstream out;
    a.write_admission_log(out);
    ENSURE(out.str().find("\"kind\":\"replace\"") != std::string::npos);
    a.rollback(mark);
    std::ostringstream restored;
    a.write_admission_log(restored);
    ENSURE(restored.str().find("\"kind\":\"replace\"") == std::string::npos);
    ENSURE(restored.str().find("\"outputs\":[3]") != std::string::npos);
}

// Root slots and query counts stay on a recorded node: removing a root after
// record_rewrite(), or adding one to an already recorded node, charges that node,
// not its rewrite target.
static void test_recorded_root_removal() {
    ast_manager m;
    auto* s = m.mk_bool_sort();
    func_decl_ref f(m.mk_func_decl(symbol("f"), s, s), m), g(m.mk_func_decl(symbol("g"), s, s), m);
    func_decl_ref a0(m.mk_const_decl(symbol("a"), s), m);
    rewrite_arena a(m);
    auto x = a.mk_app(a0, {});
    auto r = a.mk_app(f, {x});
    auto c = a.mk_app(g, {x});
    auto slot = a.add_root(r);
    ENSURE(a.record_rewrite(r, {c}));
    ENSURE(a.find(r) == c && a.query_anchor(r) == r && a.check_query_state());
    auto second = a.add_root(r);
    ENSURE(a.query_uses(c) == 0 && a.check_query_state());
    a.remove_root(slot);
    ENSURE(a.check_query_state());
    a.remove_root(second);
    ENSURE(a.query_nodes().empty() && a.check_query_state() && a.check_invariant());
}

// Replacing a child of a recorded node invalidates that node and its parents: they keep
// their own versions, so the recorded node's export must see the new child.
static void test_recorded_child_replacement() {
    ast_manager m;
    reg_decl_plugins(m);
    sort_ref s(m.mk_uninterpreted_sort(symbol("S")), m);
    func_decl_ref f(m.mk_func_decl(symbol("f"), s, s), m), h(m.mk_func_decl(symbol("h"), s, s), m);
    rewrite_arena a(m);
    auto x = a.mk_var(0, s), y = a.mk_var(1, s), z = a.mk_var(2, s);
    auto fx = a.mk_app(f, {x});
    auto top = a.mk_app(h, {fx});
    a.add_root(top);
    ENSURE(a.record_rewrite(fx, {z}));
    a.replace(x, y, symbol("child"));
    ENSURE(a.check_invariant() && a.check_query_state());
    expr_ref fy(m.mk_app(f, a.get_expr(y)), m), hfy(m.mk_app(h, fy.get()), m);
    ENSURE(a.export_term(top) == hfy);
}

// The same operations on arena::rewrite_arena and arena2::rewrite_arena, in one manager,
// produce identical exported terms, argument views, parents, query counts and proofs.
// Constructions are skipped when arena2 already holds the expression, where the two
// engines differ by design (ARENA2_PLAN.md 4.4).
// Returns the number of steps compared.
static unsigned test_differential(proof_gen_mode mode, unsigned seed) {
    ast_manager m(ast_config{mode});
    reg_decl_plugins(m);
    sort_ref s(m.mk_uninterpreted_sort(symbol("S")), m);
    func_decl_ref f(m.mk_func_decl(symbol("f"), s, s), m), g(m.mk_func_decl(symbol("g"), s, s, s), m);
    arena::rewrite_arena a1(m);
    arena::rewrite_arena_bridge b1(a1);
    rewrite_arena a2(m);
    struct pair { arena::rewrite_arena::node_id n1; node_id n2; };
    vector<pair> nodes;
    unsigned_vector scope_sizes;
    unsigned next_var = 0;
    std::mt19937 random(seed);
    auto pick = [&]() -> pair { return nodes[random() % nodes.size()]; };
    auto add = [&](arena::rewrite_arena::node_id n1, node_id n2) {
        nodes.push_back({n1, n2});
    };
    // arena1 neither dirties record_rewrite owners when a child is replaced nor charges
    // their roots consistently; once it violates its own query invariant its exports
    // can be stale, so the comparison ends there (test_recorded_child_replacement).
    bool a1_valid = true;
    auto compare = [&] {
        ENSURE(a2.check_invariant());
        if (!a1.check_query_state()) {
            a1_valid = false;
            return;
        }
        ENSURE(a1.num_root_slots() == a2.num_root_slots() && a1.query_nodes().size() == a2.query_nodes().size());
        for (auto const& p : nodes) {
            ENSURE(b1.export_expr(p.n1) == a2.export_term(p.n2));
            ENSURE(a1.num_args(p.n1) == a2.num_args(p.n2));
            for (unsigned i = 0; i < a1.num_args(p.n1); ++i)
                ENSURE(b1.export_expr(a1.arg(p.n1, i)) == a2.export_term(a2.arg(p.n2, i)));
            ENSURE(a1.parents(p.n1).size() == a2.parents(p.n2).size());
            ENSURE(a1.query_uses(p.n1) == a2.query_uses(p.n2) && a1.is_root(p.n1) == a2.is_root(p.n2));
            ENSURE(a1.is_processed(p.n1) == a2.is_processed(p.n2) && a1.is_replaced(p.n1) == a2.is_replaced(p.n2));
            if (m.proofs_enabled()) {
                proof_ref p1(m), p2(m);
                bool ok1 = true, ok2 = true;
                try { p1 = a1.extract_proof(p.n1); } catch (std::invalid_argument const&) { ok1 = false; }
                try { p2 = a2.extract_proof(p.n2); } catch (std::invalid_argument const&) { ok2 = false; }
                ENSURE(ok1 == ok2);
                if (ok1) {
                    // arena1 versions a row built over replaced arguments from its current
                    // children; arena2 starts from the stored expression.
                    expr* f1 = m.get_fact(p1);
                    expr* f2 = m.get_fact(p2);
                    ENSURE(to_app(f1)->get_arg(1) == to_app(f2)->get_arg(1));
                    ENSURE(to_app(f2)->get_arg(0) == a2.get_expr(p.n2));
                    proof_checker checker(m);
                    expr_ref_vector side(m);
                    ENSURE(checker.check(p2, side));
                }
            }
        }
    };
    for (unsigned i = 0; i < 4; ++i, ++next_var) add(a1.mk_var(next_var, s), a2.mk_var(next_var, s));
    for (unsigned step = 0; step < 160; ++step) {
        switch (random() % 9) {
        case 0:
            add(a1.mk_var(next_var, s), a2.mk_var(next_var, s));
            ++next_var;
            break;
        case 1: case 2: {
            auto const& x = pick();
            auto before = a2.num_nodes();
            auto n2 = a2.mk_app(f, {x.n2});
            if (a2.num_nodes() == before) break;
            add(a1.mk_app(f, {x.n1}), n2);
            break;
        }
        case 3: {
            auto const& x = pick();
            auto const& y = pick();
            auto before = a2.num_nodes();
            auto n2 = a2.mk_app(g, {x.n2, y.n2});
            if (a2.num_nodes() == before) break;
            add(a1.mk_app(g, {x.n1, y.n1}), n2);
            break;
        }
        case 4: {
            auto const& x = pick();
            auto const& y = pick();
            auto fx = a2.find(x.n2), fy = a2.find(y.n2);
            if (fx == fy || a2.reaches(fy, fx)) break;
            a1.replace(x.n1, y.n1, symbol("diff"));
            a2.replace(x.n2, y.n2, symbol("diff"));
            break;
        }
        case 5: {
            auto const& x = pick();
            auto const& y = pick();
            if (a2.is_processed(x.n2) || a2.is_replaced(y.n2) || a2.reaches(y.n2, x.n2)) break;
            ENSURE(a1.record_rewrite(x.n1, {y.n1}) == a2.record_rewrite(x.n2, {y.n2}));
            break;
        }
        case 6: {
            auto const& x = pick();
            // arena1 charges a root to find(), across record_rewrite links, while its
            // query invariant charges the recorded node (see test_recorded_root_removal).
            if (a2.query_anchor(x.n2) != a2.find(x.n2)) break;
            ENSURE(a1.add_root(x.n1) == a2.add_root(x.n2));
            break;
        }
        case 7:
            if (a1.num_root_slots()) {
                unsigned slot = random() % a1.num_root_slots();
                auto origin = a2.root_origin(slot);
                if (origin != node_id{} && a2.query_anchor(origin) != a2.find(origin)) break;
                a1.remove_root(slot);
                a2.remove_root(slot);
            }
            break;
        default:
            if (scope_sizes.size() < 4 && random() % 2) {
                a1.push();
                a2.push();
                scope_sizes.push_back(nodes.size());
            }
            else if (!scope_sizes.empty()) {
                a1.pop();
                a2.pop();
                nodes.shrink(scope_sizes.back());
                scope_sizes.pop_back();
            }
            break;
        }
        compare();
        if (!a1_valid) return step;
    }
    return 160;
}

#define RUN(call) do { std::cout << "rewrite_arena2: " #call << std::endl; call; } while (0)

void tst_rewrite_arena2() {
    RUN(test_tables_and_rollback());
    RUN(test_rewrite_records());
    RUN(test_forwarding());
    RUN(test_cycles_sorts_and_removed_handles());
    RUN(test_checkpoint_suffix());
    RUN(test_hashcons_semantics());
    RUN(test_random_undo());
    RUN(test_query_roots());
    RUN(test_recorded_root_query_state());
    RUN(test_query_cancellation());
    RUN(test_bridge());
    RUN(test_bridge_quantifiers());
    RUN(test_proof_journal());
    RUN(test_quantifier_proofs());
    RUN(test_deep_proof_context());
    RUN(test_admission_export());
    RUN(test_recorded_root_removal());
    RUN(test_recorded_child_replacement());
    unsigned compared = 0, complete = 0, runs = 0;
    for (unsigned seed = 1; seed <= 24; ++seed) {
        for (auto mode : {PGM_DISABLED, PGM_ENABLED}) {
            unsigned steps = test_differential(mode, seed);
            compared += steps;
            complete += steps == 160;
            ++runs;
        }
    }
    std::cout << "rewrite_arena2: test_differential: " << compared << " steps compared, " << complete << "/" << runs
              << " runs complete" << std::endl;
}
