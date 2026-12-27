/*++
Copyright (c) 2026 Microsoft Corporation

--*/
#include "ast/arena/rewrite_arena.h"
#include "ast/arena/rewrite_arena_bridge.h"
#include "ast/reg_decl_plugins.h"
#include "ast/arena/rewrite_arena_proof.h"
#include "ast/arena/rewrite_builder.h"
#include "ast/arena/rewrite_session.h"
#include "ast/proofs/proof_checker.h"
#include "ast/rewriter/th_rewriter.h"
#include "util/map.h"
#include "util/rlimit.h"
#include "util/util.h"
#include <algorithm>
#include <chrono>
#include <random>
#include <stdexcept>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <sstream>

using arena::rewrite_arena;
using arena::rewrite_arena_bridge;
using node_id = rewrite_arena::node_id;

template<typename F> static void rejects(F&& f) {
    bool rejected = false;
    try { f(); }
    catch (std::invalid_argument const&) { rejected = true; }
    ENSURE(rejected);
}

static void test_nary_division_construction() {
    ast_manager m;
    reg_decl_plugins(m);
    {
        for (bool real : {false, true}) {
            rewrite_arena a(m);
            rewrite_arena_bridge bridge(a);
            params_ref params;
            arena::rewrite_builder b(a, params);
            sort* s = real ? b.arith.mk_real() : b.arith.mk_int();
            auto kind = real ? OP_DIV : OP_IDIV;
            auto x = a.mk_var(0, s);
            auto two = b.number(rational(2), s);
            auto three = b.number(rational(3), s);
            node_id args[] = {x, two, three};
            node_id lowered;
            try { lowered = b.mk_arith(kind, {3, args}); }
            catch (std::invalid_argument const&) {}
            ENSURE(lowered != node_id{});
            ENSURE(b.is_arith(lowered, kind) && a.num_args(lowered) == 2);
            auto prefix = a.arg(lowered, 0);
            ENSURE(b.is_arith(prefix, kind) && a.num_args(prefix) == 2);
            ENSURE(a.arg(prefix, 0) == x && a.arg(prefix, 1) == two && a.arg(lowered, 1) == three);
            expr_ref_vector originals(m);
            for (auto arg : args) originals.push_back(bridge.export_expr(arg));
            expr_ref expected(m.mk_app(a.get_decl(lowered), originals.size(), originals.data()), m);
            ENSURE(bridge.export_expr(lowered) == expected);
            auto again = b.mk_arith(kind, {3, args});
            ENSURE(again == lowered);

            auto zero = b.number(rational(0), s);
            auto zeros = b.mk_arith(kind, {x, zero, zero});
            auto zero_prefix = a.arg(zeros, 0);
            ENSURE(a.arg(zero_prefix, 0) == x && a.arg(zero_prefix, 1) == zero);
            ENSURE(a.arg(zeros, 1) == zero);
            auto holder = b.mk_arith(OP_ADD, {x, two, three, zero});
            auto four = b.mk_arith(kind, b.args_view(holder));
            ENSURE(a.arg(four, 1) == zero);
            ENSURE(bridge.export_expr(a.arg(four, 0)) == expected);

            auto bad = b.boolean(true);
            auto nodes = a.num_nodes(), undo = a.num_undo_records();
            bool rejected = false;
            try { b.mk_arith(kind, {x, two, bad}); }
            catch (std::invalid_argument const&) { rejected = true; }
            catch (z3_exception const&) { rejected = true; }
            ENSURE(rejected && a.num_nodes() == nodes && a.num_undo_records() == undo);
            rejected = false;
            {
                scoped_rlimit limit(m.limit(), 2);
                try { b.mk_arith(kind, {3, args}); }
                catch (rewriter_exception const&) { rejected = true; }
            }
            ENSURE(rejected && a.num_nodes() == nodes && a.num_undo_records() == undo);
            ENSURE(a.check_invariant());
        }
    }
}

static void test_arena_table() {
    struct ext { unsigned marker = 0; };
    using table = arena::arena_table<ext>;
    using kind = arena::node_kind;
    table dag;
    auto child = dag.append(kind::nullary, 0, nullptr);
    node_id repeated[] = {child, child, child, child, child};
    auto older = dag.append(kind::variadic, 4, repeated);
    auto parent = dag.append(kind::variadic, 2, repeated);
    // Every argument occurrence is a use; the newest is first.
    table::use_id second{parent.index, 1};
    ENSURE(dag.first_use(child.index) == second && dag.parents(child).size() == 6);
    ENSURE(dag.parents(child)[0] == parent && dag.parents(child)[5] == older);

    dag.extension(parent.index).marker = 1;
    dag.shrink(kind::variadic, 1);
    table::use_id last_of_older{older.index, 3};
    ENSURE(dag.parents(child).size() == 4 && dag.first_use(child.index) == last_of_older);
    auto reused = dag.append(kind::variadic, 5, repeated);
    ENSURE(reused == parent && dag.arity(reused.index) == 5 && dag.parents(child).size() == 9);
    ENSURE(dag.extension(reused.index).marker == 0);
    dag.shrink(kind::variadic, 0);
    dag.shrink(kind::nullary, 0);
    ENSURE(dag.num_nodes() == 0);
}

static void test_arena_table_metadata() {
    using kind = arena::node_kind;
    struct ext {};
    arena::arena_table<ext> dag;
    auto c = dag.append(kind::nullary, 0, nullptr);
    auto v = dag.append(kind::var, 0, nullptr);
    auto g = dag.append(kind::unary, 1, &c);
    auto q = dag.append(kind::quantifier, 1, &g);
    node_id ground[] = {c, c};
    dag.append(kind::binary, 2, ground);
    node_id mixed[] = {c, q};
    auto a = dag.append(kind::binary, 2, mixed);
    ENSURE(dag.is_ground(c.index) && !dag.has_binders(c.index) && dag.depth(c.index) == 0);
    ENSURE(!dag.is_ground(v.index) && !dag.has_binders(v.index) && dag.depth(v.index) == 0);
    ENSURE(dag.is_ground(g.index) && !dag.has_binders(g.index) && dag.depth(g.index) == 1);
    ENSURE(!dag.is_ground(q.index) && dag.has_binders(q.index) && dag.depth(q.index) == 2);
    ENSURE(!dag.is_ground(a.index) && dag.has_binders(a.index) && dag.depth(a.index) == 3);
    dag.shrink(kind::binary, 1);
    auto reused = dag.append(kind::binary, 2, ground);
    ENSURE(reused == a && dag.is_ground(reused.index) && !dag.has_binders(reused.index) &&
           dag.depth(reused.index) == 1);
}

static void test_arena_table_construction() {
    ast_manager m;
    struct ext {};
    arena::arena_table<ext> dag;
    sort_ref s(m.mk_uninterpreted_sort(symbol("S")), m);
    func_decl_ref c(m.mk_const_decl(symbol("c"), s), m);
    func_decl_ref f(m.mk_func_decl(symbol("f"), s, s, s), m);
    auto x = dag.mk_app(c, 0, nullptr);
    auto v = dag.mk_var(0, s);
    node_id xv[] = {x, v};
    auto fx = dag.mk_app(f, 2, xv);
    ENSURE(dag.get_kind(fx) == AST_APP && dag.get_decl(fx) == f && dag.get_sort(fx) == s);
    ENSURE(dag.num_args(fx) == 2 && dag.arg(fx, 0) == x && dag.arg(fx, 1) == v);
    ENSURE(dag.get_var_index(v) == 0 && dag.parents(x).size() == 1 && dag.parents(x)[0] == fx);
    unsigned visits = 0;
    ENSURE(dag.find_app(f, 2, xv, [&] { ++visits; }) == fx && visits > 0);
    ENSURE(dag.find_var(0, s) == v && dag.find_var(1, s) == node_id{});
    rejects([&] { dag.mk_app(f, 1, xv); });
    rejects([&] { node_id bad[] = {x, dag.mk_app(m.mk_true()->get_decl(), 0, nullptr)}; dag.mk_app(f, 2, bad); });
    ENSURE(dag.check_structure());
    // Shrinking removes the indexed signature; the reused row is indexed afresh.
    dag.shrink(arena::node_kind::binary, 0);
    ENSURE(dag.check_structure() && dag.find_app(f, 2, xv) == node_id{} && dag.parents(x).empty());
    node_id vx[] = {v, x};
    auto fy = dag.mk_app(f, 2, vx);
    ENSURE(fy == fx && dag.find_app(f, 2, vx) == fy && dag.find_app(f, 2, xv) == node_id{});
    ENSURE(dag.check_structure());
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
        vector<node_id> args(arity, x);
        auto p = a.mk_app(decls.back(), args);
        parents.push_back(p);
        ENSURE(p.kind() == static_cast<rewrite_arena::node_kind>(
            static_cast<unsigned>(rewrite_arena::node_kind::nullary) + std::min(arity, 4u)));
        ENSURE(a.num_args(p) == arity);
        for (unsigned i = 0; i < arity; ++i)
            ENSURE(a.arg(p, i) == x);
    }
    ENSURE(a.parents(x).size() == 36);
    a.push();
    a.replace(x, y);
    ENSURE(a.find(x) == y);
    ENSURE(a.parents(y).size() == 36);
    // Fanout predicates agree with parents() and follow replacement.
    ENSURE(a.has_ge_parents(y, 36) && !a.has_ge_parents(y, 37) && a.has_ge2_parent(x) && !a.has_eq1_parent(y));
    for (node_id p : parents)
        for (unsigned i = 0; i < a.num_args(p); ++i)
            ENSURE(a.arg(p, i) == y);
    ENSURE(a.check_invariant());
    a.pop();
    ENSURE(a.find(x) == x);
    ENSURE(a.parents(x).size() == 36);
    ENSURE(a.parents(y).empty());
    ENSURE(a.has_ge_parents(y, 0) && !a.has_ge_parents(y, 1) && !a.has_eq1_parent(y) && !a.has_ge2_parent(y));
    ENSURE(a.check_invariant());
    a.pop();
    ENSURE(a.num_nodes() == 0);
    ENSURE(a.num_undo_records() == 0);
    ENSURE(!a.contains(x));
    ENSURE(a.check_invariant());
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
    // Processing a node as itself only marks it.
    ENSURE(a.record_rewrite(y, {y, 3}));
    ENSURE(a.is_processed(y) && a.find_rewrite(y, r) && r.result == y && r.proof == 3 && a.find(y) == y);
    // A different result becomes the node's root; parents keep their original edge.
    auto inner = a.mark();
    ENSURE(a.record_rewrite(x, {y, 7}));
    ENSURE(a.find_rewrite(x, r) && r.result == y && r.proof == 7);
    ENSURE(a.find(x) == y && a.arg(fx, 0) == x && a.parents(y).empty());
    // A processed node keeps its first result.
    ENSURE(!a.record_rewrite(x, {x}) && a.find(x) == y);
    a.rollback(inner);
    ENSURE(!a.is_processed(x) && a.find(x) == x && a.arg(fx, 0) == x && a.parents(x).size() == 1);
    a.rollback(outer);
    ENSURE(!a.is_processed(x) && !a.is_processed(y));
    ENSURE(a.check_invariant());
}

static void test_table_growth() {
    ast_manager m;
    sort_ref s(m.mk_uninterpreted_sort(symbol("S")), m);
    rewrite_arena a(m);
    auto x = a.mk_var(0, s);
    auto y = a.mk_var(1, s);
    func_decl_ref_vector decls(m);
    vector<node_id> first;
    for (unsigned arity = 0; arity <= 5; ++arity) {
        ptr_vector<sort> domain(arity, s);
        decls.push_back(m.mk_func_decl(symbol(arity), arity, domain.data(), s));
        first.push_back(a.mk_app(decls.back(), vector<node_id>(arity, x)));
    }
    a.push();
    for (unsigned i = 0; i < 260; ++i)
        for (unsigned arity = 0; arity <= 5; ++arity)
            a.mk_app(decls.get(arity), vector<node_id>(arity, x));
    a.push();
    a.replace(x, y);
    for (node_id p : first)
        for (unsigned i = 0; i < a.num_args(p); ++i)
            ENSURE(a.arg(p, i) == y);
    ENSURE(a.check_invariant());
    a.pop();
    a.pop();
    ENSURE(a.parents(x).size() == 15);
    ENSURE(a.parents(y).empty());
    ENSURE(a.check_invariant());
}

static void test_forwarding() {
    ast_manager m;
    sort_ref s(m.mk_uninterpreted_sort(symbol("S")), m);
    func_decl_ref f(m.mk_func_decl(symbol("f"), s, s), m);
    rewrite_arena a(m);
    auto x = a.mk_var(0, s);
    auto y = a.mk_var(1, s);
    auto z = a.mk_var(2, s);
    auto p = a.mk_app(f, {x});
    auto q = a.mk_app(f, {p});
    a.push();
    a.replace(x, y);
    ENSURE(a.arg(p, 0) == y);
    ENSURE(a.arg(q, 0) == p);
    size_t records = a.num_undo_records();
    ENSURE(a.find(x) == y);
    ENSURE(a.num_undo_records() == records);
    a.push();
    a.replace(y, z);
    ENSURE(a.find(x) == z);
    ENSURE(a.arg(p, 0) == z);
    a.pop(2);
    ENSURE(a.find(x) == x && a.find(y) == y);
    ENSURE(a.arg(p, 0) == x);
    ENSURE(a.arg(q, 0) == p);
    ENSURE(a.check_invariant());

    a.push();
    auto replacement = a.mk_app(f, {z});
    a.replace(p, replacement);
    ENSURE(a.arg(q, 0) == replacement);
    a.push();
    a.replace(z, y);
    ENSURE(a.arg(replacement, 0) == y);
    ENSURE(a.arg(q, 0) == replacement);
    a.pop();
    ENSURE(a.arg(replacement, 0) == z);
    ENSURE(a.arg(q, 0) == replacement);
    a.pop();
    ENSURE(a.arg(q, 0) == p);
    ENSURE(a.find(p) == p);
    ENSURE(!a.contains(replacement));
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
    size_t records = a.num_undo_records();
    size_t nodes = a.num_nodes();
    a.push();
    rejects([&] { a.replace(x, b); });
    rejects([&] { a.mk_app(f, {b}); });
    ENSURE(a.num_undo_records() == records);
    ENSURE(a.num_nodes() == nodes);
    ENSURE(a.num_scopes() == 1);
    a.pop();
    ENSURE(a.check_invariant());

    a.push();
    auto stale = a.mk_var(10, s);
    a.pop();
    ENSURE(!a.contains(stale));
    rejects([&] { a.find(stale); });
    auto fresh = a.mk_var(11, s);
    ENSURE(stale == fresh);
    ENSURE(a.get_var_index(fresh) == 11);
    a.push();
    a.replace(q, x);
    ENSURE(a.find(q) == x);
    ENSURE(a.parents(p).empty());
    ENSURE(a.check_invariant());
    a.pop();
    ENSURE(a.parents(p).size() == 1);
    ENSURE(a.has_eq1_parent(p) && !a.has_ge2_parent(p));
    ENSURE(a.check_invariant());
}

static void test_push_pop() {
    ast_manager m;
    sort_ref s(m.mk_uninterpreted_sort(symbol("S")), m);
    func_decl_ref f(m.mk_func_decl(symbol("f"), s, s), m);
    rewrite_arena a(m);
    auto x = a.mk_var(0, s);
    auto y = a.mk_var(1, s);
    auto z = a.mk_var(2, s);
    auto p = a.mk_app(f, {x});
    auto q = a.mk_app(f, {p});
    size_t records = a.num_undo_records();
    a.push();
    a.replace(x, y);
    auto temporary = a.mk_app(f, {q});
    a.push();
    a.replace(y, z);
    ENSURE(a.num_scopes() == 2);
    a.pop();
    ENSURE(a.arg(p, 0) == y);
    ENSURE(a.contains(temporary));
    ENSURE(a.find(x) == y);
    ENSURE(a.check_invariant());
    a.pop();
    ENSURE(a.arg(p, 0) == x);
    ENSURE(a.find(x) == x);
    ENSURE(!a.contains(temporary));
    ENSURE(a.num_undo_records() == records);
    ENSURE(a.check_invariant());
    rejects([&] { a.pop(); });
    a.push();
    a.push();
    a.pop(2);
    a.pop(0);
    ENSURE(a.num_scopes() == 0);
    ENSURE(a.num_undo_records() == records);
}

static void test_checkpoint_suffix() {
    ast_manager m;
    sort_ref s(m.mk_uninterpreted_sort(symbol("S")), m);
    func_decl_ref f(m.mk_func_decl(symbol("f"), s, s), m);
    rewrite_arena a(m), other(m);
    auto x = a.mk_var(0, s);
    auto y = a.mk_var(1, s);
    auto z = a.mk_var(2, s);
    auto p = a.mk_app(f, {x});
    auto q = a.mk_app(f, {p});
    size_t records = a.num_undo_records();
    auto base = a.mark();
    ENSURE(a.num_undo_records() == records);
    a.replace(x, y);
    auto first = a.mark();
    a.push();
    rejects([&] { a.rollback(first); });
    ENSURE(a.num_scopes() == 1);
    auto temporary = a.mk_app(f, {q});
    a.push();
    auto local = a.mark();
    a.replace(y, z);
    a.rollback(local);
    ENSURE(a.num_scopes() == 2);
    ENSURE(a.contains(temporary));
    ENSURE(a.find(x) == y);
    ENSURE(a.arg(p, 0) == y);
    ENSURE(a.check_invariant());
    a.replace(y, z);
    a.pop();
    ENSURE(a.arg(p, 0) == y);
    ENSURE(a.contains(temporary));
    a.pop();
    ENSURE(a.arg(p, 0) == y);
    ENSURE(!a.contains(temporary));
    a.rollback(base);
    ENSURE(a.find(x) == x);
    ENSURE(a.arg(p, 0) == x);
    ENSURE(a.check_invariant());

    a.replace(x, z);
    rejects([&] { a.rollback(first); });
    rejects([&] { a.rollback(other.mark()); });
    ENSURE(a.arg(p, 0) == z);
    a.rollback(base);
    ENSURE(a.find(x) == x);
    ENSURE(a.arg(p, 0) == x);
    a.push();
    auto sibling = a.mark();
    a.pop();
    rejects([&] { a.rollback(sibling); });
    a.push();
    rejects([&] { a.rollback(sibling); });
    rejects([&] { a.rollback(base); });
    ENSURE(a.num_scopes() == 1);
    a.pop();
    ENSURE(a.num_undo_records() == records);
    ENSURE(a.check_invariant());
}

static void test_index_reuse() {
    ast_manager m;
    sort_ref s(m.mk_bool_sort(), m);
    rewrite_arena a(m);
    ENSURE(!a.contains({}));
    rejects([&] { a.find({}); });
    auto survivor = a.mk_var(0, s);
    a.push();
    auto old = a.mk_var(1, s);
    a.pop();
    for (unsigned i = 1; i <= 3; ++i) {
        a.push();
        auto temporary = a.mk_var(i, s);
        ENSURE(temporary == old);
        ENSURE(a.get_var_index(temporary) == i);
        ENSURE(a.contains(survivor));
        ENSURE(a.check_invariant());
        a.pop();
        ENSURE(!a.contains(temporary));
    }
    auto fresh = a.mk_var(4, s);
    ENSURE(fresh == old);
    ENSURE(a.get_var_index(fresh) == 4);
    ENSURE(a.contains(survivor));
    ENSURE(a.check_invariant());
}

static void test_quantifier_metadata() {
    ast_manager m;
    sort_ref s(m.mk_bool_sort(), m);
    symbol name("x");
    expr_ref body(m.mk_var(0, s), m);
    func_decl_ref pred(m.mk_func_decl(symbol("p"), s, s), m);
    app_ref pattern_term(m.mk_app(pred, body.get()), m);
    app_ref pattern(m.mk_pattern(pattern_term.get()), m);
    expr* patterns[] = {pattern.get()};
    sort* binder_sort = s.get();
    quantifier_ref q(m.mk_forall(1, &binder_sort, &name, body, 7, symbol("qid"), symbol::null, 1, patterns), m);
    rewrite_arena a(m);
    auto v = a.mk_var(0, s);
    auto n = a.mk_quantifier(q, v);
    ENSURE(v.kind() == rewrite_arena::node_kind::var);
    ENSURE(n.kind() == rewrite_arena::node_kind::quantifier);
    ENSURE(a.get_kind(n) == AST_QUANTIFIER);
    ENSURE(a.num_args(n) == 2 && a.num_patterns(n) == 1);
    ENSURE(a.get_quantifier_template(n) == q);
    ENSURE(a.get_quantifier_template(n)->get_weight() == 7);
    ENSURE(a.get_quantifier_template(n)->get_num_patterns() == 1);
    ENSURE(a.arg(n, 0) == v);
    a.push();
    for (unsigned i = 0; i < 260; ++i) {
        a.mk_var(i + 1, s);
        a.mk_quantifier(q, v);
    }
    ENSURE(a.parents(v).size() == 261);
    ENSURE(a.get_quantifier_template(n) == q);
    ENSURE(a.check_invariant());
    a.pop();
    ENSURE(a.parents(v).size() == 1);
    ENSURE(a.get_var_index(v) == 0);
    auto alternate = a.mk_var(1, s);
    a.push();
    a.replace(v, alternate);
    ENSURE(a.arg(n, 0) == alternate);
    ENSURE(a.num_args(n) == 2 && a.num_patterns(n) == 1);
    ENSURE(a.get_quantifier_template(n)->get_pattern(0) == pattern.get());
    a.pop();
    ENSURE(a.arg(n, 0) == v);
    ENSURE(a.check_invariant());
}

static void test_random_undo() {
    ast_manager m;
    sort_ref s(m.mk_uninterpreted_sort(symbol("S")), m);
    func_decl_ref f(m.mk_func_decl(symbol("f"), s, s), m);
    rewrite_arena a(m);
    vector<node_id> leaves, parents;
    for (unsigned i = 0; i < 12; ++i)
        leaves.push_back(a.mk_var(i, s));
    for (node_id leaf : leaves)
        parents.push_back(a.mk_app(f, {leaf}));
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
        unsigned p = random() % parents.size();
        unsigned x = random() % leaves.size();
        unsigned y = random() % leaves.size();
        a.push();
        switch (i % 4) {
        case 0: {
            auto replacement = a.mk_app(f, {leaves[x]});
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
    for (unsigned i = 0; i < leaves.size(); ++i) {
        ENSURE(a.find(leaves[i]) == leaves[i]);
        ENSURE(a.arg(parents[i], 0) == leaves[i]);
        ENSURE(a.parents(leaves[i]).size() == 1);
    }
}

static void test_bridge_roundtrip() {
    ast_manager m;
    sort_ref s(m.mk_uninterpreted_sort(symbol("S")), m);
    expr_ref x(m.mk_var(0, s), m);
    func_decl_ref f(m.mk_func_decl(symbol("f"), s, s), m);
    expr_ref shared(m.mk_app(f, x.get()), m);
    rewrite_arena a(m);
    rewrite_arena_bridge bridge(a);
    auto leaf = bridge.import_expr(x);
    for (unsigned arity = 0; arity <= 8; ++arity) {
        ptr_vector<sort> domain(arity, s);
        func_decl_ref decl(m.mk_func_decl(symbol(arity), arity, domain.data(), s), m);
        ptr_vector<expr> args(arity, shared);
        expr_ref root(m.mk_app(decl, arity, args.data()), m);
        auto n = bridge.import_expr(root);
        size_t nodes = a.num_nodes();
        ENSURE(bridge.import_expr(root) == n);
        ENSURE(a.num_nodes() == nodes);
        ENSURE(bridge.export_expr(n) == root);
        for (unsigned i = 1; i < arity; ++i)
            ENSURE(a.arg(n, i) == a.arg(n, 0));
        if (arity)
            ENSURE(a.arg(a.arg(n, 0), 0) == leaf);
    }
    rejects([&] { bridge.import_expr(nullptr); });
    rejects([&] { bridge.export_expr({}); });
    ENSURE(a.check_invariant());

    // A deep DAG must not consume the C++ call stack during conversion.
    expr_ref_vector chain(m);
    chain.push_back(x);
    for (unsigned i = 0; i < 4000; ++i)
        chain.push_back(m.mk_app(f, chain.back()));
    auto deep = bridge.import_expr(chain.back());
    ENSURE(bridge.export_expr(deep) == chain.back());
}

static void test_bridge_rollback() {
    ast_manager m;
    sort_ref s(m.mk_uninterpreted_sort(symbol("S")), m);
    func_decl_ref f(m.mk_func_decl(symbol("f"), s, s), m);
    expr_ref x(m.mk_var(0, s), m);
    expr_ref y(m.mk_var(1, s), m);
    expr_ref root(m.mk_app(f, x.get()), m);
    expr_ref changed(m.mk_app(f, y.get()), m);
    rewrite_arena a(m);
    rewrite_arena::statistics statistics;
    a.set_statistics(&statistics);
    rewrite_arena_bridge bridge(a);
    auto n = bridge.import_expr(root);
    ENSURE(bridge.original(n) == root);
    ENSURE(bridge.export_expr(n) == root);
    auto visits = statistics.export_visits;
    ENSURE(bridge.export_expr(n) == root);
    ENSURE(statistics.export_visits == visits + 1);
    auto leaf = a.arg(n, 0);
    auto mark = a.mark();
    unsigned imported = bridge.num_imported();
    auto replacement = bridge.import_expr(y);
    ENSURE(bridge.original(replacement) == y);
    a.replace(leaf, replacement);
    ENSURE(bridge.import_expr(x) == replacement);
    ENSURE(bridge.export_expr(n) == changed);
    ENSURE(bridge.export_expr(leaf) == y);
    ENSURE(bridge.num_imported() == imported + 1);
    a.rollback(mark);
    ENSURE(bridge.num_imported() == imported);
    ENSURE(!bridge.original(replacement));
    visits = statistics.export_visits;
    ENSURE(bridge.export_expr(n) == root);
    ENSURE(statistics.export_visits == visits + 1);
    ENSURE(bridge.import_expr(x) == leaf);
    rejects([&] { bridge.export_expr(replacement); });

    a.push();
    auto sibling = bridge.import_expr(y);
    a.push();
    bridge.import_expr(changed);
    a.pop();
    ENSURE(bridge.num_imported() == imported + 1);
    ENSURE(bridge.import_expr(y) == sibling);
    a.pop();
    ENSURE(bridge.num_imported() == imported);
    auto fresh = bridge.import_expr(y);
    ENSURE(fresh == sibling);
    ENSURE(bridge.export_expr(fresh) == y);

    // Reused indices must not retain import memos for abandoned expressions.
    a.rollback(mark);
    expr_ref z(m.mk_var(2, s), m);
    for (expr* e : {y.get(), z.get(), y.get()}) {
        a.push();
        auto reused = bridge.import_expr(e);
        ENSURE(reused == sibling);
        ENSURE(bridge.export_expr(reused) == e);
        a.pop();
        ENSURE(bridge.num_imported() == imported);
    }
    ENSURE(bridge.export_expr(bridge.import_expr(y)) == y);
    {
        rewrite_arena_bridge second(a);
        a.push();
        second.import_expr(changed);
        a.pop();
        ENSURE(second.num_imported() == 0);
    }
    a.rollback(mark);
    ENSURE(bridge.num_imported() == imported);
    ENSURE(a.check_invariant());
}

static void test_bridge_quantifiers() {
    ast_manager m;
    reg_decl_plugins(m);
    sort_ref s(m.mk_bool_sort(), m);
    symbol name("x");
    sort* binder_sort = s.get();
    expr_ref body(m.mk_var(0, s), m);
    expr_ref alternate(m.mk_var(1, s), m);
    func_decl_ref pred(m.mk_func_decl(symbol("p"), s, s), m);
    app_ref pattern_term(m.mk_app(pred, body.get()), m);
    app_ref pattern(m.mk_pattern(pattern_term.get()), m);
    expr* patterns[] = {pattern.get()};
    quantifier_ref q(m.mk_forall(1, &binder_sort, &name, body, 7, symbol("qid"), symbol("skid"), 1, patterns), m);
    quantifier_ref no_pattern(m.mk_exists(1, &binder_sort, &name, body, 9, symbol("exists"), symbol::null, 0, nullptr, 1, &patterns[0]), m);
    quantifier_ref lambda(m.mk_lambda(1, &binder_sort, &name, body), m);
    rewrite_arena a(m);
    rewrite_arena_bridge bridge(a);
    for (quantifier* source : {q.get(), no_pattern.get(), lambda.get()}) {
        auto n = bridge.import_expr(source);
        ENSURE(bridge.export_expr(n) == source);
        ENSURE(a.num_args(n) == source->get_num_children());
        auto mark = a.mark();
        auto replacement = bridge.import_expr(alternate);
        auto modified = a.mk_quantifier(source, replacement);
        a.replace(n, modified);
        quantifier_ref expected(m.update_quantifier(source, alternate), m);
        expr_ref exported = bridge.export_expr(n);
        ENSURE(exported == expected);
        auto* result = to_quantifier(exported);
        ENSURE(result->get_kind() == source->get_kind());
        ENSURE(result->get_weight() == source->get_weight());
        ENSURE(result->get_qid() == source->get_qid());
        ENSURE(result->get_skid() == source->get_skid());
        ENSURE(result->get_num_patterns() == source->get_num_patterns());
        ENSURE(result->get_num_no_patterns() == source->get_num_no_patterns());
        a.rollback(mark);
        ENSURE(bridge.export_expr(n) == source);
        ENSURE(a.check_invariant());
    }
    ENSURE(a.check_invariant());
}

static void check_arena_proof(ast_manager& m, proof* p, expr* before, expr* after) {
    ENSURE(p && m.is_proof(p));
    expr* fact = m.get_fact(p);
    ENSURE(m.is_eq(fact));
    ENSURE(to_app(fact)->get_arg(0) == before);
    ENSURE(to_app(fact)->get_arg(1) == after);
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
    expr_ref x(m.mk_const(symbol("x"), m.mk_bool_sort()), m);
    expr_ref truth(m.mk_true(), m);
    expr_ref middle(m.mk_and(truth, x), m);
    expr_ref negated(m.mk_not(middle), m);
    expr_ref source(m.mk_not(negated), m);
    expr_ref shared(m.mk_and(source, source), m);
    expr_ref root(m.mk_or(source, shared), m);
    expr_ref final_shared(m.mk_and(x, x), m);
    expr_ref result(m.mk_or(x, final_shared), m);
    rewrite_arena a(m);
    rewrite_arena_bridge bridge(a);
    auto n = bridge.import_expr(root);
    auto from = bridge.import_expr(source);
    auto to = bridge.import_expr(middle);
    auto leaf = bridge.import_expr(x);
    auto base = a.mark();
    unsigned records = a.num_proof_records();
    symbol annotation("basic:not");
    a.replace(from, to, annotation);
    auto first = a.get_proof_record(records);
    ENSURE(first.tag == rewrite_arena::proof_record::kind::replacement);
    ENSURE(first.node == from && first.target == to);
    ENSURE(first.before == source && first.after == middle);
    ENSURE(first.rule == annotation);
    a.replace(to, leaf);
    ENSURE(a.get_proof_record(records).after == middle);
    ENSURE(a.get_proof_record(records).rule == annotation);
    ENSURE(bridge.export_expr(n) == result);
    proof_ref parent_proof = a.extract_proof(n);
    proof_ref source_proof = arena::rewrite_arena_proof_extractor(a).extract(from);
    proof_ref middle_proof = a.extract_proof(to);
    ENSURE(m.get_rewrite_rule(middle_proof).is_null());
    check_arena_proof(m, parent_proof, root, result);
    check_arena_proof(m, source_proof, source, x);
    check_arena_proof(m, middle_proof, middle, x);
    ENSURE(a.check_invariant());
    a.rollback(base);
    ENSURE(a.num_proof_records() == records);
    check_arena_proof(m, parent_proof, root, result);
    proof_ref restored = a.extract_proof(n);
    check_arena_proof(m, restored, root, root);

    // A source can already have child rewrites when its own replacement is logged.
    a.push();
    a.replace(to, leaf);
    a.replace(from, to);
    source_proof = a.extract_proof(from);
    check_arena_proof(m, source_proof, source, x);
    a.pop();
    ENSURE(a.num_proof_records() == records);

    a.push();
    auto shared_node = a.arg(n, 1);
    auto modified = a.mk_app(a.get_decl(n), {leaf, shared_node});
    a.replace(n, modified);
    expr_ref partial(m.mk_or(x, shared), m);
    proof_ref partial_proof = a.extract_proof(n);
    check_arena_proof(m, partial_proof, root, partial);
    ENSURE(a.find(from) == from);
    ENSURE(a.arg(shared_node, 0) == from);
    proof_ref unaffected = a.extract_proof(leaf);
    check_arena_proof(m, unaffected, x, x);
    a.pop();
    restored = a.extract_proof(n);
    check_arena_proof(m, restored, root, root);
    ENSURE(a.num_proof_records() == records);
    a.push();
    auto temporary = a.mk_var(10, m.mk_bool_sort());
    a.pop();
    rejects([&] { a.extract_proof(temporary); });
    ENSURE(a.num_proof_records() == records);
    ENSURE(a.check_invariant());
}

static void test_quantifier_proofs() {
    ast_manager m(ast_config{PGM_ENABLED});
    reg_decl_plugins(m);
    sort_ref s(m.mk_bool_sort(), m);
    sort* binder_sort = s.get();
    symbol name("x");
    expr_ref x(m.mk_var(0, s), m);
    expr_ref negated(m.mk_not(x), m);
    expr_ref body(m.mk_not(negated), m);
    func_decl_ref pred(m.mk_func_decl(symbol("p"), s, s), m);
    app_ref pattern_term(m.mk_app(pred, x.get()), m);
    app_ref pattern(m.mk_pattern(pattern_term.get()), m);
    expr* patterns[] = {pattern.get()};
    quantifier_ref forall(m.mk_forall(1, &binder_sort, &name, body, 7, symbol("qid"), symbol("skid"), 1, patterns), m);
    quantifier_ref exists(m.mk_exists(1, &binder_sort, &name, body), m);
    quantifier_ref lambda(m.mk_lambda(1, &binder_sort, &name, body), m);
    for (quantifier* source : {forall.get(), exists.get(), lambda.get()}) {
        rewrite_arena a(m);
        rewrite_arena_bridge bridge(a);
        auto n = bridge.import_expr(source);
        auto from = bridge.import_expr(body);
        auto to = bridge.import_expr(x);
        auto mark = a.mark();
        unsigned records = a.num_proof_records();
        a.replace(from, to);
        quantifier_ref expected(m.update_quantifier(source, x), m);
        proof_ref proof = a.extract_proof(n);
        check_arena_proof(m, proof, source, expected);
        a.rollback(mark);
        ENSURE(a.num_proof_records() == records);
        proof = a.extract_proof(n);
        check_arena_proof(m, proof, source, source);
        ENSURE(a.check_invariant());
    }
}

static void test_annotation_proofs() {
    ast_manager m(ast_config{PGM_ENABLED});
    reg_decl_plugins(m);
    auto* sort = m.mk_bool_sort();
    symbol name("x");
    expr_ref x(m.mk_var(0, sort), m), negated(m.mk_not(x), m);
    expr_ref twice(m.mk_not(negated), m);
    func_decl_ref predicate(m.mk_func_decl(symbol("annotation_p"), sort, sort), m);
    app_ref term(m.mk_app(predicate, twice.get()), m), pattern(m.mk_pattern(term.get()), m);
    app_ref expected_term(m.mk_app(predicate, x.get()), m), expected_pattern(m.mk_pattern(expected_term.get()), m);
    expr* patterns[] = {pattern};
    expr* expected_patterns[] = {expected_pattern};
    for (bool body_changes : {false, true}) {
        quantifier_ref source(m.mk_forall(1, &sort, &name, body_changes ? twice.get() : x.get(),
                                         1, symbol::null, symbol::null, 1, patterns), m);
        quantifier_ref expected(m.mk_forall(1, &sort, &name, x, 1, symbol::null,
                                           symbol::null, 1, expected_patterns), m);
        rewrite_arena a(m);
        rewrite_arena_bridge bridge(a);
        auto root = bridge.import_expr(source);
        auto from = bridge.import_expr(twice), to = bridge.import_expr(x);
        auto mark = a.mark();
        symbol rule("basic:not");
        a.replace(from, to, rule);
        auto labels = a.explain(root);
        ENSURE(labels.size() == 1 && labels[0] == rule);
        ENSURE(bridge.export_expr(root) == expected);
        proof_ref proof = a.extract_proof(root);
        check_arena_proof(m, proof, source, expected);
        a.rollback(mark);
        ENSURE(a.explain(root).empty() && bridge.export_expr(root) == source && a.check_invariant());
    }
}

static void test_deep_proof_context() {
    ast_manager m(ast_config{PGM_ENABLED});
    reg_decl_plugins(m);
    expr_ref x(m.mk_const(symbol("x"), m.mk_bool_sort()), m);
    expr_ref negated(m.mk_not(x), m);
    expr_ref source(m.mk_not(negated), m);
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
    auto from = bridge.import_expr(source);
    auto to = bridge.import_expr(x);
    a.replace(from, to);
    proof_ref proof = a.extract_proof(root);
    check_arena_proof(m, proof, before.back(), after.back());
    ENSURE(a.check_invariant());

    ast_manager disabled;
    rewrite_arena unproved(disabled);
    auto v = unproved.mk_var(0, disabled.mk_bool_sort());
    ENSURE(unproved.num_proof_records() != 0);
    rejects([&] { unproved.extract_proof(v); });
}

static void test_local_explanations(proof_gen_mode mode) {
    ast_manager m(ast_config{mode});
    reg_decl_plugins(m);
    expr_ref x(m.mk_const(symbol("x"), m.mk_bool_sort()), m);
    expr_ref y(m.mk_const(symbol("y"), m.mk_bool_sort()), m);
    expr_ref truth(m.mk_true(), m);
    expr_ref middle(m.mk_and(truth, x), m);
    expr_ref negated(m.mk_not(middle), m);
    expr_ref source(m.mk_not(negated), m);
    expr_ref shared(m.mk_and(source, source), m);
    expr_ref root(m.mk_or(source, shared), m);
    expr_ref other_negated(m.mk_not(y), m);
    expr_ref unrelated(m.mk_not(other_negated), m);
    rewrite_arena a(m);
    rewrite_arena_bridge bridge(a);
    auto n = bridge.import_expr(root);
    auto from = bridge.import_expr(source);
    auto to = bridge.import_expr(middle);
    auto leaf = bridge.import_expr(x);
    auto other = bridge.import_expr(unrelated);
    auto other_leaf = bridge.import_expr(y);
    symbol first("basic:not");
    symbol second("basic:and");
    symbol irrelevant("unrelated-rule");
    auto mark = a.mark();
    a.replace(other, other_leaf, irrelevant);
    a.replace(from, to, first);
    a.replace(to, leaf, second);
    auto reasons = a.explain(n);
    ENSURE(reasons.size() == 2);
    ENSURE(reasons.contains(first) && reasons.contains(second));
    ENSURE(!reasons.contains(irrelevant));
    expr_ref expected_shared(m.mk_and(x, x), m);
    expr_ref expected(m.mk_or(x, expected_shared), m);
    m.toggle_proof_mode(PGM_ENABLED);
    proof_ref proof = a.extract_proof(n);
    check_arena_proof(m, proof, root, expected);
    a.rollback(mark);
    ENSURE(a.explain(n).empty());

    // The replacement uses the target's current version, not its earlier history.
    expr_ref source_not(m.mk_not(x), m);
    expr_ref independent(m.mk_not(source_not), m);
    auto independent_node = bridge.import_expr(independent);
    a.replace(to, leaf, second);
    symbol direct("basic:not");
    a.replace(independent_node, to, direct);
    reasons = a.explain(independent_node);
    ENSURE(reasons.size() == 1 && reasons[0] == direct);
    proof = a.extract_proof(independent_node);
    ENSURE(m.get_rewrite_rule(proof) == direct);
    check_arena_proof(m, proof, independent, x);
    ENSURE(a.check_invariant());
}

static void test_lazy_snapshots(proof_gen_mode mode) {
    ast_manager m(ast_config{mode});
    reg_decl_plugins(m);
    auto* s = m.mk_bool_sort();
    func_decl_ref negate(m.mk_func_decl(m.get_basic_family_id(), OP_NOT, 0, nullptr, 1, &s), m);
    sort* domain[] = {s, s};
    func_decl_ref f(m.mk_func_decl(symbol("f"), 2, domain, s), m);
    symbol name("x");
    expr_ref body(m.mk_var(0, s), m);
    quantifier_ref q(m.mk_forall(1, &s, &name, body), m);
    quantifier_ref lambda(m.mk_lambda(1, &s, &name, body), m);
    rewrite_arena a(m);
    unsigned asts = m.get_num_asts();
    auto x = a.mk_var(10, s);
    auto negated = a.mk_app(negate, {x});
    auto source = a.mk_app(negate, {negated});
    auto root = source;
    for (unsigned i = 0; i < 128; ++i)
        root = a.mk_app(f, {root, root});
    auto quantified = a.mk_quantifier(q, root);
    auto abstraction = a.mk_quantifier(lambda, root);
    auto mark = a.mark();
    unsigned records = a.num_proof_records();
    symbol rule("basic:not");
    a.replace(source, x, rule);
    ENSURE(a.check_invariant());
    ENSURE(m.get_num_asts() == asts);
    auto undo = a.num_undo_records();
    auto replacement = a.get_proof_record(records);
    ENSURE(replacement.tag == rewrite_arena::proof_record::kind::replacement);
    expr_ref expected_negated(m.mk_not(m.mk_var(10, s)), m);
    ENSURE(replacement.before == m.mk_not(expected_negated));
    ENSURE(replacement.after == m.mk_var(10, s));
    ENSURE(a.num_undo_records() == undo);
    auto reasons = a.explain(quantified);
    ENSURE(reasons.size() == 1 && reasons[0] == rule);
    reasons = a.explain(abstraction);
    ENSURE(reasons.size() == 1 && reasons[0] == rule);
    m.toggle_proof_mode(PGM_ENABLED);
    rewrite_arena_bridge bridge(a);
    proof_ref proof = a.extract_proof(quantified);
    body = replacement.before;
    for (unsigned i = 0; i < 128; ++i)
        body = m.mk_app(f, body.get(), body.get());
    expr_ref before(m.update_quantifier(q, body), m);
    check_arena_proof(m, proof, before, bridge.export_expr(quantified));
    proof = a.extract_proof(abstraction);
    expr_ref lambda_before(m.update_quantifier(lambda, body), m);
    check_arena_proof(m, proof, lambda_before, bridge.export_expr(abstraction));
    a.rollback(mark);
    ENSURE(a.check_invariant() && a.explain(quantified).empty());
    m.toggle_proof_mode(PGM_DISABLED);
    asts = m.get_num_asts();
    a.push();
    auto temporary = a.mk_var(17, s);
    auto reused = temporary;
    a.replace(source, temporary, symbol("temporary"));
    ENSURE(m.get_num_asts() == asts && a.check_invariant());
    a.explain(quantified);
    a.pop();
    ENSURE(a.mk_var(18, s) == reused);
    a.replace(source, x, rule);
    m.toggle_proof_mode(PGM_ENABLED);
    proof = a.extract_proof(quantified);
    check_arena_proof(m, proof, before, bridge.export_expr(quantified));
    ENSURE(a.check_invariant());
}

static void test_symbol_justifications() {
    ast_manager m;
    reg_decl_plugins(m);
    expr_ref x(m.mk_const(symbol("x"), m.mk_bool_sort()), m);
    expr_ref not_x(m.mk_not(x), m), source(m.mk_not(not_x), m);
    rewrite_arena a(m);
    rewrite_arena_bridge bridge(a);
    auto from = bridge.import_expr(source), to = bridge.import_expr(x);
    auto mark = a.mark();
    symbol rule("basic:not");
    a.replace(from, to, rule);
    auto reasons = a.explain(from);
    ENSURE(reasons.size() == 1 && reasons[0] == rule);
    rejects([&] { a.extract_proof(from); });
    m.toggle_proof_mode(PGM_ENABLED);
    proof_ref proof = a.extract_proof(from);
    ENSURE(m.get_rewrite_rule(proof) == rule);
    check_arena_proof(m, proof, source, x);
    a.rollback(mark);
    ENSURE(a.explain(from).empty());
    symbol numeric(7);
    a.replace(from, to, numeric);
    proof = a.extract_proof(from);
    ENSURE(m.get_rewrite_rule(proof) == numeric);
    check_arena_proof(m, proof, source, x);
}

static void test_structural_lookup() {
    ast_manager m(ast_config{PGM_ENABLED});
    reg_decl_plugins(m);
    auto* s = m.mk_bool_sort();
    rewrite_arena a(m);
    auto origin = a.mark();
    ENSURE(a.find_var(0, s) == node_id{});
    auto x = a.mk_shared_var(0, s), y = a.mk_shared_var(1, s);
    ENSURE(a.mk_shared_var(0, s) == x);
    auto raw_x = a.mk_var(0, s);
    ENSURE(raw_x != x && a.find_var(0, s) == x);
    func_decl_ref_vector decls(m);
    vector<node_id> first;
    for (unsigned count = 0; count <= 5; ++count) {
        ptr_vector<sort> domain(count, s);
        decls.push_back(m.mk_func_decl(symbol(count), count, domain.data(), s));
        vector<node_id> args(count, x);
        auto n = a.mk_shared_app(decls.back(), args);
        auto nodes = a.num_nodes(), undo = a.num_undo_records();
        ENSURE(a.mk_shared_app(decls.back(), args) == n);
        ENSURE(a.num_nodes() == nodes && a.num_undo_records() == undo);
        ENSURE(a.mk_app(decls.back(), args) != n);
        first.push_back(n);
    }
    auto xy = a.mk_shared_app(decls.get(2), {x, y});
    auto yx = a.mk_shared_app(decls.get(2), {y, x});
    ENSURE(xy != yx);
    arena::rewrite_builder builder(a);
    auto shared_not = builder.mk(m.get_basic_family_id(), OP_NOT, {x});
    ENSURE(builder.mk(m.get_basic_family_id(), OP_NOT, {x}) == shared_not);
    auto checkpoint = a.mark();
    a.push();
    a.replace(x, y);
    ENSURE(a.mk_shared_var(0, s) == x && a.find(x) == y);
    for (unsigned count = 0; count <= 5; ++count) {
        ENSURE(a.mk_shared_app(decls.get(count), vector<node_id>(count, x)) == first[count]);
        auto other = a.mk_shared_app(decls.get(count), vector<node_id>(count, y));
        ENSURE((other == first[count]) == (count == 0));
        a.replace(first[count], y);
        ENSURE(a.mk_shared_app(decls.get(count), vector<node_id>(count, x)) == first[count]);
        ENSURE(a.find(first[count]) == y);
    }
    ENSURE(a.mk_shared_app(decls.get(1), {raw_x}) != first[1]);
    auto nodes = a.num_nodes(), undo = a.num_undo_records();
    ENSURE(a.mk_shared_app(decls.get(1), {x}) == first[1]);
    ENSURE(a.find(first[1]) == y);
    ENSURE(a.num_nodes() == nodes && a.num_undo_records() == undo);
    ENSURE(a.check_invariant());
    a.pop();
    ENSURE(a.find_var(0, s) == x);
    ENSURE(a.mk_shared_app(decls.get(2), {x, y}) == xy);
    ENSURE(a.mk_shared_app(decls.get(2), {y, x}) == yx);
    a.rollback(checkpoint);
    auto trial = a.mark();
    auto temporary = a.mk_shared_var(17, s);
    ENSURE(a.find_var(17, s) == temporary);
    a.rollback(trial);
    auto reused = a.mk_shared_var(18, s);
    ENSURE(reused == temporary && a.find_var(17, s) == node_id{});
    a.rollback(origin);
    ENSURE(a.find_var(0, s) == node_id{} && a.num_nodes() == 0);
    ENSURE(a.check_invariant());
}

static void test_unused_child_skips_lookup() {
    ast_manager m;
    reg_decl_plugins(m);
    auto* s = m.mk_bool_sort();
    func_decl_ref f(m.mk_func_decl(symbol("f"), s, s), m);
    sort* domain[] = {s, s};
    func_decl_ref h(m.mk_func_decl(symbol("h"), 2, domain, s), m);
    rewrite_arena a(m);
    auto x = a.mk_var(0, s), y = a.mk_var(1, s);
    // x has no uses, so no row can have x as a construction argument: no lookup is needed.
    auto finds = a.signature_finds();
    auto fx = a.mk_shared_app(f, {x});
    ENSURE(a.signature_finds() == finds);
    // Once used, x is looked up and shared.
    ENSURE(a.mk_shared_app(f, {x}) == fx && a.signature_finds() > finds);
    // One unused argument suffices to skip the lookup.
    finds = a.signature_finds();
    auto hxy = a.mk_shared_app(h, {x, y});
    ENSURE(a.signature_finds() == finds && hxy != fx);
    ENSURE(a.mk_shared_app(h, {x, y}) == hxy);
    // Rollback removes rows together with their edges, so a child that is unused again
    // is rebuilt over and then shared.
    auto z = a.mk_var(2, s);
    a.push();
    auto fz = a.mk_shared_app(f, {z});
    ENSURE(a.mk_shared_app(f, {z}) == fz);
    a.pop();
    auto again = a.mk_shared_app(f, {z});
    ENSURE(a.mk_shared_app(f, {z}) == again);
    ENSURE(a.check_invariant());
}

static void test_construction_hashcons() {
    ast_manager m(ast_config{PGM_ENABLED});
    reg_decl_plugins(m);
    auto* s = m.mk_bool_sort();
    func_decl_ref f(m.mk_func_decl(symbol("f"), s, s), m);
    rewrite_arena a(m);
    rewrite_arena_bridge bridge(a);
    auto x = a.mk_var(0, s), duplicate_x = a.mk_var(0, s), y = a.mk_var(1, s);
    auto fx = a.mk_app(f, {x});
    expr_ref source = bridge.export_expr(fx);
    // The first table lookup occurs after both child and root rewrites.
    a.replace(x, y, symbol("child-rule"));
    a.replace(fx, y, symbol("root-rule"));
    auto nodes = a.num_nodes(), undo = a.num_undo_records();
    ENSURE(a.mk_shared_app(f, {x}) == fx);
    ENSURE(a.mk_shared_var(0, s) == x);
    ENSURE(a.find(fx) == y && a.find(x) == y);
    ENSURE(a.num_nodes() == nodes && a.num_undo_records() == undo);
    auto distinct = a.mk_shared_app(f, {duplicate_x});
    ENSURE(distinct != fx && a.find(duplicate_x) == duplicate_x);
    auto fy = a.mk_shared_app(f, {y});
    ENSURE(fy != fx && fy != distinct);
    ENSURE(a.mk_shared_app(f, {y}) == fy);
    proof_ref proof = a.extract_proof(fx);
    ENSURE(m.get_fact(proof) == m.mk_eq(source, bridge.export_expr(y)));
    auto reasons = a.explain(fx);
    ENSURE(reasons.size() == 2);

    // A miss must retain the supplied key even when active argument slots resolve it.
    func_decl_ref g(m.mk_func_decl(symbol("g"), s, s), m);
    auto gx = a.mk_shared_app(g, {x});
    ENSURE(a.mk_shared_app(g, {x}) == gx);
    ENSURE(a.mk_shared_app(g, {y}) != gx);
    ENSURE(a.check_invariant());

    // Rollback must preserve construction keys, not rewritten slots.
    auto checkpoint = a.mark();
    a.mk_shared_var(17, s);
    a.rollback(checkpoint);
    ENSURE(a.mk_shared_app(f, {x}) == fx);
    ENSURE(a.mk_shared_app(g, {x}) == gx);
    ENSURE(a.mk_shared_app(f, {y}) == fy);
    ENSURE(a.check_invariant());

    symbol name("x");
    expr_ref body(m.mk_var(0, s), m), other_body(m.mk_not(body), m);
    quantifier_ref q(m.mk_forall(1, &s, &name, body, 1, symbol("q1")), m);
    quantifier_ref q2(m.mk_forall(1, &s, &name, other_body, 1, symbol("q1")), m);
    quantifier_ref different(m.mk_forall(1, &s, &name, body, 1, symbol("q2")), m);
    auto binder = a.mk_shared_quantifier(q, x);
    ENSURE(a.mk_shared_quantifier(q2, x) == binder);
    // These binders deliberately hash to the same bucket but have different qids.
    auto other_binder = a.mk_shared_quantifier(different, x);
    ENSURE(other_binder != binder);
    a.push();
    a.replace(binder, y, symbol("binder-rule"));
    nodes = a.num_nodes();
    undo = a.num_undo_records();
    ENSURE(a.mk_shared_quantifier(q2, x) == binder);
    ENSURE(a.num_nodes() == nodes && a.num_undo_records() == undo);
    ENSURE(a.find(binder) == y);
    ENSURE(a.mk_shared_quantifier(q, y) != binder);
    ENSURE(a.mk_shared_quantifier(q, duplicate_x) != binder);
    ENSURE(a.check_invariant());
    a.pop();
    ENSURE(a.mk_shared_quantifier(q2, x) == binder && a.find(binder) == binder);
    ENSURE(a.check_invariant());

    quantifier_ref weighted(m.mk_forall(1, &s, &name, body, 2, symbol("q1")), m);
    ENSURE(a.mk_shared_quantifier(weighted, x) != binder);
    app_ref pat_term(m.mk_app(f, body.get()), m), pattern(m.mk_pattern(pat_term.get()), m);
    expr* patterns[] = {pattern};
    quantifier_ref annotated(m.mk_forall(1, &s, &name, body, 1, symbol("q1"), symbol::null, 1, patterns), m);
    ENSURE(a.mk_shared_quantifier(annotated, x) != binder);

    ENSURE(a.check_invariant());
}

static void test_argument_views() {
    ast_manager m;
    reg_decl_plugins(m);
    rewrite_arena a(m);
    arena::rewrite_builder b(a);
    auto x = a.mk_var(0, m.mk_bool_sort()), y = a.mk_var(1, m.mk_bool_sort());
    for (unsigned count : {0u, 1u, 2u, 3u, 8u}) {
        auto kind = count == 0 ? OP_TRUE : count == 1 ? OP_NOT : OP_AND;
        vector<node_id> inputs(count, x);
        if (count > 1) inputs.back() = y;
        auto source = b.mk_basic(kind, inputs);
        auto view = b.args_view(source);
        auto snapshot = b.copy_args(source);
        for (unsigned i = 0; i < 270; ++i) b.mk_basic(kind, inputs);
        auto rebuilt = b.mk_basic(kind, view);
        ENSURE(b.equal(source, rebuilt));
        unsigned i = 0;
        for (auto child : view) ENSURE(child == snapshot[i++]);
        if (count) {
            snapshot[0] = y;
            ENSURE(view[0] == x);
            auto tail = view.subview(count - 1, 1);
            auto negated = b.mk_basic(OP_NOT, tail);
            ENSURE(a.arg(negated, 0) == inputs.back());
        }
        if (count > 1) {
            auto tail = view.subview(1, count - 1).subview(count - 2, 1);
            ENSURE(a.arg(b.mk_basic(OP_NOT, tail), 0) == y);
        }
    }
    ENSURE(a.check_invariant());
}

static void test_dag_comparison() {
    ast_manager m;
    reg_decl_plugins(m);
    auto* s = m.mk_bool_sort();
    func_decl_ref f(m.mk_func_decl(symbol("f"), s, s), m);
    func_decl_ref g(m.mk_func_decl(symbol("g"), s, s), m);
    sort* domain[] = {s, s};
    func_decl_ref h(m.mk_func_decl(symbol("h"), 2, domain, s), m);
    rewrite_arena a(m);
    arena::rewrite_builder b(a);
    auto leaf = a.mk_var(0, s);
    auto first = a.mk_app(f, {leaf});
    for (unsigned i = 1; i < 32; ++i) a.mk_app(f, {leaf});
    auto different = a.mk_app(g, {leaf});
    auto duplicate = a.mk_app(f, {leaf});
    auto left = a.mk_app(h, {different, first});
    auto right = a.mk_app(h, {duplicate, duplicate});
    ENSURE(!b.equal(left, right));
    ENSURE(b.compare(left, right) != 0);

    auto x = first, y = duplicate;
    for (unsigned i = 0; i < 64; ++i) {
        x = a.mk_app(h, {x, x});
        y = a.mk_app(h, {y, y});
    }
    rewrite_arena::statistics stats;
    a.set_statistics(&stats);
    ENSURE(b.equal(x, y));
    ENSURE(b.compare(x, y) == 0);
    ENSURE(stats.comparison_pairs <= 132);
    a.push();
    a.replace(duplicate, different);
    ENSURE(!b.equal(x, y));
    ENSURE(b.compare(x, y) == -b.compare(y, x));
    a.pop();
    ENSURE(b.equal(x, y) && b.compare(x, y) == 0);
}

// sort_nodes reads each element's row once but must order exactly like std::sort with
// compare, including unshared duplicates and redirected rows.
static void test_sort_nodes_matches_compare() {
    ast_manager m;
    reg_decl_plugins(m);
    auto* s = m.mk_bool_sort();
    func_decl_ref f(m.mk_func_decl(symbol("f"), s, s), m);
    sort* domain[] = {s, s};
    func_decl_ref h(m.mk_func_decl(symbol("h"), 2, domain, s), m);
    rewrite_arena a(m);
    arena::rewrite_builder b(a);
    vector<rewrite_arena::node_id> leaves, nodes;
    for (unsigned i = 0; i < 4; ++i) leaves.push_back(a.mk_var(i, s));
    auto first = a.mk_app(f, {leaves[0]});
    for (unsigned i = 1; i < 8; ++i) a.mk_app(f, {leaves[0]});
    auto duplicate = a.mk_app(f, {leaves[0]});
    for (unsigned i = 0; i < 4; ++i)
        for (unsigned j = 0; j < 4; ++j) {
            nodes.push_back(a.mk_app(h, {leaves[i], leaves[j]}));
            nodes.push_back(a.mk_app(h, {i % 2 ? first : duplicate, a.mk_app(f, {leaves[j]})}));
            nodes.push_back(a.mk_app(h, {a.mk_app(h, {leaves[j], first}), leaves[i]}));
        }
    nodes.push_back(first);
    nodes.push_back(duplicate);
    nodes.push_back(leaves[2]);
    random_gen rand(7);
    for (unsigned round = 0; round < 20; ++round) {
        for (unsigned i = nodes.size(); i > 1; --i) std::swap(nodes[i - 1], nodes[rand(i)]);
        auto expected = nodes, actual = nodes;
        std::sort(expected.begin(), expected.end(),
                  [&](rewrite_arena::node_id x, rewrite_arena::node_id y) { return b.compare(x, y) < 0; });
        b.sort_nodes(actual);
        for (unsigned i = 0; i < nodes.size(); ++i) ENSURE(actual[i] == expected[i]);
        if (round == 10) {
            a.push();
            a.replace(leaves[3], leaves[1]);
        }
    }
    a.pop();
}

// Operands that differ within their first preorder nodes are ordered by the keys
// sort_nodes reads once per operand, without comparing rows again. Operands that share a
// large first child fall back to compare and still order exactly like it.
static void test_sort_nodes_prefix_keys() {
    ast_manager m;
    reg_decl_plugins(m);
    auto* s = m.mk_bool_sort();
    func_decl_ref f(m.mk_func_decl(symbol("f"), s, s), m);
    func_decl_ref g(m.mk_func_decl(symbol("g"), s, s), m);
    sort* domain[] = {s, s};
    func_decl_ref h(m.mk_func_decl(symbol("h"), 2, domain, s), m);
    rewrite_arena a(m);
    arena::rewrite_builder b(a);
    vector<rewrite_arena::node_id> leaves, shallow, deep;
    for (unsigned i = 0; i < 6; ++i) leaves.push_back(a.mk_var(i, s));
    for (unsigned i = 0; i < 6; ++i)
        for (unsigned j = 0; j < 3; ++j) {
            auto inner = a.mk_app(j % 2 ? f : g, {leaves[i]});
            shallow.push_back(a.mk_app(h, {a.mk_app(f, {inner}), leaves[(i + j) % 6]}));
        }
    auto big = leaves[0];
    for (unsigned i = 0; i < 12; ++i) big = a.mk_app(h, {big, leaves[i % 6]});
    for (unsigned i = 0; i < 6; ++i) deep.push_back(a.mk_app(h, {big, leaves[5 - i]}));
    auto check = [&](vector<rewrite_arena::node_id> nodes, bool decided) {
        random_gen rand(11);
        for (unsigned i = nodes.size(); i > 1; --i) std::swap(nodes[i - 1], nodes[rand(i)]);
        auto expected = nodes, actual = nodes;
        std::sort(expected.begin(), expected.end(),
                  [&](rewrite_arena::node_id x, rewrite_arena::node_id y) { return b.compare(x, y) < 0; });
        rewrite_arena::statistics stats;
        a.set_statistics(&stats);
        b.sort_nodes(actual);
        a.set_statistics(nullptr);
        for (unsigned i = 0; i < nodes.size(); ++i) ENSURE(actual[i] == expected[i]);
        ENSURE(decided == (stats.comparison_pairs == 0));
    };
    check(shallow, true);
    check(deep, false);
}

// A row built after its signature lookup missed is entered with that lookup's hash, so
// the next lookup does not hash and probe for it again.
static void test_shared_miss_indexes_row() {
    ast_manager m;
    auto* s = m.mk_bool_sort();
    func_decl_ref f(m.mk_func_decl(symbol("f"), s, s), m);
    func_decl_ref g(m.mk_func_decl(symbol("g"), s, s), m);
    rewrite_arena a(m);
    auto x = a.mk_var(0, s);
    a.mk_app(g, {x});
    a.mk_shared_app(g, {x});
    auto finds = a.signature_finds();
    auto fx = a.mk_shared_app(f, {x});
    ENSURE(a.signature_finds() == finds + 1);
    ENSURE(a.mk_shared_app(f, {x}) == fx && a.signature_finds() == finds + 2);
    auto mark = a.mark();
    rewrite_arena::node_id gxs[] = {a.mk_shared_app(g, {x})};
    auto gx = a.mk_current_app(f, 1, gxs);
    ENSURE(a.mk_shared_app(f, {a.mk_shared_app(g, {x})}) == gx);
    a.rollback(mark);
    auto again = a.mk_shared_app(f, {a.mk_shared_app(g, {x})});
    ENSURE(a.contains(again) && a.mk_shared_app(f, {a.mk_shared_app(g, {x})}) == again);
    ENSURE(a.check_invariant());
}

// Rolling back a row that superseded a stale signature entry hands the entry back.
static void test_superseded_signature_rollback() {
    ast_manager m;
    auto* s = m.mk_bool_sort();
    func_decl_ref f(m.mk_func_decl(symbol("f"), s, s), m);
    func_decl_ref a0(m.mk_const_decl(symbol("a"), s), m);
    func_decl_ref b0(m.mk_const_decl(symbol("b"), s), m);
    rewrite_arena a(m);
    auto x = a.mk_shared_app(a0, {});
    auto y = a.mk_shared_app(b0, {});
    auto n = a.mk_shared_app(f, {x});
    auto mark = a.mark();
    a.replace(n, y);
    ENSURE(a.mk_current_app(f, 1, &x) != n);
    a.rollback(mark);
    ENSURE(!a.is_replaced(n));
    ENSURE(a.find_app(f, {x}) == n);
    ENSURE(a.mk_shared_app(f, {x}) == n);
    ENSURE(a.check_invariant());
}

// record_rewrite leaves edges and query counts on the recorded root.
static void test_recorded_root_query_state() {
    ast_manager m;
    auto* s = m.mk_bool_sort();
    func_decl_ref f(m.mk_func_decl(symbol("f"), s, s), m);
    func_decl_ref g(m.mk_func_decl(symbol("g"), s, s), m);
    func_decl_ref a0(m.mk_const_decl(symbol("a"), s), m);
    rewrite_arena a(m);
    auto x = a.mk_shared_app(a0, {});
    auto r = a.mk_shared_app(f, {x});
    auto c = a.mk_shared_app(g, {x});
    a.add_root(r);
    ENSURE(a.check_query_state());
    auto mark = a.mark();
    ENSURE(a.record_rewrite(r, {c}));
    ENSURE(a.find(r) == c);
    ENSURE(a.check_query_state());
    a.rollback(mark);
    ENSURE(a.find(r) == r && a.check_query_state());
}
// Allocating over a child whose cone changed since its last version marks the new row
// dirty instead of re-versioning the child's whole dirty chain (Rubik/maxxor BMC
// unrollings re-versioned about 100 rows per allocation). A later proof_version still
// records the current structure.
static void test_lazy_allocation_versions() {
    ast_manager m;
    auto* s = m.mk_bool_sort();
    func_decl_ref f(m.mk_func_decl(symbol("lazy_f"), s, s), m);
    func_decl_ref g(m.mk_func_decl(symbol("lazy_g"), s, s), m);
    rewrite_arena a(m);
    unsigned const depth = 200, rounds = 50;
    auto bottom = a.mk_var(0, s);
    auto top = bottom;
    for (unsigned i = 0; i < depth; ++i) top = a.mk_app(f, {top});
    rewrite_arena::statistics stats;
    a.set_statistics(&stats);
    arena::node_id last;
    for (unsigned k = 1; k <= rounds; ++k) {
        auto leaf = a.mk_var(k, s);
        a.replace(bottom, leaf, symbol("lazy"));
        bottom = leaf;
        last = a.mk_app(g, {a.find(top)});
    }
    std::cout << "lazy allocation versions snapshots=" << stats.snapshots << '\n';
    ENSURE(stats.snapshots < 10 * rounds);
    ENSURE(a.check_invariant());
    unsigned version = a.proof_version(last);
    ENSURE(a.check_invariant());
    for (unsigned i = 0; i <= depth; ++i) {
        auto record = a.proof_metadata(version);
        while (record.tag == rewrite_arena::proof_record::kind::replacement) {
            version = record.target_version;
            record = a.proof_metadata(version);
        }
        ENSURE(record.child_count == 1);
        version = a.proof_child(version, 0);
    }
    auto record = a.proof_metadata(version);
    while (record.tag == rewrite_arena::proof_record::kind::replacement) {
        version = record.target_version;
        record = a.proof_metadata(version);
    }
    ENSURE(record.node == bottom && record.child_count == 0);
    a.set_statistics(nullptr);
}// Paged logs keep entries in place across page boundaries, shrinks and regrowth.
static void test_paged_log() {
    arena::paged_log<unsigned, 2> log;
    for (unsigned i = 0; i < 10; ++i) log.push_back(i);
    ENSURE(log.size() == 10 && log.back() == 9 && log[4] == 4);
    log.shrink(3);
    ENSURE(log.size() == 3 && log.back() == 2);
    for (unsigned i = 3; i < 13; ++i) log.push_back(100 + i);
    for (unsigned i = 0; i < 13; ++i) ENSURE(log[i] == (i < 3 ? i : 100 + i));
    log.pop_back();
    ENSURE(log.back() == 111);
    log.shrink(0);
    ENSURE(log.empty());
    log.push_back(7);
    ENSURE(log.size() == 1 && log[0] == 7);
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
    auto undo = a.num_undo_records();
    for (auto u : a.uses(x)) {
        ENSURE(a.arg(u.parent, u.index) == x);
        ++seen;
    }
    ENSURE(seen == 3 && a.num_undo_records() == undo);
    a.push();
    a.replace(x, y);
    ENSURE(a.root(r2) == y && a.root_origin(r2) == x);
    ENSURE(a.query_uses(y) == 3 && a.query_nodes().size() == 2);
    a.remove_root(r0);
    a.remove_root(r1);
    ENSURE(a.query_uses(y) == 1 && a.query_uses(parent) == 0);
    a.remove_root(r2);
    ENSURE(a.query_nodes().empty());
    a.pop();
    ENSURE(a.root(r0) == parent && a.root(r2) == x && a.query_uses(x) == 3);
    a.rollback(base);
    ENSURE(a.num_root_slots() == 0 && a.query_nodes().empty());
    ENSURE(a.add_root(y) == r0 && a.query_uses(y) == 1);
    ENSURE(a.check_invariant());
}

static void test_incremental_caches() {
    for (auto mode : {PGM_DISABLED, PGM_ENABLED}) {
        ast_manager m(ast_config{mode});
        auto* s = m.mk_bool_sort();
        sort* domain[] = {s, s, s, s, s};
        func_decl_ref f(m.mk_func_decl(symbol("f"), 2, domain, s), m);
        func_decl_ref g(m.mk_func_decl(symbol("g"), 5, domain, s), m);
        rewrite_arena::statistics stats;
        rewrite_arena a(m);
        a.set_statistics(&stats);
        auto x = a.mk_var(0, s), y = a.mk_var(1, s);
        auto parent = a.mk_app(f, {x, x}), dormant = a.mk_app(f, {x, y});
        a.add_root(parent);
        vector<node_id> reachable = a.query_nodes();
        auto visits = stats.query_visits;
        auto base = a.mark();
        a.push();
        auto temporary = a.mk_var(17, s);
        a.mk_var(0, s);
        a.mk_app(f, {x, x});
        a.mk_app(g, {y, y, y, y, y});
        ENSURE(a.query_uses(x) == 2 && a.query_uses(dormant) == 0 && stats.query_visits == visits);
        // Initialize the index inside a scope, including a duplicate and a variadic key.
        ENSURE(a.find_var(17, s) == temporary && a.find_app(f, {x, x}) == parent);
        auto indexed = stats.signature_visits;
        a.pop();
        ENSURE(a.find_var(17, s) == node_id{} && a.find_app(g, {y, y, y, y, y}) == node_id{});
        ENSURE(a.find_var(0, s) == x && a.find_app(f, {x, x}) == parent);
        ENSURE(stats.signature_visits == indexed && stats.query_visits == visits);
        auto reused = a.mk_var(18, s);
        ENSURE(reused == temporary && a.find_var(18, s) == reused && a.find_var(17, s) == node_id{});
        a.rollback(base);
        indexed = stats.signature_visits;
        a.push();
        a.replace(x, y);
        ENSURE(a.query_uses(y) == 2 && a.query_uses(parent) == 1);
        ENSURE(a.find_var(0, s) == x && a.find_app(f, {x, x}) == parent);
        ENSURE(a.find_app(f, {y, y}) == node_id{});
        a.push();
        a.replace(parent, y);
        ENSURE(a.query_nodes().size() == 1 && a.query_uses(y) == 1);
        visits = stats.query_visits;
        a.pop();
        ENSURE(a.query_uses(parent) == 1 && a.query_uses(y) == 2 && stats.query_visits == visits);
        a.pop();
        ENSURE(a.query_uses(x) == 2 && a.query_uses(y) == 0 && stats.query_visits == visits);
        ENSURE(a.query_nodes().size() == reachable.size());
        for (unsigned i = 0; i < reachable.size(); ++i) ENSURE(a.query_nodes()[i] == reachable[i]);
        ENSURE(a.find_app(f, {x, x}) == parent && stats.signature_visits == indexed);
        a.push();
        a.replace(dormant, y);
        a.pop();
        ENSURE(stats.query_visits == visits && a.query_uses(x) == 2);
        ENSURE(a.check_invariant());
    }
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
        ENSURE(canceled && a.num_undo_records() == records && a.check_invariant() && a.check_query_state());
    };
    interrupted([&] { a.add_root(top); });
    ENSURE(a.num_root_slots() == 0 && a.query_nodes().empty() && a.query_uses(x) == 0);
    auto root = a.add_root(top);
    vector<node_id> reachable = a.query_nodes();
    interrupted([&] { a.remove_root(root); });
    interrupted([&] { a.replace(top, y); });
    ENSURE(a.root(root) == top && a.query_uses(x) == 9 && a.query_uses(y) == 0);
    ENSURE(a.query_nodes().size() == reachable.size());
    for (unsigned i = 0; i < reachable.size(); ++i) ENSURE(a.query_nodes()[i] == reachable[i]);
}

static void test_query_state() {
    for (auto mode : {PGM_DISABLED, PGM_ENABLED}) {
        ast_manager m(ast_config{mode});
        auto* s = m.mk_bool_sort();
        func_decl_ref f(m.mk_func_decl(symbol("query-state-pair"), s, s, s), m);
        func_decl_ref g(m.mk_func_decl(symbol("query-state-user"), s, s), m);
        rewrite_arena::statistics stats;
        rewrite_arena a(m);
        a.set_statistics(&stats);
        auto x = a.mk_var(0, s), y = a.mk_var(1, s);
        auto parent = a.mk_app(f, {x, x}), dormant = a.mk_app(f, {x, y});
        auto top = a.mk_app(g, {parent});
        a.add_root(top);
        auto duplicate = a.add_root(top), retained = a.add_root(parent);
        auto version = a.proof_version(top);
        auto base = a.mark();
        auto check = [&] {
            auto undo = a.num_undo_records(), history = a.num_history_bytes();
            auto records = a.num_proof_records();
            auto asts = m.get_num_asts();
            auto before = stats;
            ENSURE(a.check_query_state());
            ENSURE(a.num_undo_records() == undo && a.num_history_bytes() == history && a.num_proof_records() == records);
            ENSURE(m.get_num_asts() == asts && stats.snapshots == before.snapshots &&
                   stats.materializations == before.materializations && stats.query_visits == before.query_visits &&
                   stats.representative_hops == before.representative_hops);
        };
        check();
        a.remove_root(duplicate);
        a.remove_root(retained);
        check();
        ENSURE(a.query_uses(x) == 2 && a.query_uses(dormant) == 0);
        a.push();
        a.replace(x, y);
        check();
        ENSURE(a.proof_version(top) != version);
        check();
        a.push();
        a.replace(parent, y);
        auto temporary = a.mk_var(99, s);
        check();
        a.pop();
        check();
        ENSURE(!a.contains(temporary) && a.mk_var(100, s) == temporary);
        check();
        a.pop();
        check();
        ENSURE(a.proof_version(top) == version);
        a.rollback(base);
        check();
        ENSURE(a.query_uses(top) == 2 && a.query_uses(parent) == 2 && a.query_uses(x) == 2);
    }
}

static void test_construction_baseline() {
    using clock = std::chrono::steady_clock;
    for (auto mode : {PGM_DISABLED, PGM_ENABLED}) {
        for (bool shared : {false, true}) {
            ast_manager m(ast_config{mode});
            auto* s = m.mk_bool_sort();
            sort* domain[] = {s, s};
            func_decl_ref f(m.mk_func_decl(symbol("baseline-f"), 2, domain, s), m);
            rewrite_arena a(m);
            rewrite_arena::statistics stats;
            a.set_statistics(&stats);
            rewrite_arena_bridge bridge(a);
            unsigned asts = m.get_num_asts();
            auto start = clock::now();
            auto x = a.mk_var(0, s), y = x;
            for (unsigned i = 0; i < 128; ++i) {
                x = shared ? a.mk_shared_app(f, {x, x}) : a.mk_app(f, {x, x});
                y = shared ? a.mk_shared_app(f, {y, y}) : a.mk_app(f, {y, y});
            }
            auto constructed = clock::now();
            unsigned construction_asts = m.get_num_asts() - asts;
            a.add_root(x); a.add_root(y);
            auto reachable = a.query_nodes().size();
            expr_ref exported = bridge.export_expr(x);
            ENSURE(bridge.export_expr(y) == exported);
            auto exported_at = clock::now();
            rewrite_arena imported(m);
            rewrite_arena_bridge input(imported);
            input.import_expr(exported);
            auto end = clock::now();
            ENSURE(reachable == (shared ? 129 : 257));
            if (mode == PGM_DISABLED) ENSURE(construction_asts == 0);
            auto us = [](auto a, auto b) { return std::chrono::duration_cast<std::chrono::microseconds>(b - a).count(); };
            std::cout << "arena baseline proof=" << m.proofs_enabled() << " shared=" << shared
                      << " nodes=" << reachable << " ASTs=" << construction_asts
                      << " build-us=" << us(start, constructed) << " export-us=" << us(constructed, exported_at)
                      << " import-us=" << us(exported_at, end) << " share-hits=" << stats.shared_hits
                      << " undo-bytes=" << a.num_undo_bytes() << " history-bytes=" << a.num_history_bytes() << '\n';
        }
    }
}

static void test_coalesced_ancestors(proof_gen_mode mode) {
    ast_manager m(ast_config{mode});
    reg_decl_plugins(m);
    scoped_rlimit limit(m.limit(), 10000000);
    rewrite_arena a(m);
    rewrite_arena_bridge bridge(a);
    arena::rewrite_builder b(a);
    vector<node_id> children, variables;
    unsigned const width = 512;
    for (unsigned i = 0; i < width; ++i) {
        auto x = a.mk_var(i, m.mk_bool_sort());
        variables.push_back(x);
        children.push_back(b.mk_basic(OP_NOT, {b.mk_basic(OP_NOT, {x})}));
    }
    auto root = b.mk_basic(OP_AND, children);
    a.add_root(root);
    func_decl_ref f(m.mk_func_decl(symbol("ancestor"), m.mk_bool_sort(), m.mk_bool_sort()), m);
    auto deep = root;
    unsigned const depth = 256;
    for (unsigned i = 0; i < depth; ++i) deep = a.mk_app(f, {deep});
    a.add_root(deep);
    auto original = a.proof_version(root);
    auto deep_original = a.proof_version(deep);
    expr_ref input(bridge.export_expr(root));
    auto mark = a.mark();
    rewrite_arena::statistics stats;
    a.set_statistics(&stats);
    for (unsigned i = 0; i < width; ++i) a.replace(children[i], variables[i], symbol("not-not"));
    ENSURE(stats.ancestor_visits == depth + 1);
    ENSURE(stats.child_version_entries == 0);
    auto current = a.proof_version(root);
    ENSURE(current != original);
    ENSURE(stats.child_version_entries == width);
    ENSURE(a.proof_version(deep) != deep_original);
    ENSURE(stats.child_version_entries == width + depth);
    for (unsigned i = 0; i < width; ++i)
        ENSURE(a.proof_child(current, i) == a.proof_version(variables[i]));
    ENSURE(a.get_proof_record(original).after == input);
    if (mode == PGM_ENABLED) {
        auto proof = a.extract_proof(root);
        ENSURE(m.get_fact(proof) == m.mk_eq(input, bridge.export_expr(root)));
    }
    a.rollback(mark);
    ENSURE(a.proof_version(root) == original);
    ENSURE(bridge.export_expr(root) == input);
    ENSURE(a.check_invariant());
    std::cout << "coalesced ancestors proof=" << (mode == PGM_ENABLED)
              << " visits=" << stats.ancestor_visits << " children=" << stats.child_version_entries
              << " history-peak=" << stats.peak_history_bytes << " undo-peak=" << stats.peak_undo_bytes << '\n';
    a.set_statistics(nullptr);
}

static void test_dirty_chain(proof_gen_mode mode) {
    ast_manager m(ast_config{mode});
    reg_decl_plugins(m);
    expr_ref p(m.mk_const(symbol("dirty_chain_p"), m.mk_bool_sort()), m);
    expr_ref input(p, m);
    unsigned const depth = 600;
    for (unsigned i = 0; i < depth; ++i) input = m.mk_not(m.mk_not(input));
    arena::rewrite_session session(m);
    session.add_root(input);
    session.rewrite();
    ENSURE(session.export_root(0) == p);
    auto const& stats = session.statistics();
    ENSURE(stats.normalization_visits < 4 * depth + 10);
    if (mode == PGM_ENABLED) ENSURE(m.get_fact(session.proof(0)) == m.mk_eq(input, p));
    std::cout << "dirty chain proof=" << (mode == PGM_ENABLED) << " depth=" << depth
              << " visits=" << stats.normalization_visits << " ancestors=" << stats.ancestor_visits
              << " child-versions=" << stats.child_version_entries << '\n';
}

static void test_admission_export() {
    auto* directory = std::getenv("Z3_ARENA_ADMISSION_DIR");
    for (auto mode : {PGM_DISABLED, PGM_ENABLED}) {
        ast_manager m(ast_config{mode});
        reg_decl_plugins(m);
        expr_ref p(m.mk_const(symbol("admission_p"), m.mk_bool_sort()), m);
        bv_util bv(m);
        expr_ref x(m.mk_const(symbol("admission_x"), bv.mk_sort(3)), m);
        expr_ref zero(bv.mk_numeral(rational(0), 3), m), three(bv.mk_numeral(rational(3), 3), m);
        expr_ref sum(bv.mk_bv_add(x, zero), m);
        expr_ref equation(m.mk_eq(sum, three), m), simplified(m.mk_eq(x, three), m);
        for (bool bitvector : {false, true}) for (bool identity : {false, true}) {
            arena::rewrite_session session(m);
            session.enable_admission_log();
            expr_ref source(bitvector ? equation.get() : identity ? p.get() : m.mk_not(m.mk_not(p)), m);
            session.add_root(source);
            session.push();
            session.add_root(m.mk_false());
            session.pop();
            session.add_root(m.mk_true());
            if (!identity) session.rewrite();
            ENSURE(session.export_root(0) == (bitvector ? (identity ? equation.get() : simplified.get()) : p.get()));
            ENSURE(m.is_true(session.export_root(1)));
            std::ostringstream log;
            session.arena().write_admission_log(log);
            ENSURE(log.str().find("z3-arena-admission-v1") != std::string::npos);
            if (directory) {
                auto name = std::string(bitvector ? "bv-" : "") + (identity ? "identity" : "rewrite") +
                    (mode == PGM_ENABLED ? "-proof.json" : "-plain.json");
                std::ofstream out(std::filesystem::path(directory) / name);
                out << log.str();
                ENSURE(out.good());
            }
        }
    }
}

void tst_rewrite_arena() {
    test_arena_table();
    test_arena_table_metadata();
    test_arena_table_construction();
    test_rewrite_records();
    test_nary_division_construction();
    test_query_state();
    test_admission_export();
    test_dirty_chain(PGM_DISABLED);
    test_dirty_chain(PGM_ENABLED);
    test_coalesced_ancestors(PGM_DISABLED);
    test_coalesced_ancestors(PGM_ENABLED);
    test_incremental_caches();
    test_query_cancellation();
    test_argument_views();
    test_dag_comparison();
    test_sort_nodes_matches_compare();
    test_sort_nodes_prefix_keys();
    test_query_roots();
    test_construction_baseline();
    test_structural_lookup();
    test_construction_hashcons();
    test_shared_miss_indexes_row();
    test_superseded_signature_rollback();
    test_recorded_root_query_state();
    test_lazy_allocation_versions();
    test_paged_log();
    test_unused_child_skips_lookup();
    test_tables_and_rollback();
    test_table_growth();
    test_forwarding();
    test_cycles_sorts_and_removed_handles();
    test_push_pop();
    test_checkpoint_suffix();
    test_index_reuse();
    test_quantifier_metadata();
    test_random_undo();
    test_bridge_roundtrip();
    test_bridge_rollback();
    test_bridge_quantifiers();
    test_proof_journal();
    test_quantifier_proofs();
    test_annotation_proofs();
    test_deep_proof_context();
    test_local_explanations(PGM_DISABLED);
    test_local_explanations(PGM_ENABLED);
    test_lazy_snapshots(PGM_DISABLED);
    test_lazy_snapshots(PGM_ENABLED);
    test_symbol_justifications();
}
