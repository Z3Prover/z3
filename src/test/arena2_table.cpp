/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    arena2_table.cpp

Abstract:

    Use lists, insertion and LIFO rollback of arena2_table (ARENA2_PLAN.md 7.1).

--*/
#include "ast/arena2/arena2_table.h"
#include "ast/reg_decl_plugins.h"
#include "util/util.h"
#include <random>

using arena2::arena2_table;
using arena2::node_id;

static unsigned count_parents(arena2_table const& t, expr* e) {
    unsigned n = 0;
    for (auto const& u : t.parents(arena2_table::id_of(e))) {
        (void)u;
        ++n;
    }
    return n;
}

static void insert_dag(arena2_table& t, expr* e) {
    ptr_vector<expr> todo;
    todo.push_back(e);
    while (!todo.empty()) {
        expr* c = todo.back();
        if (t.contains(c)) { todo.pop_back(); continue; }
        bool ready = true;
        for (unsigned i = 0; i < arena2::num_children(c); ++i)
            if (!t.contains(arena2::child(c, i))) { todo.push_back(arena2::child(c, i)); ready = false; }
        if (ready) { t.insert(c); todo.pop_back(); }
    }
}

static void test_use_lists() {
    ast_manager m;
    reg_decl_plugins(m);
    sort_ref s(m.mk_uninterpreted_sort(symbol("S")), m);
    func_decl_ref f(m.mk_func_decl(symbol("f"), s, s, s), m), g(m.mk_func_decl(symbol("g"), s, s), m);
    expr_ref x(m.mk_const(symbol("x"), s), m), y(m.mk_const(symbol("y"), s), m);
    expr_ref fxx(m.mk_app(f, x.get(), x.get()), m), gx(m.mk_app(g, x.get()), m), fy(m.mk_app(f, gx.get(), y.get()), m);
    arena2_table t(m);
    ENSURE(!t.contains(x.get()));
    try { t.insert(fxx); ENSURE(false); } catch (std::invalid_argument const&) {}
    ENSURE(t.size() == 0 && t.check_structure());
    t.insert(x);
    t.insert(y);
    ENSURE(!t.insert(x));
    t.insert(fxx);
    // f(x, x) uses x twice, newest cell first: argument 1, then 0.
    ENSURE(count_parents(t, x) == 2 && t.num_uses(arena2_table::id_of(x)) == 2);
    unsigned expected = 1;
    for (auto const& u : t.parents(arena2_table::id_of(x))) {
        ENSURE(u.parent == fxx->get_id() && u.arg == expected);
        --expected;
    }
    unsigned mid = t.size();
    t.insert(gx);
    t.insert(fy);
    ENSURE(count_parents(t, x) == 3 && count_parents(t, gx) == 1 && count_parents(t, y) == 1);
    ENSURE(t.get(arena2_table::id_of(fy)) == fy.get() && t.check_structure());
    t.shrink(mid);
    ENSURE(!t.contains(gx.get()) && !t.contains(fy.get()) && t.contains(fxx.get()));
    ENSURE(count_parents(t, x) == 2 && count_parents(t, y) == 0 && t.check_structure());
    t.shrink(0);
    ENSURE(t.size() == 0 && t.num_cells() == 0 && t.check_structure());
}

static void test_pinning_and_recycling() {
    ast_manager m;
    reg_decl_plugins(m);
    sort_ref s(m.mk_uninterpreted_sort(symbol("S")), m);
    func_decl_ref f(m.mk_func_decl(symbol("f"), s, s), m);
    arena2_table t(m);
    unsigned id;
    {
        expr_ref x(m.mk_const(symbol("pinned"), s), m);
        id = x->get_id();
        t.insert(x);
    }
    // The table's reference keeps the expression and its ID alive.
    ENSURE(t.contains(node_id{id}) && t.get(node_id{id})->get_id() == id);
    t.shrink(0);
    ENSURE(!t.contains(node_id{id}));
    // A recycled ID names a different expression, which inserts normally.
    expr_ref fresh(m.mk_const(symbol("fresh"), s), m);
    t.insert(fresh);
    expr_ref fx(m.mk_app(f, fresh.get()), m);
    t.insert(fx);
    ENSURE(t.check_structure() && count_parents(t, fresh) == 1);
}

static void test_sparse_ids() {
    ast_manager m;
    reg_decl_plugins(m);
    sort_ref s(m.mk_uninterpreted_sort(symbol("S")), m);
    expr_ref_vector unrelated(m);
    for (unsigned i = 0; i < 20000; ++i) unrelated.push_back(m.mk_const(symbol(i), s));
    arena2_table t(m);
    expr_ref x(m.mk_const(symbol("late"), s), m);
    t.insert(x);
    ENSURE(t.size() == 1 && t.capacity() > 20000 && t.check_structure());
}

static void test_quantifier_children() {
    ast_manager m;
    reg_decl_plugins(m);
    sort* b = m.mk_bool_sort();
    symbol name("x");
    expr_ref v(m.mk_var(0, b), m);
    func_decl_ref p(m.mk_func_decl(symbol("p"), b, b), m);
    app_ref term(m.mk_app(p, v.get()), m), pattern(m.mk_pattern(term.get()), m);
    expr* patterns[] = {pattern.get()};
    quantifier_ref q(m.mk_forall(1, &b, &name, v, 0, symbol::null, symbol::null, 1, patterns), m);
    arena2_table t(m);
    insert_dag(t, q);
    ENSURE(arena2::num_children(q) == 2 && t.check_structure());
    ENSURE(count_parents(t, v) == 2 && count_parents(t, pattern) == 1);
    t.shrink(0);
    ENSURE(t.check_structure());
}

static void test_random_rollback() {
    ast_manager m;
    reg_decl_plugins(m);
    sort_ref s(m.mk_uninterpreted_sort(symbol("S")), m);
    func_decl_ref f(m.mk_func_decl(symbol("f"), s, s, s), m);
    expr_ref_vector pool(m);
    for (unsigned i = 0; i < 6; ++i) pool.push_back(m.mk_const(symbol(i), s));
    std::mt19937 random(5);
    for (unsigned i = 0; i < 300; ++i)
        pool.push_back(m.mk_app(f, pool.get(random() % pool.size()), pool.get(random() % pool.size())));
    arena2_table t(m);
    unsigned_vector marks;
    for (unsigned step = 0; step < 400; ++step) {
        switch (random() % 4) {
        case 0: marks.push_back(t.size()); break;
        case 1:
            if (!marks.empty()) { t.shrink(marks.back()); marks.pop_back(); }
            break;
        default: insert_dag(t, pool.get(random() % pool.size())); break;
        }
        ENSURE(t.check_structure());
    }
}

void tst_arena2_table() {
    test_use_lists();
    test_pinning_and_recycling();
    test_sparse_ids();
    test_quantifier_children();
    test_random_rollback();
}
