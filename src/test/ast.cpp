/*++
Copyright (c) 2006 Microsoft Corporation

Module Name:

    tst_ast.cpp

Abstract:

    Test AST module

Author:

    Leonardo de Moura (leonardo) 2006-09-29.

Revision History:

--*/
#include "ast/ast.h"
#include "ast/ast_lt.h"
#include "ast/ast_translation.h"
#include "ast/ast_smt2_pp.h"
#include "ast/arith_decl_plugin.h"
#include "ast/array_decl_plugin.h"
#include "ast/bv_decl_plugin.h"
#include "ast/finite_set_decl_plugin.h"
#include "ast/polymorphism_util.h"
#include "ast/reg_decl_plugins.h"
#include <sstream>

static void tst1() {
    ast_manager m;
    
    family_id fid = m.get_basic_family_id();

    sort_ref b(m.mk_bool_sort(), m);
    expr_ref a(m.mk_const(symbol("a"), b.get()), m);
    expr_ref c(m.mk_const(symbol("c"), b.get()), m);
    expr_ref i1(m.mk_app(fid, OP_AND, a.get(), c.get()), m);
    expr_ref i2(m.mk_app(fid, OP_AND, a.get(), c.get()), m);
    expr_ref i3(m.mk_app(fid, OP_OR, a.get(), c.get()), m);
    ENSURE(i1.get() == i2.get());
    ENSURE(i1.get() != i3.get());

    // TODO use smart pointers to track references
//     ast_manager m;
//     ast_ref<numeral_ast> n1(m.mk_numeral(rational(2,3)), m);
//     ast_ref<numeral_ast> n2(m.mk_numeral(rational(2,3)), m);
//     ENSURE(n1 == n2);
//     ast_ref<numeral_ast> n3(m.mk_numeral(rational(1,2)), m);
//     ENSURE(n1 != n3);
//     ast_ref<var_ast> v1 (m.mk_var(1), m);
//     ast_ref<var_ast> v2 (m.mk_var(2), m);
//     ast_ref<var_ast> v3 (m.mk_var(1), m);
//     ENSURE(v1 != v2);
//     ENSURE(v1 == v3);
//     TRACE(ast, tout << "resetting v1\n";);
//     v1.reset();
//     TRACE(ast, tout << "overwriting v3\n";);
//     v3 = v2;

//     ast_ref<type_decl_ast> t1(m.mk_type_decl(symbol("int"), 0), m);
//     ast_ref<type_ast> i(m.mk_type(t1.get(), 0, 0), m);

//     ast_ref<const_decl_ast> foo_decl(m.mk_const_decl(symbol("foo"), i.get(), i.get()), m);
//     ast_ref<const_decl_ast> x_decl(m.mk_const_decl(symbol("x"), i.get()), m);

//     ast_ref<const_ast> x(m.mk_const(x_decl.get()), m);
//     ast_ref<const_ast> foo_x(m.mk_const(foo_decl.get(), x.get()), m);
//     ast_ref<const_ast> foo_foo_x(m.mk_const(foo_decl.get(), foo_x.get()), m);
//     ast_ref<const_ast> foo_foo_x2(m.mk_const(foo_decl.get(), m.mk_const(foo_decl.get(), m.mk_const(x_decl.get()))), m);
//     ENSURE(foo_foo_x2 == foo_foo_x);
}

static void tst2() {
//     ast_manager m;
//     ast_vector<ast> m_nodes(m);

//     m_nodes.push_back(m.mk_var(1));
//     m_nodes.push_back(m.mk_numeral(rational(1,2)));
//     m_nodes.push_back(m.mk_var(2));
//     m_nodes[1] = m.mk_var(3);
//     ENSURE(m_nodes[1]->kind() == AST_VAR);
//     ENSURE(m_nodes.get(1)->kind() == AST_VAR);
//     m_nodes.pop_back();
//     ENSURE(m_nodes.size() == 2);
//     ENSURE(!m_nodes.empty());
//     m_nodes.set(1, m.mk_var(4));
//     ENSURE(&(m_nodes.get_manager()) == &m);
}

static void tst3() {
//     ast_manager m;
//     ast_ref<> n(m.mk_var(1), m);
//     n = m.mk_var(1);
//     TRACE(ast, tout << n->get_id() << "\n";);
}

static void tst4() {
//     ast_manager m;
//     ast_ref<> n1(m.mk_var(1), m);
//     ast_ref<> n2(m.mk_var(2), m);
//     ast_ref<> n3(m.mk_var(3), m);
//     weak_memoize<int> wm1;
// #ifdef Z3DEBUG
//     int r;
// #endif
//     ENSURE(!wm1.find(n1, r));
//     wm1.insert(n2, 10);
//     ENSURE(!wm1.find(n1, r));
//     ENSURE(wm1.find(n2, r) && r == 10);
//     wm1.insert(n2, 20);
//     ENSURE(!wm1.find(n1, r));
//     ENSURE(wm1.find(n2, r) && r == 20);
//     wm1.insert(n1, 0);
//     ENSURE(wm1.find(n1, r) && r == 0);
//     ENSURE(wm1.find(n2, r) && r == 20);
}

static void tst5() {
    ast_manager m;
    sort_ref b(m.mk_bool_sort(), m);
    expr_ref a1(m.mk_const(symbol("a1"), b.get()), m);
    expr_ref a2(m.mk_const(symbol("a2"), b.get()), m);
    expr_array arr1;
    expr_array arr2;
    expr_array arr3;
    m.push_back(arr1, a1);
    m.push_back(arr1, a2);
    m.pop_back(arr1, arr2);
    m.set(arr2, 0, a2, arr3);
    ENSURE(m.size(arr1) == 2);
    ENSURE(m.size(arr2) == 1);
    ENSURE(m.size(arr3) == 1);
    ENSURE(m.get(arr1, 0) == a1);
    ENSURE(m.get(arr1, 1) == a2);
    ENSURE(m.get(arr2, 0) == a1);
    ENSURE(m.get(arr3, 0) == a2);
    m.del(arr1);
    m.del(arr2);
    m.del(arr3);
}


struct foo {
    unsigned       m_id; 
    unsigned short m_ref_count;
    unsigned char  m_kind;
    unsigned char  m_arity;
    bool           m_val1:1;
    bool           m_val2:1;
};

static void tst_smt2_format_order(char const* name, unsigned arity) {
    ast_manager m;
    reg_decl_plugins(m);
    sort* b = m.mk_bool_sort();
    expr_ref a(m.mk_const(symbol("a"), b), m);
    expr_ref c(m.mk_const(symbol("c"), b), m);
    sort* domain[] = { b, b };
    expr* args[] = { a, c };
    func_decl_ref decl(m.mk_func_decl(symbol(name), arity, domain, b), m);
    expr_ref e(m.mk_app(decl, arity, args), m);
    smt2_pp_environment_dbg env(m);
    params_ref p;
    format_ns::format_ref result(format_ns::fm(m));
    sbuffer<symbol> var_names;
    mk_smt2_format(e, env, p, 0, nullptr, result, var_names);

    app* composed = to_app(result->get_arg(1));
    app* heading = to_app(composed->get_arg(0));
    app* body = to_app(composed->get_arg(1));
    app* elements = to_app(body->get_arg(0));
    app* rest = to_app(elements->get_arg(strlen(name) > 16 ? 0 : 2));
    app* close = to_app(elements->get_arg(elements->get_num_args() - 1));
    ENSURE(heading->get_id() < rest->get_id());
    ENSURE(heading->get_id() < body->get_id());
    ENSURE(rest->get_id() < close->get_id());

    std::ostringstream out;
    ast_smt2_pp(out, e, env);
    std::string expected = std::string("(") + name + " a" + (arity == 2 ? " c)" : ")");
    ENSURE(out.str() == expected);
}

static void tst_clause_event_arities() {
    proof* (ast_manager::*const constructors[])(proof*, expr*) = {
        &ast_manager::mk_assumption_add,
        &ast_manager::mk_lemma_add,
        &ast_manager::mk_th_assumption_add,
        &ast_manager::mk_th_lemma_add
    };
    for (auto constructor : constructors) {
        for (bool certified_first : { false, true }) {
            ast_manager m(ast_config{PGM_ENABLED});
            expr_ref fact(m.mk_true(), m);
            proof_ref certificate(m.mk_asserted(fact), m);
            proof_ref_vector events(m);
            for (unsigned i = 0; i < 4; ++i) {
                bool certified = certified_first != (i % 2 != 0);
                proof* pr = certified ? certificate.get() : nullptr;
                proof_ref event((m.*constructor)(pr, fact), m);
                unsigned arity = certified ? 2 : 1;
                ENSURE(event->get_num_args() == arity);
                ENSURE(event->get_decl()->get_arity() == arity);
                ENSURE(event->get_arg(arity - 1) == fact);
                ENSURE(event->get_decl()->get_domain(arity - 1) == m.mk_bool_sort());
                if (certified) {
                    ENSURE(event->get_arg(0) == certificate);
                    ENSURE(event->get_decl()->get_domain(0) == certificate->get_sort());
                }
                if (i >= 2)
                    ENSURE(event->get_decl() == events.get(i - 2)->get_decl());
                events.push_back(event);
            }
        }
    }
}

static void tst_bv_recognizers() {
    bv_recognizers recognizers;
    for (bool extra_family : { false, true }) {
        ast_manager m;
        if (extra_family)
            m.mk_family_id("extra");
        reg_decl_plugins(m);
        bv_util bv(m);
        arith_util arith(m);
        expr_ref numeral(bv.mk_numeral(rational(3), 8), m);
        expr_ref sum(bv.mk_bv_add(numeral, numeral), m);
        expr_ref extract(bv.mk_extract(3, 0, sum), m);
        expr_ref integer(arith.mk_int(3), m);
        rational value;
        unsigned width;
        ENSURE(recognizers.is_numeral(numeral, value, width));
        ENSURE(value == 3 && width == 8);
        ENSURE(recognizers.is_bv_add(sum));
        ENSURE(recognizers.is_extract(extract));
        ENSURE(recognizers.is_bv_sort(extract->get_sort()));
        ENSURE(!recognizers.is_numeral(integer));
        ENSURE(!recognizers.is_bv_sort(integer->get_sort()));
    }
}

static void tst_polymorphic_roots() {
    for (bool direct_first : { false, true }) {
        ast_manager m;
        sort_ref a(m.mk_type_var(symbol("A")), m);
        sort_ref c(m.mk_type_var(symbol("C")), m);
        sort* domain = a;
        func_decl_ref root(m.mk_func_decl(symbol("f"), 1, &domain, a), m);
        domain = c;
        func_decl_ref intermediate(m.instantiate_polymorphic(root, 1, &domain, c), m);
        ENSURE(m.poly_root(intermediate) == root);
        func_decl_ref same(m.instantiate_polymorphic(intermediate, 1, &domain, c), m);
        ENSURE(same == intermediate);
        ENSURE(m.poly_root(intermediate) == root);

        domain = m.mk_bool_sort();
        func_decl_ref direct(m), chained(m);
        if (direct_first) {
            direct = m.instantiate_polymorphic(root, 1, &domain, domain);
            chained = m.instantiate_polymorphic(intermediate, 1, &domain, domain);
        }
        else {
            chained = m.instantiate_polymorphic(intermediate, 1, &domain, domain);
            ENSURE(m.poly_root(chained) == root);
            direct = m.instantiate_polymorphic(root, 1, &domain, domain);
        }
        ENSURE(direct == chained);
        ENSURE(m.poly_root(chained) == root);
    }
}

static void tst_substitution_sort_size() {
    ast_manager m;
    reg_decl_plugins(m);
    array_util arrays(m);
    finite_set_util sets(m);
    arith_util arith(m);
    bv_util bv(m);
    sort_ref a(m.mk_type_var(symbol("A")), m);
    sort_ref b(m.mk_bool_sort(), m);
    // Nothing else has created the resulting sort, so its size comes from the substitution.
    auto size_of = [&](sort* poly, sort* arg) {
        sort_ref s(poly, m), t(arg, m);
        polymorphism::substitution sub(m);
        sub.insert(a, t);
        return sub(s)->get_num_elements();
    };
    auto is_16 = [](sort_size const& sz) { return sz.is_finite() && sz.size() == 16; };
    ENSURE(is_16(size_of(arrays.mk_array_sort(b, a), bv.mk_sort(2))));
    ENSURE(is_16(size_of(arrays.mk_array_sort(a, b), bv.mk_sort(2))));
    ENSURE(is_16(size_of(arrays.mk_array_sort(b, arrays.mk_array_sort(b, a)), b)));
    ENSURE(is_16(size_of(sets.mk_finite_set_sort(a), bv.mk_sort(2))));
    ENSURE(size_of(arrays.mk_array_sort(b, a), bv.mk_sort(64)).is_very_big());
    ENSURE(size_of(arrays.mk_array_sort(b, a), arith.mk_int()).is_infinite());
}

static void tst_sort_name_collision() {
    ast_manager m;
    reg_decl_plugins(m);
    arith_util arith(m);
    sort_ref_vector builtins(m);
    builtins.push_back(m.mk_bool_sort());
    builtins.push_back(arith.mk_int());
    builtins.push_back(arith.mk_real());
    for (sort* builtin : builtins) {
        sort_ref user(m.mk_uninterpreted_sort(builtin->get_name()), m);
        ENSURE(builtin != user);
        ENSURE(!lt(builtin, builtin));
        ENSURE(!lt(user, user));
        ENSURE(lt(builtin, user) != lt(user, builtin));
        ENSURE(lt(builtin, user) == (builtin->get_family_id() < user->get_family_id()));
    }
}

static void tst_ignore_binder_names() {
    for (bool ignore_names : { false, true }) {
        ast_manager m(ast_config{PGM_DISABLED, false, ignore_names});
        reg_decl_plugins(m);
        sort* s = m.mk_bool_sort();
        symbol x("x"), y("y");
        expr_ref body(m.mk_var(0, s), m);
        for (quantifier_kind k : { forall_k, exists_k, lambda_k }) {
            quantifier_ref q1(m.mk_quantifier(k, 1, &s, &x, body), m);
            quantifier_ref q2(m.mk_quantifier(k, 1, &s, &y, body), m);
            ENSURE((q1 == q2) == ignore_names);
            ENSURE(q2->get_decl_name(0) == (ignore_names ? x : y));
            m.compact_memory();
            quantifier_ref q3(m.mk_quantifier(k, 1, &s, &y, body), m);
            ENSURE(q2 == q3);

            ast_manager copy(m);
            ast_translation tr(m, copy);
            quantifier_ref c1(tr(q1.get()), copy);
            expr_ref copied_body(tr(body.get()), copy);
            sort* copied_sort = copied_body->get_sort();
            quantifier_ref c2(copy.mk_quantifier(k, 1, &copied_sort, &y, copied_body), copy);
            ENSURE((c1 == c2) == ignore_names);
        }

        quantifier_ref q(m.mk_forall(1, &s, &x, body), m);
        quantifier_ref exists(m.mk_exists(1, &s, &y, body), m);
        expr_ref negated(m.mk_not(body), m);
        quantifier_ref different_body(m.mk_forall(1, &s, &y, negated), m);
        quantifier_ref weight(m.mk_forall(1, &s, &y, body, 2), m);
        quantifier_ref qid(m.mk_forall(1, &s, &y, body, 0, symbol("qid")), m);
        quantifier_ref skid(m.mk_forall(1, &s, &y, body, 0, symbol(), symbol("skid")), m);
        ENSURE(q != exists && q != different_body && q != weight && q != qid && q != skid);
        arith_util arith(m);
        sort* integer = arith.mk_int();
        quantifier_ref different_sort(m.mk_forall(1, &integer, &y, m.mk_true()), m);
        quantifier_ref unused(m.mk_forall(1, &s, &x, m.mk_true()), m);
        ENSURE(unused != different_sort);

        func_decl_ref f(m.mk_func_decl(symbol("f"), 1, &s, s), m);
        func_decl_ref g(m.mk_func_decl(symbol("g"), 1, &s, s), m);
        expr_ref fx(m.mk_app(f.get(), body.get()), m);
        expr_ref gx(m.mk_app(g.get(), body.get()), m);
        expr_ref pattern1(m.mk_pattern(to_app(fx)), m);
        expr_ref pattern2(m.mk_pattern(to_app(gx)), m);
        expr* patterns1[] = { pattern1 };
        expr* patterns2[] = { pattern2 };
        quantifier_ref p1(m.mk_forall(1, &s, &x, fx, 0, symbol(), symbol(), 1, patterns1), m);
        quantifier_ref p2(m.mk_forall(1, &s, &y, fx, 0, symbol(), symbol(), 1, patterns2), m);
        expr* no_patterns[] = { fx };
        quantifier_ref no_pattern(m.mk_forall(1, &s, &y, fx, 0, symbol(), symbol(), 0, nullptr, 1, no_patterns), m);
        quantifier_ref no_annotation(m.mk_forall(1, &s, &x, fx), m);
        ENSURE(p1 != p2 && p1 != no_annotation && no_pattern != no_annotation);
    }
}

void tst_ast() {
    TRACE(ast, 
          tout << "sizeof(ast):  " << sizeof(ast) << "\n";
          tout << "sizeof(expr): " << sizeof(expr) << "\n";
          tout << "sizeof(app): " << sizeof(app) << "\n";
          );
    TRACE(ast, tout << "sizeof(foo): " << sizeof(foo) << "\n";);
    tst1();
    tst2();
    tst3();
    tst4();
    tst5();
    tst_smt2_format_order("f", 1);
    tst_smt2_format_order("f", 2);
    tst_smt2_format_order("long_function_name", 1);
    tst_smt2_format_order("long_function_name", 2);
    tst_clause_event_arities();
    tst_bv_recognizers();
    tst_polymorphic_roots();
    tst_substitution_sort_size();
    tst_sort_name_collision();
    tst_ignore_binder_names();
}
