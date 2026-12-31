/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    seq_regex_info_depth.cpp

Abstract:

    Derivatives of a regex by a symbolic element nest ite terms, one per element, so the
    regexes that seq_util::rex::get_info and seq::derive::is_nullable see can be nested
    very deeply. Both have to work without a recursion over the nesting depth.

--*/
#include "ast/arith_decl_plugin.h"
#include "ast/reg_decl_plugins.h"
#include "ast/seq_decl_plugin.h"
#include "ast/rewriter/seq_rewriter.h"
#include "util/debug.h"

static const unsigned depth = 200000;

// The info decides nullability: every branch needs at least one character.
static void tst_known_nullable() {
    ast_manager m;
    reg_decl_plugins(m);
    seq_util u(m);
    arith_util a(m);
    expr_ref x(m.mk_const(symbol("x"), a.mk_int()), m);
    expr_ref r(u.re.mk_to_re(u.str.mk_string(zstring("a"))), m);
    expr_ref b(u.re.mk_concat(u.re.mk_to_re(u.str.mk_string(zstring("b"))), u.re.mk_full_seq(r->get_sort())), m);
    for (unsigned i = 0; i < depth; ++i)
        r = m.mk_ite(m.mk_eq(x, a.mk_int(i)), b, r);
    auto info = u.re.get_info(r);
    ENSURE(info.is_known());
    ENSURE(info.nullable == l_false);
    ENSURE(info.min_length == 1);
    seq_rewriter rw(m);
    ENSURE(m.is_false(rw.is_nullable(r)));
}

// The info leaves nullability open, so is_nullable walks the whole chain and returns the
// chain of conditions: (ite (= x i) (= "" (str.at y i)) ...) down to (= "" y).
static void tst_symbolic_nullable() {
    ast_manager m;
    reg_decl_plugins(m);
    seq_util u(m);
    arith_util a(m);
    expr_ref x(m.mk_const(symbol("x"), a.mk_int()), m);
    expr_ref y(m.mk_const(symbol("y"), u.str.mk_string_sort()), m);
    expr_ref empty(u.str.mk_empty(y->get_sort()), m);
    expr_ref r(u.re.mk_to_re(y), m);
    expr_ref expected(m.mk_eq(empty, y), m);
    for (unsigned i = 0; i < depth; ++i) {
        expr_ref cond(m.mk_eq(x, a.mk_int(i)), m);
        expr_ref at(u.str.mk_at(y, a.mk_int(i)), m);
        r = m.mk_ite(cond, u.re.mk_to_re(at), r);
        expected = m.mk_ite(cond, m.mk_eq(empty, at), expected);
    }
    auto info = u.re.get_info(r);
    ENSURE(info.is_known());
    ENSURE(info.nullable == l_undef);
    seq_rewriter rw(m);
    ENSURE(rw.is_nullable(r) == expected);
}

void tst_seq_regex_info_depth() {
    tst_known_nullable();
    tst_symbolic_nullable();
}
