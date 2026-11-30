/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    opt_parse.cpp

Abstract:

    Tests for optimization input parsing.

--*/

#include "opt/opt_context.h"
#include "opt/opt_parse.h"
#include "ast/arith_decl_plugin.h"
#include "ast/reg_decl_plugins.h"
#include <sstream>

static void check_wcnf(char const* input, char const* expected, unsigned hard_count, bool x_value) {
    ast_manager m;
    reg_decl_plugins(m);
    opt::context ctx(m);
    std::istringstream in(input);
    unsigned_vector handles;
    parse_wcnf(ctx, in, handles);
    ENSURE(ctx.get_hard_constraints().size() == hard_count);
    ENSURE(handles.size() == 1);
    expr_ref_vector asms(m);
    ENSURE(ctx.optimize(asms) == l_true);
    arith_util a(m);
    rational lower, upper;
    ENSURE(a.is_numeral(ctx.get_lower(handles[0]), lower));
    ENSURE(a.is_numeral(ctx.get_upper(handles[0]), upper));
    ENSURE(lower == rational(expected));
    ENSURE(upper == lower);
    model_ref model;
    ctx.get_model(model);
    ENSURE(model);
    expr_ref x(m.mk_const(symbol(1u), m.mk_bool_sort()), m);
    ENSURE(x_value ? model->is_true(x) : model->is_false(x));
}

void tst_opt_parse() {
    check_wcnf("p wcnf 1 2 100\n10 1 0\n4294967297 -1 0\n", "10", 1, false);
    check_wcnf("p wcnf 1 2 4294967297\n10 1 0\n5 -1 0\n", "5", 0, true);
    check_wcnf("10 1 0\n4294967297 -1 0\n", "10", 0, false);
    check_wcnf("p wcnf 1 2\r\n10 1 0\n4294967295 -1 0\n", "10", 0, false);
    check_wcnf("p wcnf 1 2 18446744073709551616\n"
               "18446744073709551615 1 0\n18446744073709551614 -1 0\n",
               "18446744073709551614", 0, true);
    check_wcnf("p wcnf 1 3 4294967296\n"
               "4294967296 1 0\n4294967297 1 0\n5 -1 0\n",
               "5", 2, true);
    check_wcnf("h 1 0\n4294967297 -1 0\n", "4294967297", 1, true);
    check_wcnf("h 1 0\n4294967295 -1 0\n4294967294 -1 0\n", "8589934589", 1, true);
}
