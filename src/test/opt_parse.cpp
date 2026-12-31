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

static void check_lp(char const* input, rational const& expected) {
    ast_manager m;
    reg_decl_plugins(m);
    opt::context ctx(m);
    std::istringstream in(input);
    unsigned_vector handles;
    parse_lp(ctx, in, handles);
    ENSURE(handles.size() == 1);
    expr_ref_vector asms(m);
    ENSURE(ctx.optimize(asms) == l_true);
    arith_util a(m);
    rational lower, upper;
    ENSURE(a.is_numeral(ctx.get_lower(handles[0]), lower));
    ENSURE(a.is_numeral(ctx.get_upper(handles[0]), upper));
    ENSURE(lower == expected);
    ENSURE(upper == expected);
}

// A variable without bounds is non-negative.
static void check_lp_default_bounds() {
    char const* general[] = { "", "General\n x y\n" };
    for (std::string g : general) {
        check_lp(("Maximize\n 3 x + 2 y\nSubject To\n x + y <= 4\n x + 3 y <= 6\n" + g + "End\n").c_str(), rational(12));
        check_lp(("Minimize\n x + y\nSubject To\n x + 2 y >= -10\n" + g + "End\n").c_str(), rational(0));
        // y occurs only in the objective
        check_lp(("Minimize\n x + y\nSubject To\n x >= 2\n" + g + "End\n").c_str(), rational(2));
        // explicit bounds, before and after the section for integers
        check_lp(("Minimize\n x + y\nSubject To\n x + y >= -7\nBounds\n -inf <= x <= 3\n -2 <= y\n" + g + "End\n").c_str(), rational(-7));
        check_lp(("Minimize\n x + y\nSubject To\n x >= -7\n" + g + "Bounds\n -infinity <= x\n y <= 5\nEnd\n").c_str(), rational(-7));
    }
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

    // Leading '-' without space before variable name (issue #12372)
    check_lp(
        "Maximize\n"
        " obj: x1 + 2x2 + 3x3\n"
        "Subject To\n"
        " c1: -x1 + x2 + x3 <= 20\n"
        " c2: x1 - 3x2 + x3 <= 30\n"
        "Bounds\n"
        " 0 <= x1 <= 40\n"
        "End\n",
        rational(405, 2));

    // Leading '+' and compact signed terms without spaces after sign (including uppercase)
    check_lp(
        "Maximize\n"
        " obj: +X1 +2x2 +3x3\n"
        "Subject To\n"
        " c1: -X1 +x2 +x3 <= +20\n"
        " c2: +x1 -3x2 +x3 <= 30\n"
        "Bounds\n"
        " 0 <= x1 <= 40\n"
        " -INF <= x2 <= +INF\n"
        " 0 <= x2 <= +infinity\n"
        "End\n",
        rational(405, 2));

    // Compact terms with a negative zero coefficient
    check_lp(
        "Maximize\n"
        " obj: x\n"
        "Subject To\n"
        " c1: x -0y <= 3\n"
        " c2: x -0.0y <= 4\n"
        "End\n",
        rational(3));

    // A right-hand side without a numeral is a parse error, also at the end of the input
    for (char const* rhs : { "", " +", " + y" }) {
        ast_manager m;
        reg_decl_plugins(m);
        opt::context ctx(m);
        std::istringstream in(std::string("Maximize\n obj: x\nSubject To\n c1: x <=") + rhs);
        unsigned_vector handles;
        bool failed = false;
        try {
            parse_lp(ctx, in, handles);
        }
        catch (z3_exception&) {
            failed = true;
        }
        ENSURE(failed);
    }

    // Indicator constraint arrow '->' and leading '-x' in objective/constraint
    // Max (-x + 2y) = (-x + y) + y <= 4 + 5 = 9 (at x = 1, y = 5)
    check_lp(
        "Maximize\n"
        " -x + 2y\n"
        "Subject To\n"
        " c1: b = 1 -> -x + y <= 4\n"
        " c2: y <= 5\n"
        " c3: b = 1\n"
        "Bounds\n"
        " 0 <= x <= 10\n"
        "Binary\n"
        " b\n"
        "End\n",
        rational(9));
    check_lp_default_bounds();
}
