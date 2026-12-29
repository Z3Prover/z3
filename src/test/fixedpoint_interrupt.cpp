/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    fixedpoint_interrupt.cpp

Abstract:

    A query of a fixedpoint object stops at its resource limit. The next query
    of the same object has to be answered from the rules of the object.

--*/

#include "api/z3.h"
#include "util/debug.h"

namespace {

    // P(3) is the only fact: q3 is reachable and q9 is not.
    char const* problem =
        "(declare-rel P (Int))"
        "(declare-rel q3 ())"
        "(declare-rel q9 ())"
        "(declare-var x Int)"
        "(rule (P 3))"
        "(rule (=> (and (P x) (= x 3)) q3))"
        "(rule (=> (and (P x) (= x 9)) q9))"
        "(query q3)"
        "(query q9)";

    enum query { q3 = 0, q9 = 1 };

    Z3_lbool expected(query q) { return q == q3 ? Z3_L_TRUE : Z3_L_FALSE; }

    void set_params(Z3_context ctx, Z3_fixedpoint fp, char const* engine, unsigned rlimit) {
        Z3_params p = Z3_mk_params(ctx);
        Z3_params_inc_ref(ctx, p);
        Z3_params_set_symbol(ctx, p, Z3_mk_string_symbol(ctx, "engine"), Z3_mk_string_symbol(ctx, engine));
        Z3_params_set_uint(ctx, p, Z3_mk_string_symbol(ctx, "rlimit"), rlimit);
        Z3_fixedpoint_set_params(ctx, fp, p);
        Z3_params_dec_ref(ctx, p);
    }

    // The first query runs under the limit, the second one without a limit.
    // Returns false if the limit stopped the first query.
    bool tst_limit(Z3_context ctx, char const* engine, unsigned limit, query first, query second) {
        Z3_fixedpoint fp = Z3_mk_fixedpoint(ctx);
        Z3_fixedpoint_inc_ref(ctx, fp);
        Z3_ast_vector queries = Z3_fixedpoint_from_string(ctx, fp, problem);
        ENSURE(Z3_get_error_code(ctx) == Z3_OK);
        Z3_ast_vector_inc_ref(ctx, queries);

        set_params(ctx, fp, engine, limit);
        Z3_lbool r = Z3_fixedpoint_query(ctx, fp, Z3_ast_vector_get(ctx, queries, first));
        ENSURE(r == Z3_L_UNDEF || r == expected(first));

        set_params(ctx, fp, engine, 0);
        ENSURE(Z3_fixedpoint_query(ctx, fp, Z3_ast_vector_get(ctx, queries, second)) == expected(second));

        Z3_ast_vector_dec_ref(ctx, queries);
        Z3_fixedpoint_dec_ref(ctx, fp);
        return r != Z3_L_UNDEF;
    }

    void tst_engine(char const* engine) {
        Z3_config cfg = Z3_mk_config();
        Z3_context ctx = Z3_mk_context(cfg);
        Z3_del_config(cfg);
        // a query that stops at its limit reports an error
        Z3_set_error_handler(ctx, [](Z3_context, Z3_error_code) {});

        // Every limit from 1 up to the one at which the query for q9 completes. The preprocessing
        // of the rules is enough to answer it, so the limits also stop this part of the query for q3.
        unsigned limit = 1;
        while (!tst_limit(ctx, engine, limit, q9, q3))
            ++limit;
        ENSURE(limit > 1);
        for (unsigned i = 1; i <= limit; ++i)
            tst_limit(ctx, engine, i, q3, q9);

        Z3_del_context(ctx);
    }
}

void tst_fixedpoint_interrupt() {
    tst_engine("spacer");
    tst_engine("bmc");
}
