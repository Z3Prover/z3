/*++
Copyright (c) 2026 Microsoft Corporation
--*/
#pragma once

#include "ast/arena2/arena2_rewriter.h"
#include "ast/arena2/arena2_assertion_bridge.h"
#include "ast/arena2/arena2_query_view.h"

namespace arena2 {

class context_solver {
    struct imp;
public:
    struct statistics {
        unsigned accepted = 0, rejected = 0, limited = 0, contexts = 0, equations = 0;
        uint64_t visits = 0;
        query_cost before, after;
    };
    static void get_param_descrs(param_descrs& r);
    // Retains guards and frozen assertion versions; rejects growth in any cost component.
    static void run(rewrite_arena& a, assertion_bridge& assertions, arena_rewriter& rewriter,
                    unsigned first, params_ref const& params, statistics& stats);
};

}
