/*++
Copyright (c) 2026 Microsoft Corporation
--*/
#pragma once

#include "ast/arena2/arena2_rewriter.h"
#include "ast/arena2/arena2_assertion_bridge.h"

namespace arena2 {

class value_propagator {
    struct imp;
public:
    struct statistics {
        unsigned substitutions = 0, rewrites = 0, facts = 0;
        uint64_t visits = 0, user_visits = 0;
    };
    // All assertions must be active, ground and quantifier-free. Internal
    // templates may be appended; only the original slots need publication.
    // Returns a contradictory assertion slot, or assertion_bridge::none.
    static unsigned run(rewrite_arena& a, assertion_bridge& assertions,
                        arena_rewriter& rewriter, params_ref const& params, statistics& stats);
};

}
