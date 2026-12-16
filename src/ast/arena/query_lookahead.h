/*++
Copyright (c) 2026 Microsoft Corporation
--*/
#pragma once

#include "ast/arena/query_view.h"
#include "ast/arena/rewriter_plugin.h"
#include <functional>

namespace arena {

class query_lookahead {
public:
    enum class completion { disabled, complete, trial_limit };
    struct result {
        completion status = completion::disabled;
        unsigned trials = 0, accepted = 0, actions = 0, joint = 0, rejected = 0, over_budget = 0, watch_rebuilds = 0;
        uint64_t gates_before = 0, gates_after = 0, freed = 0, created = 0;
    };
    static result run(rewrite_builder& b, arena_params const& params,
                      std::function<rewriter_plugin*(family_id)> const& plugin,
                      std::function<void(std::function<void()> const&)> const& normalize,
                      std::function<void()> const& step, unsigned_vector const& frozen = {});
};

}
