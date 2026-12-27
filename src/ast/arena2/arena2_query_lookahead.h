/*++
Copyright (c) 2026 Microsoft Corporation
--*/
#pragma once

#include "ast/arena2/arena2_query_view.h"
#include "ast/arena2/arena2_rewriter_plugin.h"
#include <functional>

namespace arena2 {

class query_lookahead {
public:
    enum class completion { disabled, complete, trial_limit };
    struct result {
        completion status = completion::disabled;
        unsigned trials = 0, accepted = 0, actions = 0, joint = 0, rejected = 0, over_budget = 0, watch_rebuilds = 0;
        // Winners whose replay did not reproduce the trial (declined and rolled back).
        unsigned fallback = 0;
        // Trials normalized by a whole-query sweep because the committed query was no fixpoint.
        unsigned sweeps = 0;
        // Rejected candidates not retried because no commit touched them since.
        unsigned waiting = 0;
        // fanout: follow-up sites skipped because they have more users than a chain may visit.
        unsigned fanout = 0;
        uint64_t gates_before = 0, gates_after = 0, freed = 0, created = 0;
    };
    static result run(rewrite_builder& b, arena_params const& params,
                      std::function<rewriter_plugin*(family_id)> const& plugin,
                      std::function<void(std::function<void()> const&, rewrite_arena::checkpoint const*)> const& normalize,
                      std::function<void()> const& step, unsigned_vector const& frozen = {});
private:
    static result run_local(rewrite_builder& b, arena_params const& params,
                            std::function<rewriter_plugin*(family_id)> const& plugin,
                            std::function<void(std::function<void()> const&, rewrite_arena::checkpoint const*)> const& normalize,
                            std::function<void()> const& step);
};

}
