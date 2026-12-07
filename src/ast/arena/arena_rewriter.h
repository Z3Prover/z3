/*++
Copyright (c) 2026 Microsoft Corporation

--*/
#pragma once

#include "ast/arena/rewrite_arena.h"
#include "util/params.h"

namespace arena {

class rewriter_plugin;
class certified_rewriter_plugin;

class arena_rewriter {
    struct imp;
    scoped_ptr<imp> m_imp;
public:
    explicit arena_rewriter(rewrite_arena& arena, params_ref const& params = params_ref());
    ~arena_rewriter();
    arena_rewriter(arena_rewriter const&) = delete;
    arena_rewriter& operator=(arena_rewriter const&) = delete;
    // Takes ownership, including on failure; duplicate or unknown families are rejected.
    void register_plugin(rewriter_plugin* plugin);
    void register_certified_plugin(certified_rewriter_plugin* plugin);
    rewrite_arena::node_id rewrite(rewrite_arena::node_id root);
    void updt_params(params_ref const& params);
    unsigned num_steps() const;
};

}
