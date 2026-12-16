/*++
Copyright (c) 2026 Microsoft Corporation

--*/
#pragma once

#include "ast/arena/rewrite_builder.h"
#include "util/params.h"
#include <optional>

namespace arena {

class rewriter_plugin {
protected:
    scoped_ptr<params_ref> m_params;
    std::optional<arena_params> m_arena_params;
    explicit rewriter_plugin(params_ref const& params = params_ref()):
        m_params(alloc(params_ref, params)), m_arena_params(std::in_place, *m_params) {}
public:
    using candidate_ids = sbuffer<unsigned, 4>;
    virtual ~rewriter_plugin() = default;
    // Called before a top-level rewrite; true requests lazy cache invalidation.
    virtual bool prepare(rewrite_arena_bridge&) { return false; }
    virtual family_id get_family_id() const = 0;
    virtual br_status reduce(node_id n, node_id& result) = 0;
    virtual br_status reduce_eq(node_id lhs, node_id rhs, node_id& result) { return BR_FAILED; }
    // Stable rule IDs are replayed against the original node after trial rollback.
    // Matching is read-only; application only constructs nodes, without changing plugin state or existing nodes.
    virtual void get_candidates(node_id, candidate_ids&) const {}
    virtual bool apply_candidate(node_id, unsigned, node_id&, symbol&) { return false; }
    virtual void updt_params(params_ref const& params) {
        scoped_ptr<params_ref> updated(alloc(params_ref, params));
        m_arena_params.emplace(*updated);
        m_params = updated.detach();
    }
};

}
