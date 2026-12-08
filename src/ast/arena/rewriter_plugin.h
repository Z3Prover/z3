/*++
Copyright (c) 2026 Microsoft Corporation

--*/
#pragma once

#include "ast/arena/rewrite_builder.h"
#include "util/params.h"

namespace arena {

class rewriter_plugin {
protected:
    scoped_ptr<params_ref> m_params;
    explicit rewriter_plugin(params_ref const& params = params_ref()): m_params(alloc(params_ref, params)) {}
public:
    virtual ~rewriter_plugin() = default;
    // Called before a top-level rewrite; true requests lazy cache invalidation.
    virtual bool prepare(rewrite_arena_bridge&) { return false; }
    virtual family_id get_family_id() const = 0;
    virtual br_status reduce(node_id n, node_id& result) = 0;
    virtual br_status reduce_eq(node_id lhs, node_id rhs, node_id& result) { return BR_FAILED; }
    virtual void updt_params(params_ref const& params) { m_params = alloc(params_ref, params); }
};

}
