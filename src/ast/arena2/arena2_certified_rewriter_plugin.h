/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    arena2_certified_rewriter_plugin.h

Abstract:

    Interface of certified rewriter plugins for arena2_rewriter; the arena2 port of
    arena/certified_rewriter_plugin.h (ARENA2_PLAN.md 19.5, N5.2). Plugins cache the
    certified_options passed to the kernels and refresh them at operation boundaries.

--*/
#pragma once

#include "ast/arena2/arena2_rewriter_plugin.h"
#include "ast/arena2/arena2_certified_rewrite_builder.h"

namespace arena2 {

class certified_rewriter_plugin : public rewriter_plugin {
protected:
    certified_options m_options;
    explicit certified_rewriter_plugin(params_ref const& params = params_ref()):
        rewriter_plugin(params), m_options(*m_params) {}
public:
    bool prepare(rewrite_arena_bridge&) override { m_options = certified_options(*m_params); return false; }
    void updt_params(params_ref const& params) override {
        rewriter_plugin::updt_params(params);
        m_options = certified_options(*m_params);
    }
    virtual std::pair<br_status, symbol> reduce_eq_pre(node_id lhs, node_id rhs, node_id& result) {
        return {BR_FAILED, symbol::null};
    }
};

}
