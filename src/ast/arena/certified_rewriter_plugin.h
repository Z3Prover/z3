/*++
Copyright (c) 2026 Microsoft Corporation

--*/
#pragma once

#include "ast/arena/rewriter_plugin.h"
#include "ast/arena/certified_rewrite_builder.h"

namespace arena {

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
