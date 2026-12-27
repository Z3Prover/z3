/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    arena2_certified_rewriter_plugin.h

Abstract:

    Interface of certified rewriter plugins for arena2_rewriter. Port step E
    (ARENA2_PLAN.md 6.3) replaces it with the port of certified_rewriter_plugin.h,
    which adds certified_options from the certified rewrite builder.

--*/
#pragma once

#include "ast/arena2/arena2_rewriter_plugin.h"

namespace arena2 {

class certified_rewriter_plugin : public rewriter_plugin {
protected:
    explicit certified_rewriter_plugin(params_ref const& params = params_ref()): rewriter_plugin(params) {}
public:
    virtual std::pair<br_status, symbol> reduce_eq_pre(node_id lhs, node_id rhs, node_id& result) {
        return {BR_FAILED, symbol::null};
    }
};

}
