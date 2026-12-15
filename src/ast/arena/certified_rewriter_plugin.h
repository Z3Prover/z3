/*++
Copyright (c) 2026 Microsoft Corporation

--*/
#pragma once

#include "ast/arena/rewriter_plugin.h"

namespace arena {

class certified_rewriter_plugin : public rewriter_plugin {
protected:
    explicit certified_rewriter_plugin(params_ref const& params = params_ref()): rewriter_plugin(params) {}
public:
    br_status reduce(node_id n, node_id& result) final {
        symbol rule;
        return reduce(n, result, rule);
    }
    br_status reduce_eq(node_id lhs, node_id rhs, node_id& result) final {
        symbol rule;
        return reduce_eq(lhs, rhs, result, rule);
    }
    virtual br_status reduce(node_id n, node_id& result, symbol& rule) = 0;
    virtual br_status reduce_eq_pre(node_id lhs, node_id rhs, node_id& result, symbol& rule) { return BR_FAILED; }
    virtual br_status reduce_eq(node_id lhs, node_id rhs, node_id& result, symbol& rule) { return BR_FAILED; }
};

}
