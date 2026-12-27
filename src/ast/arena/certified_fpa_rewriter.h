/*++
Copyright (c) 2026 Microsoft Corporation
--*/
#pragma once
#include "ast/arena/certified_rewriter_plugin.h"
#include "ast/arena/fpa_rewriter.h"

namespace arena {
class certified_fpa_rewriter : public certified_rewriter_plugin {
    rewrite_builder& b;
    fpa_util u;
    fpa_rewriter native;
    br_status rewrite(node_id lhs, node_id rhs, bool equality, node_id& result, symbol& rule);
public:
    certified_fpa_rewriter(rewrite_builder& builder, params_ref const& params):
        certified_rewriter_plugin(params), b(builder), u(builder.m), native(builder, params) {}
    family_id get_family_id() const override { return u.get_family_id(); }
    std::pair<br_status, symbol> reduce(node_id n, node_id& result) override {
        symbol rule;
        auto br = rewrite(n, {}, false, result, rule);
        return {br, rule};
    }
    std::pair<br_status, symbol> reduce_eq(node_id lhs, node_id rhs, node_id& result) override {
        symbol rule;
        auto br = rewrite(lhs, rhs, true, result, rule);
        return {br, rule};
    }
};
}
