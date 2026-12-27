/*++
Copyright (c) 2026 Microsoft Corporation
--*/
#pragma once
#include "ast/arena/certified_rewriter_plugin.h"
#include "ast/arena/pb_rewriter.h"

namespace arena {
class certified_pb_rewriter : public certified_rewriter_plugin {
    rewrite_builder& b;
    pb_util u;
    pb_rewriter native;
public:
    certified_pb_rewriter(rewrite_builder& builder, params_ref const& params):
        certified_rewriter_plugin(params), b(builder), u(builder.m), native(builder, params) {}
    family_id get_family_id() const override { return u.get_family_id(); }
    std::pair<br_status, symbol> reduce(node_id n, node_id& result) override;
};
}
