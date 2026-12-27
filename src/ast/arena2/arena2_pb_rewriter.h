/*++
Copyright (c) 2026 Microsoft Corporation
--*/
#pragma once
#include "ast/arena2/arena2_rewriter_plugin.h"
#include "ast/pb_decl_plugin.h"

namespace arena2 {
class pb_rewriter : public rewriter_plugin {
    rewrite_builder& b;
    pb_util u;
public:
    explicit pb_rewriter(rewrite_builder& builder, params_ref const& p = params_ref()):
        rewriter_plugin(p), b(builder), u(builder.m) {}
    family_id get_family_id() const override { return u.get_family_id(); }
    std::pair<br_status, symbol> reduce(node_id n, node_id& result) override;
};
}
