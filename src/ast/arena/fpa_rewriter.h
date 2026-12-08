/*++
Copyright (c) 2026 Microsoft Corporation
--*/
#pragma once
#include "ast/arena/rewriter_plugin.h"
#include "ast/fpa_decl_plugin.h"

namespace arena {
class fpa_rewriter : public rewriter_plugin {
    rewrite_builder& b;
    fpa_util u;
    bool literal(node_id n, mpf& value);
    bool rounding(node_id n, mpf_rounding_mode& value) const;
    node_id number(mpf const& value);
public:
    explicit fpa_rewriter(rewrite_builder& builder, params_ref const& p = params_ref()):
        rewriter_plugin(p), b(builder), u(builder.m) {}
    family_id get_family_id() const override { return u.get_family_id(); }
    br_status reduce(node_id n, node_id& result) override;
    br_status reduce_eq(node_id lhs, node_id rhs, node_id& result) override;
};
}
