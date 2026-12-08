/*++
Copyright (c) 2026 Microsoft Corporation
--*/
#pragma once
#include "ast/arena/rewriter_plugin.h"
#include "ast/ff_decl_plugin.h"

namespace arena {
class ff_rewriter : public rewriter_plugin {
    rewrite_builder& b;
    ff_util u;
    bool literal(node_id n, rational& value) const;
    node_id number(rational const& value, sort* s);
public:
    explicit ff_rewriter(rewrite_builder& builder, params_ref const& p = params_ref()):
        rewriter_plugin(p), b(builder), u(builder.m) {}
    family_id get_family_id() const override { return u.get_fid(); }
    br_status reduce(node_id n, node_id& result) override;
    br_status reduce_eq(node_id lhs, node_id rhs, node_id& result) override;
};
}
