/*++
Copyright (c) 2026 Microsoft Corporation
--*/
#pragma once
#include "ast/arena2/arena2_rewriter_plugin.h"
#include "ast/datatype_decl_plugin.h"

namespace arena2 {
class datatype_rewriter : public rewriter_plugin {
    rewrite_builder& b;
    datatype::util u;
    bool is(node_id n, decl_kind k) const { return b.is(n, get_family_id(), k); }
public:
    explicit datatype_rewriter(rewrite_builder& builder, params_ref const& p = params_ref()):
        rewriter_plugin(p), b(builder), u(builder.m) {}
    family_id get_family_id() const override { return u.get_family_id(); }
    std::pair<br_status, symbol> reduce(node_id n, node_id& result) override;
    std::pair<br_status, symbol> reduce_eq(node_id lhs, node_id rhs, node_id& result) override;
};
}
