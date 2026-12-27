/*++
Copyright (c) 2026 Microsoft Corporation
--*/
#pragma once
#include "ast/arena2/arena2_rewriter_plugin.h"
#include "ast/finite_set_decl_plugin.h"

namespace arena2 {
class finite_set_rewriter : public rewriter_plugin {
    rewrite_builder& b;
    finite_set_util u;
    bool is(node_id n, decl_kind k) const { return b.is(n, get_family_id(), k); }
    node_id mk(decl_kind k, argument_view args) { return b.mk(get_family_id(), k, args); }
    node_id empty(sort* s);
public:
    explicit finite_set_rewriter(rewrite_builder& builder, params_ref const& p = params_ref()):
        rewriter_plugin(p), b(builder), u(builder.m) {}
    family_id get_family_id() const override { return u.get_family_id(); }
    std::pair<br_status, symbol> reduce(node_id n, node_id& result) override;
    std::pair<br_status, symbol> reduce_eq(node_id lhs, node_id rhs, node_id& result) override;
};
}
