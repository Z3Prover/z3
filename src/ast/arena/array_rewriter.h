/*++
Copyright (c) 2026 Microsoft Corporation

--*/
#pragma once
#include "ast/arena/rewriter_plugin.h"
#include "ast/array_decl_plugin.h"
#include "util/lbool.h"

namespace arena {

class array_rewriter : public rewriter_plugin {
    rewrite_builder& b;
    array_util arrays;
    bool is(node_id n, decl_kind k) const { return b.is(n, get_family_id(), k); }
    lbool compare_indices(vector<node_id> const& x, vector<node_id> const& y, unsigned count) const;
    node_id mk(decl_kind k, vector<node_id> const& args) { return b.mk(get_family_id(), k, args); }
    br_status select(vector<node_id> args, node_id& result);
    br_status store(vector<node_id> const& args, node_id& result);
public:
    explicit array_rewriter(rewrite_builder& builder, params_ref const& params = params_ref()):
        rewriter_plugin(params), b(builder), arrays(builder.m) {}
    family_id get_family_id() const override { return arrays.get_family_id(); }
    br_status reduce(node_id n, node_id& result) override;
    br_status reduce_eq(node_id lhs, node_id rhs, node_id& result) override;
};

}
