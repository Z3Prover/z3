/*++
Copyright (c) 2026 Microsoft Corporation

--*/
#pragma once
#include "ast/arena/rewriter_plugin.h"
#include "params/array_rewriter_params.hpp"
#include "ast/array_decl_plugin.h"
#include "util/lbool.h"

namespace arena {

class array_rewriter : public rewriter_plugin {
    cached_params<array_rewriter_params> m_array_params;
    array_rewriter_params const& array_params() const { return m_array_params.get(*this); }
    rewrite_builder& b;
    array_util arrays;
    bool is(node_id n, decl_kind k) const { return b.is(n, get_family_id(), k); }
    lbool compare_indices(argument_view x, argument_view y, unsigned count) const;
    node_id mk(decl_kind k, argument_view args) { return b.mk(get_family_id(), k, args); }
    node_id mk_with_array(decl_kind k, argument_view args, node_id array);
    br_status select(argument_view args, node_id& result);
    br_status store(argument_view args, node_id& result);
public:
    explicit array_rewriter(rewrite_builder& builder, params_ref const& params = params_ref()):
        rewriter_plugin(params), b(builder), arrays(builder.m) {}
    family_id get_family_id() const override { return arrays.get_family_id(); }
    std::pair<br_status, symbol> reduce(node_id n, node_id& result) override;
    std::pair<br_status, symbol> reduce_eq(node_id lhs, node_id rhs, node_id& result) override;
};

}
