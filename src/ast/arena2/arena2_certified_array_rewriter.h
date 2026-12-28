/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    arena2_certified_array_rewriter.h

Abstract:

    Certified array rewriter for arena2_rewriter; a port of
    arena/certified_array_rewriter.h (ARENA2_PLAN.md 19.5, N5.8). Only the namespace
    and includes differ.

--*/
#pragma once
#include "ast/arena2/arena2_certified_rewriter_plugin.h"
#include "ast/array_decl_plugin.h"

namespace arena2 {

class certified_array_rewriter : public certified_rewriter_plugin {
    rewrite_builder& b;
    array_util arrays;
    br_status rewrite(node_id lhs, node_id rhs, bool equality, node_id& result, symbol& rule);
public:
    certified_array_rewriter(rewrite_builder& builder, params_ref const& params):
        certified_rewriter_plugin(params), b(builder), arrays(builder.m) {}
    family_id get_family_id() const override { return arrays.get_family_id(); }
    std::pair<br_status, symbol> reduce(node_id n, node_id& result) override;
    std::pair<br_status, symbol> reduce_eq(node_id lhs, node_id rhs, node_id& result) override;
};

}
