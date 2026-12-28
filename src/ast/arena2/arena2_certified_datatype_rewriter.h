/*++
Copyright (c) 2026 Microsoft Corporation

Ported verbatim from ast/arena/certified_datatype_rewriter (N5.9).
--*/
#pragma once
#include "ast/arena2/arena2_certified_rewriter_plugin.h"
#include "ast/datatype_decl_plugin.h"

namespace arena2 {

class certified_datatype_rewriter : public certified_rewriter_plugin {
    rewrite_builder& b;
    datatype_util u;
    br_status rewrite(node_id source, node_id rhs, bool equality, node_id& result, symbol& rule);
public:
    certified_datatype_rewriter(rewrite_builder& builder, params_ref const& params):
        certified_rewriter_plugin(params), b(builder), u(builder.m) {}
    family_id get_family_id() const override { return u.get_family_id(); }
    std::pair<br_status, symbol> reduce(node_id n, node_id& result) override;
    std::pair<br_status, symbol> reduce_eq(node_id lhs, node_id rhs, node_id& result) override;
};

}
