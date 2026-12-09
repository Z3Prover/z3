/*++
Copyright (c) 2026 Microsoft Corporation

--*/
#pragma once
#include "ast/arena/rewriter_plugin.h"
#include "util/params.h"

namespace arena {

class basic_rewriter : public rewriter_plugin {
    rewrite_builder& b;
    node_id junction(decl_kind kind, argument_view args);
    node_id equality(node_id x, node_id y);
    bool single_use(node_id n) const;
    bool simple_condition(node_id n) const;
    node_id conditional(node_id c, node_id t, node_id e);
public:
    explicit basic_rewriter(rewrite_builder& builder, params_ref const& params = params_ref()): rewriter_plugin(params), b(builder) {}
    family_id get_family_id() const override { return b.m.get_basic_family_id(); }
    br_status reduce(node_id n, node_id& result) override;
};

}
