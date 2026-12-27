/*++
Copyright (c) 2026 Microsoft Corporation

--*/
#pragma once

#include "ast/arena/certified_rewriter_plugin.h"
#include "ast/arena/certified_rewrite_builder.h"

namespace arena {

class certified_seq_rewriter : public certified_rewriter_plugin {
    family_id m_family;
    certified_rewrite_builder m_builder;
public:
    explicit certified_seq_rewriter(rewrite_builder& b, params_ref const& params):
        certified_rewriter_plugin(params), m_family(b.m.get_family_id("seq")), m_builder(b) {}
    family_id get_family_id() const override { return m_family; }
    std::pair<br_status, symbol> reduce(node_id n, node_id& result) override;
    std::pair<br_status, symbol> reduce_eq(node_id lhs, node_id rhs, node_id& result) override;
};

}
