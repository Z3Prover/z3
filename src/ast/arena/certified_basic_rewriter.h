/*++
Copyright (c) 2026 Microsoft Corporation

--*/
#pragma once

#include "ast/arena/certified_rewriter_plugin.h"
#include "ast/arena/certified_rewrite_builder.h"
#include "ast/arena/basic_rewriter.h"

namespace arena {

class certified_basic_rewriter : public certified_rewriter_plugin {
    rewrite_builder& b;
    family_id m_family;
    certified_rewrite_builder m_builder;
    basic_rewriter m_native;
    br_status reduce_choice(node_id n, node_id& result, symbol& rule);
public:
    explicit certified_basic_rewriter(rewrite_builder& builder, params_ref const& params):
        certified_rewriter_plugin(params), b(builder), m_family(builder.m.get_basic_family_id()),
        m_builder(builder), m_native(builder, params) {}
    family_id get_family_id() const override { return m_family; }
    std::pair<br_status, symbol> reduce(node_id n, node_id& result) override;
    void updt_params(params_ref const& params) override {
        certified_rewriter_plugin::updt_params(params);
        certified_rewriter_plugin::updt_params(params);
        m_native.updt_params(params);
    }
};

}
