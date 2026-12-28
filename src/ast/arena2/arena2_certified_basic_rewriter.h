/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    arena2_certified_basic_rewriter.h

Abstract:

    Certified basic rewriter for arena2_rewriter; a port of
    arena/certified_basic_rewriter.h (ARENA2_PLAN.md 19.5, N5.3). Only the namespace and
    includes differ: requests to the extracted Bool, Bool-choice and Pb kernels
    are built and decoded by arena2::certified_rewrite_builder.

--*/
#pragma once

#include "ast/arena2/arena2_certified_rewriter_plugin.h"
#include "ast/arena2/arena2_certified_rewrite_builder.h"
#include "ast/arena2/arena2_basic_rewriter.h"
#include "params/bool_rewriter_params.hpp"

namespace arena2 {

class certified_basic_rewriter : public certified_rewriter_plugin {
    rewrite_builder& b;
    family_id m_family;
    certified_rewrite_builder m_builder;
    basic_rewriter m_native;
    // N8.6 (F1): ite_extra_rules && elim_ite snapshot, refreshed on a parameter change.
    unsigned m_generation = UINT_MAX, m_global = UINT_MAX;
    bool m_ite_extra = false;
    bool ite_extra() {
        if (options_stale(m_generation, m_global)) {
            bool_rewriter_params p(*m_params);
            m_ite_extra = p.ite_extra_rules() && p.elim_ite();
        }
        return m_ite_extra;
    }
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
