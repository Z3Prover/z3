/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    arena2_certified_finite_set_rewriter.h

Abstract:

    Certified finite-set rewriter for arena2_rewriter; a port of
    arena/certified_finite_set_rewriter.h (ARENA2_PLAN.md 19.5, N5.7). Only the namespace
    and includes differ.

--*/
#pragma once

#include "ast/arena2/arena2_certified_rewriter_plugin.h"
#include "ast/arena2/arena2_certified_rewrite_builder.h"

namespace arena2 {

class certified_finite_set_rewriter : public certified_rewriter_plugin {
    family_id m_family;
    certified_rewrite_builder m_builder;
    rewrite_builder& b;
    br_status extend(node_id lhs, node_id rhs, bool equality, node_id& result, symbol& rule);
    br_status equality(node_id lhs, node_id rhs, node_id& result, symbol& rule);
public:
    explicit certified_finite_set_rewriter(rewrite_builder& b, params_ref const& params):
        certified_rewriter_plugin(params), m_family(b.m.get_family_id("finite_set")), m_builder(b), b(b) {}
    family_id get_family_id() const override { return m_family; }
    std::pair<br_status, symbol> reduce(node_id n, node_id& result) override;
    std::pair<br_status, symbol> reduce_eq_pre(node_id lhs, node_id rhs, node_id& result) override {
        symbol rule;
        auto br = equality(lhs, rhs, result, rule);
        return {br, rule};
    }
    std::pair<br_status, symbol> reduce_eq(node_id lhs, node_id rhs, node_id& result) override;
};

}
