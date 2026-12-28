/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    arena2_certified_seq_rewriter.h

Abstract:

    Certified sequence rewriter for arena2_rewriter; a port of
    arena/certified_seq_rewriter.h (ARENA2_PLAN.md 19.5, N5.6). Only the namespace and
    includes differ. Terms the extracted Seq kernel declines fall back to the
    legacy seq rewriter (N4).

--*/
#pragma once

#include "ast/arena2/arena2_certified_rewriter_plugin.h"
#include "ast/arena2/arena2_certified_rewrite_builder.h"

namespace arena2 {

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
