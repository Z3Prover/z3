/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    arena2_certified_arith_rewriter.h

Abstract:

    Certified arithmetic rewriter for arena2_rewriter; a port of
    arena/certified_arith_rewriter.h (ARENA2_PLAN.md 19.5, N5.4). Requests to the
    extracted Arith and Complex kernels are built and decoded by
    arena2::certified_rewrite_builder; declined terms fall back to the legacy arith
    rewriter.

--*/
#pragma once

#include "ast/arena2/arena2_certified_rewriter_plugin.h"
#include "ast/arena2/arena2_certified_rewrite_builder.h"

namespace arena2 {

class certified_arith_rewriter : public certified_rewriter_plugin {
    family_id m_family;
    certified_rewrite_builder m_builder;
    rewrite_builder& b;
    // N8.6 (F1): som/som_blowup snapshot, refreshed on a parameter change (options_stale).
    unsigned m_generation = UINT_MAX, m_global = UINT_MAX, m_som_blowup = 0;
    bool m_som = false;
    br_status reduce_complex(node_id source, node_id rhs, bool equality, node_id& result, symbol& rule);
public:
    explicit certified_arith_rewriter(rewrite_builder& b, params_ref const& params):
        certified_rewriter_plugin(params), m_family(b.arith.get_family_id()), m_builder(b), b(b) {}
    family_id get_family_id() const override { return m_family; }
    std::pair<br_status, symbol> reduce(node_id n, node_id& result) override;
    std::pair<br_status, symbol> reduce_eq(node_id lhs, node_id rhs, node_id& result) override;
};

}
