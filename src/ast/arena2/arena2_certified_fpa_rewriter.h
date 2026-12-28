/*++
Copyright (c) 2026 Microsoft Corporation

Ported from ast/arena/certified_fpa_rewriter.h (N5.12). arena2 has no fpa rules of its own
(fpa is legacy-only, N4), so the candidate producer is the legacy fpa_rewriter plugin
(mk_legacy_plugin); request encoding and kernel classification are unchanged.
--*/
#pragma once
#include "ast/arena2/arena2_certified_rewriter_plugin.h"
#include "ast/arena2/arena2_legacy_rewriter.h"
#include "ast/fpa_decl_plugin.h"

namespace arena2 {
class certified_fpa_rewriter : public certified_rewriter_plugin {
    rewrite_builder& b;
    fpa_util u;
    scoped_ptr<rewriter_plugin> native;
    br_status rewrite(node_id lhs, node_id rhs, bool equality, node_id& result, symbol& rule);
public:
    certified_fpa_rewriter(rewrite_builder& builder, params_ref const& params):
        certified_rewriter_plugin(params), b(builder), u(builder.m),
        native(mk_legacy_plugin(builder, u.get_family_id(), params)) {}
    family_id get_family_id() const override { return u.get_family_id(); }
    std::pair<br_status, symbol> reduce(node_id n, node_id& result) override {
        symbol rule;
        auto br = rewrite(n, {}, false, result, rule);
        return {br, rule};
    }
    std::pair<br_status, symbol> reduce_eq(node_id lhs, node_id rhs, node_id& result) override {
        symbol rule;
        auto br = rewrite(lhs, rhs, true, result, rule);
        return {br, rule};
    }
};
}
