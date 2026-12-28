/*++
Copyright (c) 2026 Microsoft Corporation

Ported from ast/arena/certified_ff_rewriter (N5.10). arena2 has no ff rules of its own
(ff is legacy-only, N6.i), so the candidate producer is the legacy ff_rewriter plugin
(mk_legacy_plugin); the packet encoding and kernel check are unchanged.
--*/
#pragma once
#include "ast/arena2/arena2_certified_rewriter_plugin.h"
#include "ast/arena2/arena2_legacy_rewriter.h"
#include "ast/ff_decl_plugin.h"

namespace arena2 {
class certified_ff_rewriter : public certified_rewriter_plugin {
    rewrite_builder& b;
    ff_util u;
    scoped_ptr<rewriter_plugin> native;
    br_status rewrite(node_id lhs, node_id rhs, bool equality, node_id& result, symbol& rule);
public:
    certified_ff_rewriter(rewrite_builder& builder, params_ref const& params):
        certified_rewriter_plugin(params), b(builder), u(builder.m), native(mk_legacy_plugin(builder, u.get_fid(), params)) {}
    family_id get_family_id() const override { return u.get_fid(); }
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
