/*++
Copyright (c) 2026 Microsoft Corporation

Ported from ast/arena/certified_pb_rewriter.h (N5.11). arena2 has no pb rules of its own
(pb is legacy-only, N4), so the candidate producer is the legacy pb_rewriter plugin
(mk_legacy_plugin); the packet encoding and kernel check are unchanged.
--*/
#pragma once
#include "ast/arena2/arena2_certified_rewriter_plugin.h"
#include "ast/arena2/arena2_legacy_rewriter.h"
#include "ast/pb_decl_plugin.h"
#include "util/scoped_ptr_vector.h"

namespace arena2 {
class certified_pb_rewriter : public certified_rewriter_plugin {
    rewrite_builder& b;
    pb_util u;
    scoped_ptr<rewriter_plugin> native;
public:
    certified_pb_rewriter(rewrite_builder& builder, params_ref const& params):
        certified_rewriter_plugin(params), b(builder), u(builder.m),
        native(mk_legacy_plugin(builder, u.get_family_id(), params)) {}
    family_id get_family_id() const override { return u.get_family_id(); }
    std::pair<br_status, symbol> reduce(node_id n, node_id& result) override;
};
}
