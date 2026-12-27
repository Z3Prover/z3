/*++
Copyright (c) 2026 Microsoft Corporation
--*/
#pragma once

#include "ast/arena2/arena2_rewriter_plugin.h"
#include "ast/char_decl_plugin.h"

namespace arena2 {

class char_rewriter : public rewriter_plugin {
    rewrite_builder& b;
    family_id fid;
    bool value(node_id n, unsigned& c) const;
public:
    explicit char_rewriter(rewrite_builder& builder, params_ref const& params = params_ref()):
        rewriter_plugin(params), b(builder), fid(b.m.mk_family_id("char")) {}
    family_id get_family_id() const override { return fid; }
    std::pair<br_status, symbol> reduce(node_id n, node_id& result) override;
    std::pair<br_status, symbol> reduce_eq(node_id lhs, node_id rhs, node_id& result) override;
};

}
