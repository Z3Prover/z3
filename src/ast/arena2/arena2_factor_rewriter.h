/*++
Copyright (c) 2026 Microsoft Corporation
--*/
#pragma once

#include "ast/arena2/arena2_rewriter_plugin.h"

namespace arena2 {

class factor_rewriter : public rewriter_plugin {
    static constexpr decl_kind equality_kind = static_cast<decl_kind>(-1);
    rewrite_builder& b;
    br_status comparison(decl_kind kind, node_id lhs, node_id rhs, node_id& result);
public:
    explicit factor_rewriter(rewrite_builder& builder, params_ref const& params = params_ref()):
        rewriter_plugin(params), b(builder) {}
    family_id get_family_id() const override { return b.arith.get_family_id(); }
    std::pair<br_status, symbol> reduce(node_id n, node_id& result) override;
    std::pair<br_status, symbol> reduce_eq(node_id lhs, node_id rhs, node_id& result) override;
};

}
