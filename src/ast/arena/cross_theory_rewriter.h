/*++
Copyright (c) 2026 Microsoft Corporation
--*/
#pragma once

#include "ast/arena/rewrite_builder.h"

namespace arena {

class cross_theory_rewriter {
    rewrite_builder& b;
    bool bit_test(node_id n, node_id& word, unsigned& value);
    br_status equality(node_id lhs, node_id rhs, node_id& result);
    br_status conditional(node_id n, node_id& result, params_ref const& params);
public:
    explicit cross_theory_rewriter(rewrite_builder& b): b(b) {}
    br_status reduce(node_id n, node_id& result, params_ref const& params);
};

}
