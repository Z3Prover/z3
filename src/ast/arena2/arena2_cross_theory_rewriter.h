/*++
Copyright (c) 2026 Microsoft Corporation
--*/
#pragma once

#include "ast/arena2/arena2_builder.h"
#include "params/rewriter_params.hpp"

namespace arena2 {

class cross_theory_rewriter {
    rewrite_builder& b;
    bool bit_test(node_id n, node_id& word, unsigned& value);
    br_status equality(node_id lhs, node_id rhs, node_id& result);
    br_status conditional(node_id n, node_id& result, bool push_ite_arith, bool push_ite_bv);
public:
    explicit cross_theory_rewriter(rewrite_builder& b): b(b) {}
    // Option values come from rewriter_params, cached by the caller.
    br_status reduce(node_id n, node_id& result, bool pull_cheap_ite, bool push_ite_arith, bool push_ite_bv);
};

}
