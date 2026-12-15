/*++
Copyright (c) 2026 Microsoft Corporation

--*/
#include "params/poly_rewriter_params.hpp"
#include "ast/arena/certified_arith_rewriter.h"
#include "ast/arena/generated/Z3_Arena_Arith_Rewriter.h"

namespace arena {

br_status certified_arith_rewriter::reduce(node_id n, node_id& result, symbol& rule) {
    auto input = m_builder.input(n);
    auto plan = Z3_Arena_Arith_Rewriter_reduce(input);
    if (plan.kind == 303 && !input.left.number_valid) {
        unsigned choices = input.left.op == 2 ? input.left.arity : 1;
        unsigned blowup = poly_rewriter_params(*m_params).som_blowup();
        if (!poly_rewriter_params(*m_params).som() || !blowup || choices > blowup)
            return BR_FAILED;
    }
    return m_builder.apply(n, plan, result, rule);
}

}
