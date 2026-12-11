/*++
Copyright (c) 2026 Microsoft Corporation

--*/
#include "ast/arena/certified_bv_rewriter.h"
#include "ast/arena/generated/Z3_Arena_Bv_Rewriter.h"

namespace arena {

br_status certified_bv_rewriter::reduce(node_id n, node_id& result, symbol& rule) {
    auto plan = Z3_Arena_Bv_Rewriter_reduce(m_builder.input(n, *m_params));
    return m_builder.apply(n, plan, result, rule);
}

br_status certified_bv_rewriter::reduce_eq(node_id lhs, node_id rhs, node_id& result, symbol& rule) {
    auto plan = Z3_Arena_Bv_Rewriter_reduce(m_builder.input_eq(lhs, rhs, *m_params));
    return m_builder.apply({}, plan, result, rule);
}

}
