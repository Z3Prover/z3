/*++
Copyright (c) 2026 Microsoft Corporation

--*/
#include "ast/arena/certified_finite_set_rewriter.h"
#include "ast/arena/generated/Z3_Arena_FiniteSet_Rewriter.h"

namespace arena {

br_status certified_finite_set_rewriter::reduce(node_id n, node_id& result, symbol& rule) {
    auto input = m_builder.input(n);
    auto sort_id = [&](Z3_Arena_Protocol_node const& v) {
        return v.id < 3758096384u ? b.a.get_sort({v.id})->get_id() : 0;
    };
    Z3_Arena_FiniteSet_Rewriter_sort_ids ids{
        sort_id(input.source), sort_id(input.left), sort_id(input.right), sort_id(input.factor),
        sort_id(input.atom), sort_id(input.right0), sort_id(input.right1)};
    auto plan = Z3_Arena_FiniteSet_Rewriter_transport(input, ids);
    return m_builder.apply(n, plan, result, rule);
}

}
