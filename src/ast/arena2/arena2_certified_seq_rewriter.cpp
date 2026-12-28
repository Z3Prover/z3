/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    arena2_certified_seq_rewriter.cpp

Abstract:

    Certified sequence rewriter for arena2_rewriter; a port of
    arena/certified_seq_rewriter.cpp (ARENA2_PLAN.md 19.5, N5.6). Only the namespace and
    includes differ.

--*/
#include "ast/arena2/arena2_certified_seq_rewriter.h"
#include "ast/arena/generated/Z3_Arena_Seq_Rewriter.h"

namespace arena2 {

std::pair<br_status, symbol> certified_seq_rewriter::reduce(node_id n, node_id& result) {
    symbol rule;
    auto plan = Z3_Arena_Seq_Rewriter_reduce(m_builder.input(n));
    auto br = m_builder.apply(n, plan, result, rule);
    return {br, rule};
}

std::pair<br_status, symbol> certified_seq_rewriter::reduce_eq(node_id lhs, node_id rhs, node_id& result) {
    symbol rule;
    auto plan = Z3_Arena_Seq_Rewriter_reduce(m_builder.input_eq(lhs, rhs, m_options));
    auto status = m_builder.apply({}, plan, result, rule);
    return {status, status == BR_FAILED ? symbol::null : symbol("=")};
}

}
