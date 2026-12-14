/*++
Copyright (c) 2026 Microsoft Corporation

--*/
#include "ast/arena/certified_seq_rewriter.h"
#include "ast/arena/generated/Z3_Arena_Seq_Rewriter.h"

namespace arena {

br_status certified_seq_rewriter::reduce(node_id n, node_id& result, symbol& rule) {
    auto plan = Z3_Arena_Seq_Rewriter_reduce(m_builder.input(n));
    return m_builder.apply(n, plan, result, rule);
}

}
