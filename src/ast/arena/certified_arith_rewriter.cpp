/*++
Copyright (c) 2026 Microsoft Corporation

--*/
#include "ast/arena/certified_arith_rewriter.h"
#include "ast/arena/generated/Z3ArenaArithRewriter.h"

namespace arena {

br_status certified_arith_rewriter::reduce(node_id n, node_id& result, symbol& rule) {
    auto plan = Z3ArenaArithRewriter_reduce(m_builder.input(n));
    return m_builder.apply(n, plan, result, rule);
}

}
