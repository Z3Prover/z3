/*++
Copyright (c) 2026 Microsoft Corporation

--*/
#include "ast/arena/certified_basic_rewriter.h"
#include "ast/arena/generated/Z3ArenaBasicRewriter.h"

namespace arena {

br_status certified_basic_rewriter::reduce(node_id n, node_id& result, symbol& rule) {
    auto plan = Z3ArenaBasicRewriter_reduce(m_builder.input(n));
    return m_builder.apply(n, plan, result, rule);
}

}
