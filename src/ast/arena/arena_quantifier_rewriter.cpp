/*++
Copyright (c) 2026 Microsoft Corporation

--*/
#include "ast/arena/arena_quantifier_rewriter.h"
#include "ast/arena/arena_der_rewriter.h"

namespace arena {

br_status quantifier_rewriter::reduce(node_id n, node_id& result) {
    return arena_der_rewriter(b).reduce(n, result);
}

}
