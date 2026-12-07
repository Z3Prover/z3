/*++
Copyright (c) 2026 Microsoft Corporation

--*/
#pragma once
#include "ast/arena/rewrite_builder.h"

namespace arena {

class quantifier_rewriter {
    rewrite_builder& b;
    bool independent(node_id term, unsigned index) const;
public:
    explicit quantifier_rewriter(rewrite_builder& builder): b(builder) {}
    br_status reduce(node_id n, node_id& result);
};

}
