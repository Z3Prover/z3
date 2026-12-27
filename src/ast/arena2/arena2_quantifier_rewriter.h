/*++
Copyright (c) 2026 Microsoft Corporation

--*/
#pragma once
#include "ast/arena2/arena2_builder.h"

namespace arena2 {

class quantifier_rewriter {
    rewrite_builder& b;
public:
    explicit quantifier_rewriter(rewrite_builder& builder): b(builder) {}
    br_status reduce(node_id n, node_id& result);
};

}
