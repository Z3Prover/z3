/*++
Copyright (c) 2026 Microsoft Corporation

--*/
#pragma once

#include "ast/arena2/arena2_builder.h"

namespace arena2 {

class arena_der_rewriter {
    rewrite_builder b;
public:
    explicit arena_der_rewriter(rewrite_arena& arena): b(arena) {}
    explicit arena_der_rewriter(rewrite_builder& builder): b(builder.a) {}

    // Build a candidate for one quantifier, without publishing any replacements.
    br_status reduce(node_id n, node_id& result);
    node_id eliminate_unused(node_id n, bool ignore_patterns_on_ground_body = true);
    node_id reduce_lambda(node_id n);
    node_id shift_vars(node_id n, unsigned amount);
    // Bindings are indexed by de Bruijn index; remove their enclosing binder.
    node_id instantiate(node_id body, argument_view bindings);
    // Rewrite the whole DAG and record one equality at the supplied root.
    void operator()(node_id root, node_id& result);
    node_id operator()(node_id root) { node_id result; (*this)(root, result); return result; }
};

}
