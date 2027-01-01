/*++
Copyright (c) 2026 Microsoft Corporation
--*/
#pragma once
#include "ast/arena/arena_query_view.h"
#include <functional>

namespace arena {
class linear_bv {
public:
    enum class status { disabled, unchanged, accepted, rejected, over_cap, guard_limit };
    struct result {
        status completion = status::disabled;
        unsigned sums = 0, equalities = 0;
        uint64_t form_entries = 0, gates_before = 0, gates_after = 0, bits = 0;
        unsigned roots_kept = 0, roots_gated = 0;
    };
    static void get_param_descrs(param_descrs& r);
    // order: leaf keys by node index (UINT_MAX or out of range: the index), used with
    // arena_linear_legacy_shape for terms translated from another manager.
    static result run(rewrite_builder& b, params_ref const& p,
                      std::function<void()> const& step, unsigned_vector const& frozen = {},
                      unsigned_vector const* order = nullptr);
};
}
