/*++
Copyright (c) 2026 Microsoft Corporation

--*/
#pragma once

#include "ast/arena/rewrite_arena.h"
#include "util/uint_set.h"

namespace arena {

// Kind tags occupy the high handle bits; only rows within each table are dense.
class node_set {
    uint_set m_rows[static_cast<unsigned>(rewrite_arena::node_kind::invalid)];
    static unsigned row(rewrite_arena::node_id n) {
        return n.index & ((1u << rewrite_arena::node_id::kind_shift) - 1);
    }
public:
    bool contains(rewrite_arena::node_id n) const {
        return n != rewrite_arena::node_id{} && m_rows[static_cast<unsigned>(n.kind())].contains(row(n));
    }
    void insert(rewrite_arena::node_id n) {
        SASSERT(n != rewrite_arena::node_id{});
        m_rows[static_cast<unsigned>(n.kind())].insert(row(n));
    }
    void erase(rewrite_arena::node_id n) {
        SASSERT(n != rewrite_arena::node_id{});
        m_rows[static_cast<unsigned>(n.kind())].remove(row(n));
    }
};

}
