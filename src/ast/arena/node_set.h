/*++
Copyright (c) 2026 Microsoft Corporation

--*/
#pragma once

#include "ast/arena/rewrite_arena.h"
#include "util/hash.h"
#include "util/map.h"
#include "util/uint_set.h"

namespace arena {

// Node indexes keep their kind in the high bits, so an identity hash (u_map) puts equal
// rows of different kinds into one probe cluster. Proof versions form a long dense sequence of
// which a walk keys a sparse subset, so versions that differ by the table capacity collide.
// Maps keyed by node index or proof version mix the key.
struct node_index_hash { unsigned operator()(unsigned u) const { return hash_u(u); } };
template<typename Value> using node_index_map = map<unsigned, Value, node_index_hash, u_eq>;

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

// A few nodes out of a large arena: node_set's bit vectors are sized by the highest row, so
// a short-lived set that receives one late row clears memory proportional to the arena.
class sparse_node_set {
    hashtable<unsigned, node_index_hash, u_eq> m_nodes;
public:
    bool contains(rewrite_arena::node_id n) const {
        return n != rewrite_arena::node_id{} && m_nodes.contains(n.index);
    }
    void insert(rewrite_arena::node_id n) {
        SASSERT(n != rewrite_arena::node_id{});
        m_nodes.insert(n.index);
    }
    void erase(rewrite_arena::node_id n) {
        SASSERT(n != rewrite_arena::node_id{});
        m_nodes.remove(n.index);
    }
};

// A dense value per node, one vector per kind indexed by row; grows on access.
template<typename T>
class node_vector {
    svector<T> m_rows[static_cast<unsigned>(rewrite_arena::node_kind::invalid)];
    T m_default;
public:
    explicit node_vector(T d = T()): m_default(d) {}
    T& operator[](rewrite_arena::node_id n) {
        SASSERT(n != rewrite_arena::node_id{});
        auto& rows = m_rows[static_cast<unsigned>(n.kind())];
        unsigned i = n.index & ((1u << rewrite_arena::node_id::kind_shift) - 1);
        if (i >= rows.size()) rows.resize(i + 1, m_default);
        return rows[i];
    }
};

}
