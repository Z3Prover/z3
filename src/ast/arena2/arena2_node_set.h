/*++
Copyright (c) 2026 Microsoft Corporation

--*/
#pragma once

#include "ast/arena2/rewrite_arena2.h"
#include "util/hash.h"
#include "util/map.h"
#include "util/uint_set.h"

namespace arena2 {

// Proof versions form a long dense sequence of which a walk keys a sparse subset, so an
// identity hash (u_map) collides on versions that differ by the table capacity. Maps keyed
// by node index or proof version mix the key.
struct node_index_hash { unsigned operator()(unsigned u) const { return hash_u(u); } };
template<typename Value> using node_index_map = map<unsigned, Value, node_index_hash, u_eq>;

// Node handles are expression ids, dense in the manager's expression count.
class node_set {
    uint_set m_nodes;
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

// A dense value per node, indexed by expression id; grows on access.
template<typename T>
class node_vector {
    svector<T> m_values;
    T m_default;
public:
    explicit node_vector(T d = T()): m_default(d) {}
    T& operator[](rewrite_arena::node_id n) {
        SASSERT(n != rewrite_arena::node_id{});
        if (n.index >= m_values.size()) m_values.resize(n.index + 1, m_default);
        return m_values[n.index];
    }
};

}
