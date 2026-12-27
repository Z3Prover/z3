/*++
Copyright (c) 2026 Microsoft Corporation
--*/
#pragma once

#include "ast/arena2/arena2_builder.h"
#include "ast/arena2/arena2_node_set.h"
#include <tuple>

namespace arena2 {

struct query_cost {
    uint64_t gates = 0, nodes = 0, edges = 0;
    bool operator<(query_cost const& other) const {
        return std::tie(gates, nodes, edges) < std::tie(other.gates, other.nodes, other.edges);
    }
    bool operator==(query_cost const&) const = default;
    static uint64_t add(uint64_t x, uint64_t y) { return x > UINT64_MAX - y ? UINT64_MAX : x + y; }
    static uint64_t mul(uint64_t x, uint64_t y) { return y && x > UINT64_MAX / y ? UINT64_MAX : x * y; }
    static uint64_t weight(rewrite_builder const& b, func_decl* decl, unsigned arity, bool arithmetic_only = false);
};

// No AST extraction or version repair: a snapshot of the live query read set.
struct query_view {
    struct budget {};
    struct site {
        node_id node;
        unsigned slot, uses, roots, canonical;
        node_id parent;
        unsigned argument;
    };
    struct delta {
        query_cost before, after;
        unsigned surviving = 0, freed = 0, created = 0;
    };
    query_cost cost;
    vector<site> sites;
    node_index_map<unsigned> positions;
    unsigned_vector shape;
    query_view(rewrite_builder& b, unsigned max_nodes, ast_ref_vector& pins,
               unsigned_vector const& frozen = {});
    delta compare(query_view const& after) const;
    unsigned_vector path(site const& source) const;
};

}
