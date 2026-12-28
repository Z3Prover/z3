/*++
Copyright (c) 2026 Microsoft Corporation
--*/
#pragma once

#include "ast/arena2/arena2_builder.h"
#include "ast/arena2/arena2_node_set.h"
#include <tuple>

namespace arena2 {

// ARENA2_PLAN.md 17.2: arithmetic prices (zero when off). Linear arithmetic is free; each
// distinct product of unknowns, division and transcendental shape is priced once.
struct arith_weights {
    bool on = false;
    uint64_t nl = 0, div = 0, nldiv = 0, trans = 0;
    arith_weights() = default;
    explicit arith_weights(arena_params const& p):
        on(p.lookahead_arith()), nl(p.lookahead_arith_nl()), div(p.lookahead_arith_div()),
        nldiv(p.lookahead_arith_nldiv()), trans(p.lookahead_arith_trans()) {}
};

struct query_cost {
    uint64_t gates = 0, arith = 0, nodes = 0, edges = 0;
    bool operator<(query_cost const& other) const {
        return std::tie(gates, arith, nodes, edges) < std::tie(other.gates, other.arith, other.nodes, other.edges);
    }
    bool operator==(query_cost const&) const = default;
    static uint64_t add(uint64_t x, uint64_t y) { return x > UINT64_MAX - y ? UINT64_MAX : x + y; }
    static uint64_t mul(uint64_t x, uint64_t y) { return y && x > UINT64_MAX / y ? UINT64_MAX : x * y; }
    static uint64_t weight(rewrite_builder const& b, func_decl* decl, unsigned arity, bool arithmetic_only = false);
    // numeral(i, value) reports whether argument i is a numeral. Unknown factors count fully.
    template<class Numeral>
    static uint64_t arith_weight(rewrite_builder const& b, func_decl* decl, unsigned arity,
                                 Numeral const& numeral, arith_weights const& w) {
        if (!w.on || decl->get_family_id() != b.arith.get_family_id()) return 0;
        rational value;
        switch (decl->get_decl_kind()) {
        case OP_MUL: {
            uint64_t degree = 0;
            for (unsigned i = 0; i < arity; ++i) if (!numeral(i, value)) ++degree;
            return degree >= 2 ? mul(w.nl, degree - 1) : 0;
        }
        case OP_POWER:
            if (arity != 2 || numeral(0, value)) return 0;
            if (!numeral(1, value)) return w.nldiv;
            if (value.is_int() && value >= rational(2))
                return mul(w.nl, value.is_uint64() ? value.get_uint64() - 1 : UINT64_MAX);
            return value.is_int() ? 0 : w.trans;
        case OP_DIV: case OP_DIV0:
            return arity == 2 && numeral(1, value) && !value.is_zero() ? 0 : w.nldiv;
        case OP_IDIV: case OP_IDIV0: case OP_MOD: case OP_MOD0: case OP_REM:
            return arity == 2 && numeral(1, value) && !value.is_zero() ? w.div : w.nldiv;
        case OP_TO_INT: case OP_IS_INT:
            return w.div;
        case OP_IRRATIONAL_ALGEBRAIC_NUM:
        case OP_SIN: case OP_COS: case OP_TAN: case OP_ASIN: case OP_ACOS: case OP_ATAN:
        case OP_SINH: case OP_COSH: case OP_TANH: case OP_ASINH: case OP_ACOSH: case OP_ATANH:
        case OP_EXP: case OP_ATAN2: case OP_LOG: case OP_U_ASIN: case OP_U_ACOS: case OP_NEG_ROOT:
            return w.trans;
        default:
            return 0;
        }
    }
    // The same price for an arena node, reading its arguments.
    static uint64_t arith_weight(rewrite_builder const& b, node_id n, arith_weights const& w) {
        auto* decl = w.on ? b.a.app_decl(n) : nullptr;
        if (!decl) return 0;
        auto args = b.args_view(n);
        return arith_weight(b, decl, args.size(), [&](unsigned i, rational& v) { return b.numeral(args[i], v); }, w);
    }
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
               unsigned_vector const& frozen = {}, arith_weights const& weights = arith_weights());
    delta compare(query_view const& after) const;
    unsigned_vector path(site const& source) const;
};

}
