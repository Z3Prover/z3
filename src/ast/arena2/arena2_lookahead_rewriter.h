/*++
Copyright (c) 2026 Microsoft Corporation

--*/
#pragma once

#include "ast/arena2/arena2_rewriter_plugin.h"
#include "ast/arena2/arena2_proof_trace.h"
#include "util/statistics.h"
#include "ast/arena2/arena2_node_set.h"

namespace arena2 {

class lookahead_rewriter {
public:
    struct reducer {
        virtual ~reducer() = default;
        virtual std::pair<br_status, symbol> reduce_core(node_id, node_id&) = 0;
    };
private:
    struct budget {};
    struct cost {
        uint64_t gates = 0, arith = 0, nodes = 0, edges = 0;
        bool operator<(cost const& other) const;
        bool operator==(cost const&) const = default;
    };
    struct value { node_id node; unsigned reason = proof_trace::none; };
    rewrite_builder& b;
    arena_params params;
    unsigned tried = 0, accepted = 0, over_budget = 0, replay_mismatches = 0;
    cost measure(node_id root, node_set* frontier = nullptr, svector<unsigned>* shape = nullptr,
                 ast_ref_vector* declarations = nullptr);
    value normalize(node_id root, node_id source, node_set const& frontier,
                    reducer& reduce, proof_trace* trace);
public:
    lookahead_rewriter(rewrite_builder& b, params_ref const& p): b(b), params(p) {}
    bool select(node_id source, rewriter_plugin& plugin, reducer& reduce,
                node_id& result, symbol& rule, proof_trace* trace, unsigned& reason);
    void collect_statistics(::statistics& st) const;
    void reset_statistics();
};

}
