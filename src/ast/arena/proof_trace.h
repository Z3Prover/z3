/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    proof_trace.h

Abstract:

    Deferred proof recipes for arena-based rewriters.

--*/
#pragma once

#include "ast/arena/rewrite_arena.h"
#include "util/buffer.h"
#include "util/scoped_ptr_vector.h"

namespace arena {

// The manager and bridge must outlive the trace. Recorded nodes must remain
// valid and unchanged until extraction.
class proof_trace {
public:
    using node_id = rewrite_arena::node_id;
    static constexpr unsigned none = ~0u;
    enum class kind { rewrite, congruence, quantifier, eliminate, transitivity, given };
private:
    struct step {
        kind tag;
        node_id before, after;
        symbol rule;
        sbuffer<unsigned, 3> premises;
        proof_ref value;
        step(ast_manager& m, kind k, node_id a, node_id b): tag(k), before(a), after(b), value(m) {}
    };
    ast_manager& m;
    rewrite_arena_bridge& bridge;
    scoped_ptr_vector<step> steps;
public:
    proof_trace(ast_manager& m, rewrite_arena_bridge& bridge): m(m), bridge(bridge) {}
    unsigned mark() const { return steps.size(); }
    void rollback(unsigned mark) { SASSERT(mark <= steps.size()); steps.resize(mark); }
    unsigned add(kind k, node_id before, node_id after, unsigned n = 0,
                 unsigned const* premises = nullptr, symbol const& rule = symbol::null);
    unsigned rewrite(node_id before, node_id after, symbol const& rule = symbol::null);
    unsigned transitivity(unsigned first, unsigned second);
    unsigned given(proof* p);
    proof_ref extract(unsigned id);
};

}
