/*++
Copyright (c) 2026 Microsoft Corporation
--*/
#pragma once

#include "ast/arena2/arena2_builder.h"
#include "util/scoped_ptr_vector.h"

namespace arena2 {

class assertion_bridge;

class solve_eqs_plugin {
public:
    enum class priority { definition, theory, term };
    struct candidate {
        node_id variable, term;
        priority rank = priority::definition;
        unsigned_vector path;
        // The node reached by each path step. Solving reads the structure along the path, so
        // a candidate is stale once an edge changed or a node on it was replaced.
        vector<node_id> nodes;
        bool written = true;
        node_id condition, then_term, else_term;
    };
    virtual ~solve_eqs_plugin() = default;
    virtual void reset() {}
    virtual void pre_process(rewrite_builder& b, assertion_bridge& assertions, params_ref const& params) {}
    // Enumerate without allocating arena nodes. Paths and terms are plugin-specific.
    virtual void get_candidates(rewrite_builder& b, node_id equation, vector<candidate>& out) = 0;
    // Cones referenced by the solved term; virtual solved forms must override this.
    virtual void term_leaves(rewrite_builder& b, node_id equation, candidate const& c, vector<node_id>& out) {
        if (c.term != node_id{}) out.push_back(c.term);
    }
    // Only construct nodes. A non-null rule requests equation <-> (variable = result).
    // Without a rule, the input must already justify the substitution.
    virtual node_id solve(rewrite_builder& b, node_id equation, candidate const& c, symbol& rule) = 0;
};

void register_solve_eqs_plugins(scoped_ptr_vector<solve_eqs_plugin>& plugins, params_ref const& params = params_ref());
void register_theory_solve_eqs_plugins(scoped_ptr_vector<solve_eqs_plugin>& plugins, params_ref const& params);

}
