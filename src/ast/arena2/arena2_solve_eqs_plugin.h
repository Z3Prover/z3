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
        // Solved from the equation's linear form (15.4), recomputed when solving.
        bool linear = false;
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

// ARENA2_PLAN.md 15.4: solve an arithmetic or bit-vector equation l = r through the
// linear form of l - r, sum c_i * a_i + k over maximal non-linear atoms a_i. Offers
// variables that occur more than once in that form (for example on both sides), with a
// coefficient that can be divided out exactly; path candidates cover single occurrences.
void linear_candidates(rewrite_builder& b, node_id equation, vector<solve_eqs_plugin::candidate>& out);
// The other atoms of the linear form: the solved term's leaves.
void linear_leaves(rewrite_builder& b, node_id equation, node_id variable, vector<node_id>& out);
// x = -(sum_{a_i != x} c_i * a_i + k) / c_x in linear normal form, or `variable` itself
// (declined) when the current equation no longer admits the solution.
node_id linear_solve(rewrite_builder& b, node_id equation, node_id variable);

void register_solve_eqs_plugins(scoped_ptr_vector<solve_eqs_plugin>& plugins, params_ref const& params = params_ref());
void register_theory_solve_eqs_plugins(scoped_ptr_vector<solve_eqs_plugin>& plugins, params_ref const& params);

}
