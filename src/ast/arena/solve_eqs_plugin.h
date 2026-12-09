/*++
Copyright (c) 2026 Microsoft Corporation
--*/
#pragma once

#include "ast/arena/rewrite_builder.h"
#include "util/scoped_ptr_vector.h"

namespace arena {

class solve_eqs_plugin {
public:
    enum class priority { definition, theory, term };
    struct candidate {
        node_id variable, term;
        priority rank = priority::definition;
        unsigned_vector path;
        bool written = true;
    };
    virtual ~solve_eqs_plugin() = default;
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

void register_solve_eqs_plugins(scoped_ptr_vector<solve_eqs_plugin>& plugins);

}
