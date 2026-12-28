/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    arena2_certified_rewrite_builder.h

Abstract:

    arena2 port of arena/certified_rewrite_builder.h (N5.2).

--*/
#pragma once

#include "ast/arena2/arena2_builder.h"
#include "util/params.h"

struct Z3_Arena_Protocol_node_s;
struct Z3_Arena_Protocol_request_s;
struct Z3_Arena_Protocol_plan_s;

namespace arena2 {

enum class verified_rule : unsigned { none, not_not, add_zero, int_lt_round, extract_full };

// Rewriter options passed to certified kernels. Reading them consults the global
// parameter modules, so plugins cache them and refresh at operation boundaries.
struct certified_options {
    bool flat = true, extract_prop = false, elim_sign_ext = true, not_simpl = false,
         hi_div0 = false, bit2bool = true, split_concat_eq = false;
    certified_options() = default;
    explicit certified_options(params_ref const& params);
};

class certified_rewrite_builder {
    rewrite_builder& b;
    family_id m_seq_family;
    family_id m_finite_set_family;
    Z3_Arena_Protocol_node_s view(node_id n) const;
    Z3_Arena_Protocol_request_s describe(node_id source, node_id target) const;
public:
    explicit certified_rewrite_builder(rewrite_builder& builder):
        b(builder), m_seq_family(builder.m.get_family_id("seq")),
        m_finite_set_family(builder.m.get_family_id("finite_set")) {}
    Z3_Arena_Protocol_request_s input(node_id source) const;
    Z3_Arena_Protocol_request_s input(node_id source, certified_options const& options) const;
    Z3_Arena_Protocol_request_s input_eq(node_id lhs, node_id rhs, certified_options const& options) const;
    br_status apply(node_id source, Z3_Arena_Protocol_plan_s const& plan, node_id& result, symbol& rule);
    verified_rule check(node_id source, node_id target) const;
};

}
