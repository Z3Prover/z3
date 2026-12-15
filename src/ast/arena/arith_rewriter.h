/*++
Copyright (c) 2026 Microsoft Corporation

--*/
#pragma once
#include "ast/arena/rewriter_plugin.h"
#include "util/params.h"

namespace arena {

class arith_rewriter : public rewriter_plugin {
    static constexpr decl_kind equality_kind = static_cast<decl_kind>(-1);
    struct monomial {
        rational coefficient;
        vector<node_id> factors;
    };
    rewrite_builder& b;
    void collect(node_id n, rational const& coefficient, vector<monomial>& terms);
    node_id render(vector<monomial> const& terms, sort* s);
    node_id sum(argument_view args, sort* s);
    node_id product(argument_view args, sort* s, bool expand = true);
    bool integral(node_id n) const;
    bool nonnegative(monomial const& term, sort* s) const;
    node_id zero_product(monomial const& term, sort* s);
    br_status special_comparison(decl_kind kind, node_id lhs, rational const& bound, node_id& result);
    br_status comparison(decl_kind kind, node_id lhs, node_id rhs, node_id& result);
    br_status division(decl_kind kind, node_id lhs, node_id rhs, node_id& result);
    br_status power(node_id base, node_id exponent, node_id& result);
    br_status transcendental(decl_kind kind, node_id arg, node_id& result);
    bool algebraic(node_id n, node_id& result);
public:
    explicit arith_rewriter(rewrite_builder& builder, params_ref const& params = params_ref()): rewriter_plugin(params), b(builder) {}
    family_id get_family_id() const override { return b.arith.get_family_id(); }
    br_status reduce(node_id n, node_id& result) override;
    br_status reduce_eq(node_id lhs, node_id rhs, node_id& result) override { return comparison(equality_kind, lhs, rhs, result); }
};

}
