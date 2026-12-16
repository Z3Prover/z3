/*++
Copyright (c) 2026 Microsoft Corporation

--*/
#pragma once
#include "ast/arena/rewriter_plugin.h"
#include "util/params.h"

namespace arena {

class bv_rewriter : public rewriter_plugin {
    struct monomial { rational coefficient; vector<node_id> factors; };
    rewrite_builder& b;
    unsigned width(node_id n) const { return b.bv.get_bv_size(b.a.get_sort(n)); }
    rational signed_value(rational const& value, unsigned w) const;
    node_id concat(argument_view args);
    node_id extract(unsigned high, unsigned low, node_id n);
    node_id extension(bool sign, unsigned count, node_id n);
    node_id bit(node_id n, unsigned index);
    node_id bitwise(decl_kind kind, argument_view args, unsigned w);
    node_id pack_fields(argument_view args, unsigned w);
    monomial monomial_of(argument_view args, rational coefficient, unsigned w);
    bool collect(argument_view args, decl_kind kind, unsigned w, vector<monomial>& terms);
    node_id render(monomial const& term, unsigned w);
    node_id render(vector<monomial> const& terms, unsigned w);
    node_id polynomial(decl_kind kind, argument_view args, unsigned w);
    br_status normalize_eq(node_id lhs, node_id rhs, node_id& result);
    br_status divide(decl_kind kind, node_id lhs, node_id rhs, node_id& result);
    br_status compare(decl_kind kind, node_id lhs, node_id rhs, node_id& result);
    node_id rotate(bool left, unsigned amount, node_id n);
    node_id overflow(decl_kind kind, argument_view args);
public:
    explicit bv_rewriter(rewrite_builder& builder, params_ref const& params = params_ref()): rewriter_plugin(params), b(builder) {}
    family_id get_family_id() const override { return b.bv.get_family_id(); }
    br_status reduce(node_id n, node_id& result) override;
    br_status reduce_eq(node_id lhs, node_id rhs, node_id& result) override;
    void get_candidates(node_id n, candidate_ids& candidates) const override;
    bool apply_candidate(node_id n, unsigned id, node_id& result, symbol& rule) override;
};

}
