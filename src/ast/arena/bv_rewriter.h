/*++
Copyright (c) 2026 Microsoft Corporation

--*/
#pragma once
#include "ast/arena/rewriter_plugin.h"
#include "params/bv_rewriter_params.hpp"
#include "params/bool_rewriter_params.hpp"
#include "util/params.h"

namespace arena {

// 2^k. rational::power_of_two caches every smaller power as well, which takes time and
// memory quadratic in k on very wide bit-vectors; wide powers are computed directly.
inline rational pow2(unsigned k) {
    return k <= 1024 ? rational::power_of_two(k) : rational(2).expt(static_cast<int>(k));
}

class bv_rewriter : public rewriter_plugin {
    cached_params<bv_rewriter_params> m_bv_params;
    bv_rewriter_params const& bv_params() const { return m_bv_params.get(*this); }
    cached_params<bool_rewriter_params> m_bool_params;
    bool_rewriter_params const& bool_params() const { return m_bool_params.get(*this); }
    // Inline factors: most monomials have one or two, and every summand builds one.
    struct monomial { rational coefficient; sbuffer<node_id, 2> factors; };
    rewrite_builder& b;
    u64_map<func_decl*> m_extract_decls;
    func_decl_ref_vector m_pinned_decls;
    func_decl* extract_decl(unsigned high, unsigned low, sort* s);
    unsigned width(node_id n) const { return b.bv.get_bv_size(b.a.get_sort(n)); }
    rational signed_value(rational const& value, unsigned w) const;
    node_id concat(argument_view args);
    // False when concat(args) is the concatenation of args itself: no nested concat,
    // adjacent numerals or adjacent contiguous extracts of the same term.
    bool concat_changes(argument_view args) const;
    bool sum_changes(argument_view args) const;
    node_id extract(unsigned high, unsigned low, node_id n);
    node_id extract_node(unsigned high, unsigned low, node_id n);
    bool single_use(node_id n) const;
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
    unsigned low_zeros(node_id n, unsigned depth) const;
    unsigned low_zeros(monomial const& term, unsigned w) const;
    br_status divide(decl_kind kind, node_id lhs, node_id rhs, node_id& result);
    br_status compare(decl_kind kind, node_id lhs, node_id rhs, node_id& result);
    node_id rotate(bool left, unsigned amount, node_id n);
    node_id overflow(decl_kind kind, argument_view args);
public:
    explicit bv_rewriter(rewrite_builder& builder, params_ref const& params = params_ref()): rewriter_plugin(params), b(builder), m_pinned_decls(builder.m) {}
    family_id get_family_id() const override { return b.bv.get_family_id(); }
    std::pair<br_status, symbol> reduce(node_id n, node_id& result) override;
    std::pair<br_status, symbol> reduce_eq(node_id lhs, node_id rhs, node_id& result) override;
    void get_candidates(node_id n, candidate_ids& candidates) const override;
    bool apply_candidate(node_id n, unsigned id, node_id& result, symbol& rule) override;
};

}
