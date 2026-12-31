/*++
Copyright (c) 2026 Microsoft Corporation

--*/
#pragma once
#include "ast/arena/arena_rewriter_plugin.h"
#include "params/bv_rewriter_params.hpp"
#include "params/bool_rewriter_params.hpp"
#include "params/poly_rewriter_params.hpp"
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
    struct options {
        bool bit2bool = false, bv_extract_prop = false, bv_not_simpl = false, bv_sort_ac = false, elim_sign_ext = false, hi_div0 = false, mul2concat = false, split_concat_eq = false, flat = false, offset_sum = true, som = false, hoist_mul = false, ashr_expand = false;
        unsigned lookahead_max_nodes = 0, som_blowup = 10;
    };
    mutable options m_options;
    mutable unsigned m_options_generation = 0, m_options_global = 0;
    options const& opt() const {
        if (options_stale(m_options_generation, m_options_global)) {
            auto const& p = bv_params();
            m_options.bit2bool = p.bit2bool();
            m_options.bv_extract_prop = p.bv_extract_prop();
            m_options.bv_not_simpl = p.bv_not_simpl();
            m_options.bv_sort_ac = p.bv_sort_ac();
            m_options.elim_sign_ext = p.elim_sign_ext();
            m_options.hi_div0 = p.hi_div0();
            m_options.mul2concat = p.mul2concat();
            m_options.split_concat_eq = p.split_concat_eq();
            m_options.flat = bool_params().flat();
            poly_rewriter_params poly(*m_params);
            // Like legacy poly_rewriter: sum-of-monomials form requires flattening.
            m_options.som = poly.som() && m_options.flat;
            m_options.som_blowup = poly.som_blowup();
            m_options.hoist_mul = poly.hoist_mul() && !m_options.som;
            m_options.offset_sum = m_params->get_bool("arena_bv_offset_sum", true);
            m_options.ashr_expand = m_params->get_bool("arena_bv_ashr_expand", false);
            m_options.lookahead_max_nodes = m_arena_params->lookahead_max_nodes();
        }
        return m_options;
    }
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
    bool shared_sum(node_id n) const;
    void expand_shared(vector<monomial>& terms, unsigned w);
    node_id render(monomial const& term, unsigned w);
    node_id render(vector<monomial> const& terms, unsigned w);
    node_id polynomial(decl_kind kind, argument_view args, unsigned w);
    bool sum_of_monomials(monomial const& product, unsigned arity, unsigned w, node_id& result);
    bool hoist_multiplication(vector<monomial>& terms, unsigned w);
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
