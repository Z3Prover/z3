/*++
Copyright (c) 2026 Microsoft Corporation

--*/
#pragma once
#include "ast/arena2/arena2_factor_rewriter.h"
#include "params/arith_rewriter_params.hpp"
#include "params/poly_rewriter_params.hpp"
#include "util/params.h"

namespace arena2 {

class arith_rewriter : public rewriter_plugin {
    cached_params<arith_rewriter_params> m_arith_params;
    arith_rewriter_params const& arith_params() const { return m_arith_params.get(*this); }
    cached_params<poly_rewriter_params> m_poly_params;
    poly_rewriter_params const& poly_params() const { return m_poly_params.get(*this); }
    // Generated parameter getters scan the parameter entries and the global module with
    // string comparisons on every call; reduce() reads these per node, so they are
    // snapshot here and refreshed only when local or global parameters change (a2t7).
    struct options {
        bool algebraic_number_evaluator = false, sort_sums = false, mul_to_power = false, expand_power = false,
            gcd_rounding = false, elim_to_real = false, arith_lhs = false, eq2ineq = false, arith_ineq_lhs = false,
            elim_rem = false, push_to_real = false, expand_tan = false, factor = false, arith_eq_isolate = false,
            arena2_arith_done = true, sort_eq = false, arena2_sub_atoms = true, difference_bound = true, sum_done = true, coefficient_monomials = true, same_sign_split = true, hoist_mul = false, som = false;
        unsigned max_degree = 0, som_blowup = 0;
    };
    mutable options m_options;
    mutable unsigned m_options_generation = 0, m_options_global = 0;
    options const& opt() const;
    static constexpr decl_kind equality_kind = static_cast<decl_kind>(-1);
    // Factors are stored inline: most monomials have one or two, and comparisons and sums
    // collect several monomials per call, each of which allocated its factor list (a2t10).
    struct monomial {
        rational coefficient;
        sbuffer<node_id, 2> factors;
    };
    // Comparisons and sums collect a few monomials per call: keep up to four inline.
    using monomials = buffer<monomial, true, 4>;
    // Buckets collected monomials by a structural hash of their sorted factors, so
    // merging a term into a long sum does not compare it with every prior term.
    struct term_index {
        struct table {
            structural_index hashes;
            std::unordered_map<uint64_t, unsigned_vector> buckets;
            explicit table(rewrite_builder& b): hashes(b) {}
        };
        rewrite_builder& b;
        scoped_ptr<table> t;
        unsigned indexed = 0;
        explicit term_index(rewrite_builder& b): b(b) {}
        table& get() { if (!t) t = alloc(table, b); return *t; }
    };
    rewrite_builder& b;
    factor_rewriter factor;
    void collect(node_id n, rational const& coefficient, monomials& terms, term_index* index = nullptr);
    node_id render(monomials const& terms, sort* s);
    bool sub_atoms(node_id x, node_id y, sort* s, node_id& result);
    br_status difference_bound(decl_kind kind, node_id lhs, node_id rhs, node_id& result);
public:
    br_status reduce_args(func_decl* d, argument_view args, node_id& result) override;
private:
    // Set by sum()/product() when the result is render() over collected terms without
    // hoisting, distribution or new powers: a normal form that need not be revisited (a2t22).
    bool m_render_final = false;
    // A shared (* c t) with numeral c is still read as coefficient c of t: splitting it
    // duplicates nothing, and keeping it opaque gave one atom two normal forms (a2t23).
    bool coefficient_product(node_id n) const;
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
    explicit arith_rewriter(rewrite_builder& builder, params_ref const& params = params_ref()):
        rewriter_plugin(params), b(builder), factor(builder) {}
    family_id get_family_id() const override { return b.arith.get_family_id(); }
    std::pair<br_status, symbol> reduce(node_id n, node_id& result) override;
    std::pair<br_status, symbol> reduce_eq(node_id lhs, node_id rhs, node_id& result) override;
};

}
