/*++
Copyright (c) 2026 Microsoft Corporation

--*/
#pragma once
#include "ast/arena/factor_rewriter.h"
#include "params/arith_rewriter_params.hpp"
#include "params/poly_rewriter_params.hpp"
#include "util/params.h"

namespace arena {

class arith_rewriter : public rewriter_plugin {
    cached_params<arith_rewriter_params> m_arith_params;
    arith_rewriter_params const& arith_params() const { return m_arith_params.get(*this); }
    cached_params<poly_rewriter_params> m_poly_params;
    poly_rewriter_params const& poly_params() const { return m_poly_params.get(*this); }
    static constexpr decl_kind equality_kind = static_cast<decl_kind>(-1);
    struct monomial {
        rational coefficient;
        vector<node_id> factors;
    };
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
    void collect(node_id n, rational const& coefficient, vector<monomial>& terms, term_index* index = nullptr);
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
    explicit arith_rewriter(rewrite_builder& builder, params_ref const& params = params_ref()):
        rewriter_plugin(params), b(builder), factor(builder) {}
    family_id get_family_id() const override { return b.arith.get_family_id(); }
    std::pair<br_status, symbol> reduce(node_id n, node_id& result) override;
    std::pair<br_status, symbol> reduce_eq(node_id lhs, node_id rhs, node_id& result) override;
};

}
