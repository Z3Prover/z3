/*++
Copyright (c) 2026 Microsoft Corporation
--*/
#pragma once
#include "ast/arena2/arena2_rewriter_plugin.h"
#include "ast/ff_decl_plugin.h"
#include <map>
#include <vector>

namespace arena2 {
class ff_rewriter : public rewriter_plugin {
    rewrite_builder& b;
    ff_util u;
    bool literal(node_id n, rational& value) const;
    node_id number(rational const& value, sort* s);
    using monomial = std::vector<unsigned>;
    struct monomial_order {
        rewrite_builder& b;
        bool operator()(monomial const& x, monomial const& y) const {
            if (x.size() != y.size()) return x.size() < y.size();
            for (unsigned i = 0; i < x.size(); ++i)
                if (auto c = b.compare({x[i]}, {y[i]})) return c < 0;
            return false;
        }
    };
    using coefficients = std::map<monomial, rational, monomial_order>;
    void collect(node_id n, rational scale, rational const& p, coefficients& terms,
                 rational& constant, unsigned& count);
    node_id product(monomial const& factors, rational const& coefficient, sort* s);
    node_id sum(coefficients const& terms, rational const& constant, sort* s);
    bool occurs(node_id variable, node_id term);
public:
    explicit ff_rewriter(rewrite_builder& builder, params_ref const& p = params_ref()):
        rewriter_plugin(p), b(builder), u(builder.m) {}
    family_id get_family_id() const override { return u.get_fid(); }
    std::pair<br_status, symbol> reduce(node_id n, node_id& result) override;
    std::pair<br_status, symbol> reduce_eq(node_id lhs, node_id rhs, node_id& result) override;
};
}
