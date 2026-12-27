/*++
Copyright (c) 2026 Microsoft Corporation

--*/
#pragma once
#include "ast/arena/rewriter_plugin.h"
#include "params/bool_rewriter_params.hpp"
#include "util/params.h"

namespace arena {

class basic_rewriter : public rewriter_plugin {
    cached_params<bool_rewriter_params> m_bool_params;
    bool_rewriter_params const& bool_params() const { return m_bool_params.get(*this); }
    rewrite_builder& b;
    // sort_eq is a local-only option; re-read it only when the local parameters change.
    mutable unsigned m_sort_eq_generation = 0;
    mutable bool m_sort_eq = false;
    bool sort_eq() const {
        if (m_sort_eq_generation != m_params_generation) {
            m_sort_eq = m_params->get_bool("sort_eq", false);
            m_sort_eq_generation = m_params_generation;
        }
        return m_sort_eq;
    }
    node_id junction(decl_kind kind, argument_view args, node_id original = node_id{});
    node_id equality(node_id x, node_id y, node_id original = node_id{});
    bool single_use(node_id n) const;
    bool simple_condition(node_id n) const;
    node_id conditional(node_id c, node_id t, node_id e);
    bool value_leaf(node_id n) const;
    bool ite_values_fit(node_id x, node_id y, unsigned& pairs, bool& shared) const;
    node_id ite_values_eq(node_id x, node_id y);
public:
    explicit basic_rewriter(rewrite_builder& builder, params_ref const& params = params_ref()): rewriter_plugin(params), b(builder) {}
    family_id get_family_id() const override { return b.m.get_basic_family_id(); }
    std::pair<br_status, symbol> reduce(node_id n, node_id& result) override;
};

}
