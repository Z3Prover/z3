/*++
Copyright (c) 2026 Microsoft Corporation

--*/
#pragma once
#include "ast/arena2/arena2_rewriter_plugin.h"
#include "params/array_rewriter_params.hpp"
#include "ast/array_decl_plugin.h"
#include "util/lbool.h"

namespace arena2 {

class array_rewriter : public rewriter_plugin {
    cached_params<array_rewriter_params> m_array_params;
    array_rewriter_params const& array_params() const { return m_array_params.get(*this); }
    struct options { bool blast_select_store = false, expand_select_store = false, expand_select_ite = false,
                     sort_store = false, expand_store_eq = false, private_store = false, expand_nested_stores = false; };
    mutable options m_options;
    mutable unsigned m_options_generation = 0, m_options_global = 0;
    options const& opt() const {
        if (options_stale(m_options_generation, m_options_global)) {
            auto const& p = array_params();
            m_options = {p.blast_select_store(), p.expand_select_store(), p.expand_select_ite(), p.sort_store(),
                         p.expand_store_eq(), m_arena_params->private_store(), p.expand_nested_stores()};
        }
        return m_options;
    }
    rewrite_builder& b;
    array_util arrays;
    bool is(node_id n, decl_kind k) const { return b.is(n, get_family_id(), k); }
    lbool compare_indices(argument_view x, argument_view y, unsigned count) const;
    node_id mk(decl_kind k, argument_view args) { return b.mk(get_family_id(), k, args); }
    node_id mk_with_array(decl_kind k, argument_view args, node_id array);
    br_status select(argument_view args, node_id& result, symbol& rule);
    bool value_index(node_id n) const;
    bool private_use(node_id n) const;
    bool select_resolves(argument_view args, node_id branch, unsigned& budget) const;
    bool push_select_ite(argument_view args, node_id ite) const;
    br_status store(argument_view args, node_id& result, symbol& rule);
    bool squash_store(argument_view args, node_id& result);
    node_id mk_bool_map(decl_kind op, argument_view operands);
    bool is_bool_map(node_id n, decl_kind op) const;
    std::pair<br_status, symbol> reduce_map(node_id n, node_id& result);
    std::pair<br_status, symbol> reduce_junction(node_id n, bool conjunction, node_id& result);
    bool is_lambda_node(node_id n) const;
    node_id mk_generated_forall(node_id lambda, node_id body);
    node_id store_pointwise(node_id lhs, node_id rhs, node_id lhs_base, node_id rhs_base);
    node_id expand_store(node_id s);
    bool is_expandable_store(node_id s) const;
public:
    explicit array_rewriter(rewrite_builder& builder, params_ref const& params = params_ref()):
        rewriter_plugin(params), b(builder), arrays(builder.m) {}
    family_id get_family_id() const override { return arrays.get_family_id(); }
    std::pair<br_status, symbol> reduce(node_id n, node_id& result) override;
    std::pair<br_status, symbol> reduce_eq(node_id lhs, node_id rhs, node_id& result) override;
};

}
