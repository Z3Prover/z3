/*++
Copyright (c) 2026 Microsoft Corporation
--*/
#pragma once

#include "ast/arena2/arena2_rewriter_plugin.h"
#include "params/seq_rewriter_params.hpp"
#include "ast/seq_decl_plugin.h"

namespace arena2 {

class seq_rewriter : public rewriter_plugin {
    cached_params<seq_rewriter_params> m_seq_params;
    seq_rewriter_params const& seq_params() const { return m_seq_params.get(*this); }
    mutable bool m_coalesce_chars = false;
    mutable unsigned m_options_generation = 0, m_options_global = 0;
    bool coalesce_chars() const {
        if (options_stale(m_options_generation, m_options_global)) m_coalesce_chars = seq_params().coalesce_chars();
        return m_coalesce_chars;
    }
    rewrite_builder& b;
    seq_util seq;
    bool is(node_id n, decl_kind k) const { return b.is(n, get_family_id(), k); }
    bool value(node_id n, zstring& s) const;
    bool empty(node_id n) const;
    node_id string(zstring const& s);
    node_id empty_seq(sort* s);
    node_id mk(decl_kind k, argument_view args, sort* range = nullptr) {
        return b.mk(get_family_id(), k, args, 0, nullptr, range);
    }
    node_id integer(rational const& r) { return b.number(r, b.arith.mk_int()); }
    br_status concat(node_id n, node_id& result);
    br_status regex(node_id n, node_id& result);
    lbool matches(node_id re, zstring const& s, unsigned depth, unsigned& budget) const;
public:
    explicit seq_rewriter(rewrite_builder& builder, params_ref const& params = params_ref()):
        rewriter_plugin(params), b(builder), seq(b.m) {}
    family_id get_family_id() const override { return seq.get_family_id(); }
    std::pair<br_status, symbol> reduce(node_id n, node_id& result) override;
    std::pair<br_status, symbol> reduce_eq(node_id lhs, node_id rhs, node_id& result) override;
};

}
