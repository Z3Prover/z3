/*++
Copyright (c) 2026 Microsoft Corporation
--*/
#pragma once
#include "ast/arena2/arena2_rewriter_plugin.h"
#include "params/fpa_rewriter_params.hpp"
#include "ast/fpa_decl_plugin.h"

namespace arena2 {
class fpa_rewriter : public rewriter_plugin {
    cached_params<fpa_rewriter_params> m_fpa_params;
    fpa_rewriter_params const& fpa_params() const { return m_fpa_params.get(*this); }
    mutable bool m_hi_fp_unspecified = false;
    mutable unsigned m_options_generation = 0, m_options_global = 0;
    bool hi_fp_unspecified() const {
        if (options_stale(m_options_generation, m_options_global)) m_hi_fp_unspecified = fpa_params().hi_fp_unspecified();
        return m_hi_fp_unspecified;
    }
    rewrite_builder& b;
    fpa_util u;
    bool literal(node_id n, mpf& value);
    bool rounding(node_id n, mpf_rounding_mode& value) const;
    node_id number(mpf const& value);
    node_id special(decl_kind kind, sort* s);
    br_status to_fp(node_id n, node_id& result);
    br_status to_bv(node_id n, bool is_signed, node_id& result);
    br_status predicate(decl_kind kind, node_id arg, node_id& result);
    br_status zero_fma(argument_view args, node_id& result);
    node_id integer_overflow(mpf_rounding_mode rm, sort* s, node_id integer);
public:
    explicit fpa_rewriter(rewrite_builder& builder, params_ref const& p = params_ref()):
        rewriter_plugin(p), b(builder), u(builder.m) {}
    family_id get_family_id() const override { return u.get_family_id(); }
    std::pair<br_status, symbol> reduce(node_id n, node_id& result) override;
    std::pair<br_status, symbol> reduce_eq(node_id lhs, node_id rhs, node_id& result) override;
};
}
