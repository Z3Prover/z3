/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    arena2_legacy_rewriter.cpp

--*/
#include "ast/arena2/arena2_legacy_rewriter.h"
#include "ast/rewriter/arith_rewriter.h"
#include "ast/rewriter/array_rewriter.h"
#include "ast/rewriter/bool_rewriter.h"
#include "ast/rewriter/bv_rewriter.h"
#include "ast/rewriter/char_rewriter.h"
#include "ast/rewriter/datatype_rewriter.h"
#include "ast/rewriter/dl_rewriter.h"
#include "ast/rewriter/fpa_rewriter.h"
#include "ast/rewriter/pb_rewriter.h"
#include "ast/rewriter/seq_rewriter.h"
#include "util/z3_exception.h"
#include <string>
#include <type_traits>

namespace arena2 {

namespace {

template<class R>
class legacy_plugin : public rewriter_plugin {
    rewrite_builder& b;
    family_id m_family;
    symbol m_rule;
    scoped_ptr<R> m_rw;

    void make() {
        if constexpr (std::is_constructible_v<R, ast_manager&, params_ref const&>)
            m_rw = alloc(R, b.m, *m_params);
        else
            m_rw = alloc(R, b.m);
    }

    // Arguments are read through the argument views and exported, so a child replaced
    // since the node was built is passed as its current term.
    void args(node_id n, expr_ref_vector& out) {
        for (auto child : b.args_view(n))
            out.push_back(b.a.export_term(child));
    }

    std::pair<br_status, symbol> finish(br_status st, expr_ref const& r, node_id& result) {
        if (st == BR_FAILED || !r) return {BR_FAILED, symbol::null};
        result = b.a.import_expr(r);
        return {st, m_rule};
    }

public:
    legacy_plugin(rewrite_builder& builder, family_id family, params_ref const& params):
        rewriter_plugin(params), b(builder), m_family(family),
        m_rule(("legacy." + builder.m.get_family_name(family).str()).c_str()) {
        make();
    }

    family_id get_family_id() const override { return m_family; }

    std::pair<br_status, symbol> reduce(node_id n, node_id& result) override {
        if (b.a.get_kind(n) != AST_APP) return {BR_FAILED, symbol::null};
        expr_ref_vector es(b.m);
        args(n, es);
        expr_ref r(b.m);
        auto st = m_rw->mk_app_core(b.a.get_decl(n), es.size(), es.data(), r);
        return finish(st, r, result);
    }

    std::pair<br_status, symbol> reduce_eq(node_id lhs, node_id rhs, node_id& result) override {
        if constexpr (requires(R& rw, expr* e, expr_ref& out) { rw.mk_eq_core(e, e, out); }) {
            expr_ref l = b.a.export_term(lhs), r2 = b.a.export_term(rhs), r(b.m);
            auto st = m_rw->mk_eq_core(l, r2, r);
            return finish(st, r, result);
        }
        else
            return {BR_FAILED, symbol::null};
    }

    void updt_params(params_ref const& params) override {
        rewriter_plugin::updt_params(params);
        make();
    }
};

template<class R>
rewriter_plugin* mk(rewrite_builder& b, family_id f, params_ref const& p) {
    return alloc(legacy_plugin<R>, b, f, p);
}

}

rewriter_plugin* mk_legacy_plugin(rewrite_builder& b, family_id family, params_ref const& params) {
    std::string name = b.m.get_family_name(family).str();
    if (name == "basic") return mk<::bool_rewriter>(b, family, params);
    if (name == "arith") return mk<::arith_rewriter>(b, family, params);
    if (name == "bv") return mk<::bv_rewriter>(b, family, params);
    if (name == "array") return mk<::array_rewriter>(b, family, params);
    if (name == "datatype") return mk<::datatype_rewriter>(b, family, params);
    if (name == "seq") return mk<::seq_rewriter>(b, family, params);
    if (name == "fpa") return mk<::fpa_rewriter>(b, family, params);
    if (name == "char") return mk<::char_rewriter>(b, family, params);
    if (name == "pb") return mk<::pb_rewriter>(b, family, params);
    if (name == "datalog_relation") return mk<::dl_rewriter>(b, family, params);
    return nullptr;
}

bool use_legacy_rewriter(ast_manager& m, char const* spec, family_id family) {
    std::string s(spec ? spec : "arena");
    if (s == "arena") return false;
    if (s == "legacy") return true;
    if (s.rfind("legacy:", 0) != 0)
        throw default_exception("arena2_theory_rewriters must be arena, legacy or legacy:<families>");
    std::string name = m.get_family_name(family).str();
    size_t start = 7;
    while (start <= s.size()) {
        size_t end = s.find(',', start);
        if (end == std::string::npos) end = s.size();
        if (s.compare(start, end - start, name) == 0 && name.size() == end - start) return true;
        start = end + 1;
    }
    return false;
}

}
