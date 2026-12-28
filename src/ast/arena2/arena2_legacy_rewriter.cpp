/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    arena2_legacy_rewriter.cpp

--*/
#include "ast/arena2/arena2_legacy_rewriter.h"
#include "ast/arena2/arena2_factor_rewriter.h"
#include "ast/rewriter/arith_rewriter.h"
#include "ast/rewriter/array_rewriter.h"
#include "ast/rewriter/bool_rewriter.h"
#include "ast/rewriter/bv_rewriter.h"
#include "ast/rewriter/char_rewriter.h"
#include "ast/rewriter/datatype_rewriter.h"
#include "ast/rewriter/dl_rewriter.h"
#include "ast/rewriter/ff_rewriter.h"
#include "ast/rewriter/finite_set_rewriter.h"
#include "ast/rewriter/fpa_rewriter.h"
#include "ast/rewriter/pb_rewriter.h"
#include "ast/rewriter/recfun_rewriter.h"
#include "ast/recfun_decl_plugin.h"
#include "ast/rewriter/seq_rewriter.h"
#include "util/z3_exception.h"
#include <algorithm>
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
    bool m_final = true;
    // arena_factor: arithmetic comparisons are first split by common factors (arena2's own
    // factor plugin), as arena2's arithmetic rules did before they were removed (N3b.9).
    scoped_ptr<factor_rewriter> m_factor;
    // recfun (N6.h): the definition generation observed at the last operation boundary.
    unsigned m_generation = 0;

    void make() {
        m_final = m_params->get_bool("arena2_legacy_final", true);
        // arena2's arithmetic normal form (ARENA2_PLAN.md 19.9), unless the caller chose.
        params_ref p(*m_params);
        if constexpr (std::is_same_v<R, ::arith_rewriter>) {
            if (!p.contains("arith_split_sign")) p.set_bool("arith_split_sign", true);
            if (!p.contains("arith_keep_strict")) p.set_bool("arith_keep_strict", true);
            if (!p.contains("arith_numeral_right")) p.set_bool("arith_numeral_right", true);
            if (!p.contains("arith_arena_rules")) p.set_bool("arith_arena_rules", true);
        }
        if constexpr (std::is_same_v<R, ::seq_rewriter>) {
            if (!p.contains("seq_arena_rules")) p.set_bool("seq_arena_rules", true);
        }
        if constexpr (std::is_same_v<R, ::char_rewriter>) {
            if (!p.contains("char_arena_rules")) p.set_bool("char_arena_rules", true);
        }
        if constexpr (std::is_same_v<R, ::fpa_rewriter>) {
            if (!p.contains("fpa_arena_rules")) p.set_bool("fpa_arena_rules", true);
        }
        if constexpr (std::is_same_v<R, ::recfun_rewriter>) {
            if (!p.contains("recfun_arena_rules")) p.set_bool("recfun_arena_rules", true);
        }
        if constexpr (std::is_same_v<R, ::finite_set_rewriter>) {
            if (!p.contains("finite_set_arena_rules")) p.set_bool("finite_set_arena_rules", true);
        }
        if constexpr (std::is_same_v<R, ::arith_rewriter>)
            m_factor = m_arena_params->factor() ? alloc(factor_rewriter, b, *m_params) : nullptr;
        if constexpr (std::is_constructible_v<R, ast_manager&, params_ref const&>)
            m_rw = alloc(R, b.m, p);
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
        // A final result that hash-conses to a node the run already replaced is revisited
        // instead: recording it as final fails (ARENA2_PLAN.md 19.9, N3b.2 hazard).
        if (st == BR_DONE && b.a.is_replaced(result)) st = BR_REWRITE_FULL;
        return {st, m_rule};
    }

    // N3b.7: arena2 hands an inequality its difference argument unreduced (defer_linear). Reduce
    // it here bottom-up as the engine would, without importing the intermediate sum. The
    // difference's own arguments are normal; any other family or a long chain declines.
    bool normalize(expr* e, ptr_buffer<expr, 16>& normal, expr_ref& out, unsigned& budget) {
        if (!is_app(e) || to_app(e)->get_num_args() == 0 || std::find(normal.begin(), normal.end(), e) != normal.end()) {
            out = e;
            return true;
        }
        app* a = to_app(e);
        if (a->get_family_id() != m_family || budget == 0) return false;
        --budget;
        expr_ref_vector args(b.m);
        bool changed = false;
        for (expr* arg : *a) {
            expr_ref r(b.m);
            if (!normalize(arg, normal, r, budget)) return false;
            changed |= r != arg;
            args.push_back(r);
        }
        expr_ref r(b.m);
        auto st = m_rw->mk_app_core(a->get_decl(), args.size(), args.data(), r);
        if (st == BR_FAILED) {
            out = changed ? b.m.mk_app(a->get_decl(), args.size(), args.data()) : a;
            normal.push_back(out);
            return true;
        }
        if (st == BR_DONE) {
            out = r;
            normal.push_back(out);
            return true;
        }
        return normalize(r, normal, out, budget);
    }

    // Returns false when a deferred difference was replaced by a single legacy step instead,
    // and the comparison must be revisited. changed is set when an argument was replaced.
    bool normalize_differences(func_decl* d, expr_ref_vector& es, bool& changed) {
        if constexpr (!std::is_same_v<R, ::arith_rewriter>)
            return true;
        else {
            auto k = d->get_decl_kind();
            if (d->get_family_id() != m_family || (k != OP_LE && k != OP_GE && k != OP_LT && k != OP_GT))
                return true;
            bool complete = true;
            for (unsigned i = 0; i < es.size(); ++i) {
                if (!b.arith.is_sub(es.get(i))) continue;
                // The difference's arguments are normal; so is each node normalized below.
                ptr_buffer<expr, 16> normal;
                for (expr* arg : *to_app(es.get(i))) normal.push_back(arg);
                unsigned budget = 64;
                expr_ref r(b.m);
                if (normalize(es.get(i), normal, r, budget)) {
                    changed |= r != es.get(i);
                    es.set(i, r);
                    continue;
                }
                app* s = to_app(es.get(i));
                if (m_rw->mk_app_core(s->get_decl(), s->get_num_args(), s->get_args(), r) != BR_FAILED) {
                    complete = false;
                    changed = true;
                    es.set(i, r);
                }
            }
            return complete;
        }
    }

public:
    legacy_plugin(rewrite_builder& builder, family_id family, params_ref const& params):
        rewriter_plugin(params), b(builder), m_family(family),
        m_rule(("legacy." + builder.m.get_family_name(family).str()).c_str()) {
        make();
        if constexpr (std::is_same_v<R, ::recfun_rewriter>)
            m_generation = recfun::util(b.m).get_generation();
    }

    family_id get_family_id() const override { return m_family; }

    // recfun (N6.h): the unfolding budget is per operation, as th_rewriter resets it per
    // term. Definitions are observed at operation boundaries: a change since the last one
    // forgets the blocked applications and the engine's cache (returning true).
    bool prepare(rewrite_arena_bridge&) override {
        if constexpr (std::is_same_v<R, ::recfun_rewriter>) {
            m_rw->reset_unfolds();
            unsigned generation = recfun::util(b.m).get_generation();
            if (generation == m_generation) return false;
            m_generation = generation;
            m_rw->reset();
            return true;
        }
        else
            return false;
    }

    std::pair<br_status, symbol> reduce(node_id n, node_id& result) override {
        if (b.a.get_kind(n) != AST_APP) return {BR_FAILED, symbol::null};
        if constexpr (std::is_same_v<R, ::recfun_rewriter>) {
            if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
            // A definition changed within an operation is used after the next boundary.
            if (recfun::util(b.m).get_generation() != m_generation) return {BR_FAILED, symbol::null};
        }
        if (m_factor) {
            auto status = m_factor->reduce(n, result).first;
            if (status != BR_FAILED) return {status, m_rule};
        }
        expr_ref_vector es(b.m);
        args(n, es);
        expr_ref r(b.m);
        auto* d = b.a.get_decl(n);
        bool changed = false;
        if (!normalize_differences(d, es, changed)) {
            r = b.m.mk_app(d, es.size(), es.data());
            return finish(BR_REWRITE_FULL, r, result);
        }
        auto st = m_rw->mk_app_core(d, es.size(), es.data(), r);
        if (st == BR_FAILED && changed) {
            r = b.m.mk_app(d, es.size(), es.data());
            st = BR_DONE;
        }
        // N3b.8: the engine would revisit a non-final arithmetic result bottom-up over normal
        // children; do it here without importing the intermediate terms (e.g. the
        // (+ x (* -1 y)) of a difference, whose revisit only fails).
        if constexpr (std::is_same_v<R, ::arith_rewriter>) {
            // With proofs, a step whose result keeps the source operator (e.g. gcd cancellation
            // of a div before its quotient split) stays a separate proof step (N6.p): the
            // folded step is not certifiable as one leaf, while other folds are.
            bool keep_step = b.m.proofs_enabled() && r && is_app(r) && to_app(r)->get_decl() == d;
            if (m_final && !keep_step && st != BR_FAILED && st != BR_DONE) {
                ptr_buffer<expr, 16> normal;
                for (expr* arg : es) normal.push_back(arg);
                unsigned budget = 64;
                expr_ref out(b.m);
                if (normalize(r, normal, out, budget)) {
                    r = out;
                    st = BR_DONE;
                }
            }
        }
        return finish(st, r, result);
    }

    std::pair<br_status, symbol> reduce_eq(node_id lhs, node_id rhs, node_id& result) override {
        if constexpr (requires(R& rw, expr* e, expr_ref& out) { rw.mk_eq_core(e, e, out); }) {
            if (m_factor) {
                auto status = m_factor->reduce_eq(lhs, rhs, result).first;
                if (status != BR_FAILED) return {status, m_rule};
            }
            expr_ref l = b.a.export_term(lhs), r2 = b.a.export_term(rhs), r(b.m);
            auto st = m_rw->mk_eq_core(l, r2, r);
            return finish(st, r, result);
        }
        else
            return {BR_FAILED, symbol::null};
    }

    // ARENA2_PLAN.md 17.3 A2: in a product with another non-numeral factor, the first ite
    // factor whose branches are numerals. Pushing the product into it makes each branch linear.
    unsigned ite_factor(node_id n) const {
        if constexpr (std::is_same_v<R, ::arith_rewriter>) {
            if (!m_arena_params->lookahead_arith() || !b.is_arith(n, OP_MUL)) return UINT_MAX;
            auto args = b.args_view(n);
            unsigned found = UINT_MAX, unknown = 0;
            rational v;
            for (unsigned i = 0; i < args.size(); ++i) {
                auto x = args[i];
                if (b.numeral(x, v)) continue;
                if (found == UINT_MAX && b.is_basic(x, OP_ITE) && b.numeral(b.a.arg(x, 1), v) &&
                    b.numeral(b.a.arg(x, 2), v)) found = i;
                else ++unknown;
            }
            return unknown ? found : UINT_MAX;
        }
        else
            return UINT_MAX;
    }

    void get_candidates(node_id n, candidate_ids& candidates) const override {
        if (ite_factor(n) != UINT_MAX) candidates.push_back(0);
    }

    bool apply_candidate(node_id n, unsigned id, node_id& result, symbol& rule) override {
        unsigned index = id == 0 ? ite_factor(n) : UINT_MAX;
        if (index == UINT_MAX) return false;
        auto args = b.args_view(n);
        auto ite = args[index];
        node_id condition = b.a.arg(ite, 0);
        node_id branches[2] = {b.a.arg(ite, 1), b.a.arg(ite, 2)};
        node_id products[2];
        for (unsigned j = 0; j < 2; ++j) {
            vector<node_id> factors;
            for (unsigned i = 0; i < args.size(); ++i) factors.push_back(i == index ? branches[j] : args[i]);
            products[j] = b.mk_arith(OP_MUL, factors);
        }
        result = b.mk_basic(OP_ITE, {condition, products[0], products[1]});
        rule = symbol("arena.lookahead.arith-push-ite");
        return true;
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
    if (name == "finite_set") return mk<::finite_set_rewriter>(b, family, params);
    if (name == "recfun") return mk<::recfun_rewriter>(b, family, params);
    if (name == "ff") return mk<::ff_rewriter>(b, family, params);
    return nullptr;
}

bool use_legacy_rewriter(ast_manager& m, char const* spec, family_id family) {
    return use_legacy_rewriter(spec, m.get_family_name(family).str());
}

bool is_legacy_only_family(std::string const& name) {
    for (char const* f : {"arith", "seq", "char", "datatype", "datalog_relation", "fpa", "pb", "finite_set", "recfun", "ff"})
        if (name == f) return true;
    return false;
}

bool use_legacy_rewriter(char const* spec, std::string const& name) {
    if (is_legacy_only_family(name)) return true;
    std::string s(spec ? spec : "mixed");
    if (s == "arena") return false;
    if (s == "legacy") return true;
    if (s == "mixed") return false;
    if (s.rfind("legacy:", 0) != 0)
        throw default_exception("arena2_theory_rewriters must be mixed, arena, legacy or legacy:<families>");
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
