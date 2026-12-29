#include "tactic/portfolio/ff_tactic.h"
/*++
Copyright (c) 2012 Microsoft Corporation

Module Name:

    default_tactic.cpp

Abstract:

    General purpose tactic for the Z3 logic (when the logic is not specified).

Author:

    Leonardo (leonardo) 2012-02-22

Notes:

--*/
#include "tactic/portfolio/default_tactic.h"
#include "tactic/tactical.h"
#include "tactic/probe.h"
#include "ast/for_each_expr.h"
#include "ast/ff_decl_plugin.h"
#include "tactic/ff/ff_solve_tactic.h"
#include "tactic/ff/ff2bv_tactic.h"
#include "tactic/core/simplify_tactic.h"
#include "ast/simplifiers/seq_regular_simplifier.h"
#include "ast/seq_decl_plugin.h"
#include "ast/arith_decl_plugin.h"
#include "tactic/arith/propagate_ineqs_tactic.h"
#include "tactic/dependent_expr_state_tactic.h"
#include "params/smt_params_helper.hpp"
#include "tactic/core/elim_uncnstr_tactic.h"
#include "tactic/smtlogics/qfbv_tactic.h"
#include "tactic/smtlogics/qfbv_tactic_params.hpp"
#include "tactic/smtlogics/qflia_tactic.h"
#include "tactic/smtlogics/qflra_tactic.h"
#include "tactic/smtlogics/qfnia_tactic.h"
#include "tactic/smtlogics/qfnra_tactic.h"
#include "tactic/smtlogics/nra_tactic.h"
#include "tactic/arith/probe_arith.h"
#include "tactic/smtlogics/quant_tactics.h"
#include "tactic/fpa/qffp_tactic.h"
#include "tactic/fpa/qffplra_tactic.h"
#include "tactic/smtlogics/qfaufbv_tactic.h"
#include "tactic/smtlogics/qfauflia_tactic.h"
#include "tactic/fd_solver/fd_solver.h"
#include "tactic/smtlogics/smt_tactic.h"
#include "params/theory_bv_params.h"
namespace {
class automatic_seq_regular_tactic : public dependent_expr_state_tactic {
    params_ref m_params;
public:
    automatic_seq_regular_tactic(ast_manager& m, params_ref const& p):
        dependent_expr_state_tactic(m, p,
            [](ast_manager& m, params_ref const& p, dependent_expr_state& s) -> dependent_expr_simplifier* {
                return alloc(seq_regular_simplifier, m, p, s, true);
            }), m_params(p) {}

    void updt_params(params_ref const& p) override {
        m_params.append(p);
        dependent_expr_state_tactic::updt_params(p);
    }

    tactic* translate(ast_manager& m) override {
        return alloc(automatic_seq_regular_tactic, m, m_params);
    }

    void operator()(goal_ref const& in, goal_ref_buffer& result) override {
        smt_params_helper params(m_params);
        bool has_strings = false;
        bool eligible = params.seq_regular() && params.string_solver() == "nseq" && !in->proofs_enabled();
        for (unsigned i = 0; eligible && i < in->size(); ++i) {
            eligible = !::has_quantifiers(in->form(i));
            if (!has_strings)
                has_strings = seq_regular_simplifier::has_string_terms(in->m(), in->form(i));
        }
        if (eligible && has_strings)
            dependent_expr_state_tactic::operator()(in, result);
        else
            result.push_back(in.get());
    }
};

class automatic_seq_bounds_tactic : public dependent_expr_state_tactic {
public:
    automatic_seq_bounds_tactic(ast_manager& m):
        dependent_expr_state_tactic(m, params_ref{},
            [](auto& m, auto& p, auto& s) -> dependent_expr_simplifier* {
                return alloc(bound_simplifier, m, p, s);
            }) {}

    tactic* translate(ast_manager& m) override {
        return alloc(automatic_seq_bounds_tactic, m);
    }

    void operator()(goal_ref const& in, goal_ref_buffer& result) override {
        if (!in->proofs_enabled()) {
            auto& m = in->m();
            seq_util seq(m);
            arith_util arith(m);
            obj_hashtable<expr> lowers, uppers;
            for (unsigned i = 0; i < in->size(); ++i) {
                expr* f = in->form(i), * lhs = nullptr, * rhs = nullptr;
                bool negated = m.is_not(f, f);
                if (!(arith.is_le(f, lhs, rhs) || arith.is_lt(f, lhs, rhs) ||
                      arith.is_ge(f, rhs, lhs) || arith.is_gt(f, rhs, lhs)))
                    continue;
                if (negated)
                    std::swap(lhs, rhs);
                if (seq.str.is_length(lhs) && arith.is_numeral(rhs))
                    uppers.insert(lhs);
                else if (seq.str.is_length(rhs) && arith.is_numeral(lhs))
                    lowers.insert(rhs);
                else
                    continue;
                // Bounds from both directions can expose a fixed string
                // length before the SMT solver starts exploring word values.
                if (lowers.contains(lhs) || uppers.contains(rhs)) {
                    dependent_expr_state_tactic::operator()(in, result);
                    return;
                }
            }
        }
        result.push_back(in.get());
    }
};
}

tactic * mk_default_tactic(ast_manager & m, params_ref const & p) {
    tactic* regular = alloc(automatic_seq_regular_tactic, m, p);
    // set here, for all steps: the first simplify runs before the probes select a tactic
    params_ref main_p = p;
    if (theory_bv_params::is_intblast(p))
        theory_bv_params::set_intblast_defaults(main_p);
    tactic * st = using_params(and_then(regular, mk_simplify_tactic(m, p),
                                        alloc(automatic_seq_bounds_tactic, m),
                                        cond(mk_and(mk_is_propositional_probe(), mk_not(mk_produce_proofs_probe())),
                                             mk_lazy_tactic(m, p, [&](auto& m, auto const& p) { return mk_fd_tactic(m, p); }),
                                        cond(mk_is_qfbv_probe(), mk_lazy_tactic(m, p, [&](auto& m, auto const& p) { return theory_bv_params::is_intblast(p) ? mk_intblast_tactic(m, p) : mk_qfbv_tactic(m, p); }, qfbv_tactic_params::collect_param_descrs),
                                        cond(mk_is_qfaufbv_probe(), mk_lazy_tactic(m, p, [&](auto& m, auto const& p) { return theory_bv_params::is_intblast(p) ? mk_intblast_tactic(m, p) : mk_qfaufbv_tactic(m, p); }),
                                        cond(mk_is_qflia_probe(), mk_lazy_tactic(m, p, [&](auto& m, auto const& p) { return mk_qflia_tactic(m, p); }),
                                        cond(mk_is_qfauflia_probe(), mk_lazy_tactic(m, p, [&](auto& m, auto const& p) { return mk_qfauflia_tactic(m, p); }),
                                        cond(mk_is_qflra_probe(), mk_lazy_tactic(m, p, [&](auto& m, auto const& p) { return mk_qflra_tactic(m, p); }),
                                        cond(mk_is_qfnra_probe(), mk_lazy_tactic(m, p, [&](auto& m, auto const& p) { return mk_qfnra_tactic(m, p); }),
                                        cond(mk_is_qfnia_probe(), mk_lazy_tactic(m, p, [&](auto& m, auto const& p) { return mk_qfnia_tactic(m, p); }),
                                        cond(mk_is_lira_probe(), mk_lazy_tactic(m, p, [&](auto& m, auto const& p) { return mk_lira_tactic(m, p); }),
                                        cond(mk_is_nra_probe(), mk_lazy_tactic(m, p, [&](auto& m, auto const& p) { return mk_nra_tactic(m, p); }),
                                        cond(mk_is_qffp_probe(), mk_lazy_tactic(m, p, [&](auto& m, auto const& p) { return mk_qffp_tactic(m, p); }),
                                        cond(mk_is_qffplra_probe(), mk_lazy_tactic(m, p, [&](auto& m, auto const& p) { return mk_qffplra_tactic(m, p); }),
                                        //cond(mk_is_qfufnra_probe(), mk_qfufnra_tactic(m, p),
                                             // Keep private concatenations intact until unconstrained elimination.
                                             and_then(mk_elim_uncnstr_seq_concat_tactic(m, p), mk_preamble_tactic(m), mk_lazy_tactic(m, p, [&](auto& m, auto const& p) { return mk_smt_tactic(m, p);}))))))))))))))),
                               main_p);
    // Preserve native equality/Boolean reasoning on residual field goals;
    // the field theory itself supplies exact BV fallback when needed.
    if (m.proofs_enabled())
        return cond(mk_has_ff_probe(), and_then(mk_ff_simplify_tactic(m, p), mk_ff_smt_tactic(m, p)), st);
    return cond(mk_has_ff_probe(), and_then(mk_ff_unique_tactic(m, p), mk_ff_simplify_tactic(m, p), or_else(mk_ff_solve_tactic(m, p), mk_ff_sat_tactic(m, p), mk_ff_smt_tactic(m, p))), st);
}
