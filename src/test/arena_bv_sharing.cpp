#include "ast/arena/app_rewriter.h"
#include "ast/ast_translation.h"
#include "ast/ast_smt2_pp.h"
#include "ast/arith_decl_plugin.h"
#include "ast/reg_decl_plugins.h"
#include "ast/rewriter/maximize_ac_sharing.h"
#include "ast/rewriter/rewriter_def.h"
#include "ast/proofs/proof_checker.h"
#include "ast/scoped_proof.h"
#include "solver/solver.h"
#include "smt/smt_solver.h"
#include "util/gparams.h"
#include <stdexcept>

namespace {

struct legacy_sharing_cfg : default_rewriter_cfg {
    maximize_bv_sharing rules;
    explicit legacy_sharing_cfg(ast_manager& m): rules(m) {}
    br_status reduce_app(func_decl* f, unsigned n, expr* const* args, expr_ref& result, proof_ref& pr) {
        return rules.reduce_app(f, n, args, result, pr);
    }
    void reset() { rules.reset(); }
};

void structural_contract(bool proofs) {
    ast_manager m(ast_config{proofs ? PGM_ENABLED : PGM_DISABLED});
    expr_ref p(m.mk_const(symbol("p"), m.mk_bool_sort()), m);
    expr_ref q(m.mk_const(symbol("q"), m.mk_bool_sort()), m);
    expr_ref truth(m.mk_true(), m), falsity(m.mk_false(), m);
    expr_ref source(m.mk_and(p, truth), m), expected(m.mk_or(p, falsity), m);
    bool fail = false;
    unsigned callbacks = 0;
    arena::app_rewriter rw(m, [&](app* a, expr_ref& result, proof_ref&) {
        ++callbacks;
        if (fail) throw rewriter_exception("injected application reducer failure");
        if (a == source) { result = expected; return true; }
        if (a == expected) { result = p; return true; }
        return false;
    });
    expr_ref result(m), pinned(source, m);
    proof_ref pr(m);
    rw(source, result, pr);
    ENSURE(result == expected);
    if (proofs) ENSURE(pr && m.get_fact(pr) == m.mk_eq(source, expected));
    expr_ref parent(m.mk_or(source, source), m), expected_parent(m.mk_or(expected, expected), m);
    rw(parent, result, pr);
    auto visits = callbacks;
    rw(parent, result, pr);
    ENSURE(result == expected_parent && callbacks == visits + 1);
    visits = callbacks;
    rw(source, result, pr);
    ENSURE(result == expected && callbacks > visits);
    rw.reset();
    fail = true;
    result = q;
    bool failed = false;
    try { rw(source, result, pr); }
    catch (rewriter_exception const&) { failed = true; }
    ENSURE(failed && result == q && !pr && rw.get_cache_size() == 0);
    fail = false;
    rw(source, result);
    ENSURE(result == expected);
    expr_ref unchanged(m.mk_and(p, p), m);
    rw(unchanged, result);
    ENSURE(result == unchanged);
    expr_ref disjunction(m.mk_or(p, q), m), negation(m.mk_not(disjunction), m);
    auto* internal = disjunction.get();
    disjunction = nullptr;
    ENSURE(internal->get_ref_count() == 1);
    arena::app_rewriter identity(m, [](app*, expr_ref&, proof_ref&) { return false; });
    identity(negation, result);
    ENSURE(result == negation && internal->get_ref_count() == 1);
    auto* sort = m.mk_bool_sort();
    symbol name("unused");
    quantifier_ref quantified(m.mk_forall(1, &sort, &name, truth), m);
    rw(quantified, result);
    ENSURE(result == quantified);
    quantifier_ref replacement(m.mk_forall(1, &sort, &name, p), m);
    arena::app_rewriter final_binder(m, [&](app*, expr_ref& out, proof_ref&) {
        out = replacement;
        return true;
    });
    final_binder(p, result);
    ENSURE(result == replacement);
    sort_ref other(m.mk_uninterpreted_sort(symbol("other")), m);
    expr_ref incompatible(m.mk_const(symbol("incompatible"), other), m);
    arena::app_rewriter wrong_sort(m, [&](app*, expr_ref& out, proof_ref&) {
        out = incompatible;
        return true;
    });
    result = q;
    failed = false;
    try { wrong_sort(p, result, pr); }
    catch (std::invalid_argument const&) { failed = true; }
    ENSURE(failed && result == q && !pr && wrong_sort.get_cache_size() == 0);
}

void sharing_contract(bool proofs) {
    ast_manager m(ast_config{proofs ? PGM_ENABLED : PGM_DISABLED});
    reg_decl_plugins(m);
    bv_util bv(m);
    arith_util arith(m);
    maximize_bv_sharing_rw native(m);
    legacy_sharing_cfg cfg(m);
    rewriter_tpl<legacy_sharing_cfg> legacy(m, proofs, cfg);
    expr_ref_vector bits(m);
    for (unsigned i = 0; i < 140; ++i)
        bits.push_back(m.mk_const(symbol(i), bv.mk_sort(8)));
    expr_ref result(m), reference(m);
    proof_ref pr(m), reference_pr(m);
    auto check = [&](expr* source) {
        native(source, result, pr);
        legacy(source, reference, reference_pr);
        if (result != reference) {
            params_ref pp;
            pp.set_bool("flat_assoc", false);
            std::cerr << "proofs: " << proofs << "\nsource: " << mk_ismt2_pp(source, m, pp)
                      << "\nnative: " << mk_ismt2_pp(result, m, pp)
                      << "\nlegacy: " << mk_ismt2_pp(reference, m, pp) << "\n";
        }
        ENSURE(result == reference);
        if (proofs) {
            ENSURE(pr && reference_pr && m.get_fact(pr) == m.get_fact(reference_pr));
            proof_checker checker(m);
            expr_ref_vector conditions(m);
            ENSURE(checker.check(pr, conditions));
        }
    };
    for (auto kind : {OP_BADD, OP_BMUL, OP_BOR, OP_BAND}) {
        for (unsigned n : {3u, 4u, 17u, 127u, 128u, 129u}) {
            expr_ref source(m.mk_app(bv.get_family_id(), kind, n, bits.data()), m);
            check(source);
            ENSURE(to_app(result)->get_num_args() == 2 && to_app(result)->get_decl_kind() == kind);
        }
        expr_ref numeral(bv.mk_numeral(rational(3), 8), m);
        expr* args[] = {numeral, bits.get(0), bits.get(1), bits.get(2)};
        expr_ref source(m.mk_app(bv.get_family_id(), kind, 4, args), m);
        check(source);
        ENSURE(to_app(result)->get_arg(0) == numeral);
    }
    expr_ref zero(bv.mk_numeral(rational(0), 8), m);
    expr_ref binary(bv.mk_bv_add(bits.get(0), zero), m);
    check(binary);
    ENSURE(result == binary);
    expr_ref p(m.mk_const(symbol("bool_p"), m.mk_bool_sort()), m), truth(m.mk_true(), m);
    expr_ref boolean(m.mk_and(p, truth), m);
    check(boolean);
    ENSURE(result == boolean);
    expr_ref one(arith.mk_int(1), m), integer_zero(arith.mk_int(0), m);
    expr_ref arithmetic(arith.mk_add(one, integer_zero), m);
    check(arithmetic);
    ENSURE(result == arithmetic);
    expr_ref_vector sums(m);
    for (unsigned i = 0; i < 12; ++i)
        sums.push_back(m.mk_app(bv.get_family_id(), OP_BADD, i + 3, bits.data()));
    auto* bv_sort = bv.mk_sort(8);
    sort* sorts[] = {bv_sort, bv_sort};
    symbol names[] = {symbol("x"), symbol("unused")};
    expr_ref bound(m.mk_var(0, bv_sort), m);
    expr* args[] = {bound, bits.get(0), bits.get(1)};
    expr_ref sum(m.mk_app(bv.get_family_id(), OP_BADD, 3, args), m);
    expr_ref body(m.mk_eq(sum, zero), m);
    func_decl_ref f(m.mk_func_decl(symbol("f"), bv_sort, bv_sort), m);
    app_ref pat_term(m.mk_app(f, sum.get()), m), pattern(m.mk_pattern(pat_term.get()), m);
    expr* patterns[] = {pattern};
    quantifier_ref quantified(m.mk_forall(2, sorts, names, body, 7, symbol("sharing-qid"),
                                          symbol("sharing-skid"), 1, patterns), m);
    check(quantified);
    ENSURE(to_quantifier(result)->get_num_decls() == 2 && to_quantifier(result)->get_weight() == 7);
    ENSURE(to_quantifier(result)->get_qid() == symbol("sharing-qid"));
    ENSURE(to_quantifier(result)->get_num_patterns() == 1);
    expr* no_patterns[] = {pat_term};
    quantifier_ref no_pattern(m.mk_forall(2, sorts, names, body, 5, symbol("no-pattern"),
                                         symbol::null, 0, nullptr, 1, no_patterns), m);
    check(no_pattern);
    expr_ref untouched_body(m.mk_eq(bound, zero), m);
    quantifier_ref untouched(m.mk_forall(2, sorts, names, untouched_body, 5, symbol("untouched"),
                                        symbol::null, 0, nullptr, 1, no_patterns), m);
    check(untouched);
    quantifier_ref lambda(m.mk_lambda(1, &bv_sort, names, sum), m);
    check(lambda);
    func_decl_ref g(m.mk_func_decl(symbol("g"), bv_sort, bv_sort), m);
    expr_ref deep(sum, m);
    for (unsigned i = 0; i < 2048; ++i) deep = m.mk_app(g, deep.get());
    check(deep);

    ast_manager target(ast_config{proofs ? PGM_ENABLED : PGM_DISABLED});
    reg_decl_plugins(target);
    ast_translation tr(m, target);
    maximize_bv_sharing_rw translated(target);
    translated.translate(native, tr);
    legacy_sharing_cfg target_cfg(target);
    target_cfg.rules.translate(cfg.rules, tr);
    rewriter_tpl<legacy_sharing_cfg> target_legacy(target, proofs, target_cfg);
    expr_ref input(tr(sums.get(5)), target), after(target), expected(target);
    proof_ref after_pr(target), expected_pr(target);
    translated(input, after, after_pr);
    target_legacy(input, expected, expected_pr);
    ENSURE(after == expected);
    native.push_scope();
    cfg.rules.push_scope();
    for (auto* sum : sums) check(sum);
    native.pop_scope(1);
    cfg.rules.pop_scope(1);
    native.reset();
    cfg.rules.reset();
    for (auto* sum : sums) check(sum);
    expr* fresh_args[] = {bits.get(139), bits.get(0), bits.get(1)};
    expr_ref fresh(m.mk_app(bv.get_family_id(), OP_BADD, 3, fresh_args), m);
    native(fresh, result, pr);
    legacy(fresh, reference, reference_pr);
    // Reset retains each driver's opportunistic traversal memo, not a canonical shape.
    expr_ref native_eq(m.mk_eq(fresh, result), m), legacy_eq(m.mk_eq(fresh, reference), m);
    expr_ref both(m.mk_and(native_eq, legacy_eq), m), negated(m.mk_not(both), m);
    solver_ref solver = mk_smt_solver(m, params_ref(), symbol::null);
    solver->assert_expr(negated);
    scoped_rlimit limit(m.limit(), 1000000);
    ENSURE(solver->check_sat(0, nullptr) == l_false);
}

void global_options_contract() {
    struct reset_globals { ~reset_globals() { gparams::reset(); } } reset;
    gparams::set("rewriter.max_steps", "0");
    gparams::set("rewriter.max_memory", "0");
    gparams::set("rewriter.rewrite_patterns", "false");
    gparams::set("rewriter.flat", "true");
    gparams::set("rewriter.cache_all", "true");
    ast_manager m(ast_config{PGM_ENABLED});
    reg_decl_plugins(m);
    bv_util bv(m);
    auto* sort = bv.mk_sort(8);
    expr_ref x(m.mk_var(0, sort), m), y(m.mk_const(symbol("y"), sort), m);
    expr_ref z(m.mk_const(symbol("z"), sort), m), truth(m.mk_true(), m);
    expr* args[] = {x, y, z};
    app_ref sum(m.mk_app(bv.get_family_id(), OP_BADD, 3, args), m);
    app_ref pattern(m.mk_pattern(sum.get()), m);
    expr* patterns[] = {pattern};
    symbol name("x");
    quantifier_ref source(m.mk_forall(1, &sort, &name, truth, 1, symbol::null, symbol::null, 1, patterns), m);
    maximize_bv_sharing_rw native(m);
    legacy_sharing_cfg cfg(m);
    rewriter_tpl<legacy_sharing_cfg> legacy(m, true, cfg);
    expr_ref result(m), reference(m);
    proof_ref pr(m), reference_pr(m);
    native(source, result, pr);
    legacy(source, reference, reference_pr);
    ENSURE(result == reference && result != source && is_quantifier(result));
    ENSURE(to_quantifier(result)->get_num_decls() == 1 && to_quantifier(result)->get_num_patterns() == 1);
    ENSURE(to_app(to_app(to_quantifier(result)->get_pattern(0))->get_arg(0))->get_num_args() == 2);
}

void ownership_and_proof_mode(bool proofs) {
    auto retained = [&](bool use_native) {
        ast_manager m(ast_config{proofs ? PGM_ENABLED : PGM_DISABLED});
        reg_decl_plugins(m);
        expr_ref p(m.mk_const(symbol("p"), m.mk_bool_sort()), m);
        expr_ref q(m.mk_const(symbol("q"), m.mk_bool_sort()), m);
        expr_ref child(m.mk_or(p, q), m), source(m.mk_and(child, p), m), result(m);
        proof_ref pr(m);
        if (use_native) {
            maximize_bv_sharing_rw rw(m);
            rw(source, result, pr);
            return child->get_ref_count();
        }
        legacy_sharing_cfg cfg(m);
        rewriter_tpl<legacy_sharing_cfg> rw(m, proofs, cfg);
        rw(source, result, pr);
        return child->get_ref_count();
    };
    ENSURE(retained(true) == retained(false));
    ast_manager m(ast_config{proofs ? PGM_ENABLED : PGM_DISABLED});
    reg_decl_plugins(m);
    bv_util bv(m);
    auto* sort = bv.mk_sort(8);
    expr_ref x(m.mk_const(symbol("x"), sort), m), y(m.mk_const(symbol("y"), sort), m);
    expr_ref z(m.mk_const(symbol("z"), sort), m), result(m), reference(m);
    expr* args[] = {x, y, z};
    expr_ref sum(m.mk_app(bv.get_family_id(), OP_BADD, 3, args), m);
    maximize_bv_sharing_rw native(m);
    legacy_sharing_cfg cfg(m);
    rewriter_tpl<legacy_sharing_cfg> legacy(m, proofs, cfg);
    proof_ref pr(m), reference_pr(m);
    scoped_proof_mode mode(m, proofs ? PGM_DISABLED : PGM_ENABLED);
    for (auto* source : {x.get(), sum.get()}) {
        native(source, result, pr);
        legacy(source, reference, reference_pr);
        ENSURE(result == reference && static_cast<bool>(pr) == static_cast<bool>(reference_pr));
    }
}

void cancellation_contract() {
    ast_manager m(ast_config{PGM_ENABLED});
    reg_decl_plugins(m);
    bv_util bv(m);
    expr_ref_vector args(m);
    for (unsigned i = 0; i < 16; ++i)
        args.push_back(m.mk_const(symbol(i), bv.mk_sort(8)));
    expr_ref source(m.mk_app(bv.get_family_id(), OP_BADD, args.size(), args.data()), m);
    bool completed = false, interrupted_after_work = false;
    for (unsigned budget = 1; budget < 512; ++budget) {
        maximize_bv_sharing_rw rw(m);
        expr_ref result(m.mk_true(), m), sentinel(result, m);
        proof_ref pr(m);
        bool canceled = false;
        auto before = m.limit().count();
        {
            scoped_rlimit limit(m.limit(), budget);
            try { rw(source, result, pr); }
            catch (rewriter_exception const&) { canceled = true; }
            interrupted_after_work |= canceled && m.limit().count() - before > 64;
        }
        if (!canceled) { completed = true; break; }
        ENSURE(result == sentinel && !pr);
        rw(source, result, pr);
        ENSURE(result != source && pr && m.get_fact(pr) == m.mk_eq(source, result));
    }
    ENSURE(completed && interrupted_after_work);
    expr_ref_vector booleans(m);
    for (unsigned i = 0; i < 8; ++i)
        booleans.push_back(m.mk_fresh_const("p", m.mk_bool_sort()));
    expr_ref unchanged(m.mk_and(booleans), m), result(m.mk_false(), m), sentinel(result, m);
    proof_ref pr(m);
    maximize_bv_sharing_rw rw(m);
    bool canceled = false;
    {
        scoped_rlimit limit(m.limit(), 4);
        try { rw(unchanged, result, pr); }
        catch (rewriter_exception const&) { canceled = true; }
    }
    ENSURE(canceled && result == sentinel && !pr);
    rw(unchanged, result, pr);
    ENSURE(result == unchanged && pr && m.get_fact(pr) == m.mk_eq(unchanged, result));
}

}

void tst_arena_bv_sharing() {
    structural_contract(false);
    structural_contract(true);
    sharing_contract(false);
    sharing_contract(true);
    ownership_and_proof_mode(false);
    ownership_and_proof_mode(true);
    global_options_contract();
    cancellation_contract();
}
