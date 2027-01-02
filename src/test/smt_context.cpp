
/*++
Copyright (c) 2015 Microsoft Corporation
--*/

#include "smt/smt_context.h"
#include "smt/mam.h"
#include "smt/smt_solver.h"
#include "smt/smt_case_split_queue.h"
#include "smt/theory_nseq.h"
#include "smt/seq_nseq_ambient_context.h"
#include "smt/theory_seq_empty.h"
#include "math/lp/lar_solver.h"
#include "ast/reg_decl_plugins.h"
#include "ast/arith_decl_plugin.h"
#include "ast/seq_decl_plugin.h"
#include "ast/seq/seq_proof.h"
#include "ast/ast_util.h"
#include "ast/for_each_expr.h"
#include "ast/rewriter/var_subst.h"
#include "ast/proofs/proof_checker.h"
#include "ast/converters/generic_model_converter.h"
#include "cmd_context/cmd_context.h"
#include "util/gparams.h"
#include "parsers/smt2/smt2parser.h"
#include "ast/rewriter/distribute_forall.h"
#include "ast/rewriter/array_rewriter.h"
#include "ast/simplifiers/distribute_forall.h"
#include "solver/solver.h"
#include "solver/assertions/asserted_formulas.h"
#include "solver/solver2tactic.h"
#include "model/model.h"
#include "qe/qsat.h"
#include "tactic/goal.h"
#include "tactic/tactic.h"
#include "tactic/tactical.h"
#include "tactic/bv/bit_blaster_tactic.h"
#include "tactic/core/simplify_tactic.h"
#include "tactic/fpa/fpa2bv_tactic.h"
#include "tactic/smtlogics/quant_tactics.h"
#include "tactic/smtlogics/smt_tactic.h"
#include <cstring>
#include <sstream>

// #12319: every integer in [10, 20] has exactly two decimal digits.
static void check_optinf_itos_length() {
    ast_manager m;
    reg_decl_plugins(m);
    seq_util seq(m);
    arith_util a(m);
    smt_params params;
    params.m_arith_mode = arith_solver_id::AS_OPTINF;
    smt::context ctx(m, params);
    expr_ref x(m.mk_const("x", a.mk_int()), m);
    ctx.assert_expr(m.mk_eq(x, seq.str.mk_length(seq.str.mk_itos(x))));
    ctx.assert_expr(a.mk_ge(x, a.mk_int(10)));
    ctx.assert_expr(a.mk_le(x, a.mk_int(20)));
    ENSURE(ctx.check() == l_false);
}

// The context must own the reason for unknown: callers pass text that they free
// right after, such as ex.what() or the reason found by a worker of smt.threads.
static void check_reason_unknown_lifetime() {
    ast_manager m;
    reg_decl_plugins(m);
    ref<solver> s = mk_smt_solver(m, params_ref(), symbol::null);
    std::string expected(64, 'x');
    std::string reason = expected;
    s->set_reason_unknown(reason.c_str());
    reason.assign(64, 'y');
    ENSURE(s->reason_unknown() == expected);
}

static void check_sequence_solver_aliases() {
    for (char const* solver : {"nseq", "seq", "auto", "empty"}) {
        for (bool qf_s : {false, true}) {
            ast_manager m;
            reg_decl_plugins(m);
            seq_util seq(m);
            arith_util arith(m);
            smt_params params;
            params.m_string_solver = symbol(solver);
            smt::context ctx(m, params);
            if (qf_s)
                ENSURE(ctx.set_logic(symbol("QF_S")));
            expr_ref x(m.mk_const("x", seq.str.mk_string_sort()), m);
            if (!strcmp(solver, "empty")) {
                ctx.assert_expr(seq.str.mk_contains(x, seq.str.mk_string("a")));
                ENSURE(ctx.check() == l_undef);
                ENSURE(dynamic_cast<smt::theory_seq_empty*>(ctx.get_theory(seq.get_family_id())));
                continue;
            }
            expr_ref len(seq.str.mk_length(x), m);
            ctx.assert_expr(m.mk_eq(len, arith.mk_int(2)));
            ENSURE(ctx.check() == l_true);
            ENSURE(dynamic_cast<smt::theory_nseq*>(ctx.get_theory(seq.get_family_id())));
            ctx.push();
            ctx.assert_expr(m.mk_eq(x, seq.str.mk_string("a")));
            ENSURE(ctx.check() == l_false);
            ctx.pop(1);
            ENSURE(ctx.check() == l_true);
        }
    }
}

static void check_nseq_incremental_length_model() {
    for (char const* constraint : {
             "(= 0 (str.len (str.replace x \"\" \"\")))",
             "(= 0 (str.len x))",
             "(= 2 (str.len x))"}) {
        ast_manager m;
        reg_decl_plugins(m);
        cmd_context cmd(false, &m);
        cmd.set_solver_factory(mk_smt_strategic_solver_factory());
        std::ostringstream out;
        cmd.set_regular_stream(out);
        std::string input =
            "(push 1)(declare-fun y () String)"
            "(assert (> (str.len y) 0))(check-sat)"
            "(declare-fun x () String)(assert " + std::string(constraint) + ")"
            "(check-sat)(get-value (" + std::string(constraint) + "))";
        std::istringstream is(input);
        ENSURE(parse_smt2_commands(cmd, is));
        ENSURE(out.str().find("sat\nsat\n") == 0);
        ENSURE(out.str().find("true") != std::string::npos);
    }
}

static void check_nseq_bounded_replace_search() {
    ast_manager m;
    reg_decl_plugins(m);
    cmd_context cmd(false, &m);
    cmd.set_solver_factory(mk_smt_strategic_solver_factory());
    cmd.params().set_rlimit(500000);
    std::ostringstream out;
    cmd.set_regular_stream(out);
    std::istringstream input(R"(
        (set-option :model_validate true)
        (declare-fun a () String)
        (declare-fun b () String)
        (declare-fun c () String)
        (assert (distinct (str.substr a 3 (str.len b)) ""))
        (assert (distinct
                 (ite (= (str.len (str.substr (str.replace a b "") 0 (- (str.len c)))) 1) 0 2)
                 (ite (= (str.at (str.replace a b "") 2) "") 1 2)))
        (check-sat)
    )");
    ENSURE(parse_smt2_commands(cmd, input));
    ENSURE(out.str() == "sat\n");
    auto check_model = [&]() {
        model_ref model;
        cmd.get_solver()->get_model(model);
        ENSURE(model);
        for (expr* assertion : cmd.assertions())
            ENSURE(model->is_true(assertion));
    };
    check_model();
    out.str("");
    std::istringstream scoped(R"(
        (push 1)
        (assert (= (str.len b) 1))
        (check-sat)
        (pop 1)
        (check-sat)
    )");
    ENSURE(parse_smt2_commands(cmd, scoped));
    ENSURE(out.str() == "unsat\nsat\n");
    check_model();
}

static void check_nseq_fresh_value_model() {
    // Model construction picks a fresh value for an unconstrained (Seq Int)
    // token and then evaluates the token's length; the fresh value must stay
    // alive across that evaluation.
    ast_manager m;
    reg_decl_plugins(m);
    cmd_context cmd(false, &m);
    cmd.set_solver_factory(mk_smt_strategic_solver_factory());
    std::ostringstream out;
    cmd.set_regular_stream(out);
    std::istringstream is(
        "(set-option :model_validate true)\n"
        "(declare-const x1 Bool)\n"
        "(declare-const q0 (Seq Int))\n"
        "(declare-const q1 (Seq Int))\n"
        "(declare-const q (Seq Int))\n"
        "(declare-const k Int)\n"
        "(define-fun a1 () Bool (seq.suffixof (seq.replace q q1 (as seq.empty (Seq Int)))\n"
        "  (seq.replace q0 q1 (as seq.empty (Seq Int)))))\n"
        "(define-fun a2 () Bool (seq.prefixof q0 (ite x1 q (seq.unit k))))\n"
        "(define-fun a3 () Bool (= k (ite (< 0 (seq.len q0)) (seq.nth q0 0) 0)))\n"
        "(assert a1)(assert a2)(assert a3)\n"
        "(check-sat)\n"
        "(eval (and a1 a2 a3))\n");
    ENSURE(parse_smt2_commands(cmd, is));
    ENSURE(out.str() == "sat\ntrue\n");
}

static void check_nseq_ambient_literal_proof() {
    ast_manager m(ast_config{PGM_ENABLED});
    reg_decl_plugins(m);
    seq_util u(m);
    smt_params params;
    params.m_string_solver = symbol("nseq");
    smt::context ctx(m, params);
    expr_ref s(m.mk_const("s", u.str.mk_string_sort()), m);
    expr_ref empty(u.str.mk_empty(s->get_sort()), m);
    ctx.assert_expr(m.mk_eq(s, empty));
    ENSURE(ctx.check() == l_true);
    auto* th = dynamic_cast<smt::theory_nseq*>(ctx.get_theory(u.get_family_id()));
    ENSURE(th);
    seq::theory_nseq_ambient_context ac(*th);
    expr_ref a(m.mk_const("a", u.mk_char_sort()), m);
    expr_ref b(m.mk_const("b", u.mk_char_sort()), m);
    expr_ref equality(m.mk_eq(a, b), m), different(m.mk_not(equality), m);
    for (bool positive : {true, false}) {
        ctx.push();
        ctx.internalize(equality, false);
        ENSURE(!ac.literal_if_false(equality));
        smt::literal lit = ctx.get_literal(equality);
        ctx.assign(positive ? lit : ~lit, smt::b_justification::mk_axiom());
        if (positive) {
            ENSURE(!ac.literal_if_false(equality));
        }
        else {
            trail_stack trail;
            seq::eq_tree tree(trail, m.limit());
            auto* root = tree.mk_root();
            auto id = tree.register_facet<seq::eq_facet>(*root, m, u, tree.dep_mgr());
            ac.set_eq_id(id);
            tree.set_ambient_context(&ac);
            expr_ref lhs(u.str.mk_unit(a), m), rhs(u.str.mk_unit(b), m);
            root->facet_as<seq::eq_facet>(id).add_equation(lhs, rhs, tree.dep_mgr().mk_leaf(1));
            seq::proof_tracker proofs(m, tree.dep_mgr());
            proofs.set_context_facts([](expr_ref_vector&) {});
            proofs.begin(*root, "ambient-literal");
            proofs.start_step(*root, "eq-propagate", false);
            seq::eq_propagation propagation(m, u);
            ENSURE(propagation.propagate(*root) == stx::simplify_result::conflict);
            proofs.propagate(*root, "eq-propagate");
            proofs.end(*root, stx::search_result::unsat);
            expr_ref fact(proofs.get_fact(), m), pr(proofs.get_proof(), m);
            ENSURE(pr);
            ENSURE(any_of(subterms::ground(fact), [&](expr* e) { return e == different; }));
            ENSURE(any_of(subterms::ground(pr), [&](expr* e) {
                return m.is_proof(e) && m.is_hypothesis(to_app(e)) && m.get_fact(to_app(e)) == different;
            }));
        }
        ctx.pop(1);
    }
}

static void check_nseq_ambient_bound_dependencies() {
    ast_manager m(ast_config{PGM_ENABLED});
    reg_decl_plugins(m);
    seq_util u(m);
    arith_util a(m);
    smt_params params;
    params.m_string_solver = symbol("nseq");
    smt::context ctx(m, params);
    expr_ref s(m.mk_const("s", u.str.mk_string_sort()), m);
    expr_ref n(m.mk_const("n", a.mk_int()), m);
    expr_ref lower(a.mk_ge(n, a.mk_int(2)), m), upper(a.mk_le(n, a.mk_int(5)), m);
    ctx.assert_expr(m.mk_eq(s, u.str.mk_empty(s->get_sort())));
    ctx.assert_expr(lower);
    ctx.assert_expr(upper);
    ENSURE(ctx.check() == l_true);
    auto* th = dynamic_cast<smt::theory_nseq*>(ctx.get_theory(u.get_family_id()));
    ENSURE(th);
    seq::theory_nseq_ambient_context ac(*th);
    seq::eq_tree::dep_tracker dep = nullptr;
    rational lo, hi;
    ENSURE(ac.lower_bound(n, lo, dep, false) && lo == rational(2) && !dep);
    ENSURE(ac.upper_bound(n, hi, dep, false) && hi == rational(5) && !dep);
    scoped_dependency_manager<unsigned> dm;
    expr_ref probe(m.mk_const("probe", m.mk_bool_sort()), m);
    ENSURE(dm.contains(ac.add_conditional_dep(probe), 0));
    ENSURE(ac.lower_bound(n, lo, dep) && dep && dm.contains(dep, 2));
    ENSURE(ac.external_conditional_dep_expr(1) == lower);
    ENSURE(ac.upper_bound(n, hi, dep) && dep && dm.contains(dep, 4));
    ENSURE(ac.external_conditional_dep_expr(2) == upper);
}

static void check_arithmetic_normalization() {
    for (char const* solver : {"auto", "seq", "nseq"}) {
        for (bool proofs : {false, true}) {
            for (lbool arith_lhs : {l_undef, l_false, l_true}) {
                ast_manager m(ast_config{proofs ? PGM_ENABLED : PGM_DISABLED});
                reg_decl_plugins(m);
                arith_util arith(m);
                params_ref p;
                p.set_sym("string_solver", symbol(solver));
                if (arith_lhs != l_undef)
                    p.set_bool("arith_lhs", arith_lhs == l_true);
                smt_params params;
                params.updt_params(p);
                asserted_formulas formulas(m, params, p);
                sort* int_sort = arith.mk_int();
                expr_ref x(m.mk_const("x", int_sort), m);
                expr_ref y(m.mk_const("y", int_sort), m);
                expr_ref z(m.mk_const("z", int_sort), m);
                expr_ref sum(arith.mk_add(x, y), m);
                expr_ref equality(m.mk_eq(sum, z), m);
                formulas.assert_expr(equality);
                VERIFY(formulas.get_num_formulas() == 1);
                expr* lhs = nullptr, *rhs = nullptr;
                VERIFY(m.is_eq(formulas.get_formula(0), lhs, rhs));
                bool normalized = arith.is_zero(lhs) || arith.is_zero(rhs);
                VERIFY(normalized);
                if (proofs) {
                    proof_checker checker(m);
                    expr_ref_vector side_conditions(m);
                    VERIFY(checker.check(formulas.get_formula_proof(0), side_conditions));
                }
            }
        }
    }
}

static void check_nseq_symbolic_ncontains() {
    char const* constraints[] = {
        "(assert (str.in_re x (re.+ (str.to_re \"a\"))))"
        "(assert (= (str.len x) 2))"
        "(assert (str.in_re y (re.+ (str.to_re \"b\"))))"
        "(assert (= (str.len y) 1))",
        "(assert (= (str.len x) 2))"
        "(assert (= (str.at x 0) \"a\"))"
        "(assert (= (str.at x 1) \"a\"))"
        "(assert (= (str.len y) 1))"
        "(assert (= (str.at y 0) \"b\"))",
        "(assert (= x \"aa\"))"
        "(assert (= y \"b\"))",
    };
    for (bool proofs : {false, true}) {
        for (bool suffix : {false, true}) {
            for (char const* constraint : constraints) {
                ast_manager m(ast_config{proofs ? PGM_ENABLED : PGM_DISABLED});
                reg_decl_plugins(m);
                cmd_context cmd(false, &m);
                std::string input = "(declare-const x String)"
                                    "(declare-const y String)"
                                    "(declare-const z String)"
                                    "(assert (= (str.len z) 0))";
                input += constraint;
                input += suffix ? "(assert (not (str.contains (str.++ x \"a\" y) (str.++ x \"b\" z))))"
                                : "(assert (not (str.contains (str.++ x \"a\" y) (str.++ x \"b\"))))";
                std::istringstream is(input);
                ENSURE(parse_smt2_commands(cmd, is));
                params_ref p;
                p.set_sym("string_solver", symbol("nseq"));
                p.set_uint("timeout", 3000);
                ref<solver> slv = mk_smt2_solver(m, p, symbol::null);
                for (expr* assertion : cmd.assertions())
                    slv->assert_expr(assertion);
                // Incomplete symbolic containment may return unknown, but not sat.
                ENSURE(slv->check_sat(0, nullptr) != l_true);
            }
        }
    }
}

static void check_case_split_relevant_first() {
    for (unsigned strategy : {0u, 1u, 2u}) {
        for (unsigned relevancy : {0u, 2u}) {
            for (unsigned setting : {0u, 1u, 2u}) {
                ast_manager m;
                reg_decl_plugins(m);
                params_ref p;
                p.set_bool("auto_config", false);
                p.set_uint("case_split", strategy);
                p.set_uint("relevancy", relevancy);
                if (setting != 0)
                    p.set_bool("case_split_relevant_first", setting == 2);
                smt_params params;
                params.updt_params(p);
                params.m_random_var_freq = 0;
                smt::context ctx(m, params, p);
                ctx.push();
                app_ref irrelevant(m.mk_const("irrelevant", m.mk_bool_sort()), m);
                app_ref relevant(m.mk_const("relevant", m.mk_bool_sort()), m);
                ctx.internalize(irrelevant, false);
                ctx.internalize(relevant, false);
                ctx.mark_as_relevant(relevant.get());
                smt::bool_var vi = ctx.get_bool_var(irrelevant);
                smt::bool_var vr = ctx.get_bool_var(relevant);
                ctx.set_activity(vi, 2);
                ctx.set_activity(vr, 1);
                scoped_ptr<smt::case_split_queue> queue(smt::mk_case_split_queue(ctx, params));
                queue->mk_var_eh(vi);
                queue->mk_var_eh(vr);
                bool relevant_first = setting == 2 && relevancy != 0;
                smt::bool_var next;
                lbool phase;
                queue->next_case_split(next, phase);
                VERIFY(next == (relevant_first ? vr : vi));
                queue->next_case_split(next, phase);
                VERIFY(next == (relevant_first ? vi : vr));
                queue->next_case_split(next, phase);
                VERIFY(next == smt::null_bool_var);
            }
        }
    }
}

static void check_late_equality_justification() {
    for (bool proofs : {false, true}) {
        ast_manager m(ast_config{proofs ? PGM_ENABLED : PGM_DISABLED});
        reg_decl_plugins(m);
        cmd_context cmd(false, &m);
        std::istringstream is(
            "(declare-sort U 0)\n"
            "(declare-const i U)\n"
            "(declare-const d U)\n"
            "(declare-const c U)\n"
            "(declare-const t Bool)\n"
            "(declare-const p Bool)\n"
            "(declare-const z Bool)\n"
            "(declare-const e Bool)\n"
            "(declare-const a (Array U Bool))\n"
            "(declare-const b (Array U Bool))\n"
            "(assert (= a (lambda ((x U)) (= x c))))\n"
            "(assert (not (select b i)))\n"
            "(assert (or t (= b a)))\n"
            "(assert (or t (not p)))\n"
            "(assert (or (not t) (not p)))\n"
            "(assert (or (= b a) p))\n"
            "(assert (or (= i d) z))\n"
            "(assert (or (= d c) z))\n"
            "(assert (or (not z) e))\n");
        VERIFY(parse_smt2_commands(cmd, is));
        params_ref p;
        ref<solver> slv = mk_smt2_solver(m, p, symbol::null);
        for (expr* a : cmd.assertions())
            slv->assert_expr(a);
        VERIFY(l_true == slv->check_sat(0, nullptr));
    }
}

static void check_sat_smt_recfun(char const* input)
{
    ast_manager m;
    reg_decl_plugins(m);
    cmd_context cmd(false, &m);
    std::istringstream is(input);
    VERIFY(parse_smt2_commands(cmd, is));
    params_ref p;
    p.set_bool("smt", true);
    ref<solver> slv = mk_smt2_solver(m, p, symbol::null);
    for (expr* a : cmd.assertions())
        slv->assert_expr(a);
    VERIFY(l_true == slv->check_sat(0, nullptr));
}

static void check_sat_smt_model(char const* input)
{
    ast_manager m;
    reg_decl_plugins(m);
    cmd_context cmd(false, &m);
    std::istringstream is(input);
    VERIFY(parse_smt2_commands(cmd, is));
    params_ref p;
    p.set_bool("smt", true);
    ref<solver> slv = mk_smt2_solver(m, p, symbol::null);
    for (expr* a : cmd.assertions())
        slv->assert_expr(a);
    VERIFY(l_true == slv->check_sat(0, nullptr));
    model_ref model;
    slv->get_model(model);
    VERIFY(model);
}

static lbool check_sat_smt_result(char const* input)
{
    ast_manager m;
    reg_decl_plugins(m);
    cmd_context cmd(false, &m);
    std::istringstream is(input);
    VERIFY(parse_smt2_commands(cmd, is));
    params_ref p;
    p.set_bool("smt", true);
    ref<solver> slv = mk_smt2_solver(m, p, symbol::null);
    for (expr* a : cmd.assertions())
        slv->assert_expr(a);
    return slv->check_sat(0, nullptr);
}

static void check_recfun_rlimit(char const* input, unsigned rlimit) {
    ast_manager m;
    reg_decl_plugins(m);
    cmd_context cmd(false, &m);
    cmd.set_solver_factory(mk_smt_strategic_solver_factory());
    cmd.params().set_rlimit(rlimit);
    std::ostringstream out;
    cmd.set_regular_stream(out);
    std::istringstream is(input);
    VERIFY(parse_smt2_commands(cmd, is));
    cmd.check_sat(0, nullptr);
    VERIFY(cmd.cs_state() == cmd_context::css_unknown);
    VERIFY(out.str() == "unknown\n");
}

// Labels are eliminated by NNF preprocessing; the QF_UF/QF_LIA configurations
// disable it, so labelled formulas must select the configuration for ALL.
static void check_quantifier_free_labels() {
    auto check = [](char const* input, cmd_context::check_sat_state expected) {
        ast_manager m;
        reg_decl_plugins(m);
        cmd_context cmd(false, &m);
        cmd.set_solver_factory(mk_smt_strategic_solver_factory());
        std::ostringstream out;
        cmd.set_regular_stream(out);
        std::istringstream is(input);
        VERIFY(parse_smt2_commands(cmd, is));
        cmd.check_sat(0, nullptr);
        VERIFY(cmd.cs_state() == expected);
    };
    check("(declare-const p Bool)(declare-const q Bool)"
          "(assert (! (or p q) :lblneg L))(assert (not p))(assert (not q))",
          cmd_context::css_unsat);
    check("(declare-const p Bool)(declare-const x Int)"
          "(assert (! (and p (> x 0)) :lblpos L))(assert (<= x 0))",
          cmd_context::css_unsat);
    check("(declare-const p Bool)(declare-const q Bool)"
          "(assert (! (or p q) :lblneg L))(assert (not p))",
          cmd_context::css_sat);
    check("(declare-fun P (Int) Bool)"
          "(assert (! (forall ((x Int)) (P x)) :lblpos L))(assert (not (P 3)))",
          cmd_context::css_unsat);
}

// The helpers below have internal linkage: all tests are linked into one binary, and a helper
// of the same name with a different layout in another test file (api.cpp has a similar
// scoped_global_param) would violate the one definition rule.
namespace {

// Set a global parameter and restore its previous value on scope exit.
struct scoped_set_gparam {
    char const* m_name;
    std::string m_old;
    scoped_set_gparam(char const* name, char const* value): m_name(name), m_old(gparams::get_value(name)) {
        gparams::set(name, value);
    }
    ~scoped_set_gparam() {
        gparams::set(m_name, m_old.c_str());
    }
};

static void check_const_array_store_chain(bool sat_smt) {
    // Two constant arrays that are equal to stores over a common base. Index
    // #b10 would have to map to both #b0 and #b1, so the formula is unsat.
    scoped_set_gparam sat_smt_param("sat.smt", sat_smt ? "true" : "false");
    ast_manager m;
    reg_decl_plugins(m);
    cmd_context cmd(false, &m);
    cmd.set_solver_factory(mk_smt_strategic_solver_factory());
    std::ostringstream out;
    cmd.set_regular_stream(out);
    std::string input = R"(
        (set-option :model_validate true)
        (set-logic QF_ABV)
        (declare-const a (Array (_ BitVec 2) (_ BitVec 1)))
        (assert (= ((as const (Array (_ BitVec 2) (_ BitVec 1))) #b0) (store a #b00 #b0)))
        (assert (= ((as const (Array (_ BitVec 2) (_ BitVec 1))) #b1) (store a #b01 #b1)))
        (check-sat)
    )";
    std::istringstream is(input);
    ENSURE(parse_smt2_commands(cmd, is));
    ENSURE(out.str() == "unsat\n");
}

static void check_as_array_late_select() {
    // The read-over-write axiom creates (select (_ as-array f) i) after the
    // as-array term was registered. It is equal to (f i), so the formula is unsat.
    ast_manager m;
    reg_decl_plugins(m);
    cmd_context cmd(false, &m);
    cmd.set_solver_factory(mk_smt_strategic_solver_factory());
    std::ostringstream out;
    cmd.set_regular_stream(out);
    std::istringstream is(R"(
        (set-option :model_validate true)
        (declare-const i (_ BitVec 1))
        (declare-const a (Array (_ BitVec 1) Int))
        (declare-fun f ((_ BitVec 1)) Int)
        (assert (distinct
          (select (_ as-array f) i)
          (select (store a i
            (select (store (_ as-array f) (_ bv1 1) (select (_ as-array f) (_ bv1 1))) i)) i)))
        (assert (= 0 (select (_ as-array f) (_ bv1 1))))
        (check-sat)
    )");
    ENSURE(parse_smt2_commands(cmd, is));
    ENSURE(out.str() == "unsat\n");
}

// Running into the unfolding budget is slow in debug builds. Use a small budget.
struct scoped_recfun_unfold_limit : scoped_set_gparam {
    scoped_recfun_unfold_limit(char const* limit): scoped_set_gparam("rewriter.max_recfun_unfoldings", limit) {}
};

}

static void check_recfun_rlimits() {
    scoped_recfun_unfold_limit _limit("1000");
    for (char const* input : {
            "(define-fun-rec f ((x Int)) Int (f x))\n"
            "(assert (= (f 0) 1))\n",
            "(define-fun-rec f ((x Int)) Int (+ 1 (f (+ x 1))))\n"
            "(assert (= (f 0) 1))\n",
            "(define-fun-rec f () Int (+ 1 f))\n"
            "(assert (= f 1))\n",
            "(define-funs-rec ((f ((x Int)) Int) (g ((x Int)) Int))"
            " ((g x) (f x)))\n"
            "(assert (= (f 0) 1))\n",
            // unfolding on values that does not terminate
            "(define-fun-rec f ((x Int)) Int (ite (> x 0) 0 (f x)))\n"
            "(assert (= (f 0) 1))\n",
            "(define-fun-rec f ((x Int)) Int (ite (> x 0) 0 (f (+ x 0))))\n"
            "(assert (= (f 0) 1))\n",
            "(define-fun-rec f ((x Int)) Int (ite (> x 0) 0 (f (- x 1))))\n"
            "(assert (= (f 0) 1))\n",
            "(define-fun-rec f ((x Int) (y Int)) Int (ite (> (+ x y) 5) 0 (f y x)))\n"
            "(assert (= (f 0 1) 1))\n",
            "(define-funs-rec ((f ((x Int)) Int) (g ((x Int)) Int))"
            " ((g x) (ite (> x 0) 0 (f x))))\n"
            "(assert (= (f 0) 1))\n"}) {
        check_recfun_rlimit(input, 1);
    }
    check_recfun_rlimit(
        "(define-fun-rec f ((x Int)) Int (+ 1 (f (+ x 1))))\n"
        "(assert (= (f 0) 1))\n", 1000);
}

static void check_recfun_output(char const* input, char const* expected) {
    ast_manager m;
    reg_decl_plugins(m);
    cmd_context cmd(false, &m);
    cmd.set_solver_factory(mk_smt_strategic_solver_factory());
    std::ostringstream out;
    cmd.set_regular_stream(out);
    std::istringstream is(input);
    VERIFY(parse_smt2_commands(cmd, is));
    if (out.str() != expected)
        std::cout << "expected:\n" << expected << "got:\n" << out.str();
    VERIFY(out.str() == expected);
}

// The recfun solver of the SAT/SMT core (sat.euf, sat.smt) kept the guards of case predicates
// across a user pop. Guards of a recursive function defined inside the popped scope then
// referred to a definition that was erased (crash in get_case_def) or replaced (the guard
// conditions of the old definition were asserted for the new one: spurious unsat).
// The solver now drops the guards introduced in a popped user scope. The first two sessions
// fail without that. The other sessions pin down what must not change with it: guards are
// dropped only by a user pop, and a dropped guard leaves nothing behind.
// Guards of the innermost user scope must survive the pops of the search too. No session
// here detects a solver that drops them there by its answers; debug builds assert in
// recfun::solver::pop that a guard is dropped only when its user scope is popped.
static void check_sat_core_recfun_user_pop() {
    for (char const* core : {"sat.euf", "sat.smt"}) {
        scoped_set_gparam _core(core, "true");
        // The definition is replaced after the pop. This session comes first: without the fix
        // it reports the wrong answer, while the next one crashes.
        check_recfun_output(
            "(declare-const x Int)\n"
            "(assert (or (= x 1) (= x 2)))\n"
            "(push)\n"
            "(define-fun-rec f ((n Int)) Int (ite (<= n 0) 0 (+ 1 (f (- n 1)))))\n"
            "(assert (= (f x) 0))\n"
            "(check-sat)\n"
            "(pop)\n"
            "(define-fun-rec f ((n Int)) Int (ite (<= n 5) 42 (+ 1 (f (- n 1)))))\n"
            "(define-fun-rec g ((n Int)) Int (ite (<= n 0) 0 (+ 1 (g (- n 1)))))\n"
            "(assert (= (f x) 42))\n"
            "(assert (>= (g x) 1))\n"
            "(check-sat)\n",
            "unsat\nsat\n");
        // The definition is gone after the pop.
        check_recfun_output(
            "(declare-const x Int)\n"
            "(assert (or (= x 1) (= x 2)))\n"
            "(push)\n"
            "(define-fun-rec f ((n Int)) Int (ite (<= n 0) 0 (+ 1 (f (- n 1)))))\n"
            "(assert (= (f x) 0))\n"
            "(check-sat)\n"
            "(pop)\n"
            "(check-sat)\n",
            "unsat\nsat\n");
        // A definition of an outer scope is unfolded inside a scope and needed again after the pop.
        check_recfun_output(
            "(declare-const x Int)\n"
            "(assert (or (= x 1) (= x 2)))\n"
            "(define-fun-rec f ((n Int)) Int (ite (<= n 0) 0 (+ 1 (f (- n 1)))))\n"
            "(push)\n"
            "(assert (= (f x) 0))\n"
            "(check-sat)\n"
            "(pop)\n"
            "(assert (= (f x) 2))\n"
            "(check-sat)\n"
            "(push)\n"
            "(assert (= (f (+ x 1)) 2))\n"
            "(check-sat)\n"
            "(pop)\n"
            "(check-sat)\n",
            "unsat\nsat\nunsat\nsat\n");
        // Guards must survive the pops of the search: the unsat core of a round names disabled
        // guards, and a guard that was dropped in between is no longer recognized there, so
        // that the check can end with unsat. There is no user scope here. q(0) = 7, q(1) = 9,
        // q(2) = 11, q(3) = 13, so x = 0 and x = 1 are solutions.
        check_recfun_output(
            "(declare-const x Int)\n"
            "(assert (or (= x 0) (= x 1) (= x 2) (= x 3)))\n"
            "(define-fun-rec q ((n Int)) Int (ite (<= n -1) 5 (+ 2 (q (- n 1)))))\n"
            "(assert (and (distinct x 3) (distinct (q x) 11)))\n"
            "(check-sat)\n",
            "sat\n");
        // A dropped guard must not leave its entry in the map of pending guard conditions:
        // a guard that is created later at the same address would not be registered as
        // disabled. Whether this session detects such an entry depends on the allocator
        // handing out the address of a dropped guard again, which it does for the term
        // order of this session at the time of writing, and which the test cannot enforce.
        // Debug builds check the size of the map in recfun::solver::pop instead.
        // h(2) = 3, h(3) = 4, h(4) = 5, h(5) = 6, so x = 2, y = 2 is a solution.
        check_recfun_output(
            "(declare-const x Int)\n"
            "(declare-const y Int)\n"
            "(assert (or (= x 0) (= x 1) (= x 2) (= x 3)))\n"
            "(assert (and (<= 0 y) (<= y 3)))\n"
            "(define-fun-rec h ((n Int)) Int (ite (<= n 1) 2 (ite (>= n 6) 5 (+ 1 (h (- n 1))))))\n"
            "(assert (distinct (h (+ x 2)) 6))\n"
            "(push)\n"
            "(pop)\n"
            "(assert (=> (<= (h (+ x y)) 4) (= (h x) 4)))\n"
            "(assert (not (= (h (h y)) 3)))\n"
            "(push)\n"
            "(push)\n"
            "(check-sat)\n"
            "(pop 2)\n"
            "(check-sat)\n"
            "(check-sat)\n",
            "sat\nsat\nsat\n");
        // A dropped guard must not stay in the sets of disabled or enabled guards: it would
        // be enabled again after the pop, when its pending conditions are gone.
        // q(y) is 4, 4, 7, 10 for y = 0..3 and f(x) is 3, -2, 3, -2 for x = 0..3, so
        // (<= (q y) (f x)) never holds.
        check_recfun_output(
            "(declare-const x Int)\n"
            "(declare-const y Int)\n"
            "(assert (and (<= 0 x) (<= x 3)))\n"
            "(assert (and (<= 0 y) (<= y 3)))\n"
            "(define-fun-rec q ((n Int)) Int (ite (<= n 1) 4 (+ 3 (q (- n 1)))))\n"
            "(define-fun-rec f ((n Int)) Int (ite (<= n 0) 3 (- 1 (f (- n 1)))))\n"
            "(assert (<= (q y) (f x)))\n"
            "(push)\n"
            "(check-sat)\n"
            "(assert (or (distinct (f y) 0) (= (q (+ x y)) 8)))\n"
            "(check-sat)\n"
            "(pop 1)\n"
            "(check-sat)\n",
            "unsat\nunsat\nunsat\n");
    }
}

// A recursive function that is popped and defined again (issue #12201), for the simplifiers that
// keep a rewriter, or a pipeline that contains one. The simplify simplifier is part of the
// preprocessing of sat.smt.
static void check_recfun_redefined_after_simplifier_pop() {
    auto check = [](std::string const& prefix) {
        // After the pop f(3) = 9.
        check_recfun_output((prefix +
            "(push 1)\n"
            "(define-fun-rec f ((x Int)) Int (ite (<= x 0) 0 (+ 2 (f (- x 1)))))\n"
            "(assert (= (f 3) 6))\n"
            "(check-sat)\n"
            "(pop 1)\n"
            "(define-fun-rec f ((x Int)) Int (ite (<= x 0) 0 (+ 3 (f (- x 1)))))\n"
            "(assert (= (f 3) 9))\n"
            "(check-sat)\n").c_str(), "sat\nsat\n");
        // After the pop p(5) unfolds to p(-1), which is false.
        check_recfun_output((prefix +
            "(push 1)\n"
            "(define-fun-rec p ((x Int)) Bool (ite (<= x 0) true (p (- x 2))))\n"
            "(assert (p 5))\n"
            "(check-sat)\n"
            "(pop 1)\n"
            "(define-fun-rec p ((x Int)) Bool (ite (<= x 0) (= x 0) (p (- x 2))))\n"
            "(assert (p 5))\n"
            "(check-sat)\n").c_str(), "sat\nunsat\n");
    };
    for (char const* simplifier : {"simplify", "fold-unfold", "propagate-ineqs", "ff-simplify"})
        check(std::string("(set-simplifier ") + simplifier + ")\n");
    scoped_set_gparam _core("sat.smt", "true");
    check("");
}

// The default core (theory_recfun) asserts the clauses that tie the case predicate of an enabled
// guard to its conditions when a round of iterative deepening starts. A guard enabled in a check
// inside a user scope stayed enabled after the pop, but its clauses were popped: the case predicate
// was then free, and the next check could pick the body of a case whose conditions do not hold.
// f(0) = 2, f(1) = 1, f(2) = 1, f(3) = 0, f(4) = 0, f(5) = -1, f(6) = -1.
static void check_smt_recfun_user_pop_enabled_guards() {
    char const* def =
        "(declare-const x Int)\n"
        "(declare-const y Int)\n"
        "(define-fun-rec f ((n Int)) Int (ite (<= n 0) 2 (ite (= (mod n 2) 0) (f (- n 1)) (- (f (- n 2)) 1))))\n"
        "(assert (and (<= 0 x) (<= x 6)))\n"
        "(assert (= (f x) y))\n";
    check_recfun_output((std::string(def) +
        "(push)\n(assert (= (f 5) y))\n(check-sat)\n(pop)\n(assert (= y 7))\n(check-sat)\n").c_str(),
        "sat\nunsat\n");
    check_recfun_output((std::string(def) +
        "(push)\n(assert (<= y (f y)))\n(check-sat)\n(pop)\n(assert (= y 7))\n(check-sat)\n").c_str(),
        "sat\nunsat\n");
    check_recfun_output((std::string(def) +
        "(push)\n(check-sat)\n(pop)\n(push)\n(assert (= y 7))\n(check-sat)\n(pop)\n(assert (= y (- 1)))\n(check-sat)\n").c_str(),
        "sat\nunsat\nsat\n");
}

// A recursive function that is popped and then defined again with the same name and
// signature but another body was still unfolded with the popped body: the rewriter of the
// context caches unfoldings and a user pop did not reset it (issue #12201).
static void check_recfun_redefined_after_user_pop() {
    // After the pop f(3) = 6, so the second query is sat.
    check_recfun_output(
        "(set-logic ALL)\n"
        "(declare-fun g (Int) Int)\n"
        "(push 1)\n"
        "(define-fun-rec f ((x Int)) Int (ite (<= x 0) 0 (+ 1 (f (- x 1)))))\n"
        "(assert (forall ((x Int)) (= (g x) (f x))))\n"
        "(assert (= (g 3) 3))\n"
        "(check-sat)\n"
        "(pop 1)\n"
        "(define-fun-rec f ((x Int)) Int (ite (<= x 0) 0 (+ 2 (f (- x 1)))))\n"
        "(assert (forall ((x Int)) (= (g x) (f x))))\n"
        "(assert (= (g 3) 6))\n"
        "(check-sat)\n",
        "sat\nsat\n");
    // Ground variant. After the pop f(3) = 6 and k = 1, so h(k) = 36 and not 9.
    check_recfun_output(
        "(set-logic ALL)\n"
        "(declare-const k Int)\n"
        "(push 1)\n"
        "(define-fun-rec f ((x Int)) Int (ite (<= x 0) 0 (+ 1 (f (- x 1)))))\n"
        "(define-fun-rec h ((x Int)) Int (ite (<= x 0) (* (f 3) (f 3)) (h (- x 1))))\n"
        "(assert (and (> k 0) (< k 2)))\n"
        "(assert (= (h k) 9))\n"
        "(check-sat)\n"
        "(pop 1)\n"
        "(define-fun-rec f ((x Int)) Int (ite (<= x 0) 0 (+ 2 (f (- x 1)))))\n"
        "(define-fun-rec h ((x Int)) Int (ite (<= x 0) (* (f 3) (f 3)) (h (- x 1))))\n"
        "(assert (and (> k 0) (< k 2)))\n"
        "(assert (= (h k) 9))\n"
        "(check-sat)\n",
        "sat\nunsat\n");
}

// solve-eqs solves x = 1 within a disjunction. The equation is not a consequence of the
// formula, but it was asserted when a later formula used x: spurious unsat.
static void check_solve_eqs_nested_equation_replay() {
    for (bool sat_smt : {false, true}) {
        scoped_set_gparam _core("sat.smt", sat_smt ? "true" : "false");
        std::string prefix = sat_smt ? "" : "(set-simplifier solve-eqs)\n";
        prefix +=
            "(declare-const a Bool)\n"
            "(declare-const x Int)\n"
            "(assert (or a (= x 1)))\n";
        check_recfun_output((prefix +
            "(check-sat)\n"
            "(assert (= x 0))\n"
            "(check-sat)\n"
            "(assert (not a))\n"
            "(check-sat)\n").c_str(), "sat\nsat\nunsat\n");
        // within a scope, and again after the pop
        check_recfun_output((prefix +
            "(push)\n"
            "(assert (= x 0))\n"
            "(check-sat)\n"
            "(assert (not a))\n"
            "(check-sat)\n"
            "(pop)\n"
            "(assert (= x 2))\n"
            "(check-sat)\n"
            "(assert (not a))\n"
            "(check-sat)\n").c_str(), "sat\nunsat\nsat\nunsat\n");
    }
}

static void check_euf_completion_canonical() {
    for (char const* term : {"(cos 0.0)", "(^ 2.0 0.0)"}) {
        for (char const* prefix : {
            "",
            "(check-sat)(reset-assertions)",
            "(push)(assert (= 2.0 2.0))(check-sat)(pop)"
        }) {
            ast_manager m;
            reg_decl_plugins(m);
            cmd_context cmd(false, &m);
            cmd.set_solver_factory(mk_smt_strategic_solver_factory());
            std::ostringstream out;
            cmd.set_regular_stream(out);
            std::string input = prefix;
            input += "(set-simplifier euf-completion)(assert (= 1.0 ";
            input += term;
            input += "))(check-sat)";
            std::istringstream is(input);
            VERIFY(parse_smt2_commands(cmd, is));
            std::string expected = *prefix ? "sat\n" : "";
            expected += "sat\n";
            VERIFY(out.str() == expected);
        }
    }
}

// The side condition solver of euf-completion popped its trail in push and pushed it in pop:
// any push crashed. The rewriter of euf-completion also kept unfoldings of popped definitions.
static void check_euf_completion_user_scopes() {
    std::string simplifier = "(set-simplifier euf-completion)\n";
    check_recfun_output((simplifier +
        "(declare-const x Int)\n"
        "(assert (> x 0))\n"
        "(push 2)\n"
        "(assert (< x 0))\n"
        "(check-sat)\n"
        "(pop 1)\n"
        "(assert (= x 1))\n"
        "(check-sat)\n"
        "(pop 1)\n"
        "(assert (= x 2))\n"
        "(check-sat)\n").c_str(), "unsat\nsat\nsat\n");
    check_recfun_output((simplifier +
        "(push 1)\n"
        "(define-fun-rec f ((x Int)) Int (ite (<= x 0) 0 (+ 2 (f (- x 1)))))\n"
        "(assert (= (f 3) 6))\n"
        "(check-sat)\n"
        "(pop 1)\n"
        "(define-fun-rec f ((x Int)) Int (ite (<= x 0) 0 (+ 3 (f (- x 1)))))\n"
        "(assert (= (f 3) 9))\n"
        "(check-sat)\n").c_str(), "sat\nsat\n");
}

static void check_polymorphic_sorts() {
    // (Array Bool Bool) has 4 elements, also when an instance of f creates it.
    check_recfun_output(
        "(declare-type-var A)\n"
        "(declare-fun f (A) (Array Bool A))\n"
        "(assert (= (f true) (f true)))\n"
        "(define-fun pair ((x Bool) (y Bool)) (Array Bool Bool)\n"
        "  (store ((as const (Array Bool Bool)) x) true y))\n"
        "(define-sort M () (Array (Array Bool Bool) Int))\n"
        "(assert (= ((as const M) 2)\n"
        "  (store (store (store (store ((as const M) 1)\n"
        "    (pair false false) 2) (pair false true) 2) (pair true false) 2) (pair true true) 2)))\n"
        "(check-sat)\n", "sat\n");

    // The operators on finite sets are polymorphic too: set.singleton creates (FiniteSet Bool).
    check_recfun_output(
        "(declare-const x Bool)\n"
        "(assert (set.in x (set.singleton x)))\n"
        "(declare-const a (FiniteSet Bool))\n"
        "(declare-const b (FiniteSet Bool))\n"
        "(declare-const c (FiniteSet Bool))\n"
        "(declare-const d (FiniteSet Bool))\n"
        "(assert (forall ((s (FiniteSet Bool))) (or (= s a) (= s b) (= s c) (= s d))))\n"
        "(check-sat)\n", "sat\n");

    // An instance with A = Unicode still matches (Seq A).
    check_recfun_output(
        "(declare-type-var A)\n"
        "(declare-fun f (A) (Seq A))\n"
        "(declare-fun g ((Seq A)) A)\n"
        "(declare-const c Unicode)\n"
        "(assert (forall ((x A)) (= (g (f x)) x)))\n"
        "(assert (distinct (g (f c)) c))\n"
        "(check-sat)\n", "unsat\n");
}

static void check_polymorphic_instance_chain() {
    char const* decls =
        "(declare-type-var A)\n"
        "(declare-type-var C)\n"
        "(declare-fun f (A) A)\n"
        "(declare-fun g (C) Bool)\n";
    char const* identity = "(assert (forall ((x A)) (= (f x) x)))\n";
    char const* axiom = "(assert (forall ((u C)) (g (f u))))\n";
    std::string prefix = std::string(decls) + identity + axiom;
    check_recfun_output((prefix + "(assert (not (g true)))\n(check-sat)\n").c_str(), "unsat\n");
    check_recfun_output((std::string(decls) + axiom + identity +
        "(assert (not (g true)))\n(check-sat)\n").c_str(), "unsat\n");
    check_recfun_output((prefix + "(assert (g true))\n(check-sat)\n").c_str(), "sat\n");

    check_recfun_output(
        "(declare-type-var A)\n"
        "(declare-type-var B)\n"
        "(declare-type-var C)\n"
        "(declare-fun f (A) A)\n"
        "(declare-fun g (B) B)\n"
        "(declare-fun h (C) Bool)\n"
        "(assert (forall ((x A)) (= (f x) x)))\n"
        "(assert (forall ((x B)) (= (g x) (f x))))\n"
        "(assert (forall ((x C)) (h (g x))))\n"
        "(assert (not (h true)))\n"
        "(check-sat)\n", "unsat\n");

    check_recfun_output((prefix +
        "(check-sat)\n"
        "(push)\n"
        "(assert (not (g true)))\n"
        "(check-sat)\n"
        "(pop)\n"
        "(check-sat)\n"
        "(push)\n"
        "(assert (not (g false)))\n"
        "(check-sat)\n"
        "(pop)\n"
        "(check-sat)\n").c_str(), "sat\nunsat\nsat\nunsat\nsat\n");
}

static void check_mbqi_division_by_zero() {
    // The model checker interprets division, modulus and remainder by a zero
    // divisor as the current model does. A free choice refutes satisfied quantifiers.
    check_recfun_output(
        "(assert (forall ((x Int)) (= 0 (mod 0 x))))\n"
        "(check-sat)\n", "sat\n");
    check_recfun_output(
        "(declare-fun a () Real)\n"
        "(declare-fun b () Real)\n"
        "(declare-fun c () Real)\n"
        "(declare-fun d () Real)\n"
        "(assert (not (exists ((e Real)) (=> (and (= 0 (/ a (- b e)) c)) (< c d)))))\n"
        "(check-sat)\n", "sat\n");
    check_recfun_output(
        "(assert (forall ((x Int) (y Int) (z Int)) (= x (/ 1 y z (- 128 z 1)))))\n"
        "(check-sat)\n", "unsat\n");
}

static void check_mbqi_lambda_arrays() {
    ast_manager m;
    reg_decl_plugins(m);
    cmd_context cmd(false, &m);
    std::istringstream is(
        "(declare-datatypes ((S1 0)) (((mk_S1 (S1_a (Array Int Int)) (S1_n Int)))))\n"
        "(declare-datatypes ((S2 0)) (((mk_S2 (S2_a (Array Int S1)) (S2_n Int)))))\n"
        "(define-fun S2_sub ((s S2) (o Int) (m Int)) S2\n"
        "  (mk_S2 (lambda ((k Int)) (select (S2_a s) (+ k o))) m))\n"
        "(declare-datatypes ((D4 0))\n"
        "  (((mk_D4 (D4_0 S2) (D4_1 Int) (D4_2 Int) (D4_3 Int)))))\n"
        "(declare-datatypes ((D6 0)) (((mk_D6 (D6_0 Int) (D6_1 Bool)))))\n"
        "(declare-datatypes ((D12 0)) (((D12_0) (D12_1 (D12_1_0 S1)))))\n"
        "(declare-const self!1 D4)\n"
        "(declare-fun sum!4 (Bool (Array Int S1) Int) Int)\n"
        "(assert (let ((s (D4_0 self!1))) (<= 0 (sum!4 true (S2_a s) (S2_n s)))))\n"
        "(assert (let ((s (D4_0 self!1)))\n"
        "  (<= (sum!4 true (S2_a s) (S2_n s)) 18446744073709551615)))\n"
        "(assert (let ((s (D4_0 self!1)))\n"
        "  (let ((n (sum!4 true (S2_a s) (S2_n s))))\n"
        "    (= (D4_1 self!1) (ite (and (<= 0 n) (<= n 18446744073709551615)) n 0)))))\n"
        "(declare-const h!10 S2)\n"
        "(assert (forall ((k!e10 Int))\n"
        "  (! (let ((s (select (S2_a h!10) k!e10)))\n"
        "    (and (<= 0 (S1_n s)) (<= (S1_n s) 72057594037927936)\n"
        "      (forall ((k!e11 Int))\n"
        "        (! (let ((v (select (S1_a (select (S2_a h!10) k!e10)) k!e11)))\n"
        "          (and (<= 0 v) (<= v 255))) :qid |seq-elem-range#kl6|))))\n"
        "    :qid |seq-elem-range#kl7|)))\n"
        "(declare-const t!17 D6)\n"
        "(assert (= t!17\n"
        "  (let ((n (S2_n h!10)))\n"
        "  (let ((nonempty (> n 0)))\n"
        "  (let ((tail (ite nonempty (S2_sub h!10 1 (- n 1)) h!10)))\n"
        "  (let ((v (sum!4 true (S2_a tail) (S2_n tail))))\n"
        "  (let ((total (+ (ite (and (<= 0 v) (<= v 18446744073709551615)) v 0)\n"
        "    (S1_n (D12_1_0 (ite nonempty\n"
        "      (D12_1 (select (S2_a h!10) 0)) D12_0))))))\n"
        "  (let ((overflow (not (and (<= 0 total) (<= total 18446744073709551615)))))\n"
        "    (mk_D6 (ite overflow 0 total) overflow)))))))))\n"
        "(declare-const t!19 D6)\n"
        "(assert (= t!19 (let ((n (+ (D6_0 t!17) 32)))\n"
        "  (let ((overflow (not (and (<= 0 n) (<= n 18446744073709551615)))))\n"
        "    (mk_D6 (ite overflow 0 n) overflow)))))\n"
        "(assert (let ((n (D6_0 t!19))) (and (<= 0 n) (<= n 18446744073709551615))))\n");
    VERIFY(parse_smt2_commands(cmd, is));
    params_ref p;
    p.set_bool("auto_config", false);
    p.set_bool("mbqi", true);
    scoped_ptr<solver_factory> factory(mk_smt_strategic_solver_factory());
    ref<solver> slv = (*factory)(m, p, false, true, false, symbol::null);
    for (expr* e : cmd.assertions())
        slv->assert_expr(e);
    uint64_t count = m.limit().count();
    scoped_rlimit limit(m.limit(), 50000);
    VERIFY(slv->check_sat(0, nullptr) != l_false);
    VERIFY(m.limit().count() < count + 50000);
}

static void check_recfun_unfold_limit() {
    // the simplifier unfolds recursive functions on values within a budget.
    check_recfun_output(
        "(define-fun-rec sum ((n Int)) Int (ite (<= n 0) 0 (+ n (sum (- n 1)))))\n"
        "(simplify (sum 50))\n"
        "(simplify (sum 50) :max_recfun_unfoldings 10)\n",
        "1275\n"
        "(+ 455 (sum 40))\n");
    // a call in a branch that is not taken does not block unfolding.
    check_recfun_output(
        "(define-fun-rec g ((x Int)) Int (ite (> x 0) (g x) 7))\n"
        "(define-fun-rec max2 ((x Int) (y Int)) Int (ite (>= x y) x (max2 y x)))\n"
        "(simplify (g 0))\n"
        "(simplify (max2 3 3))\n",
        "7\n"
        "3\n");
    // model evaluation terminates on applications that cannot be evaluated.
    scoped_recfun_unfold_limit _limit("1000");
    check_recfun_output(
        "(define-fun-rec f ((x Int)) Int (ite (> x 0) 0 (f x)))\n"
        "(assert (= (f 0) 1))\n"
        "(check-sat)\n"
        "(get-value ((f 0) (f 5)))\n"
        "(eval (f 0))\n",
        "sat\n"
        "(((f 0) (f 0))\n"
        " ((f 5) 0))\n"
        "(f 0)\n");
    check_recfun_output(
        "(define-fun-rec f ((x Int)) Int (f x))\n"
        "(assert (= (f 0) 1))\n"
        "(check-sat)\n"
        "(eval (f 0))\n",
        "sat\n"
        "(f 0)\n");
}

static void check_qe2_false_answer() {
    // qe2 reports a false answer as false, not as false under re-bound variables.
    check_recfun_output(
        "(declare-fun v () (Array Bool Bool))\n"
        "(assert (forall ((r (Array Bool Bool)) (a (Array (Array Bool Bool) Bool)))\n"
        "  (distinct true (select (store (store a v true) r true) (store v false false)))))\n"
        "(check-sat-using qe2)\n", "unsat\n");
}

static bool get_uint_stat(statistics const& st, char const* key, unsigned& value) {
    for (unsigned i = 0; i < st.size(); ++i)
        if (st.is_uint(i) && !strcmp(st.get_key(i), key)) {
            value = st.get_uint_value(i);
            return true;
        }
    return false;
}

static void check_ematching_parent_rlimit() {
    {
        ast_manager m;
        reg_decl_plugins(m);
        cmd_context cmd(false, &m);
        std::ostringstream text;
        text << "(declare-sort U 0)"
             << "(declare-fun f (U U) U)(declare-fun g (U) U)"
             << "(declare-const a U)(declare-const b U)"
             << "(assert (forall ((x U) (y U))"
             << " (! (= (f (g x) y) y) :pattern ((f (g x) y)))))"
             << "(assert (= (g b) b))";
        for (unsigned i = 0; i < 128; ++i)
            text << "(declare-const b" << i << " U)"
                 << "(assert (= (f a b" << i << ") b" << i << "))";
        std::istringstream input(text.str());
        ENSURE(parse_smt2_commands(cmd, input));
        smt_params params;
        params.m_relevancy_lvl = 0;
        smt::context ctx(m, params);
        for (unsigned i = 1; i < cmd.assertions().size(); ++i)
            ctx.internalize(cmd.assertions()[i], false);
        auto* q = to_quantifier(cmd.assertions()[0]);
        smt::mam* matcher = smt::mk_mam(ctx);
        matcher->add_pattern(q, to_app(q->get_pattern(0)));
        app* g = to_app(to_app(cmd.assertions()[1])->get_arg(0));
        app* f = to_app(to_app(cmd.assertions()[2])->get_arg(0));
        auto* a = ctx.get_enode(f->get_arg(0));
        auto* gb = ctx.get_enode(g);
        unsigned parents = a->get_num_parents();
        ENSURE(parents >= 128);
        {
            scoped_rlimit limit(m.limit(), 10);
            uint64_t before = m.limit().count();
            {
                scoped_suspend_rlimit suspend(m.limit());
                matcher->add_eq_eh(a, gb);
                ENSURE(m.limit().not_canceled());
            }
            ENSURE(m.limit().count() - before >= parents);
            ENSURE(m.limit().is_canceled());
        }
        dealloc(matcher);
    }

    ast_manager m;
    reg_decl_plugins(m);
    cmd_context cmd(false, &m);
    std::istringstream input(
        "(declare-fun l (Int Int) Int)"
        "(assert (forall ((x Int) (y Int) (z Int))"
        "  (= (l (l x y) z) (l 1 (l y z)))))"
        "(assert (forall ((x Int)) (= 1 (l 1 0))))"
        "(assert (distinct (l (l 10 20) 30) (l 1 (l 20 30))))");
    ENSURE(parse_smt2_commands(cmd, input));
    smt_params params;
    smt::context ctx(m, params);
    ctx.assert_expr(cmd.assertions()[0]);
    ctx.assert_expr(cmd.assertions()[1]);
    {
        scoped_rlimit limit(m.limit(), 1000000);
        ENSURE(ctx.check() == l_undef);
    }
    ctx.push();
    ctx.assert_expr(cmd.assertions()[2]);
    ENSURE(ctx.check() == l_false);
    ctx.pop(1);
}

static void check_legacy_arith_zero_product() {
    for (bool reflect : {false, true}) {
        for (unsigned flags = 0; flags < 8; ++flags) {
            bool zero_first = flags & 1;
            bool cancel = flags & 2;
            ast_manager m;
            reg_decl_plugins(m);
            smt_params params;
            params.m_arith_mode = arith_solver_id::AS_OLD_ARITH;
            params.m_arith_reflect = reflect;
            smt::context ctx(m, params);
            ctx.push();
            arith_util a(m);
            expr_ref zero(a.mk_real(0), m);
            expr_ref x(m.mk_const("x", a.mk_real()), m);
            expr_ref y(m.mk_const("y", a.mk_real()), m);
            expr_ref c(m.mk_const("c", m.mk_bool_sort()), m);
            expr_ref term(flags & 4 ? m.mk_ite(c, x, y) : x.get(), m);
            expr_ref product(zero_first ? a.mk_mul(zero, term) : a.mk_mul(term, zero), m);
            if (cancel)
                m.limit().cancel();
            ctx.internalize(product, false, 0);
            smt::enode* e = ctx.get_enode(product);
            VERIFY(e);
            VERIFY(e->get_num_args() == (reflect ? 2u : 0u));
            if (reflect) {
                VERIFY(e->get_arg(0) == ctx.get_enode(to_app(product)->get_arg(0)));
                VERIFY(e->get_arg(1) == ctx.get_enode(to_app(product)->get_arg(1)));
            }
            if (cancel) {
                VERIFY(ctx.check() == l_undef);
                m.limit().reset_cancel();
            }
            ctx.assert_expr(m.mk_not(m.mk_eq(product, zero)));
            VERIFY(ctx.check() == l_false);
        }
    }
}

struct propagation_context : smt::context {
    using smt::context::context;
    using smt::context::propagate;
};

static void check_bv_roundtrip_propagation() {
    ast_manager m;
    reg_decl_plugins(m);
    smt_params params;
    propagation_context ctx(m, params);
    ctx.push();
    bv_util bv(m);
    arith_util arith(m);
    expr_ref x(m.mk_const("x", bv.mk_sort(2)), m);
    expr_ref i(m.mk_const("i", arith.mk_int()), m);
    expr_ref y(bv.mk_int2bv(2, i), m);
    expr_ref eq(m.mk_eq(i, bv.mk_ubv2int(x)), m);
    expr_ref x0(bv.mk_bit2bool(x, 0), m), y0(bv.mk_bit2bool(y, 0), m);
    ctx.internalize(y, false);
    ctx.internalize(eq, false);
    ctx.mark_as_relevant(eq.get());
    ctx.mark_as_relevant(x0.get());
    // Leave the high bit open so matching fixed values cannot trigger the merge.
    ctx.assign(ctx.get_literal(x0), smt::b_justification::mk_axiom());
    ctx.assign(ctx.get_literal(eq), smt::b_justification::mk_axiom());
    ENSURE(ctx.propagate());
    ENSURE(ctx.get_enode(x)->get_root() == ctx.get_enode(y)->get_root());
    ENSURE(ctx.get_assignment(ctx.get_literal(y0)) == l_true);
}

static void check_arithmetic_propagation_cancellation() {
    for (bool cancel : {false, true}) {
        ast_manager m;
        reg_decl_plugins(m);
        smt_params params;
        propagation_context ctx(m, params);
        ctx.push();
        VERIFY(ctx.at_base_level());
        arith_util a(m);
        expr_ref x(m.mk_const("x", a.mk_int()), m);
        expr_ref y(m.mk_const("y", a.mk_int()), m);
        expr_ref sum(a.mk_add(x, y), m);
        expr_ref one(a.mk_int(1), m);
        expr_ref bound(a.mk_ge(sum, one), m);
        ctx.internalize(bound, false);
        ctx.mark_as_relevant(bound.get());
        ctx.assign(ctx.get_literal(bound), smt::b_justification::mk_axiom());
        {
            scoped_rlimit limit(m.limit(), cancel ? 0 : 1);
            if (cancel)
                m.limit().cancel();
            VERIFY(ctx.propagate());
            statistics st;
            ctx.collect_statistics(st);
            unsigned pivots = 0;
            get_uint_stat(st, "arith-pivots", pivots);
            VERIFY(pivots == 0);
        }
        VERIFY(ctx.check() == l_true);
        statistics st;
        ctx.collect_statistics(st);
        unsigned pivots = 0;
        VERIFY(get_uint_stat(st, "arith-pivots", pivots) && pivots > 0);
        ctx.push();
        ctx.assert_expr(m.mk_not(bound));
        VERIFY(ctx.check() == l_false);
        ctx.pop(1);
        VERIFY(ctx.check() == l_true);
        ctx.pop(1);
        VERIFY(ctx.check() == l_true);
    }
}

static void check_lp_cancellation_recovery() {
    struct resource_limit : lp::lp_resource_limit {
        reslimit limit;
        lp::statistics const* stats = nullptr;
        bool enabled = true;
        bool cancel_after_pivot = false;
        bool pivot_checked = false;
        bool get_cancel_flag() override {
            if (enabled && cancel_after_pivot && stats->m_pivots > 0)
                limit.cancel();
            return !limit.inc();
        }
        bool get_cancel_flag(unsigned cost) override {
            pivot_checked = true;
            if (enabled && !cancel_after_pivot)
                limit.cancel();
            return !limit.inc(cost);
        }
    };
    for (bool after_pivot : {false, true}) {
        resource_limit resource;
        lp::lar_solver solver;
        resource.stats = &solver.settings().stats();
        resource.cancel_after_pivot = after_pivot;
        solver.settings().set_resource_limit(resource);
        auto x = solver.add_var(0, true);
        auto y = solver.add_var(1, true);
        vector<std::pair<lp::mpq, lp::lpvar>> coeffs;
        coeffs.push_back({lp::mpq(1), x});
        coeffs.push_back({lp::mpq(1), y});
        auto term = solver.add_term(coeffs, 2);
        solver.add_var_bound(term, lp::GE, lp::mpq(1));
        {
            scoped_rlimit limit(resource.limit, 0);
            VERIFY(solver.find_feasible_solution() == lp::lp_status::CANCELLED);
            VERIFY(resource.pivot_checked);
            VERIFY(solver.settings().stats().m_pivots == (after_pivot ? 1u : 0u));
            VERIFY(solver.ax_is_correct());
        }
        resource.enabled = false;
        VERIFY(solver.find_feasible_solution() == lp::lp_status::OPTIMAL);
        VERIFY(solver.ax_is_correct());
        VERIFY(solver.column_is_feasible(term));
    }
}

// A multiplication overflow test in the condition of an if-then-else term, x <= 1, y <= 1:
//   z = (ite (x * y does not overflow) (x * y) 7), z >= 4                (in_arith = false)
//   i + (ite (x * y does not overflow) j 100) <= 5, i >= 4, j >= 4       (in_arith = true)
// Returns false if the limit does not stop the first check.
static bool check_mul_overflow_rlimit(unsigned limit, bool in_arith) {
    ast_manager m;
    reg_decl_plugins(m);
    bv_util bv(m);
    arith_util a(m);
    params_ref p;
    ref<solver> s = mk_smt_solver(m, p, symbol::null);
    sort* bv3 = bv.mk_sort(3);
    expr_ref x(m.mk_const("x", bv3), m), y(m.mk_const("y", bv3), m), z(m.mk_const("z", bv3), m);
    expr_ref i(m.mk_const("i", a.mk_int()), m), j(m.mk_const("j", a.mk_int()), m);
    expr_ref no_overflow(in_arith ? bv.mk_bvsmul_no_ovfl(x, y) : bv.mk_bvumul_no_ovfl(x, y), m);
    s->push();
    if (in_arith) {
        s->assert_expr(a.mk_le(a.mk_add(i, m.mk_ite(no_overflow, j, a.mk_int(100))), a.mk_int(5)));
        s->assert_expr(a.mk_ge(i, a.mk_int(4)));
        s->assert_expr(a.mk_ge(j, a.mk_int(4)));
    }
    else {
        s->assert_expr(m.mk_eq(z, m.mk_ite(no_overflow, bv.mk_bv_mul(x, y), bv.mk_numeral(7, 3))));
        s->assert_expr(bv.mk_ule(bv.mk_numeral(4, 3), z));
    }
    s->assert_expr(bv.mk_ule(x, bv.mk_numeral(1, 3)));
    s->assert_expr(bv.mk_ule(y, bv.mk_numeral(1, 3)));
    lbool r = l_undef;
    {
        scoped_rlimit _limit(m.limit(), limit);
        try {
            r = s->check_sat(0, nullptr);
        }
        catch (z3_exception&) {
        }
    }
    ENSURE(r != l_true);
    // Nothing is missing when the first check stops while the overflow test is internalized.
    ENSURE(s->check_sat(0, nullptr) == l_false);
    return r == l_undef;
}

static void check_mul_overflow_rlimits() {
    for (bool in_arith : {false, true}) {
        unsigned limit = 1;
        while (check_mul_overflow_rlimit(limit, in_arith))
            ++limit;
        ENSURE(limit > 1);
    }
}

static void check_array_domain(char const* input, lbool expected) {
    ast_manager m;
    reg_decl_plugins(m);
    cmd_context cmd(false, &m);
    std::istringstream is(input);
    VERIFY(parse_smt2_commands(cmd, is));
    ref<solver> slv = mk_smt2_solver(m, params_ref(), symbol::null);
    for (expr* a : cmd.assertions())
        slv->assert_expr(a);
    VERIFY(expected == slv->check_sat(0, nullptr));
}

static void check_unknown_array_domains() {
    auto check = [](std::string const& input, bool unsat, bool euf) {
        ast_manager m;
        reg_decl_plugins(m);
        cmd_context cmd(false, &m);
        std::istringstream is(input);
        VERIFY(parse_smt2_commands(cmd, is));
        params_ref p;
        p.set_bool("euf", euf);
        ref<solver> slv = mk_smt2_solver(m, p);
        slv->push();
        for (expr* a : cmd.assertions())
            slv->assert_expr(a);
        scoped_rlimit limit(m.limit(), 1000000);
        lbool result = slv->check_sat(0, nullptr);
        VERIFY(unsat ? result == l_false : result != l_false);
    };
    std::string prefix =
        "(declare-sort U 0)\n"
        "(declare-datatypes ((O 0)) ((none (some (val U)))))\n"
        "(declare-datatypes ((St 0)) (((mk (set (Array U Bool)) (opt O)))))\n"
        "(declare-const c U)\n(declare-const s St)\n"
        "(assert (= s (mk ((as const (Array U Bool)) true) (some c))))\n";
    for (bool euf : {false, true}) {
        // Issue #11928 and its ground reduction are satisfiable on a singleton.
        check(prefix +
            "(assert (not (exists ((q U))\n"
            " (not (= (set s) (store ((as const (Array U Bool)) false) q true))))))\n", false, euf);
        check(prefix +
            "(assert (= (set s) (store ((as const (Array U Bool)) false) c true)))\n", false, euf);
        check(
            "(declare-sort U 0)\n"
            "(declare-datatype St ((mk (set (Array U Bool Bool)) (elt U))))\n"
            "(declare-const c U)\n(declare-const s St)\n"
            "(assert (= s (mk ((as const (Array U Bool Bool)) true) c)))\n"
            "(assert (= (set s) (store (store ((as const (Array U Bool Bool)) false)\n"
            " c false true) c true true)))\n", false, euf);
        check(
            "(declare-sort U 0)\n"
            "(declare-datatype St ((mk (set (Array U Int Bool)) (elt U))))\n"
            "(declare-const c U)\n(declare-const s St)\n"
            "(assert (= s (mk ((as const (Array U Int Bool)) true) c)))\n"
            "(assert (= (set s) (store ((as const (Array U Int Bool)) false) c 0 true)))\n", true, euf);
    }
}

static void check_generated_quantifiers() {
    struct {
        char const* input;
        bool positive_sat;
        bool negative_sat;
    } cases[] = {
        {"(assert (forall ((x Int) (b Bool))"
         " (! (or b (not b) (= x 0)) :skolemid generated)))", true, false},
        {"(assert (forall ((x Int) (b Bool))"
         " (! (and b (> x 0)) :skolemid generated)))", false, true},
        {"(declare-const p Bool)"
         "(assert (forall ((x Int) (b Bool))"
         " (! (or p (and b (> x 0))) :skolemid generated)))", true, true}
    };
    for (auto const& test : cases) {
        for (bool positive : {false, true}) {
            ast_manager m;
            reg_decl_plugins(m);
            cmd_context cmd(false, &m);
            std::istringstream is(test.input);
            VERIFY(parse_smt2_commands(cmd, is));
            smt_params params;
            smt::context ctx(m, params);
            expr* q = cmd.assertions().get(0);
            for (unsigned i = 0; i < 2; ++i) {
                ctx.push();
                ctx.internalize(q, true);
                ctx.mark_as_relevant(q);
                smt::literal lit = ctx.get_literal(q);
                ctx.assign(positive ? lit : ~lit, smt::b_justification::mk_axiom());
                bool sat = positive ? test.positive_sat : test.negative_sat;
                VERIFY(ctx.check() == (sat ? l_true : l_false));
                ctx.pop(1);
            }
        }
    }

    {
        ast_manager m;
        reg_decl_plugins(m);
        cmd_context cmd(false, &m);
        std::istringstream is(
            "(declare-const p Bool)\n"
            "(assert (forall ((x Int)) (! (or p (= x 0)) :skolemid generated)))");
        VERIFY(parse_smt2_commands(cmd, is));
        smt_params params;
        params.m_relevancy_lvl = 2;
        smt::context ctx(m, params);
        expr* q = cmd.assertions().get(0);
        app_ref p(m.mk_const(symbol("p"), m.mk_bool_sort()), m);
        for (unsigned i = 0; i < 2; ++i) {
            ctx.push();
            ctx.internalize(q, true);
            ctx.mark_as_relevant(q);
            ctx.assign(~ctx.get_literal(q), smt::b_justification::mk_axiom());
            VERIFY(ctx.check() == l_true);
            VERIFY(ctx.is_relevant(p.get()));
            ctx.pop(1);
        }
    }

    for (char const* input : {
        "(assert (= ((as const (Array Int Int)) 0)"
        "           (lambda ((x Int)) (+ x 0))))",
        "(assert (= (lambda ((x Int) (b Bool)) (ite b x 0))"
        "           (lambda ((x Int) (b Bool)) (ite b (+ x 0) 0))))"}) {
        ast_manager m;
        reg_decl_plugins(m);
        cmd_context cmd(false, &m);
        std::istringstream is(input);
        VERIFY(parse_smt2_commands(cmd, is));
        app* eq = to_app(cmd.assertions().get(0));
        array_rewriter rw(m);
        expr_ref result(m);
        VERIFY(rw.mk_eq_core(eq->get_arg(0), eq->get_arg(1), result) == BR_REWRITE2);
        VERIFY(is_forall(result));
        VERIFY(to_quantifier(result)->get_skid() == symbol("generated"));
    }
}

static void check_stored_lambdas() {
    auto check = [](char const* input, lbool expected) {
        ast_manager m;
        reg_decl_plugins(m);
        cmd_context cmd(false, &m);
        cmd.set_solver_factory(mk_smt_strategic_solver_factory());
        std::ostringstream out;
        cmd.set_regular_stream(out);
        std::istringstream is(input);
        VERIFY(parse_smt2_commands(cmd, is));
        cmd.check_sat(0, nullptr);
        VERIFY(out.str() == (expected == l_false ? "unsat\n" : "sat\n"));
    };
    // Regression for issue #11929: both lambda-defined arrays are empty.
    char const* empty_arrays =
        "(declare-const s (Array Int Bool))\n"
        "(declare-const t (Array Int Bool))\n"
        "(declare-const b Int)\n"
        "(declare-const c Int)\n"
        "(assert (= s (lambda ((r Int)) (and (<= 0 r) (<= r (- 1))))))\n"
        "(assert (= t (lambda ((r Int)) (and (<= 0 r) (<= r (- 1))))))\n"
        "(assert (exists ((q Int)) (not (= s (ite (= q c) s\n"
        "  (lambda ((el Int)) (exists ((y Int)) (and (select t y) (= el b)))))))))\n";
    check(empty_arrays, l_false);
    check_array_domain(empty_arrays, l_false);
    check(
        "(declare-const s (Array Int Bool))\n"
        "(declare-const t (Array Int Bool))\n"
        "(declare-const b Int)\n"
        "(declare-const c Int)\n"
        "(assert (= s (lambda ((r Int)) (and (<= 0 r) (<= r (- 1))))))\n"
        "(assert (= t (lambda ((r Int)) (and (<= 0 r) (<= r 0)))))\n"
        "(assert (exists ((q Int)) (not (= s (ite (= q c) s\n"
        "  (lambda ((el Int)) (exists ((y Int)) (and (select t y) (= el b)))))))))\n", l_true);
    check(
        "(declare-const p Bool)\n"
        "(declare-const b Int)\n"
        "(assert (not (= (lambda ((r Int)) (and (<= 0 r) (<= r (- 1))))\n"
        "  (ite p (lambda ((r Int)) (and (<= 0 r) (<= r (- 1))))\n"
        "    (lambda ((el Int)) (exists ((y Int)) (and (<= 0 y) (<= y (- 1)) (= el b))))))))\n", l_false);
    // Regression for issue #11267: stores must preserve lambda semantics.
    for (char const* input : {
        "(assert (= (store (lambda ((x Int)) x) 7 0)\n"
        "           (store ((as const (Array Int Int)) 3) 7 0)))\n",
        "(assert (= (store ((as const (Array Int Int)) 3) 7 0)\n"
        "           (store (lambda ((x Int)) x) 7 0)))\n",
        "(assert (= (store (lambda ((x Int)) (+ x 1)) 7 0)\n"
        "           (store ((as const (Array Int Int)) 3) 7 0)))\n",
        "(assert (= (store (lambda ((x Int)) x) 7 0)\n"
        "           (store (lambda ((x Int)) 3) 7 0)))\n",
        "(declare-const a (Array Int Int))\n"
        "(assert (= a (store (lambda ((x Int)) x) 7 0)))\n"
        "(assert (= a (store ((as const (Array Int Int)) 3) 7 0)))\n",
        "(declare-const a (Array Int Int))\n"
        "(assert (= (store a 7 0) (store ((as const (Array Int Int)) 3) 7 0)))\n"
        "(assert (= a (lambda ((x Int)) x)))\n",
        "(declare-datatypes ((W 0)) (((mk (arr (Array Int Int))))))\n"
        "(declare-const w W)\n"
        "(assert (= w (mk (store (lambda ((x Int)) x) 7 0))))\n"
        "(assert (= w (mk (store ((as const (Array Int Int)) 3) 7 0))))\n",
        "(assert (= (store (store (lambda ((x Int)) x) 7 0) 8 0)\n"
        "           (store (store ((as const (Array Int Int)) 3) 7 0) 8 0)))\n",
        "(assert (= (store (lambda ((x Int) (y Int)) (+ x y)) 7 8 0)\n"
        "           (store ((as const (Array Int Int Int)) 3) 7 8 0)))\n",
        "(assert (= (store ((_ map (+ (Int Int) Int)) (lambda ((x Int)) x)\n"
        "                   ((as const (Array Int Int)) 1)) 7 0)\n"
        "           (store ((as const (Array Int Int)) 3) 7 0)))\n"}) {
        check(input, l_false);
    }
    check(
        "(assert (= (store (lambda ((x Int)) (ite (= x 7) 1 3)) 7 0)\n"
        "           (store ((as const (Array Int Int)) 3) 7 0)))\n", l_true);
    check(
        "(assert (= (store (lambda ((x Bool)) (ite x 1 3)) true 0)\n"
        "           (store ((as const (Array Bool Int)) 3) true 0)))\n", l_true);
}

static void check_patterned_lambda_store() {
    char const* quantified =
        "(assert (forall ((a (Array Int Bool)) (y Int))\n"
        "  (! (= (lambda ((x Int)) (= x y))\n"
        "        (store ((as const (Array Int Bool)) false) y true))\n"
        "     :pattern ((select a y)))))\n";
    char const* ground =
        "(assert (= (lambda ((x Int)) (= x 0))\n"
        "           (store ((as const (Array Int Bool)) false) 0 true)))\n";
    char const* unpatterned =
        "(assert (forall ((a (Array Int Bool)) (y Int))\n"
        "  (= (lambda ((x Int)) (= x y))\n"
        "     (store ((as const (Array Int Bool)) false) y true))))\n";
    for (unsigned test = 0; test < 5; ++test) {
        ast_manager m;
        reg_decl_plugins(m);
        cmd_context cmd(false, &m);
        cmd.set_solver_factory(mk_smt_strategic_solver_factory());
        std::ostringstream out;
        cmd.set_regular_stream(out);
        std::istringstream input(
            std::string(test == 1 ? "" : test == 4 ? unpatterned : quantified) +
            (test == 2 ? "" : ground) +
            (test == 3 ? "(assert (not (= (select (lambda ((x Int)) (= x 0)) 0) true)))\n" : ""));
        VERIFY(parse_smt2_commands(cmd, input));
        cmd.check_sat(0, nullptr);
        VERIFY(out.str() == (test == 3 ? "unsat\n" : "sat\n"));
    }

    ast_manager m;
    reg_decl_plugins(m);
    cmd_context cmd(false, &m);
    cmd.set_solver_factory(mk_smt_strategic_solver_factory());
    std::ostringstream out;
    cmd.set_regular_stream(out);
    std::istringstream input(
        "(assert (= (default (lambda ((x Bool)) x))\n"
        "           (default (lambda ((x Bool)) (not x)))))\n");
    VERIFY(parse_smt2_commands(cmd, input));
    cmd.check_sat(0, nullptr);
    VERIFY(out.str() == "unsat\n");

    cmd.reset_assertions();
    out.str("");
    std::istringstream multi(
        "(assert (forall ((a (Array Int Bool Bool)) (y Int) (z Bool))\n"
        "  (! (= (lambda ((x Int) (b Bool)) (and (= x y) (= b z)))\n"
        "        (store ((as const (Array Int Bool Bool)) false) y z true))\n"
        "     :pattern ((select a y z)))))\n"
        "(assert (= (lambda ((x Int) (b Bool)) (and (= x 0) b))\n"
        "           (store ((as const (Array Int Bool Bool)) false) 0 true true)))\n");
    VERIFY(parse_smt2_commands(cmd, multi));
    cmd.check_sat(0, nullptr);
    VERIFY(out.str() == "sat\n");

    for (char const* text : {
        "(assert (= (default (lambda ((x Int)) (= x 0)))\n"
        "           (default (lambda ((x Int)) (not (= x 0))))))\n",
        "(assert (= (default (store (lambda ((x Int)) (= x 0)) 1 false))\n"
        "           (default (store (lambda ((x Int)) (not (= x 0))) 1 false))))\n"}) {
        cmd.reset_assertions();
        out.str("");
        std::istringstream defaults(text);
        VERIFY(parse_smt2_commands(cmd, defaults));
        cmd.check_sat(0, nullptr);
        VERIFY(out.str() == "unknown\n" || out.str() == "unsat\n");
    }
}

static void check_uninterpreted_lambda_arguments() {
    // Regression for issue #11735: finite array tables need not denote lambdas.
    for (char const* input : {
        "(declare-fun f ((Array Int Int)) Bool)\n"
        "(assert (f (lambda ((n Int)) n)))\n",
        "(declare-fun f ((Array Int Int)) Bool)\n"
        "(declare-const a (Array Int Int))\n"
        "(assert (= a (lambda ((n Int)) n)))\n"
        "(assert (f a))\n",
        "(declare-fun f ((Array Int Bool)) Bool)\n"
        "(declare-fun g (Int) Real)\n"
        "(declare-const e Real)\n"
        "(assert (forall ((eps Real)) (=> (> eps 0.0)\n"
        "  (f (lambda ((n Int)) (< (g n) eps))))))\n"
        "(assert (> e 0.0))\n"
        "(assert (not (f (lambda ((n Int)) (< (g n) e)))))\n"}) {
        for (unsigned seed : {0u, 24u, 41u, 79u, 108u}) {
            ast_manager m;
            reg_decl_plugins(m);
            params_ref p;
            p.set_uint("random_seed", seed);
            cmd_context cmd(false, &m);
            cmd.set_solver(mk_smt2_solver(m, p, symbol::null));
            std::ostringstream out;
            cmd.set_regular_stream(out);
            std::istringstream is(input);
            VERIFY(parse_smt2_commands(cmd, is));
            scoped_rlimit limit(m.limit(), 100000);
            cmd.check_sat(0, nullptr);
            VERIFY(cmd.cs_state() == cmd_context::css_unsat || cmd.cs_state() == cmd_context::css_unknown);
        }
    }
}

static void check_array_definitions_in_uninterpreted_arguments() {
    // Regression for issue #12041, a benchmark from issue #4600.
    // indx1 has a guarded pointwise definition and is an argument of length.
    // Solving indx1 by a lambda puts a lambda below length, where the array
    // solver gives up (issue #11735), so the quantifier has to be solved by MBQI.
    std::string decls =
        "(set-option :produce-models true)\n"
        "(set-option :model_validate true)\n"
        "(declare-fun length ((Array Int Int)) Int)\n"
        "(declare-const lindx2 (Array Int Int))\n"
        "(declare-const indx1 (Array Int Int))\n"
        "(declare-const orig_findx1 (Array Int Int))\n";
    std::string equal_prefix =
        "(forall ((i Int) (j Int))\n"
        "  (let ((a!1 (and (<= 0 i)\n"
        "                  (<= i (- (length indx1) 1))\n"
        "                  (<= 0 j)\n"
        "                  (<= j (- (length orig_findx1) 1))\n"
        "                  (= i j))))\n"
        "    (=> a!1 (= (select indx1 i) (select orig_findx1 j)))))\n";
    std::string definition =
        "(forall ((i Int)) (=> (and (<= 3 i) (<= i 25)) (= (select indx1 i) (- 1))))\n";
    // The same definition in a form that solve-eqs does not solve.
    std::string unsolved_definition =
        "(forall ((i Int)) (=> (and (<= 3 i) (<= i 25))\n"
        "  (and (<= (select indx1 i) (- 1)) (>= (select indx1 i) (- 1)))))\n";
    for (std::string const& input : {
            decls + "(assert (and " + equal_prefix + "(= (length lindx2) 11)\n" + definition + "))\n",
            decls + "(assert (and " + equal_prefix + "(= (length lindx2) 11)\n" + unsolved_definition + "))\n",
            decls + "(assert " + definition + ")\n(assert (= (length indx1) 11))\n"}) {
        ast_manager m;
        reg_decl_plugins(m);
        cmd_context cmd(false, &m);
        cmd.set_solver_factory(mk_smt_strategic_solver_factory());
        std::ostringstream out;
        cmd.set_regular_stream(out);
        std::istringstream is(input + "(check-sat)\n");
        VERIFY(parse_smt2_commands(cmd, is));
        VERIFY(out.str() == "sat\n");
        model_ref md;
        VERIFY(cmd.is_model_available(md));
        md->set_model_completion(true);
        // model_validate skips quantified assertions: evaluate their instances
        // over a range of integers that contains the guards of the definition.
        arith_util a(m);
        expr_ref_vector fmls(m);
        for (expr* e : cmd.assertions())
            flatten_and(e, fmls);
        for (expr* f : fmls) {
            if (!is_forall(f)) {
                VERIFY(md->is_true(f));
                continue;
            }
            quantifier* q = to_quantifier(f);
            unsigned n = q->get_num_decls();
            VERIFY(n == 1 || n == 2);
            for (int i = -2; i <= 40; ++i) {
                for (int j = (n == 2 ? -2 : 0); j <= (n == 2 ? 40 : 0); ++j) {
                    expr_ref_vector args(m);
                    args.push_back(a.mk_int(i));
                    if (n == 2)
                        args.push_back(a.mk_int(j));
                    VERIFY(md->is_true(instantiate(m, q, args.data())));
                }
            }
        }
    }
}

static void check_sat_array_lambdas() {
    for (char const* input : {
        "(assert (= (store (lambda ((x Int)) x) 7 0)\n"
        "           (store ((as const (Array Int Int)) 3) 7 0)))\n",
        "(assert (= (store (lambda ((x Int)) x) 7 0)\n"
        "           (store (lambda ((x Int)) (+ x 1)) 7 0)))\n",
        "(declare-const a (Array Int Int))\n"
        "(assert (= (store a 7 0) (store ((as const (Array Int Int)) 3) 7 0)))\n"
        "(assert (= a (lambda ((x Int)) x)))\n",
        "(declare-datatypes ((W 0)) (((mk (arr (Array Int Int))))))\n"
        "(declare-const w W)\n"
        "(assert (= w (mk (store (lambda ((x Int)) x) 7 0))))\n"
        "(assert (= w (mk (store ((as const (Array Int Int)) 3) 7 0))))\n",
        "(assert (= (store (store (lambda ((x Int)) x) 7 0) 8 0)\n"
        "           (store (store ((as const (Array Int Int)) 3) 7 0) 8 0)))\n",
        "(assert (= (store ((_ map (+ (Int Int) Int)) (lambda ((x Int)) x)\n"
        "                   ((as const (Array Int Int)) 1)) 7 0)\n"
        "           (store ((as const (Array Int Int)) 3) 7 0)))\n",
        "(declare-const a (Array Int Int))\n"
        "(assert (= a (store (lambda ((x Int)) x) 7 0)))\n"
        "(assert (= a (store ((as const (Array Int Int)) 3) 7 0)))\n",
        "(declare-fun f (Int) Int)\n"
        "(assert (= (f 0) 0))\n"
        "(assert (= (store (_ as-array f) 7 0)\n"
        "           (store ((as const (Array Int Int)) 3) 7 0)))\n",
        "(declare-fun f (Int) Int)\n"
        "(declare-const a (Array Int Int))\n"
        "(assert (= (f 0) 0))\n"
        "(assert (= a (store (_ as-array f) 7 0)))\n"
        "(assert (= a (store ((as const (Array Int Int)) 3) 7 0)))\n"}) {
        for (bool smt : {false, true}) {
            ast_manager m;
            reg_decl_plugins(m);
            cmd_context cmd(false, &m);
            std::istringstream is(input);
            VERIFY(parse_smt2_commands(cmd, is));
            params_ref p;
            p.set_bool("smt", smt);
            p.set_bool("euf", !smt);
            ref<solver> slv = mk_smt2_solver(m, p, symbol::null);
            for (unsigned i = 0; i < 2; ++i) {
                slv->push();
                for (expr* a : cmd.assertions())
                    slv->assert_expr(a);
                // These backends may give up on lambdas, but must not report sat.
                VERIFY(l_true != slv->check_sat(0, nullptr));
                slv->pop(1);
                VERIFY(l_true == slv->check_sat(0, nullptr));
            }
        }
    }
}

static void check_expand_store_eq() {
    struct {
        char const* input;
        lbool expected;
    } cases[] = {
        {"(assert (= (store ((as const (Array Bool Int)) 0) false 1)\n"
         "           (store ((as const (Array Bool Int)) 1) true 0)))\n",
         l_true},
        {"(assert (= (store (store ((as const (Array Bool Bool Int)) 0)\n"
         "                         false false 1) false true 1)\n"
         "           (store (store ((as const (Array Bool Bool Int)) 1)\n"
         "                         true false 0) true true 0)))\n",
         l_true},
        {"(assert (= (store ((as const (Array (_ BitVec 2) Int)) 0) #b00 1)\n"
         "           (store ((as const (Array (_ BitVec 2) Int)) 1) #b01 0)))\n",
         l_false},
        {"(assert (= (store ((as const (Array Int Int)) 0) 0 1)\n"
         "           (store ((as const (Array Int Int)) 1) 1 0)))\n",
         l_false},
        {"(declare-const a (Array Bool Int))\n"
         "(assert (= (store a false 0) (store a false 1)))\n",
         l_false}
    };
    for (auto const& test : cases) {
        ast_manager m;
        reg_decl_plugins(m);
        cmd_context cmd(false, &m);
        std::istringstream is(test.input);
        VERIFY(parse_smt2_commands(cmd, is));
        params_ref p;
        p.set_bool("expand_store_eq", true);
        ref<solver> slv = mk_smt2_solver(m, p, symbol::null);
        for (expr* assertion : cmd.assertions())
            slv->assert_expr(assertion);
        VERIFY(test.expected == slv->check_sat(0, nullptr));
    }
}

static void check_sequence_last_index() {
    char const* const cases[] = {
        "(assert (= (seq.last_indexof (seq.++ (seq.unit 10) (seq.unit 20))"
        "                           (seq.unit 20)) 1))",
        "(assert (= (seq.last_indexof (seq.++ (seq.unit 10) (seq.unit 20))"
        "                           (seq.unit 10)) 0))",
        "(assert (= (seq.last_indexof"
        "  (seq.++ (seq.unit 10) (seq.unit 20) (seq.unit 10) (seq.unit 20) (seq.unit 10))"
        "  (seq.++ (seq.unit 10) (seq.unit 20) (seq.unit 10))) 2))",
        "(declare-const p (Seq Int))"
        "(assert (= (seq.last_indexof (seq.++ p (seq.unit 10) p (seq.unit 20))"
        "                           (seq.++ p (seq.unit 20))) (+ (seq.len p) 1)))",
        "(declare-const p (Seq Int))"
        "(assert (= (seq.last_indexof (seq.++ p (seq.unit 10) p (seq.unit 20) (seq.unit 30))"
        "                           (seq.++ p (seq.unit 20))) (+ (seq.len p) 1)))",
        "(declare-const t String)"
        "(assert (= (seq.last_indexof (str.++ t \"a\" t \"b\") (str.++ t \"b\")) (+ (str.len t) 1)))"
    };
    for (bool sat_smt : {false, true}) {
        for (auto const& test : cases) {
            ast_manager m;
            reg_decl_plugins(m);
            cmd_context cmd(false, &m);
            std::istringstream input(test);
            VERIFY(parse_smt2_commands(cmd, input));
            params_ref p;
            p.set_bool("smt", sat_smt);
            ref<solver> slv = mk_smt2_solver(m, p, symbol::null);
            expr* assertion = cmd.assertions()[0];
            // Each equation is valid, including for arbitrary symbolic prefixes.
            // Check both accepting its value and rejecting every other value.
            for (bool negate : {false, true}) {
                slv->push();
                slv->assert_expr(negate ? m.mk_not(assertion) : assertion);
                lbool expected = negate ? l_false : l_true;
                lbool actual = slv->check_sat(0, nullptr);
                bool correct = actual == expected;
                if (!correct)
                    std::cerr << "last_indexof: expected " << expected << ", got " << actual
                              << ", sat.smt=" << sat_smt << ", negate=" << negate
                              << '\n' << test << '\n';
                VERIFY(correct);
                slv->pop(1);
            }
        }
    }
}

static void check_array_index_dependencies() {
    for (char const* input : {
        "(declare-datatypes () ((D a b c)))\n"
        "(declare-const x D)\n"
        "(assert (= ((as const (Array D Bool)) false)\n"
        "  (store (store (store ((as const (Array D Bool)) true)\n"
        "                      a false) b false) x false)))\n",
        "(declare-datatypes () ((D a b c)))\n"
        "(declare-const x D)\n"
        "(declare-const y Bool)\n"
        "(assert (= ((as const (Array D Bool Bool)) false)\n"
        "  (store (store (store (store (store (store\n"
        "    ((as const (Array D Bool Bool)) true)\n"
        "    a false false) a true false) b false false) b true false) c false false) x y false)))\n"}) {
        for (unsigned backend = 0; backend < 3; ++backend) {
            bool sat_smt = backend == 2;
            auto mode = backend == 1 ? PGM_ENABLED : PGM_DISABLED;
            ast_manager m(ast_config{mode});
            reg_decl_plugins(m);
            cmd_context cmd(false, &m);
            std::istringstream is(input);
            VERIFY(parse_smt2_commands(cmd, is));
            params_ref p;
            p.set_bool("smt", sat_smt);
            p.set_bool("unsat_core", true);
            auto make_solver = [&]() {
                ref<solver> slv = mk_smt2_solver(m, p, symbol::null);
                for (expr* assertion : cmd.assertions())
                    slv->assert_expr(assertion);
                return slv;
            };
            ref<solver> slv = make_solver();
            VERIFY(l_true == slv->check_sat(0, nullptr));

            expr_ref_vector assumptions(m);
            assumptions.push_back(m.mk_eq(m.mk_const(cmd.find_func_decl(symbol("x"))),
                                          m.mk_const(cmd.find_func_decl(symbol("a")))));
            if (cmd.is_func_decl(symbol("y")))
                assumptions.push_back(m.mk_not(m.mk_const(cmd.find_func_decl(symbol("y")))));

            for (expr* assumption : assumptions) {
                slv = make_solver();
                VERIFY(l_false == slv->check_sat(1, &assumption));
                expr_ref_vector core(m);
                slv->get_unsat_core(core);
                // The array equality is satisfiable, so the conflict must
                // depend on the assumption about the index component.
                VERIFY(core.size() == 1);
                VERIFY(core[0] == assumption);
                VERIFY(l_true == slv->check_sat(0, nullptr));
            }
        }
    }
}

static void check_singleton_array_defaults() {
    struct {
        char const* input;
        lbool expected;
    } cases[] = {
        {"(declare-datatypes () ((D d)))\n"
         "(assert (= (default (store ((as const (Array D Int)) 0) d 1)) 1))\n",
         l_true},
        {"(declare-datatypes () ((D d)))\n"
         "(assert (= (default (store ((as const (Array D Int)) 0) d 1)) 0))\n",
         l_false},
        {"(declare-datatypes () ((D d) (E e)))\n"
         "(declare-const v Int)\n"
         "(assert (distinct v 0))\n"
         "(assert (= (default (store ((as const (Array D E Int)) 0) d e v)) v))\n",
         l_true},
        {"(declare-datatypes () ((D d) (E e)))\n"
         "(declare-const v Int)\n"
         "(assert (distinct v 0))\n"
         "(assert (= (default (store ((as const (Array D E Int)) 0) d e v)) 0))\n",
         l_false}
    };
    for (auto const& test : cases) {
        ast_manager m;
        reg_decl_plugins(m);
        cmd_context cmd(false, &m);
        std::istringstream is(test.input);
        VERIFY(parse_smt2_commands(cmd, is));
        params_ref p;
        p.set_bool("smt", true);
        ref<solver> slv = mk_smt2_solver(m, p, symbol::null);
        for (expr* assertion : cmd.assertions())
            slv->assert_expr(assertion);
        VERIFY(test.expected == slv->check_sat(0, nullptr));
    }
}

static void check_singleton_array_range_cardinality() {
    char const* declarations =
        "(declare-datatypes () ((One one)))\n"
        "(declare-datatypes ((Box 1))\n"
        "  ((par (T) ((box (value (Array T One)))))))\n"
        "(declare-const b (Box Int))\n";
    std::string equality =
        "(= (store ((as const (Array (Box Int) Bool)) false) b true)\n"
        "   ((as const (Array (Box Int) Bool)) true))";
    struct {
        bool sat_smt;
        bool negate;
    } cases[] = {{false, false}, {false, true}, {true, false}, {true, true}};
    for (auto const& test : cases) {
        ast_manager m;
        reg_decl_plugins(m);
        cmd_context cmd(false, &m);
        std::string input = std::string(declarations) + "(assert " +
            (test.negate ? "(not " + equality + ")" : equality) + ")\n";
        std::istringstream is(input);
        VERIFY(parse_smt2_commands(cmd, is));
        params_ref p;
        p.set_bool("smt", test.sat_smt);
        ref<solver> slv = mk_smt2_solver(m, p, symbol::null);
        for (expr* assertion : cmd.assertions())
            slv->assert_expr(assertion);
        VERIFY((test.negate ? l_false : l_true) == slv->check_sat(0, nullptr));
    }
}

static void check_symbolic_regex_substring() {
    for (unsigned relevancy : {0u, 2u}) {
        for (char const* word : {"x", "xy"}) {
            ast_manager m;
            reg_decl_plugins(m);
            cmd_context cmd(false, &m);
            std::istringstream is(
                std::string("(set-logic QF_SLIA)\n")
                + "(declare-const t String)\n"
                + "(declare-const i Int)\n"
                + "(assert (distinct (str.substr t i 2) \"\"))\n"
                + "(assert (str.in_re \"" + word
                + "\" (re.++ (str.to_re (str.substr t i 2)) re.allchar)))\n");
            VERIFY(parse_smt2_commands(cmd, is));
            params_ref p;
            p.set_uint("relevancy", relevancy);
            ref<solver> slv = mk_smt2_solver(m, p, symbol::null);
            for (expr* assertion : cmd.assertions())
                slv->assert_expr(assertion);
            lbool expected = !strcmp(word, "x") ? l_false : l_true;
            VERIFY(expected == slv->check_sat(0, nullptr));

            slv->push();
            slv->assert_expr(m.mk_not(cmd.assertions()[0]));
            VERIFY(l_false == slv->check_sat(0, nullptr));
            slv->pop(1);
            VERIFY(expected == slv->check_sat(0, nullptr));
        }
    }
}

static void check_nseq_quantified_decompositions() {
    char const* inputs[] = {
        "(declare-const s String)(declare-const t String)"
        "(assert (forall ((x String) (y String))"
        "  (=> (= (str.++ x y) t) (distinct x s))))"
        "(assert (str.prefixof s t))",
        "(declare-const s String)(declare-const t String)"
        "(assert (forall ((x String) (y String))"
        "  (=> (= (str.++ x y) t) (distinct y s))))"
        "(assert (str.suffixof s t))",
        "(declare-const s String)(declare-const t String)"
        "(assert (forall ((x String) (y String) (z String))"
        "  (=> (= (str.++ x y z) t) (distinct y s))))"
        "(assert (str.contains t s))"
    };
    for (char const* input : inputs) {
        for (bool proofs : {false, true}) {
            for (unsigned relevancy : {0u, 2u}) {
                ast_manager m(ast_config{proofs ? PGM_ENABLED : PGM_DISABLED});
                reg_decl_plugins(m);
                cmd_context cmd(false, &m);
                std::istringstream is(input);
                ENSURE(parse_smt2_commands(cmd, is));
                params_ref p;
                p.set_sym("string_solver", symbol("nseq"));
                p.set_uint("relevancy", relevancy);
                p.set_uint("timeout", 2000);
                p.set_bool("unsat_core", true);
                ref<solver> slv = mk_smt2_solver(m, p, symbol::null);
                expr_ref quantified(m.mk_const("quantified", m.mk_bool_sort()), m);
                expr_ref predicate(m.mk_const("predicate", m.mk_bool_sort()), m);
                slv->assert_expr(cmd.assertions()[0], quantified);
                for (unsigned i = 0; i < 2; ++i) {
                    slv->push();
                    slv->assert_expr(cmd.assertions()[1], predicate);
                    ENSURE(l_false == slv->check_sat(0, nullptr));
                    expr_ref_vector core(m);
                    slv->get_unsat_core(core);
                    ENSURE(core.size() == 2);
                    if (proofs)
                        ENSURE(slv->get_proof());
                    slv->pop(1);
                }
            }
        }
    }
}

static void check_nseq_quantified_reverse_append() {
    char const* input =
        "(declare-sort E 0)"
        "(declare-fun rev ((Seq E)) (Seq E))"
        "(assert (forall ((xs (Seq E)))"
        " (! (= (rev xs)"
        "       (ite (= xs (as seq.empty (Seq E))) (as seq.empty (Seq E))"
        "            (seq.++ (rev (seq.extract xs 1 (- (seq.len xs) 1)))"
        "                    (seq.unit (seq.nth xs 0)))))"
        "    :pattern ((rev xs)))))"
        "(declare-const h E)(declare-const t (Seq E))(declare-const y (Seq E))"
        "(assert (= (rev (seq.++ t y)) (seq.++ (rev y) (rev t))))"
        "(assert (not (= (rev (seq.++ (seq.unit h) t y))"
        "                (seq.++ (rev y) (rev (seq.++ (seq.unit h) t))))))";
    for (unsigned seed : {0u, 1u, 2u, 7u}) {
        ast_manager m;
        reg_decl_plugins(m);
        cmd_context cmd(false, &m);
        std::istringstream is(input);
        ENSURE(parse_smt2_commands(cmd, is));
        params_ref p;
        p.set_sym("string_solver", symbol("nseq"));
        p.set_uint("random_seed", seed);
        ref<solver> slv = mk_smt2_solver(m, p, symbol::null);
        for (expr* e : cmd.assertions())
            slv->assert_expr(e);
        scoped_rlimit limit(m.limit(), 1000000);
        ENSURE(l_false == slv->check_sat(0, nullptr));
    }
}

static void check_nseq_quantified_word_scopes() {
    ast_manager m;
    reg_decl_plugins(m);
    cmd_context cmd(false, &m);
    std::istringstream is(
        "(declare-sort E 0)"
        "(declare-fun f (E) E)"
        "(assert (forall ((a E)) (= (f a) a)))"
        "(declare-const x (Seq E))(declare-const y (Seq E))"
        "(declare-const z (Seq E))(declare-const t (Seq E))"
        "(assert (= x (seq.++ y z)))"
        "(assert (= t (seq.++ z y)))"
        "(assert (not (= (seq.++ x y) (seq.++ y t))))");
    ENSURE(parse_smt2_commands(cmd, is));
    params_ref p;
    p.set_sym("string_solver", symbol("nseq"));
    ref<solver> slv = mk_smt2_solver(m, p, symbol::null);
    for (unsigned i = 0; i + 1 < cmd.assertions().size(); ++i)
        slv->assert_expr(cmd.assertions()[i]);
    scoped_rlimit limit(m.limit(), 100000);
    ENSURE(l_true == slv->check_sat(0, nullptr));
    for (unsigned i = 0; i < 2; ++i) {
        slv->push();
        slv->assert_expr(cmd.assertions().back());
        ENSURE(l_false == slv->check_sat(0, nullptr));
        slv->pop(1);
        ENSURE(l_true == slv->check_sat(0, nullptr));
    }
}

static void check_nseq_ground_arithmetic_replay() {
    struct {
        char const* input;
        lbool expected;
    } const examples[] = {
        {
            "(set-logic ALL)"
            "(declare-datatypes ()"
            " ((list_Int (list.int (list.int.seq (Seq Int))"
            "                     (list.int.content (Array (Seq Int) Int))))))"
            "(declare-const list.int.empty list_Int)"
            "(assert (= list.int.empty"
            " (list.int (as seq.empty (Seq Int))"
            "           ((as const (Array (Seq Int) Int)) -12345))))"
            "(declare-const res list_Int)"
            "(assert (! (not (=> (> (seq.len (list.int.seq res)) 0)"
            " (exists ((index Int))"
            "  (and (>= index 0) (< index (seq.len (list.int.seq res)))"
            "       (< (select (list.int.content res)"
            "                  (seq.at (list.int.seq res) index)) 5)))))"
            " :named gen-0))",
            l_true
        },
        {
            "(declare-const A (Seq Int))"
            "(declare-const m Int)"
            "(declare-const f_A (Seq Int))"
            "(assert (<= 0 m))"
            "(assert (< m (seq.len A)))"
            "(assert (forall ((i Int)) (<= (seq.nth A i) (seq.nth A m))))"
            "(assert (= f_A"
            " (let ((max (seq.nth A m)) (n (seq.len A)))"
            "  (ite (or (>= max n) (< max 0))"
            "       (seq.unit 74)"
            "       (seq.++ (seq.extract A 0 m)"
            "               (seq.extract A (+ m 1) (- (- n 1) m)))))))"
            "(define-fun spec ((s (Seq Int))) Bool"
            " (and (<= 0 (seq.nth s 0))"
            "      (< (seq.nth s 0) (seq.len s))))"
            "(assert (and (spec f_A) (not (spec A))))"
            "(assert (< 2 (seq.len A)))"
            "(assert (< (seq.len A) 5))",
            l_false
        },
        {
            "(declare-const s (Seq Int))"
            "(assert (> (seq.len s) 0))"
            "(assert (forall ((i Int)) (>= (seq.nth s i) 0)))"
            "(assert (< (seq.nth s 0) 0))",
            l_false
        }
    };
    for (auto const& example : examples) {
        ast_manager m;
        reg_decl_plugins(m);
        cmd_context cmd(false, &m);
        std::istringstream input(example.input);
        ENSURE(parse_smt2_commands(cmd, input));
        params_ref p;
        p.set_sym("string_solver", symbol("nseq"));
        p.set_bool("unsat_core", true);
        ref<solver> slv = mk_smt2_solver(m, p, cmd.get_logic());
        for (expr* assertion : cmd.assertions())
            slv->assert_expr(assertion);
        scoped_rlimit limit(m.limit(), 20000000);
        lbool result = slv->check_sat(0, nullptr);
        if (result != example.expected)
            std::cerr << "nseq quantified arithmetic replay: " << example.input
                      << "\nreason: " << slv->reason_unknown() << "\n";
        ENSURE(result == example.expected);
    }
}

static void check_nseq_fixed_itos() {
    for (char const* number : {"42", "123456789012345678901234567890"}) {
        ast_manager m;
        reg_decl_plugins(m);
        std::ostringstream text;
        text << "(define-fun intToStr ((i Int)) String"
             << " (ite (> i 0) (int.to.str i) (str.++ \"-\" (int.to.str (- i)))))"
             << "(declare-const t Int)(declare-const s String)"
             << "(assert (= t " << number << "))"
             << "(assert (= s (intToStr t)))"
             << "(assert (distinct s \"" << number << "\"))";
        cmd_context cmd(false, &m);
        std::istringstream input(text.str());
        ENSURE(parse_smt2_commands(cmd, input));
        params_ref p;
        p.set_sym("string_solver", symbol("nseq"));
        p.set_bool("unsat_core", true);
        ref<solver> slv = mk_smt2_solver(m, p, symbol::null);
        slv->set_model_converter(cmd.get_model_converter());
        expr_ref value(m.mk_const("value", m.mk_bool_sort()), m);
        expr_ref different(m.mk_const("different", m.mk_bool_sort()), m);
        slv->assert_expr(cmd.assertions()[1]);
        scoped_rlimit limit(m.limit(), 5000000);
        unsigned model_checks = 0;
        auto check_model = [&]() {
            ++model_checks;
            lbool result = slv->check_sat(0, nullptr);
            if (result != l_true) {
                std::cerr << "nseq fixed integer conversion " << number
                          << " model check " << model_checks
                          << "\nreason: " << slv->reason_unknown() << "\n";
                statistics st;
                slv->collect_statistics(st);
                st.display(std::cerr);
            }
            ENSURE(result == l_true);
            model_ref mdl;
            slv->get_model(mdl);
            ENSURE(mdl);
            expr_ref evaluated(m);
            ENSURE(mdl->eval_expr(cmd.assertions()[1], evaluated, true) && m.is_true(evaluated));
        };
        check_model();
        slv->push();
        slv->assert_expr(cmd.assertions()[0], value);
        slv->assert_expr(cmd.assertions()[2], different);
        ENSURE(l_false == slv->check_sat(0, nullptr));
        expr_ref_vector core(m);
        slv->get_unsat_core(core);
        ENSURE(core.size() == 2);
        slv->pop(1);
        check_model();
    }
}

// The default axiom of a map makes the map relevant. An if-then-else needs its array variable by then.
static void check_array_map_of_ite() {
    cmd_context cmd;
    std::ostringstream output;
    cmd.set_solver_factory(mk_smt_strategic_solver_factory());
    cmd.set_regular_stream(output);
    std::istringstream input(R"(
(declare-const a (Array Int Int))
(declare-const b (Array Int Int))
(declare-const c (Array Int Int))
(declare-const p Bool)
(push 1)
(assert (= c ((_ map (- (Int Int) Int)) (ite p a b) (ite p a b))))
(check-sat)
)");
    ENSURE(parse_smt2_commands(cmd, input));
    ENSURE(output.str() == "sat\n");
}

static void check_nseq_shared_ite_model() {
    for (bool proofs : {false, true}) {
        for (bool regular : {false, true}) {
            for (unsigned relevancy : {0u, 2u}) {
                ast_manager m(ast_config{proofs ? PGM_ENABLED : PGM_DISABLED});
                reg_decl_plugins(m);
                cmd_context cmd(false, &m);
                std::istringstream is(
                    "(declare-const x Int)\n"
                    "(declare-fun n (String String) Int)\n"
                    "(declare-const e String)\n"
                    "(declare-const d String)\n"
                    "(assert (= d (str.++ e \"@\")))\n"
                    "(assert (= 0 (n e \"@\")))\n"
                    "(assert (= 1 (n (ite (= 0 (str.len (str.substr d 0 1)))\n"
                    "                       \"\" (str.substr e x 1)) \"@\")))\n"
                    "(assert (= x (- 1)))\n");
                ENSURE(parse_smt2_commands(cmd, is));
                params_ref p;
                p.set_sym("string_solver", symbol("nseq"));
                p.set_bool("seq.regular", regular);
                p.set_uint("relevancy", relevancy);
                ref<solver> slv = mk_smt2_solver(m, p, symbol::null);
                for (unsigned i = 0; i < 3; ++i)
                    slv->assert_expr(cmd.assertions()[i]);
                auto check_model = [&](unsigned count) {
                    ENSURE(l_true == slv->check_sat(0, nullptr));
                    model_ref mdl;
                    slv->get_model(mdl);
                    ENSURE(mdl);
                    for (unsigned i = 0; i < count; ++i) {
                        expr_ref value(m);
                        ENSURE(mdl->eval_expr(cmd.assertions()[i], value, true) && m.is_true(value));
                    }
                };
                check_model(3);
                slv->push();
                slv->assert_expr(cmd.assertions()[3]);
                check_model(4);
                slv->pop(1);
                check_model(3);
            }
        }
    }
}

static void check_nseq_nested_index_replace() {
    for (bool proofs : {false, true}) {
        for (bool regular : {false, true}) {
            ast_manager m(ast_config{proofs ? PGM_ENABLED : PGM_DISABLED});
            reg_decl_plugins(m);
            cmd_context cmd(false, &m);
            std::istringstream is(R"(
(declare-const url String)
(assert (let ((a!1 (str.indexof (str.substr url 0 (str.indexof url ":" 0)) "A" 0)))
(let ((a!2 (str.replace (str.substr (str.substr url 0 (str.indexof url ":" 0))
                                    0
                                    (+ 1 a!1))
                        "A"
                        "a"))
      (a!3 (+ (- 1)
              (str.len (str.substr url 0 (str.indexof url ":" 0)))
              (* (- 1) a!1))))
(let ((a!4 (str.++ a!2
                   (str.substr (str.substr url 0 (str.indexof url ":" 0))
                               (+ 1 a!1)
                               a!3))))
  (= "imap" a!4)))))
(assert (str.contains (str.substr url 0 (str.indexof url ":" 0)) "A"))
(assert (not (<= (str.indexof url ":" 0) 0)))
(assert (= url "imAp:"))
)");
            ENSURE(parse_smt2_commands(cmd, is));
            params_ref p;
            p.set_sym("string_solver", symbol("nseq"));
            p.set_bool("seq.regular", regular);
            ref<solver> slv = mk_smt2_solver(m, p, symbol("QF_SLIA"));
            for (unsigned i = 0; i < 3; ++i)
                slv->assert_expr(cmd.assertions()[i]);
            auto check_model = [&](unsigned count) {
                ENSURE(slv->check_sat(0, nullptr) == l_true);
                model_ref mdl;
                slv->get_model(mdl);
                ENSURE(mdl);
                for (unsigned i = 0; i < count; ++i) {
                    expr_ref value(m);
                    ENSURE(mdl->eval_expr(cmd.assertions()[i], value, true) && m.is_true(value));
                }
            };
            check_model(3);
            slv->push();
            slv->assert_expr(cmd.assertions()[3]);
            check_model(4);
            slv->pop(1);
            check_model(3);
        }
    }
}

static void check_nseq_decimal_bound_regex() {
    for (bool signed_conversion : {false, true}) {
        ast_manager m;
        reg_decl_plugins(m);
        cmd_context cmd(false, &m);
        std::istringstream is(
            "(set-logic QF_SLIA)"
            "(declare-const s String)"
            "(define-fun t () String (str.substr s 3 (- (str.len s) 3)))"
            "(define-fun value () Int " +
            std::string(signed_conversion ?
                "(ite (= (str.substr t 0 1) \"-\")"
                "     (- (str.to_int (str.substr t 1 (- (str.len t) 1))))"
                "     (str.to_int t))" : "(str.to_int t)") + ")"
            "(assert (str.in_re s (re.+ (re.range \"0\" \"9\"))))"
            "(assert (<= (str.len s) 6))"
            "(assert (> value 255))"
            "(assert (= s \"000255\"))"
            "(assert (= s \"000256\"))");
        ENSURE(parse_smt2_commands(cmd, is));
        params_ref p;
        p.set_sym("string_solver", symbol("nseq"));
        p.set_bool("seq.regular", true);
        p.set_uint("timeout", 5000);
        ref<solver> slv = mk_smt2_solver(m, p, symbol("QF_SLIA"));
        for (unsigned i = 0; i < 3; ++i)
            slv->assert_expr(cmd.assertions()[i]);
        auto check_model = [&]() {
            ENSURE(slv->check_sat(0, nullptr) == l_true);
            model_ref mdl;
            slv->get_model(mdl);
            ENSURE(mdl);
            for (expr* assertion : slv->get_assertions()) {
                expr_ref value(m);
                ENSURE(mdl->eval_expr(assertion, value, true) && m.is_true(value));
            }
        };
        check_model();
        slv->push();
        slv->assert_expr(cmd.assertions()[3]);
        ENSURE(slv->check_sat(0, nullptr) == l_false);
        slv->pop(1);
        check_model();
        model_ref mdl;
        slv->get_model(mdl);
        expr_ref witness(m);
        seq_util u(m);
        expr_ref s(m.mk_const("s", u.str.mk_string_sort()), m);
        ENSURE(mdl->eval_expr(s, witness, true));
        expr_ref equality(m.mk_eq(s, witness), m);
        slv->push();
        slv->assert_expr(m.mk_not(equality));
        check_model();
        slv->pop(1);
        check_model();
        slv->push();
        slv->assert_expr(cmd.assertions()[4]);
        check_model();
        slv->pop(1);
        check_model();
    }
}

static void check_nseq_binary_digit_reconciliation() {
    for (bool proofs : {false, true}) {
        for (bool regular : {false, true}) {
            for (bool substr : {false, true}) {
                ast_manager m(ast_config{proofs ? PGM_ENABLED : PGM_DISABLED});
                reg_decl_plugins(m);
                cmd_context cmd(false, &m);
                std::string dx = substr ? "(str.substr x (- (str.len x) 1) 1)" :
                    "(str.at x (- (str.len x) 1))";
                std::string dy = substr ? "(str.substr y (- (str.len y) 1) 1)" :
                    "(str.at y (- (str.len y) 1))";
                std::istringstream is(
                    "(declare-const x String)(declare-const y String)"
                    "(define-fun dx () Int (str.to_int " + dx + "))"
                    "(define-fun dy () Int (str.to_int " + dy + "))"
                    "(assert (str.in_re x (re.+ (re.range \"0\" \"1\"))))"
                    "(assert (str.in_re y (re.+ (re.range \"0\" \"1\"))))"
                    "(assert (>= dx 0))(assert (>= dy 0))(assert (< (+ dx dy) 2))"
                    "(assert (= (str.len x) 1))(assert (= (str.len y) 1))"
                    "(assert (= dx 1))(assert (= dy 0))"
                    "(assert (= dy 1))");
                ENSURE(parse_smt2_commands(cmd, is));
                params_ref p;
                p.set_sym("string_solver", symbol("nseq"));
                p.set_bool("seq.regular", regular);
                p.set_uint("timeout", 5000);
                ref<solver> slv = mk_smt2_solver(m, p, symbol("QF_SLIA"));
                for (unsigned i = 0; i < 7; ++i)
                    slv->assert_expr(cmd.assertions()[i]);
                auto check_model = [&](unsigned count) {
                    ENSURE(slv->check_sat(0, nullptr) == l_true);
                    model_ref mdl;
                    slv->get_model(mdl);
                    ENSURE(mdl);
                    for (unsigned i = 0; i < count; ++i) {
                        expr_ref value(m);
                        ENSURE(mdl->eval_expr(cmd.assertions()[i], value, true) && m.is_true(value));
                    }
                };
                check_model(7);
                slv->push();
                slv->assert_expr(cmd.assertions()[7]);
                slv->assert_expr(cmd.assertions()[8]);
                check_model(9);
                slv->push();
                slv->assert_expr(cmd.assertions()[9]);
                ENSURE(slv->check_sat(0, nullptr) == l_false);
                slv->pop(2);
                check_model(7);
            }
        }
    }
}

static void check_nseq_generic_contains_regex() {
    struct {
        char const* sort;
        char const* first;
        char const* second;
    } alphabets[] = {
        {"String", "\"US\"", "\"AE\""},
        {"Int", "1", "2"},
        {"Bool", "true", "false"},
        {"(_ BitVec 8)", "#x01", "#x02"},
    };
    for (bool proofs : {false, true}) {
        for (auto const& alphabet : alphabets) {
            std::string first = std::string("(seq.unit ") + alphabet.first + ")";
            std::string second = std::string("(seq.unit ") + alphabet.second + ")";
            std::string re_first = "(seq.to.re " + first + ")";
            std::string re_second = "(seq.to.re " + second + ")";
            std::string all = std::string("(as re.all (RegEx (Seq ") + alphabet.sort + ")))";
            std::string pred_first = std::string("(re.of.pred (lambda ((x ") +
                alphabet.sort + ")) (= x " + alphabet.first + ")))";
            std::string pred_second = std::string("(re.of.pred (lambda ((x ") +
                alphabet.sort + ")) (= x " + alphabet.second + ")))";
            std::string contains_first = "(re.++ " + all + " " + pred_first + " " + all + ")";
            std::string contains_second = "(re.++ " + all + " " + pred_second + " " + all + ")";
            std::string lambda_membership = "(assert (seq.in.re t (re.inter " +
                contains_first + " (re.comp " + contains_second + "))))";
            std::string cases[] = {
                "(assert (seq.contains t " + first + "))"
                "(assert (not (seq.contains t " + second + ")))",
                "(assert (seq.in.re t (re.union " + re_first + " " + re_second + ")))"
                "(assert (seq.in.re t (re.comp " + re_first + ")))",
                "(assert (seq.in.re t (re.* (re.union " + re_first + " " + re_second + "))))"
                "(assert (= (seq.len t) 2))"
                "(assert (seq.contains t " + first + "))"
                "(assert (not (seq.contains t " + second + ")))",
                "(assert (seq.in.re t (re.++ (re.* " + re_second + ") " + re_first +
                    " (re.* " + re_second + "))))"
                "(assert (not (seq.contains t " + first + ")))",
                lambda_membership,
                lambda_membership + "(assert (not (seq.contains t " + first + ")))",
                lambda_membership + "(assert (= (seq.len t) 0))",
            };
            for (unsigned i = 0; i < std::size(cases); ++i) {
                ast_manager m(ast_config{proofs ? PGM_ENABLED : PGM_DISABLED});
                reg_decl_plugins(m);
                cmd_context cmd(false, &m);
                std::string input = std::string("(declare-const t (Seq ") +
                    alphabet.sort + "))\n" + cases[i];
                std::istringstream is(input);
                ENSURE(parse_smt2_commands(cmd, is));
                params_ref p;
                p.set_sym("string_solver", symbol("nseq"));
                p.set_uint("timeout", 3000);
                if (i == 4 && proofs)
                    p.set_bool("seq.monadic_leaf", false);
                ref<solver> slv = mk_smt2_solver(m, p, symbol::null);
                for (expr* assertion : cmd.assertions())
                    slv->assert_expr(assertion);
                lbool expected = i == 3 || i >= 5 ? l_false : l_true;
                auto check = [&]() {
                    ENSURE(slv->check_sat(0, nullptr) == expected);
                    if (expected != l_true)
                        return;
                    model_ref mdl;
                    slv->get_model(mdl);
                    ENSURE(mdl);
                    for (expr* assertion : cmd.assertions()) {
                        expr_ref value(m);
                        ENSURE(mdl->eval_expr(assertion, value, true));
                        bool valid = m.is_true(value);
                        if (!valid) {
                            // Generic regex membership can remain unreduced by model evaluation.
                            params_ref validation;
                            validation.set_sym("string_solver", symbol("seq"));
                            ref<solver> checker = mk_smt2_solver(m, validation, symbol::null);
                            checker->assert_expr(m.mk_not(value));
                            valid = checker->check_sat(0, nullptr) == l_false;
                        }
                        if (!valid) {
                            std::cerr << "generic sequence model: " << alphabet.sort << " case=" << i
                                      << " proofs=" << proofs << "\n" << input << "\n";
                            std::cerr << mk_pp(assertion, m) << "\n" << mk_pp(value, m) << "\n";
                        }
                        ENSURE(valid);
                    }
                    if (i == 4 && std::string(alphabet.sort) == "String") {
                        seq_util u(m);
                        expr* subject = to_app(cmd.assertions()[0])->get_arg(0);
                        for (char const* literal : {"US", "AE"}) {
                            expr_ref element(u.str.mk_string(zstring(literal)), m);
                            expr_ref word(u.str.mk_unit(element), m);
                            expr_ref contains(u.str.mk_contains(subject, word), m), value(m);
                            ENSURE(mdl->eval_expr(contains, value, true));
                            ENSURE(m.is_true(value) == (std::string(literal) == "US"));
                            ENSURE(m.is_true(value) || m.is_false(value));
                        }
                    }
                };
                check();
                if (i == 4) {
                    seq_util u(m);
                    arith_util a(m);
                    expr* subject = to_app(cmd.assertions()[0])->get_arg(0);
                    expr_ref length(u.str.mk_length(subject), m);
                    expr_ref two(a.mk_int(2), m);
                    slv->push();
                    slv->assert_expr(m.mk_eq(length, two));
                    check();
                    model_ref mdl;
                    slv->get_model(mdl);
                    expr_ref value(m);
                    ENSURE(mdl->eval_expr(length, value, true));
                    ENSURE(value == two);
                    slv->pop(1);
                    check();
                }
                slv->push();
                slv->assert_expr(m.mk_not(cmd.assertions()[0]));
                ENSURE(slv->check_sat(0, nullptr) == l_false);
                slv->pop(1);
                check();
            }
        }
    }
}

// The first check stops at the limit, and the second one goes on with the state that it leaves behind.
static void check_nla_propagation_rlimits() {
    std::string result;
    for (unsigned limit = 1; result != "sat\nsat\n"; ++limit) {
        ast_manager m;
        reg_decl_plugins(m);
        cmd_context cmd(false, &m);
        cmd.set_solver_factory(mk_smt_strategic_solver_factory());
        std::ostringstream out;
        cmd.set_regular_stream(out);
        std::istringstream is(
            "(declare-const x Int) (declare-const y Int) (push 1)\n"
            "(assert (> (mod y 7) (* x (+ y 1)))) (assert (> x 5)) (assert (> y (- 2)))\n"
            "(set-option :rlimit " + std::to_string(limit) + ") (check-sat)\n"
            "(set-option :rlimit 0) (check-sat)\n");
        VERIFY(parse_smt2_commands(cmd, is));
        result = out.str();
        ENSURE(result == "unknown\nsat\n" || result == "sat\nsat\n");
    }
}

static void check_nonlinear_to_int() {
    for (char const* input : {
            "(declare-fun N () Int)\n"
            "(assert (<= 1 N))\n"
            "(assert (<= N 3))\n"
            "(assert (> (- (* (to_real N) (to_real N))"
            " (* 2.0 (to_real (to_int (/ (* (to_real N) (to_real N)) 2.0))))) 1.0))\n",
            "(declare-fun N () Int)\n"
            "(assert (<= 4.0 (to_real N)))\n"
            "(assert (<= (to_real N) 16.0))\n"
            "(assert (> (- (* -4.0 (* (to_real N) (to_real N)))"
            " (* 128.0 (to_real (to_int (/ (* -4.0 (* (to_real N) (to_real N))) 128.0))))) 124.0))\n"}) {
        ast_manager m;
        reg_decl_plugins(m);
        cmd_context cmd(false, &m);
        std::istringstream is(input);
        VERIFY(parse_smt2_commands(cmd, is));
        ref<solver> slv = mk_smt2_solver(m, params_ref(), symbol::null);
        for (expr* assertion : cmd.assertions())
            slv->assert_expr(assertion);
        VERIFY(l_false == slv->check_sat(0, nullptr));

        slv = mk_smt2_solver(m, params_ref(), symbol::null);
        slv->assert_expr(cmd.assertions()[0]);
        slv->assert_expr(cmd.assertions()[1]);
        expr_ref complement(m.mk_not(cmd.assertions()[2]), m);
        slv->assert_expr(complement);
        VERIFY(l_true == slv->check_sat(0, nullptr));
        model_ref model;
        slv->get_model(model);
        expr_ref value(m);
        VERIFY(model->eval_expr(complement, value));
        VERIFY(m.is_true(value));
    }
}

// The unrelated nonlinear assertion makes nlsat provide the model. That model takes the
// integer column of to_int, which is not a variable of nlsat, from the LP solution.
static void check_nonlinear_to_int_nra_model() {
    for (unsigned seed = 0; seed < 40; ++seed) {
        for (bool sat : {false, true}) {
            ast_manager m;
            reg_decl_plugins(m);
            cmd_context cmd(false, &m);
            // N * N mod 2 > 1 has no solution, N * N mod 2 >= 1 has the solutions 1 and 3.
            std::string input =
                "(declare-const x2 Bool)\n"
                "(declare-const x Bool)\n"
                "(declare-fun N () Int)\n"
                "(assert (<= 1 N))\n"
                "(assert (<= N 3))\n"
                "(assert (" + std::string(sat ? ">=" : ">") + " (- (* (to_real N) (to_real N))"
                " (* 2.0 (to_real (to_int (/ (* (to_real N) (to_real N)) 2.0))))) 1.0))\n"
                "(declare-fun v () Real)\n"
                "(declare-fun v5 () Real)\n"
                "(assert (ite x (= 0 v) (= (or x2 (distinct 1.0 v5)) (< v5 (* v5 v v5)))))\n";
            std::istringstream is(input);
            VERIFY(parse_smt2_commands(cmd, is));
            params_ref p;
            p.set_uint("random_seed", seed);
            ref<solver> slv = mk_smt2_solver(m, p, symbol::null);
            for (expr* assertion : cmd.assertions())
                slv->assert_expr(assertion);
            VERIFY((sat ? l_true : l_false) == slv->check_sat(0, nullptr));
            if (!sat)
                continue;
            model_ref model;
            slv->get_model(model);
            for (expr* assertion : cmd.assertions())
                VERIFY(model->is_true(assertion));
        }
    }
}

// get_consequences pushes a scope of its own for the assumption (not b). At every limit, the scope of the user must stay.
static void check_get_consequences_at_a_limit() {
    lbool r = l_undef;
    for (unsigned limit = 1; r == l_undef; ++limit) {
        ast_manager m;
        reg_decl_plugins(m);
        arith_util a(m);
        params_ref p;
        ref<solver> s = mk_smt_solver(m, p, symbol::null);
        expr_ref x(m.mk_const("x", a.mk_int()), m), b(m.mk_const("b", m.mk_bool_sort()), m);
        expr_ref_vector asms(m), vars(m), conseq(m);
        asms.push_back(m.mk_not(b));
        vars.push_back(x);
        s->push();
        s->assert_expr(a.mk_ge(x, a.mk_int(5)));
        try {
            scoped_rlimit _limit(m.limit(), limit);
            r = s->get_consequences(asms, vars, conseq);
        }
        catch (z3_exception&) {
        }
        s->assert_expr(a.mk_le(x, a.mk_int(3)));
        VERIFY(s->check_sat(0, nullptr) == l_false);
        s->pop(1);
        s->assert_expr(a.mk_ge(x, a.mk_int(9)));
        VERIFY(s->check_sat(0, nullptr) == l_true);
    }
}

static void check_real_power_bounds() {
    for (unsigned seed = 0; seed < 8; ++seed) {
        for (char const* input : {
                "(declare-const y Real)\n"
                "(assert (>= y 1))\n"
                "(assert (< (^ (/ 1 2) y) (/ 1 2)))\n",
                "(declare-const y Real)\n"
                "(assert (> y 0))\n"
                "(assert (<= y 1))\n"
                "(assert (> (^ (/ 1 2) y) (/ 1 2)))\n"}) {
            ast_manager m;
            reg_decl_plugins(m);
            cmd_context cmd(false, &m);
            std::istringstream is(input);
            VERIFY(parse_smt2_commands(cmd, is));
            params_ref p;
            p.set_bool("smt", true);
            p.set_uint("random_seed", seed);
            ref<solver> slv = mk_smt2_solver(m, p, symbol::null);
            slv->push();
            for (expr* assertion : cmd.assertions())
                slv->assert_expr(assertion);
            // General real powers may return unknown, but must not refute these witnesses.
            VERIFY(l_false != slv->check_sat(0, nullptr));
        }
    }
}

static void check_integer_power(bool euf) {
    struct example { char const* input; lbool expected; };
    example examples[] = {
        {"(declare-const x Real)(assert (< x 0.0))"
         "(assert (distinct (^ x (/ 1.0 2.0)) 0.0))", l_false},
        {"(declare-const x Real)(assert (= x (- 8.0)))"
         "(assert (= (^ x (/ 1.0 3.0)) (- 2.0)))", l_true},
        {"(declare-const x Real)(declare-const y Real)"
         "(assert (<= x (- 1.0)))(assert (>= x (- 1.0)))"
         "(assert (<= y (/ 1.0 2.0)))(assert (>= y (/ 1.0 2.0)))"
         "(assert (distinct (^ x y) 0.0))", l_false},
        {"(declare-const x Real)(declare-const y Real)"
         "(assert (<= x (- 1.0)))(assert (>= x (- 1.0)))"
         "(assert (<= y (/ 1.0 2.0)))(assert (>= y (/ 1.0 2.0)))"
         "(assert (= (^ x y) 0.0))", l_true},
        {"(declare-const x Real)(declare-const y Real)"
         "(assert (<= x (- 8.0)))(assert (>= x (- 8.0)))"
         "(assert (<= y (/ (- 1.0) 3.0)))(assert (>= y (/ (- 1.0) 3.0)))"
         "(assert (distinct (^ x y) (/ (- 1.0) 2.0)))", l_false},
        {"(declare-const x Real)(declare-const y Real)"
         "(assert (< x 0.0))(assert (= (* y y) 2.0))"
         "(assert (distinct (^ x y) 0.0))", l_false},
        {"(assert (= (^ 0.0 0.0) 1.0))", l_true},
        {"(assert (distinct (^ 0.0 0.0) 1.0))", l_false},
        {"(declare-const x Real)(assert (distinct (^ x 0.0) 1.0))", l_false},
        {"(declare-const x Real)(declare-const y Real)"
         "(assert (<= x 0.0))(assert (>= x 0.0))"
         "(assert (<= y 0.0))(assert (>= y 0.0))"
         "(assert (distinct (^ x y) 1.0))", l_false},
        {"(declare-const x Real)(declare-const y Real)"
         "(assert (<= x 0.0))(assert (>= x 0.0))"
         "(assert (<= y 0.0))(assert (>= y 0.0))"
         "(assert (= (^ x y) 1.0))", l_true},
        {"(set-logic QF_NIA)(assert (= (mod (** 2 (- 3)) 3) 0))", l_true},
        {"(set-logic QF_NIA)(assert (= (** 0 0) 1))(assert (= (** 0 (- 3)) 0))"
         "(assert (= (** (- 1) (- 3)) (- 1)))(assert (= (** (- 1) (- 4)) 1))"
         "(assert (= (** 2 (- 1000000000000000000000000000000)) 0))"
         "(assert (= (** (- 1) (- 1000000000000000000000000000000)) 1))", l_true},
        {"(declare-const n Int)(assert (>= n 0))(assert (= (** 2 n) 3))", l_false},
        {"(set-logic QF_NIA)(declare-const n Int)(assert (> n 10))(assert (= (** 2 n) 2048))", l_true},
        {"(declare-const x Int)(declare-const y Int)"
         "(assert (> x y))(assert (>= y 1))(assert (<= (** 2 x) (** 2 y)))", l_false},
        {"(declare-const x Int)(declare-const y Int)"
         "(assert (< x (- 1)))(assert (< y (- 2)))(assert (> y (- 4)))"
         "(assert (= (** x y) (- 8)))", l_false},
        {"(declare-const x Int)(declare-const y Int)"
         "(assert (< x (- 1)))(assert (< y (- 2)))(assert (> y (- 4)))"
         "(assert (= (** x y) 0))", l_true},
        {"(declare-const x Int)(declare-const y Int)"
         "(assert (> y 0))(assert (= (** 2 x) (** 3 y)))", l_false},
        {"(declare-const x Int)(declare-const y Int)"
         "(assert (< x 0))(assert (< y 0))(assert (= (** 2 x) (** 3 y)))", l_true},
        {"(declare-const x Int)(declare-const y Int)"
         "(assert (< y 0))(assert (= (** x y) 0))(assert (= (* x x) 1))", l_false},
        {"(declare-const n Int)(declare-const f Int)(assert (>= n 1))"
         "(assert (distinct (* (+ f n) (** 2 n))"
         " (+ (* 2 (+ f n (- 1)) (** 2 (- n 1))) (** 2 n))))", l_false},
        {"(declare-const x Int)(declare-const y Int)"
         "(assert (> (* x x) 4))(assert (> (* y y) 4))"
         "(assert (= (** (** x y) y) (** x (** y y))))", l_false},
        {"(declare-const x Int)(assert (= (** x 0) 1))(assert (= x 0))", l_true},
        {"(declare-const n Int)(declare-const r Real)"
         "(assert (= (* r r) 2.0))(assert (> r 0.0))"
         "(assert (>= n 1))(assert (<= n 4))(assert (= (** 2 n) 8))", l_true},
        {"(declare-const n Int)(declare-const r Real)"
         "(assert (= (* r r) 2.0))(assert (> r 0.0))"
         "(assert (>= n 1))(assert (<= n 4))(assert (= (** 2 n) 3))", l_false},
    };
    for (auto const& example : examples) {
        ast_manager m;
        reg_decl_plugins(m);
        cmd_context cmd(false, &m);
        std::istringstream is(example.input);
        ENSURE(parse_smt2_commands(cmd, is));
        params_ref p;
        p.set_uint("timeout", 10000);
        if (euf) {
            p.set_bool("smt", true);
            p.set_bool("euf", true);
        }
        ref<solver> slv = mk_smt2_solver(m, p, symbol::null);
        for (expr* assertion : cmd.assertions())
            slv->assert_expr(assertion);
        lbool result = slv->check_sat(0, nullptr);
        if (result != example.expected) {
            std::cerr << "integer power: " << example.input << "\nresult: " << result
                      << "\nreason: " << slv->reason_unknown() << "\n";
            statistics st;
            slv->collect_statistics(st);
            std::cerr << st << "\n";
        }
        ENSURE(result == example.expected);
        if (result == l_true) {
            model_ref mdl;
            slv->get_model(mdl);
            for (expr* assertion : cmd.assertions()) {
                expr_ref value(m);
                ENSURE(mdl->eval_expr(assertion, value, true) && m.is_true(value));
            }
        }
        slv->push();
        slv->assert_expr(m.mk_false());
        ENSURE(slv->check_sat(0, nullptr) == l_false);
        slv->pop(1);
        ENSURE(slv->check_sat(0, nullptr) == example.expected);
    }
    {
        ast_manager m;
        reg_decl_plugins(m);
        arith_util a(m);
        expr_ref n(m.mk_const(symbol("n"), a.mk_int()), m);
        expr_ref p(m.mk_const(symbol("p"), m.mk_bool_sort()), m);
        expr_ref q(m.mk_const(symbol("q"), m.mk_bool_sort()), m);
        expr_ref ten(a.mk_int(10), m), two(a.mk_int(2), m), target(a.mk_int(2048), m);
        expr_ref positive(a.mk_gt(n, ten), m), power(a.mk_power(two, n), m);
        expr_ref equality(m.mk_eq(power, target), m), witness(m.mk_and(positive, equality), m);
        expr_ref zero(a.mk_int(0), m), negative(a.mk_lt(n, zero), m);
        expr_ref first(m.mk_implies(p, witness), m), second(m.mk_implies(q, negative), m);
        params_ref params;
        params.set_bool("unsat_core", true);
        if (euf) {
            params.set_bool("smt", true);
            params.set_bool("euf", true);
        }
        ref<solver> slv = mk_smt2_solver(m, params, symbol::null);
        slv->assert_expr(first);
        slv->assert_expr(second);
        expr* assumptions[] = {p, q};
        ENSURE(slv->check_sat(1, assumptions) == l_true);
        ENSURE(slv->check_sat(2, assumptions) == l_false);
        expr_ref_vector core(m);
        slv->get_unsat_core(core);
        ENSURE(core.size() == 2 && core.contains(p) && core.contains(q));
        params.set_uint("rlimit", 20);
        slv->updt_params(params);
        ENSURE(slv->check_sat(1, assumptions) != l_false);
        params.set_uint("rlimit", 0);
        slv->updt_params(params);
        ENSURE(slv->check_sat(1, assumptions) == l_true);

        params.set_bool("core.minimize", true);
        slv = mk_smt2_solver(m, params, symbol::null);
        expr_ref one(a.mk_int(1), m);
        positive = a.mk_ge(n, one);
        expr_ref is_one(m.mk_eq(n, one), m);
        expr_ref not_one(m.mk_not(is_one), m);
        first = m.mk_implies(p, positive);
        second = m.mk_implies(q, not_one);
        slv->assert_expr(first);
        slv->assert_expr(second);
        slv->assert_expr(a.mk_gt(power, zero));
        ENSURE(slv->check_sat(2, assumptions) == l_true);
        model_ref mdl;
        slv->get_model(mdl);
        expr_ref result(m);
        ENSURE(mdl->eval_expr(p, result, true) && m.is_true(result));
        ENSURE(mdl->eval_expr(q, result, true) && m.is_true(result));
    }
}

static void check_special_relation_logic() {
    for (char const* logic : {"UFDTLIA", "ALL", ""}) {
        for (bool external : {false, true}) {
            for (bool initialized : {false, true}) {
                ast_manager m;
                reg_decl_plugins(m);
                cmd_context cmd(false, external ? &m : nullptr);
                if (initialized)
                    cmd.m();
                bool restricted = !strcmp(logic, "UFDTLIA");
                std::ostringstream input;
                if (*logic)
                    input << "(set-logic " << logic << ")\n";
                input << "(declare-sort U 0)\n"
                      << "(declare-const h U)\n";
                if (restricted)
                    input << "(declare-fun partial-order (U U) Bool)\n";
                input << "(assert (partial-order h h))\n";
                std::istringstream is(input.str());
                ENSURE(parse_smt2_commands(cmd, is));
                ENSURE(cmd.assertions().size() == 1);
                auto* assertion = to_app(cmd.assertions().get(0));
                ENSURE(assertion->get_family_id() ==
                       (restricted ? null_family_id : cmd.m().get_family_id("specrels")));
            }
        }
    }
}

static void check_qsat_proofs() {
    struct {
        char const* input;
        lbool expected;
        bool quantified = false;
    } cases[] = {
        {"(declare-fun a () (Array Int (Array Int Int)))\n"
         "(assert (= a (store a 0 (store (select a 0) 0 0))))\n", l_true},
        {"(declare-const x Int)\n"
         "(assert (> x 0))\n"
         "(assert (< x 0))\n", l_false},
        {"(assert (forall ((a Real)) (exists ((b Real))\n"
         " (and (>= (+ a b) 0.0) (<= b 0.0)))))\n", l_false, true}
    };
    for (bool proofs : {false, true}) {
        for (auto const& test : cases) {
            ast_manager m(ast_config{proofs ? PGM_ENABLED : PGM_DISABLED});
            reg_decl_plugins(m);
            cmd_context cmd(false, &m);
            std::istringstream is(test.input);
            VERIFY(parse_smt2_commands(cmd, is));
            tactic_ref t = mk_qsat_tactic(m, params_ref());
            goal_ref g = alloc(goal, m, proofs, true, false);
            for (expr* a : cmd.assertions())
                g->assert_expr(a);
            model_ref md;
            labels_vec labels;
            proof_ref pr(m);
            expr_dependency_ref core(m);
            std::string reason_unknown;
            lbool expected = proofs && test.quantified ? l_undef : test.expected;
            VERIFY(expected == check_sat(*t, g, md, labels, pr, core, reason_unknown));
            if (expected == l_undef) {
                VERIFY(reason_unknown == "qsat does not support proof production");
                VERIFY(!pr);
            }
            else if (expected == l_true) {
                VERIFY(md);
                for (expr* a : cmd.assertions()) {
                    expr_ref value(m);
                    VERIFY(md->eval_expr(a, value) && m.is_true(value));
                }
            }
            else if (proofs) {
                VERIFY(pr && m.is_false(m.get_fact(pr)));
                proof_checker checker(m);
                expr_ref_vector side_conditions(m);
                VERIFY(checker.check(pr, side_conditions));
            }
        }
    }
}

static void check_qe_rec_proofs() {
    for (bool proofs : {false, true}) {
        ast_manager m(ast_config{proofs ? PGM_ENABLED : PGM_DISABLED});
        reg_decl_plugins(m);
        cmd_context cmd(false, &m);
        std::istringstream is(
            "(declare-const p Bool)\n"
            "(assert (not (exists ((x Int)) p)))\n"
            "(assert p)\n");
        VERIFY(parse_smt2_commands(cmd, is));
        tactic_ref t = mk_qe_rec_tactic(m, params_ref());
        goal_ref g = alloc(goal, m, proofs, false, false);
        for (expr* a : cmd.assertions())
            g->assert_expr(a);
        model_ref md;
        labels_vec labels;
        proof_ref pr(m);
        expr_dependency_ref core(m);
        std::string reason_unknown;
        tactic_ref solve = proofs ? t.get() : and_then(t.get(), mk_smt_tactic(m));
        VERIFY(l_false == check_sat(*solve, g, md, labels, pr, core, reason_unknown));
        if (proofs) {
            VERIFY(pr && m.is_false(m.get_fact(pr)));
            proof_checker checker(m);
            expr_ref_vector side_conditions(m);
            VERIFY(checker.check(pr, side_conditions));
        }

        std::istringstream quantified(
            "(assert (forall ((a Real)) (exists ((b Real))\n"
            " (and (>= (+ a b) 0.0) (<= b 0.0)))))\n");
        cmd.reset_assertions();
        VERIFY(parse_smt2_commands(cmd, quantified));
        g = alloc(goal, m, proofs, false, false);
        for (expr* a : cmd.assertions())
            g->assert_expr(a);
        if (proofs) {
            VERIFY(l_undef == check_sat(*t, g, md, labels, pr, core, reason_unknown));
            VERIFY(reason_unknown == "qsat does not support proof production");
            VERIFY(!pr);
        }
        else {
            goal_ref_buffer result;
            (*t)(g, result);
            VERIFY(result.size() == 1);
            for (unsigned i = 0; i < result[0]->size(); ++i)
                VERIFY(!has_quantifiers(result[0]->form(i)));
        }
    }
}

static void check_proof_mode_guards() {
    ast_manager m(ast_config{PGM_ENABLED});
    reg_decl_plugins(m);
    tactic_manager tactics;
    install_tactics(tactics);
    cmd_context cmd(false, &m);
    std::istringstream input(
        "(declare-datatype Color ((red) (green) (blue)))\n"
        "(declare-const c Color)\n"
        "(declare-const b (_ BitVec 8))\n"
        "(declare-const f (_ FloatingPoint 8 24))\n"
        "(declare-const x Int)\n"
        "(declare-const y Int)\n"
        "(declare-fun h (Int Int) Int)\n"
        "(assert (or (= c red) (= c green)))\n"
        "(assert (= (bvadd b #x01) #x02))\n"
        "(assert (fp.isZero f))\n"
        "(assert (> x 0))\n"
        "(assert (< x 3))\n"
        "(assert (= (div x y) 3))\n"
        "(assert (forall ((k Int)) (= (h k 0) k)))\n");
    ENSURE(parse_smt2_commands(cmd, input));
    for (char const* name : {
        "ackermannize_bv", "add-bounds", "aig", "bit-blast", "bv_bound_chk", "diff-neq",
        "dt2bv", "elim-small-bv", "eq2bv", "ff-sat", "ff-solve", "ff2bv", "fix-dl-var",
        "fm", "fpa2bv", "lia2card", "lia2pb",
        "nla2bv", "nlqsat", "nlsat", "normalize-bounds", "occf", "pb2bv", "pb-preprocess",
        "pqffd", "psat", "psmt", "qe2", "qe_rec",
        "qffd", "qfnra-nlsat", "qsat",
        "recover-01", "reduce-args", "reduce-bv-size", "sat", "sat-preprocess",
        "smtfd", "solver-subsumption", "symmetry-reduce", "tseitin-cnf",
        "tseitin-cnf-core", "unit-subsume-simplify", "ctx-solver-simplify", "propagate-values",
        "blast-term-ite", "bv-slice", "bv1-blast", "bvarray2uf", "card2bv",
        "cofactor-term-ite", "dom-simplify", "elim-predicates", "elim-uncnstr2",
        "euf-completion", "factor", "fold-unfold",
        "injectivity", "max-bv-sharing", "propagate-bv-bounds2", "propagate-ineqs",
        "qe-light", "reduce-args2", "special-relations"
    }) {
        bool rejects = false;
        for (char const* rejecting : {
            "ackermannize_bv", "aig", "bv_bound_chk", "diff-neq", "elim-small-bv",
            "ff-sat", "ff-solve", "ff2bv", "fm",
            "lia2pb", "nla2bv", "nlsat", "occf", "pb2bv", "pqffd", "psat", "psmt",
            "qe2", "qe_rec", "qffd", "qfnra-nlsat", "qsat", "recover-01", "reduce-bv-size",
            "sat", "sat-preprocess", "smtfd", "symmetry-reduce", "tseitin-cnf", "tseitin-cnf-core",
            "unit-subsume-simplify"
        })
            rejects |= !strcmp(name, rejecting);
        tactic_cmd* factory = tactics.find_tactic_cmd(symbol(name));
        if (!factory)
            std::cerr << "Missing proof-mode test tactic: " << name << "\n";
        ENSURE(factory);
        tactic_ref t = factory->mk(m);
        if (!strcmp(name, "bit-blast")) {
            params_ref p;
            p.set_bool("blast_quant", true);
            t->updt_params(p);
        }
        for (bool cores : {false, true}) {
            goal_ref g = alloc(goal, m, true, true, cores);
            for (expr* a : cmd.assertions())
                g->assert_expr(a, cores ? a : nullptr);
            g->set_depth(7);
            g->add(alloc(generic_model_converter, m, "proof-noop"));
            goal_ref before = alloc(goal, *g);
            goal_ref_buffer result;
            bool rejected = false;
            try {
                (*t)(g, result);
            }
            catch (z3_exception const& ex) {
                ENSURE(rejects);
                ENSURE(strstr(ex.what(), "does not support proof production") ||
                       strstr(ex.what(), "generation of proof objects is not supported") ||
                       !strcmp(ex.what(), "QF_FF certificates are not supported in v1") ||
                       (cores && strstr(ex.what(), "does not support unsat core production")));
                rejected = true;
            }
            ENSURE(rejected == rejects);
            if (rejected) {
                t->cleanup();
                continue;
            }
            ENSURE(result.size() == 1 && result[0] == g.get());
            ENSURE(g->size() == before->size() && g->depth() == before->depth());
            ENSURE(g->prec() == before->prec());
            ENSURE(g->pc() == before->pc() && g->mc() == before->mc() && g->dc() == before->dc());
            for (unsigned i = 0; i < g->size(); ++i) {
                ENSURE(g->form(i) == before->form(i));
                ENSURE(g->pr(i) == before->pr(i));
                ENSURE(g->dep(i) == before->dep(i));
            }
            t->cleanup();
        }
    }

#ifndef SINGLE_THREAD
    {
        goal_ref g = alloc(goal, m, true, false, false);
        for (expr* a : cmd.assertions())
            g->assert_expr(a);
        tactic_ref t = par_and_then(mk_skip_tactic(), mk_skip_tactic());
        goal_ref_buffer result;
        bool rejected = false;
        try {
            (*t)(g, result);
        }
        catch (tactic_exception const& ex) {
            ENSURE(!strcmp(ex.what(), "par_and_then does not support proof production"));
            rejected = true;
        }
        ENSURE(rejected);
    }
#endif

    struct {
        char const* name;
        char const* input;
    } cases[] = {
        {"dt2bv", "(declare-datatype C ((r) (g) (b))) (declare-const c C)"
                  "(assert (or (= c r) (= c g)))"},
        {"bit-blast", "(declare-const b (_ BitVec 8)) (assert (= (bvadd b #x01) #x02))"},
        {"fpa2bv", "(declare-const f (_ FloatingPoint 8 24)) (assert (fp.isZero f))"},
        {"fix-dl-var", "(declare-const x Int) (declare-const y Int) (assert (<= (- x y) 3))"},
        {"purify-arith", "(declare-const x Int) (declare-const y Int) (assert (= (div x y) 3))"},
        {"sat", "(declare-const a Bool) (declare-const b Bool) (assert (or a b))"}
    };
    for (auto const& test : cases) {
        ast_manager n;
        reg_decl_plugins(n);
        cmd_context ctx(false, &n);
        std::istringstream source(test.input);
        ENSURE(parse_smt2_commands(ctx, source));
        goal_ref g = alloc(goal, n, false, true, false);
        for (expr* a : ctx.assertions())
            g->assert_expr(a);
        tactic_ref normalize = mk_simplify_tactic(n);
        goal_ref_buffer normalized;
        (*normalize)(g, normalized);
        ENSURE(normalized.size() == 1);
        g = normalized[0];
        goal_ref before = alloc(goal, *g);
        tactic_ref t = tactics.find_tactic_cmd(symbol(test.name))->mk(n);
        goal_ref_buffer result;
        (*t)(g, result);
        ENSURE(result.size() == 1);
        bool changed = result[0]->size() != before->size();
        for (unsigned i = 0; !changed && i < before->size(); ++i)
            changed = result[0]->form(i) != before->form(i);
        ENSURE(changed);
        t->cleanup();
    }
}

// ctx-solver-simplify merges the goal into one formula without dependencies,
// so it has to leave goals that track unsat cores unchanged.
static void check_ctx_solver_simplify_unsat_core() {
    {
        ast_manager m;
        reg_decl_plugins(m);
        cmd_context cmd(false, &m);
        std::ostringstream out;
        cmd.set_regular_stream(out);
        std::istringstream input(
            "(set-option :produce-unsat-cores true)\n"
            "(declare-const x Int)\n"
            "(assert (! (> x 5) :named p0))\n"
            "(assert (! (< x 3) :named p1))\n"
            "(check-sat-using (then ctx-solver-simplify smt))\n"
            "(get-unsat-core)\n");
        ENSURE(parse_smt2_commands(cmd, input));
        ENSURE(out.str() == "unsat\n(p0 p1)\n" || out.str() == "unsat\n(p1 p0)\n");
    }
    // It still simplifies goals without cores.
    ast_manager m;
    reg_decl_plugins(m);
    tactic_manager tactics;
    install_tactics(tactics);
    arith_util a(m);
    expr_ref x(m.mk_const("x", a.mk_int()), m);
    goal_ref g = alloc(goal, m, false, true, false);
    g->assert_expr(a.mk_gt(x, a.mk_int(5)));
    g->assert_expr(a.mk_lt(x, a.mk_int(3)));
    tactic_ref t = tactics.find_tactic_cmd(symbol("ctx-solver-simplify"))->mk(m);
    goal_ref_buffer result;
    (*t)(g, result);
    ENSURE(result.size() == 1 && result[0]->inconsistent());
    t->cleanup();
}

class counting_proof_converter : public proof_converter {
    unsigned& m_calls;
public:
    counting_proof_converter(unsigned& calls): m_calls(calls) {}

    proof_ref operator()(ast_manager& m, unsigned num_source, proof* const* source) override {
        ENSURE(num_source == 1 && source[0] && m.is_false(m.get_fact(source[0])));
        ++m_calls;
        return proof_ref(source[0], m);
    }

    proof_converter* translate(ast_translation&) override {
        return alloc(counting_proof_converter, m_calls);
    }

    void display(std::ostream& out) override { out << "(counting-proof-converter)\n"; }
};

static void check_solver2tactic_proof_mode() {
    for (bool parent_converter : {false, true}) {
        ast_manager m(ast_config{PGM_ENABLED});
        reg_decl_plugins(m);
        goal_ref g = alloc(goal, m, true, false, false);
        expr_ref a(m.mk_const("a", m.mk_bool_sort()), m);
        expr_ref b(m.mk_const("b", m.mk_bool_sort()), m);
        expr_ref clause(m.mk_or(a, b), m);
        expr_ref not_a(m.mk_not(a), m), not_b(m.mk_not(b), m);
        g->assert_expr(clause);
        g->assert_expr(not_a);
        g->assert_expr(not_b);
        unsigned calls = 0;
        if (parent_converter)
            g->add(alloc(counting_proof_converter, calls));
        ref<solver> s = mk_smt_solver(m, params_ref(), symbol::null);
        tactic_ref t = mk_solver2tactic(s.get());
        model_ref model;
        labels_vec labels;
        proof_ref pr(m);
        expr_dependency_ref core(m);
        std::string reason;
        ENSURE(check_sat(*t, g, model, labels, pr, core, reason) == l_false);
        ENSURE(pr && m.is_false(m.get_fact(pr)));
        ENSURE(calls == (parent_converter ? 1u : 0u));
        proof_checker checker(m);
        expr_ref_vector conditions(m);
        ENSURE(checker.check(pr, conditions) && conditions.empty());
    }
}

static void check_horn_uninterpreted_as_array() {
    ast_manager m;
    reg_decl_plugins(m);
    cmd_context cmd(false, &m);
    cmd.set_solver_factory(mk_smt_strategic_solver_factory());
    std::ostringstream out;
    cmd.set_regular_stream(out);
    std::istringstream input(R"(
(declare-fun f (Int) Int)
(declare-fun g (Int) Int)
(assert (= f g))
(check-sat-using horn)
)");
    ENSURE(parse_smt2_commands(cmd, input));
    ENSURE(out.str() == "unknown\n");
}

static void check_horn_proof_mode() {
    ast_manager m(ast_config{PGM_ENABLED});
    reg_decl_plugins(m);
    cmd_context cmd(false, &m);
    cmd.set_solver_factory(mk_smt_strategic_solver_factory());
    std::ostringstream out;
    cmd.set_regular_stream(out);
    std::istringstream input(
        "(set-logic HORN)\n"
        "(set-option :produce-proofs true)\n"
        "(declare-fun inv (Int) Bool)\n"
        "(assert (forall ((x Int)) (=> (= x 0) (inv x))))\n"
        "(assert (forall ((x Int)) (=> (inv x) (inv (+ x 1)))))\n"
        "(assert (forall ((x Int)) (=> (and (inv x) (> x 5)) false)))\n");
    ENSURE(parse_smt2_commands(cmd, input));
    cmd.check_sat(0, nullptr);
    ENSURE(out.str() == "unsat\n");
    proof_ref pr(cmd.get_check_sat_result()->get_proof(), m);
    ENSURE(pr);
    bool has_hyper_resolve = false;
    for (expr* e : subterms::all(expr_ref(pr, m)))
        has_hyper_resolve |= is_app(e) && m.is_hyper_resolve(to_app(e));
    ENSURE(has_hyper_resolve);

    goal_ref g = alloc(goal, m, true, false, false);
    for (expr* assertion : cmd.assertions())
        g->assert_expr(assertion);
    tactic_manager tactics;
    install_tactics(tactics);
    unsigned calls = 0;
    goal_ref h = alloc(goal, *g);
    h->add(alloc(counting_proof_converter, calls));
    tactic_ref horn = tactics.find_tactic_cmd(symbol("horn"))->mk(m);
    model_ref model;
    labels_vec labels;
    expr_dependency_ref core(m);
    std::string reason;
    ENSURE(check_sat(*horn, h, model, labels, pr, core, reason) == l_false);
    ENSURE(pr && m.is_false(m.get_fact(pr)) && calls == 1);
    tactic_ref simplify = tactics.find_tactic_cmd(symbol("horn-simplify"))->mk(m);
    goal_ref_buffer result;
    (*simplify)(g, result);
    ENSURE(result.size() == 1 && result[0]->depth() > 0);
    ENSURE(result[0]->prec() == goal::UNDER_OVER);
}

static void check_proof_mode_compositions() {
    struct {
        char const* name;
        bool cores;
    } cases[] = {
        {"purify-arith", false}, {"nra", false}, {"qfnra", false},
        {"qfufbv_ackr", false},
        {"quasi-macros", false}, {"quasi-macros", true}
    };
    for (auto const& test : cases) {
        ast_manager m(ast_config{PGM_ENABLED});
        reg_decl_plugins(m);
        tactic_manager tactics;
        install_tactics(tactics);
        cmd_context cmd(false, &m);
        std::istringstream input(
            !strcmp(test.name, "quasi-macros") ?
            "(declare-fun h (Int Int) Int)"
            "(assert (forall ((k Int)) (= (h k 0) k)))"
            "(assert (not (= (h 1 0) 1)))" :
            "(declare-const x Real)"
            "(assert (> (+ x 0.0) 0.0)) (assert (< x 0.0))");
        ENSURE(parse_smt2_commands(cmd, input));
        goal_ref g = alloc(goal, m, true, false, test.cores);
        for (expr* a : cmd.assertions())
            g->assert_expr(a, test.cores ? a : nullptr);
        goal_ref before = alloc(goal, *g);
        tactic_ref t = tactics.find_tactic_cmd(symbol(test.name))->mk(m);
        goal_ref_buffer result;
        (*t)(g, result);
        ENSURE(result.size() == 1);
        bool changed = result[0]->size() != before->size();
        for (unsigned i = 0; !changed && i < before->size(); ++i)
            changed = result[0]->form(i) != before->form(i);
        ENSURE(changed);
        for (unsigned i = 0; i < result[0]->size(); ++i) {
            proof* pr = result[0]->pr(i);
            ENSURE(pr && m.get_fact(pr) == result[0]->form(i));
            if (test.cores)
                ENSURE(result[0]->dep(i));
            for (expr* e : subterms::all(expr_ref(pr, m))) {
                if (!m.is_asserted(e))
                    continue;
                bool original = false;
                for (expr* a : cmd.assertions())
                    original |= a == m.get_fact(to_app(e));
                ENSURE(original);
            }
        }
    }

    ast_manager m(ast_config{PGM_ENABLED});
    reg_decl_plugins(m);
    arith_util a(m);
    expr_ref x(m.mk_const(symbol("x"), a.mk_real()), m);
    expr_ref zero(a.mk_real(0), m), sum(a.mk_add(x, zero), m);
    expr_ref lower(a.mk_gt(sum, zero), m), upper(a.mk_lt(x, zero), m);
    goal_ref g = alloc(goal, m, true, false, false);
    g->assert_expr(lower);
    g->assert_expr(upper);
    tactic_ref t = and_then(mk_simplify_tactic(m), mk_bit_blaster_tactic(m), mk_smt_tactic(m));
    model_ref md;
    labels_vec labels;
    proof_ref pr(m);
    expr_dependency_ref core(m);
    std::string reason;
    ENSURE(check_sat(*t, g, md, labels, pr, core, reason) == l_false);
    ENSURE(pr && m.is_false(m.get_fact(pr)));
    proof_checker checker(m);
    expr_ref_vector side_conditions(m);
    ENSURE(checker.check(pr, side_conditions));
}

static void check_proof_mode_sls() {
    for (char const* name : {"qfbv-sls", "sls-smt"}) {
        for (bool proofs : {false, true}) {
            for (bool satisfiable : {false, true}) {
                ast_manager m(ast_config{proofs ? PGM_ENABLED : PGM_DISABLED});
                reg_decl_plugins(m);
                tactic_manager tactics;
                install_tactics(tactics);
                cmd_context cmd(false, &m);
                std::istringstream input(
                    satisfiable ?
                    "(declare-const x (_ BitVec 4)) (assert (= (bvmul x x) #x1))" :
                    "(declare-const x (_ BitVec 4)) (assert (= (bvmul x x) #x2))");
                ENSURE(parse_smt2_commands(cmd, input));
                goal_ref g = alloc(goal, m, proofs, true, false);
                for (expr* a : cmd.assertions())
                    g->assert_expr(a);
                tactic_ref t = tactics.find_tactic_cmd(symbol(name))->mk(m);
                model_ref md;
                labels_vec labels;
                proof_ref pr(m);
                expr_dependency_ref core(m);
                std::string reason;
                lbool status;
                {
                    scoped_rlimit limit(m.limit(), 50000);
                    status = check_sat(*t, g, md, labels, pr, core, reason);
                }
                if (proofs) {
                    ENSURE(status == l_undef);
                    ENSURE(reason == "bv-size-reduction does not support proof production");
                    ENSURE(!g->is_decided_unsat());
                }
                else {
                    ENSURE(status == (satisfiable ? l_true : l_undef));
                    if (satisfiable) {
                        ENSURE(md);
                        for (expr* assertion : cmd.assertions()) {
                            expr_ref value(m);
                            ENSURE(md->eval_expr(assertion, value, true));
                            ENSURE(m.is_true(value));
                        }
                    }
                    else
                        ENSURE(!g->is_decided_unsat());
                }
                t->cleanup();
            }
        }
    }
}

static void check_proof_mode_fallbacks() {
    struct {
        char const* name;
        char const* input;
    } cases[] = {
        {"qfbv", "(declare-const x (_ BitVec 8))"
                  "(assert (= (bvand x #x01) #x01))"
                  "(assert (= (bvand x #x01) #x00))"},
        {"qffp", "(declare-datatype C ((r) (g) (b))) (declare-const c C)"
                 "(declare-const f (_ FloatingPoint 8 24)) (assert (fp.isZero f))"
                 "(assert (or (= c r) (= c g))) (assert (not (= c r))) (assert (not (= c g)))"},
        {"qfnia", "(declare-const x Int) (assert (> x 0)) (assert (< x 0))"},
        {"qfnra", "(declare-const x Real) (assert (> x 0.0)) (assert (< x 0.0))"},
        {"nra", "(declare-const x Real) (assert (> x 0.0)) (assert (< x 0.0))"},
        {"lra", "(assert (forall ((a Real)) (exists ((b Real))"
                " (and (>= (+ a b) 0.0) (<= b 0.0)))))"}
    };
    for (auto const& test : cases) {
        ast_manager m(ast_config{PGM_ENABLED});
        reg_decl_plugins(m);
        tactic_manager tactics;
        install_tactics(tactics);
        cmd_context cmd(false, &m);
        std::istringstream input(test.input);
        ENSURE(parse_smt2_commands(cmd, input));
        goal_ref g = alloc(goal, m, true, false, false);
        for (expr* a : cmd.assertions())
            g->assert_expr(a);
        tactic_ref t = tactics.find_tactic_cmd(symbol(test.name))->mk(m);
        model_ref md;
        labels_vec labels;
        proof_ref pr(m);
        expr_dependency_ref core(m);
        std::string reason;
        ENSURE(check_sat(*t, g, md, labels, pr, core, reason) == l_false);
        ENSURE(pr && m.is_false(m.get_fact(pr)));
        for (expr* e : subterms::all(expr_ref(pr, m))) {
            if (!m.is_asserted(e))
                continue;
            bool original = false;
            for (expr* assertion : cmd.assertions())
                original |= assertion == m.get_fact(to_app(e));
            ENSURE(original);
        }
        // The legacy checker rejects OEQ definition premises in BV congruence.
        if (strcmp(test.name, "qfbv")) {
            proof_checker checker(m);
            expr_ref_vector side_conditions(m);
            ENSURE(checker.check(pr, side_conditions));
        }
    }
}


static void check_intblast_signed_mod() {
    for (int x = 0; x < 8; ++x) {
        for (int y = 0; y < 8; ++y) {
            int sx = x < 4 ? x : x - 8;
            int sy = y < 4 ? y : y - 8;
            int expected = sx;
            if (sy != 0) {
                expected = sx % sy;
                if (expected != 0 && (expected < 0) != (sy < 0))
                    expected += sy;
            }
            expected = (expected + 8) % 8;
            std::ostringstream spec;
            spec << "(declare-const x (_ BitVec 3))\n"
                 << "(declare-const y (_ BitVec 3))\n"
                 << "(assert (bvule (_ bv" << x << " 3) x))\n"
                 << "(assert (bvule x (_ bv" << x << " 3)))\n"
                 << "(assert (bvule (_ bv" << y << " 3) y))\n"
                 << "(assert (bvule y (_ bv" << y << " 3)))\n"
                 << "(assert (= (ubv_to_int (bvsmod x y)) " << expected << "))\n";
            ast_manager m;
            reg_decl_plugins(m);
            cmd_context cmd(false, &m);
            std::istringstream input(spec.str());
            ENSURE(parse_smt2_commands(cmd, input));
            params_ref p;
            p.set_uint("bv.solver", 2);
            ref<solver> slv = mk_smt2_solver(m, p, symbol::null);
            for (unsigned i = 0; i + 1 < cmd.assertions().size(); ++i)
                slv->assert_expr(cmd.assertions()[i]);
            slv->push();
            slv->assert_expr(m.mk_not(cmd.assertions().back()));
            ENSURE(l_false == slv->check_sat(0, nullptr));
            slv->pop(1);
            slv->assert_expr(cmd.assertions().back());
            ENSURE(l_true == slv->check_sat(0, nullptr));
        }
    }
}

static void check_inactive_nseq() {
    ast_manager m;
    reg_decl_plugins(m);
    smt_params params;
    params.m_auto_config = false;
    params.m_string_solver = symbol("nseq");
    smt::context ctx(m, params);
    cmd_context cmd(false, &m);
    std::istringstream input(
        "(declare-const a (Array Int Int))\n"
        "(assert (= (select a 0) 1))\n");
    ENSURE(parse_smt2_commands(cmd, input));
    for (expr* e : cmd.assertions())
        ctx.assert_expr(e);

    auto solve_calls = [&]() {
        statistics st;
        ctx.collect_statistics(st);
        for (unsigned i = 0; i < st.size(); ++i)
            if (std::strcmp(st.get_key(i), "seq-stx num solve calls") == 0)
                return st.get_uint_value(i);
        return 0u;
    };
    ENSURE(ctx.check() == l_true);
    ENSURE(solve_calls() == 0);

    seq_util seq(m);
    expr_ref x(m.mk_const("x", seq.str.mk_string_sort()), m);
    expr_ref a(seq.str.mk_string("a"), m);
    expr_ref re(seq.re.mk_to_re(a), m);
    expr_ref membership(seq.re.mk_in_re(x, re), m);
    ctx.push();
    ctx.assert_expr(membership);
    ENSURE(ctx.check() == l_true);
    ENSURE(solve_calls() > 0);
    ctx.push();
    expr_ref b(seq.str.mk_string("b"), m);
    ctx.assert_expr(m.mk_eq(x, b));
    ENSURE(ctx.check() == l_false);
    ctx.pop(1);
    ENSURE(ctx.check() == l_true);
    unsigned before_pop = solve_calls();
    ctx.pop(1);
    ENSURE(ctx.check() == l_true);
    ENSURE(solve_calls() == before_pop);
}

static void check_intblast_constant_multiple_index() {
    for (char const* assertion : {
             "(assert (= i (select (store a #x00 i) (bvmul i #x02))))",
             "(assert (= (f i) (g (bvmul i #x02))))",
             "(assert (= (f (select a (bvmul i #x02))) (h a)))"}) {
        ast_manager m;
        reg_decl_plugins(m);
        cmd_context cmd(false, &m);
        std::istringstream input(
            std::string("(declare-const a (Array (_ BitVec 8) (_ BitVec 8)))\n"
                        "(declare-const i (_ BitVec 8))\n"
                        "(declare-fun f ((_ BitVec 8)) (_ BitVec 8))\n"
                        "(declare-fun g ((_ BitVec 8)) (_ BitVec 8))\n"
                        "(declare-fun h ((Array (_ BitVec 8) (_ BitVec 8))) (_ BitVec 8))\n") +
            assertion);
        ENSURE(parse_smt2_commands(cmd, input));
        params_ref p;
        p.set_bool("smt", true);
        p.set_uint("bv.solver", 2);
        ref<solver> slv = mk_smt2_solver(m, p, symbol::null);
        for (expr* a : cmd.assertions())
            slv->assert_expr(a);
        scoped_rlimit limit(m.limit(), 100000);
        ENSURE(l_true == slv->check_sat(0, nullptr));
    }
}

static void check_elim_predicates_named_assertions() {
    for (unsigned named = 0; named < 4; ++named) {
        for (bool contradictory : {false, true}) {
            ast_manager m;
            reg_decl_plugins(m);
            cmd_context cmd(false, &m);
            cmd.set_solver_factory(mk_smt_strategic_solver_factory());
            std::ostringstream out;
            cmd.set_regular_stream(out);
            std::string input =
                "(set-option :unsat_core true)\n"
                "(set-option :model_validate true)\n"
                "(set-simplifier elim-predicates)\n"
                "(declare-const p Bool)\n"
                "(declare-const y Int)\n";
            input += named & 1 ? "(assert (! (= p (> y 0)) :named d))\n" : "(assert (= p (> y 0)))\n";
            std::string body = contradictory ? "(and p (< y 0))" : "(and p (> y 0))";
            input += named & 2 ? "(assert (! " + body + " :named g))\n" : "(assert " + body + ")\n";
            input += "(check-sat)\n";
            if (contradictory && named)
                input += "(get-unsat-core)\n";
            std::istringstream stream(input);
            ENSURE(parse_smt2_commands(cmd, stream));
            std::string output = out.str();
            ENSURE(output.find(contradictory ? "unsat\n" : "sat\n") == 0);
            if (contradictory && named) {
                expr_ref_vector core(m);
                cmd.get_check_sat_result()->get_unsat_core(core);
                ENSURE(core.size() == ((named == 3) ? 2u : 1u));
                if (named & 1) ENSURE(core.contains(cmd.assertion_names()[0]));
                if (named & 2) ENSURE(core.contains(cmd.assertion_names()[1]));
            }
        }
        for (char const* simplifier : {"simplify", "elim-predicates"}) {
            ast_manager m;
            reg_decl_plugins(m);
            cmd_context cmd(false, &m);
            cmd.set_solver_factory(mk_smt_strategic_solver_factory());
            std::ostringstream out;
            cmd.set_regular_stream(out);
            std::string input =
                "(set-option :unsat_core true)\n"
                "(set-simplifier " + std::string(simplifier) + ")\n"
                "(declare-const p Bool)\n"
                "(declare-const q Bool)\n"
                "(assert (! (and p q) :named d))\n"
                "(check-sat)\n"
                "(check-sat)\n"
                "(push)\n"
                "(assert (! (not p) :named g))\n"
                "(check-sat)\n"
                "(get-unsat-core)\n"
                "(pop)\n"
                "(check-sat)\n";
            std::istringstream stream(input);
            ENSURE(parse_smt2_commands(cmd, stream));
            ENSURE(out.str() == "sat\nsat\nunsat\n(d g)\nsat\n" ||
                   out.str() == "sat\nsat\nunsat\n(g d)\nsat\n");
        }
    }
}

// Runs a script with the default solver and returns what it prints. The
// resource limit turns a search that no longer terminates into a wrong
// answer instead of a hang. Models are validated by the solver and evaluated
// on the assertions once more. `st` receives the statistics of the solver.
static std::string run_issue_12040_script(std::string const& script, statistics* st = nullptr,
                                          unsigned rlimit = 5000000) {
    ast_manager m;
    reg_decl_plugins(m);
    cmd_context cmd(false, &m);
    cmd.set_solver_factory(mk_smt_strategic_solver_factory());
    cmd.params().set_rlimit(rlimit);
    std::ostringstream out;
    cmd.set_regular_stream(out);
    std::istringstream input("(set-option :model_validate true)" + script + "(check-sat)");
    if (!parse_smt2_commands(cmd, input))
        return out.str() + "parse error";
    if (st)
        cmd.get_solver()->collect_statistics(*st);
    if (out.str() == "sat\n") {
        model_ref model;
        cmd.get_solver()->get_model(model);
        if (!model)
            return "no model";
        for (expr* assertion : cmd.assertions())
            if (!model->is_true(assertion))
                return "invalid model";
    }
    return out.str();
}

// Issue #12040, part 3: smt.seq.validate belonged to the legacy sequence
// solver. Scripts that set it must keep working.
static void check_issue_12040_seq_validate() {
    for (char const* value : {"true", "false"}) {
        std::string script = "(set-option :smt.seq.validate " + std::string(value) + ")"
                             "(declare-const s String)"
                             "(assert (str.< s \"\"))";
        ENSURE(run_issue_12040_script(script) == "unsat\n");
    }
}

// Issue #12040, part 2: seq.nth(s, i) is rewritten to an if-then-else over
// nth_i and nth_u. Patterns are inferred over the nth_u terms, which are
// not relevant while the index is within bounds, so E-matching found no
// instance and the solver answered unknown.
static void check_issue_12040_nth_patterns() {
    char const* input =
        "(declare-fun s () (Seq Int))"
        "(declare-fun x () Int)"
        "(declare-fun y () Int)"
        "(assert (and (<= 0 x) (<= x y) (< y (seq.len s))))"
        "(assert (forall ((i Int) (j Int))"
        "  (=> (and (<= 0 i) (<= i j) (< j (seq.len s))) (<= (seq.nth s i) (seq.nth s j)))))"
        "(assert (not (<= (seq.nth s x) (seq.nth s y))))";
    for (bool mbqi : {false, true}) {
        ast_manager m;
        reg_decl_plugins(m);
        cmd_context cmd(false, &m);
        std::istringstream is(input);
        ENSURE(parse_smt2_commands(cmd, is));
        params_ref p;
        p.set_bool("mbqi", mbqi);
        ref<solver> slv = mk_smt2_solver(m, p, symbol::null);
        for (expr* e : cmd.assertions())
            slv->assert_expr(e);
        scoped_rlimit limit(m.limit(), 1000000);
        ENSURE(l_false == slv->check_sat(0, nullptr));
    }
}

// Issue #12040, part 1: memberships in regular expressions that mention
// str.to_re of a term that is not a value. The regex procedures only handle
// ground regular expressions, so such memberships were left undecided.
static void check_issue_12040_non_ground_regex() {
    std::string decls = "(declare-const a String)(declare-const b String)(declare-const c String)";
    char const* sat[] = {
        // #5121
        "(assert (str.in_re a (re.union (str.to_re \"z\") (str.to_re (str.substr \"z\" 0 (str.len b))))))",
        // #5134
        "(assert (str.in_re (str.++ \"z\" a) (re.++ (re.* (re.union (re.diff"
        " (re.++ (re.* (re.union (str.to_re \"z\") (str.to_re \"b\"))) (str.to_re \"a\"))"
        " (re.+ (re.* (re.union (str.to_re \"z\") (str.to_re (str.at \"a\" (str.len a)))))))"
        " (re.* (re.range \"a\" \"u\")))) (str.to_re \"b\") (re.* (str.to_re \"\")))))",
        // #5140
        "(assert (str.in_re a (re.inter (re.union (str.to_re \"0\") (str.to_re \"1\"))"
        " (re.comp (re.++ (re.* (str.to_re \"1\")) (str.to_re b))))))"
        "(assert (= 0 (str.len b)))",
        "(assert (str.in_re a (re.diff (re.union (re.* (str.to_re \"b\")) (str.to_re \"z\"))"
        " (re.++ (re.* (str.to_re \"z\")) (str.to_re b)))))"
        "(assert (= 0 (str.len b)))",
        "(assert (str.in_re a (re.++ (re.diff"
        " (re.++ (re.* (re.union (str.to_re \"a\") (str.to_re \"b\"))) (str.to_re \"b\"))"
        " (re.++ (re.inter"
        "   (re.++ (re.++ (re.* (re.union (str.to_re \"a\") (str.to_re \"b\"))) (str.to_re \"b\")) (str.to_re a))"
        "   (re.++ (re.* (re.union (str.to_re \"a\") (str.to_re \"b\")))))"
        "  (str.to_re \"a\")))"
        " (str.to_re (ite (str.in_re a (re.union (str.to_re \"b\"))) \"b\" \"a\"\"b\")))))",
        "(assert (str.in_re a (re.comp (str.to_re b))))"
        "(assert (= (str.len a) (str.len b)))(assert (= (str.len a) 2))",
        "(assert (str.in_re a (re.++ (str.to_re b) (re.* (str.to_re \"x\")) (str.to_re c))))"
        "(assert (= (str.len a) 5))(assert (= (str.len b) 1))(assert (= (str.len c) 2))",
        "(assert (str.in_re a (re.inter (re.comp (str.to_re b)) (re.++ (str.to_re \"q\") (str.to_re b)))))",
    };
    char const* unsat[] = {
        "(assert (str.in_re a (re.union (str.to_re \"z\") (str.to_re b))))"
        "(assert (not (= a \"z\")))(assert (not (= a b)))",
        "(assert (str.in_re a (re.++ (re.* (str.to_re \"z\")) (str.to_re b))))"
        "(assert (not (str.suffixof b a)))",
        "(assert (str.in_re a (re.++ (str.to_re b) (re.* (str.to_re \"x\")))))"
        "(assert (not (str.prefixof b a)))",
        "(assert (str.in_re a (re.comp (str.to_re b))))(assert (= a b))",
        "(assert (str.in_re a (re.diff (re.union (str.to_re b) (str.to_re \"z\")) (str.to_re b))))"
        "(assert (not (= a \"z\")))",
        "(assert (str.in_re a (re.inter (str.to_re b) (str.to_re c))))(assert (not (= b c)))",
        "(assert (str.in_re a (re.++ (str.to_re b) (re.* (str.to_re \"x\")) (str.to_re c))))"
        "(assert (= (str.len a) 5))(assert (= (str.len b) 1))(assert (= (str.len c) 2))"
        "(assert (not (str.contains a \"xx\")))",
        "(assert (str.in_re a (re.++ (re.+ (str.to_re \"ab\")) (str.to_re b))))"
        "(assert (= (str.len a) 3))(assert (not (= (str.len b) 1)))",
    };
    for (char const* script : sat)
        ENSURE(run_issue_12040_script(decls + script) == "sat\n");
    for (char const* script : unsat)
        ENSURE(run_issue_12040_script(decls + script) == "unsat\n");
    // #5122
    ENSURE(run_issue_12040_script(
        "(declare-fun a () String)(declare-fun b () String)(declare-fun c () String)"
        "(declare-fun var_1 () String)(declare-fun var_2 () String)(declare-fun var_4 () String)"
        "(assert (str.in_re (str.++ (str.replace var_1 (str.++ var_2 var_4) var_1) var_4)"
        " (re.union (str.to_re (str.at c (+ (str.len (str.++ a var_4)) (- (str.len var_2)) 1)))"
        "  (re.++ (str.to_re \"b\") (str.to_re (str.replace \"a\" c \"b\"))))))"
        "(assert (str.suffixof var_1 c))"
        "(assert (>= 0 (mod 0 (str.len (str.at (str.replace \"a\" c b) 0)))))") == "sat\n");
}

// Issue #12040, part 1: the final check proposes the assumptions of a leaf
// to the context. The context can have assigned one of them false while the
// literal was not relevant. The search did not get that literal, returned the
// same leaf again, and the final check repeated until a limit stopped it.
static void check_issue_12040_rejected_leaf() {
    // A bound on a length.
    ENSURE(run_issue_12040_script(
        "(declare-const a String)(declare-const b String)"
        "(assert (not (str.contains a b)))(assert (str.contains b a))(assert (<= (str.len b) 1))") == "sat\n");
    // #5134: a bound on the length of a term that the search introduces.
    ENSURE(run_issue_12040_script(
        "(declare-fun a () String)"
        "(assert (str.in_re (str.++ \"z\" a) (re.++ (re.* (re.union (re.diff"
        " (re.++ (re.* (re.union (str.to_re \"z\") (str.to_re \"b\"))) (str.to_re \"a\"))"
        " (re.+ (re.* (re.union (str.to_re \"z\") (str.to_re (str.at \"a\" (str.len a)))))))"
        " (re.* (re.range \"a\" \"u\")))) (str.to_re \"b\") (re.* (str.to_re \"\")))))",
        nullptr, 20000000) == "sat\n");
    // A character of a word: the second check adds a membership whose first
    // character the leaf of the search gets wrong.
    ENSURE(run_issue_12040_script(
        "(declare-const b String)(declare-const c String)(declare-const d String)(declare-const e String)"
        "(declare-const s0 Bool)(declare-const s1 Bool)(declare-const s2 Bool)(declare-const s3 Bool)"
        "(assert (=> s0 (or (= (str.len b) (str.len (str.++ \"ba\" \"abc\"))) (not (str.contains d \"ab\")))))"
        "(assert (=> s1 (not (str.contains (str.++ (str.at d 1) (str.++ b c)) e))))"
        "(assert (=> s2 (str.prefixof e d)))"
        "(assert (=> s3 (str.in_re d (re.* (str.to_re \"a\")))))"
        "(check-sat-assuming (s0 s1 s2))"
        "(check-sat-assuming (s0 s1 s2 s3))") == "sat\nsat\nsat\n");
}

// Issue #12040, part 1: a negative containment with a symbolic needle was
// left pending unless the needle was known to be longer than the haystack.
// Words of the same length contain each other only if they are equal. A
// search that is stuck is repeated with a step that compares the lengths.
static void check_issue_12040_ncontains() {
    std::string decls = "(declare-const a String)(declare-const b String)"
                        "(declare-const c String)(declare-const d String)";
    auto num_equal_splits = [](statistics const& st) {
        unsigned n = 0;
        get_uint_stat(st, "seq-ncontains-equal-split num splits", n);
        return n;
    };
    auto num_equal_searches = [](statistics const& st) {
        unsigned n = 0;
        get_uint_stat(st, "nseq equal length searches", n);
        return n;
    };
    // Every check answered sat or unknown, and the last one `last`.
    auto not_refuted = [](std::string answer, char const* last = nullptr) {
        std::string line;
        while (!answer.empty()) {
            size_t end = answer.find('\n');
            line = answer.substr(0, end);
            if (end == std::string::npos || (line != "sat" && line != "unknown"))
                return false;
            answer = answer.substr(end + 1);
        }
        return !line.empty() && (!last || line == last);
    };
    char const* sat[] = {
        // #1953
        "(assert (str.contains a b))(assert (str.contains a c))"
        "(assert (not (str.contains b c)))(assert (not (str.contains c b)))",
        "(assert (not (str.contains a b)))(assert (= (str.len a) (str.len b)))(assert (> (str.len a) 0))",
        "(assert (not (str.contains a b)))(assert (not (str.contains b a)))",
        "(assert (not (str.contains a b)))(assert (not (str.contains b a)))(assert (= (str.len a) 2))",
        "(assert (not (str.contains a b)))(assert (not (str.contains b a)))"
        "(assert (not (str.contains a c)))(assert (not (str.contains c a)))"
        "(assert (not (str.contains b c)))(assert (not (str.contains c b)))",
        // A reduction next to a negative containment of the input.
        "(assert (not (str.contains a b)))(assert (= (str.len a) (str.len b)))(assert (> (str.len a) 0))"
        "(assert (= (str.indexof c d 0) (- 1)))(assert (= (str.len c) (str.len d)))(assert (> (str.len c) 0))",
        // The first search answers these. It did so before the step existed
        // and must go on doing so.
        "(assert (not (str.contains a b)))(assert (str.contains b a))",
        "(assert (not (str.contains \"ba\" (str.++ c b))))(assert (str.prefixof \"aa\" b))",
        "(assert (not (str.contains (str.++ d b) (str.++ a b))))(assert (not (str.contains a d)))"
        "(assert (not (str.contains (str.at d 0) a)))",
        "(assert (or (= (str.len c) (str.len a)) (not (str.contains (str.++ a a) c))))"
        "(assert (or (not (str.contains d a)) (not (str.contains c \"b\"))))"
        "(assert (not (str.contains a d)))"
        "(assert (or (<= (str.len a) (str.len d)) (str.contains d \"a\")))",
    };
    char const* unsat[] = {
        "(assert (not (str.contains b c)))(assert (= (str.len b) (str.len c)))(assert (str.suffixof b c))",
        "(assert (not (str.contains a b)))(assert (<= (str.len a) (str.len b)))"
        "(assert (<= (str.len b) (str.len a)))(assert (str.prefixof a b))",
    };
    for (char const* script : sat)
        ENSURE(run_issue_12040_script(decls + script) == "sat\n");
    for (char const* script : unsat)
        ENSURE(run_issue_12040_script(decls + script) == "unsat\n");

    // The three length cases are exhaustive. With equal lengths b is empty
    // and the two words are equal, and the haystack is not shorter: the only
    // models have a longer haystack, for example a = "x", b = "y". That
    // case keeps the obligation, so the answer may be unknown, not unsat.
    {
        statistics st;
        ENSURE(not_refuted(run_issue_12040_script(
            decls + "(assert (not (str.contains (str.++ a b a) (str.++ a a))))", &st)));
        ENSURE(num_equal_splits(st) > 0);
    }

    // The case of a shorter haystack is refuted at once where the step
    // runs, and still the step needs it. In the second check the lengths of
    // the first model hold as decisions of the context, the haystack is not
    // shorter under them, and the case of equal lengths fails. The conflict
    // must depend on those decisions, or the second check is unsat.
    ENSURE(run_issue_12040_script(
        decls + "(push)(assert (= (str.len d) 0))"
        "(assert (not (str.contains (str.++ d (str.++ d d)) (str.++ (str.++ c a) (str.++ c b)))))"
        "(check-sat)(assert (= a \"\"))(assert (str.prefixof d c))") == "sat\nsat\n");

    // A search that is stuck is repeated, with splits.
    {
        statistics st;
        ENSURE(run_issue_12040_script(decls + sat[1], &st) == "sat\n");
        ENSURE(num_equal_searches(st) > 0 && num_equal_splits(st) > 0);
    }
    // A negative containment that states the case "the pattern does not
    // occur" of str.indexof, seq.last_indexof or str.replace does not get
    // the step: a search with nothing else to do is not repeated.
    char const* guards[] = {
        "(assert (= (seq.last_indexof a b) (- 1)))(assert (= (str.len a) (str.len b)))(assert (> (str.len a) 0))",
        "(assert (= (str.indexof (str.++ a b) (str.++ b c) 0) (- 1)))"
        "(assert (= (str.len a) (str.len c)))(assert (> (str.len a) 0))(assert (> (str.len b) 0))",
        "(assert (= (str.replace (str.++ a b) (str.++ b c) d) (str.++ a b)))"
        "(assert (= (str.len a) (str.len c)))(assert (> (str.len a) 0))(assert (> (str.len b) 0))",
        "(assert (= (seq.last_indexof (str.++ a b) (str.++ b c)) (- 1)))"
        "(assert (= (str.len a) (str.len c)))(assert (> (str.len a) 0))(assert (> (str.len b) 0))",
        // The case "this is the last occurrence": the rest of the word,
        // which is a skolem term, does not contain the pattern again.
        "(assert (= (seq.last_indexof a b) 0))(assert (= (str.len a) 2))(assert (= (str.len b) 1))",
    };
    for (char const* script : guards) {
        statistics st;
        ENSURE(not_refuted(run_issue_12040_script(decls + script, &st)));
        ENSURE(num_equal_splits(st) == 0 && num_equal_searches(st) == 0);
    }

    // The same containment is a guard if the context has the reduction, in
    // whatever order it got the two, and is not a guard without it.
    std::string lengths = "(assert (= (str.len a) (str.len c)))(assert (> (str.len a) 0))(assert (> (str.len b) 0))";
    std::string negative = "(assert (not (str.contains (str.++ a b) (str.++ b c))))";
    std::string reduction = "(assert (= (str.indexof (str.++ a b) (str.++ b c) 0) (- 1)))";
    struct { std::string script; bool is_guard; } orders[] = {
        { negative, false },
        { negative + reduction, true },
        { reduction + negative, true },
        { "(push)" + reduction + "(check-sat)" + negative, true },
        { "(push)" + reduction + "(check-sat)(pop)" + negative, false },
    };
    for (auto const& o : orders) {
        statistics st;
        ENSURE(not_refuted(run_issue_12040_script(decls + lengths + o.script, &st), o.is_guard ? nullptr : "sat"));
        ENSURE((num_equal_splits(st) == 0) == o.is_guard);
    }
    {
        // The reduction comes after a check: no further split.
        statistics before, after;
        ENSURE(run_issue_12040_script(decls + lengths + "(push)" + negative, &before) == "sat\n");
        ENSURE(not_refuted(run_issue_12040_script(decls + lengths + "(push)" + negative + "(check-sat)" + reduction,
                                                  &after)));
        ENSURE(num_equal_splits(before) > 0 && num_equal_splits(before) == num_equal_splits(after));
    }

    // k containments have up to 3^k length cases. The repeated search has
    // a node budget: a cycle of six words is not searched until the
    // resource limit. The cycle has models, so the answer is not unsat.
    std::string cycle;
    for (unsigned i = 0; i < 6; ++i)
        cycle += "(declare-const x" + std::to_string(i) + " String)";
    for (unsigned i = 0; i < 6; ++i)
        cycle += "(assert (not (str.contains x" + std::to_string(i) + " x" + std::to_string((i + 1) % 6) + ")))";
    statistics st;
    std::string answer = run_issue_12040_script(cycle + "(check-sat)(get-info :reason-unknown)", &st);
    ENSURE(answer.find("unsat\n") != 0 && answer.find("\nunsat\n") == std::string::npos);
    ENSURE(answer.find("canceled") == std::string::npos && answer.find("resource") == std::string::npos);
    ENSURE(num_equal_searches(st) > 0);
}

// Issue #12066: mod by a divisor that is the negation of another symbolic divisor.
// The solver is used incrementally, so that c = -b is not solved for c before the
// search. Without the lemma mod(x, -y) = mod(x, y) nlsat enumerates values of the
// quotients and the unsatisfiable queries run into the resource limit.
// The lemma is produced from the current model. In the satisfiable queries below
// the search has to pass through models where it applies, so that a lemma with a
// wrong sign or without one of its guards makes them unsatisfiable.
static void check_issue_12066_negated_divisor() {
    std::string decls = "(declare-const a Int)(declare-const b Int)(declare-const c Int)(declare-const d Int)";
    struct { char const* script; lbool expected; } cases[] = {
        // the two queries of the issue
        { "(assert (= c (- b)))(assert (distinct (mod a c) (mod a (- b))))", l_false },
        { "(assert (>= a 0))(assert (< b 0))(assert (= c (- b)))(assert (distinct (mod a c) (mod a b)))", l_false },
        // the divisors are opposite by a linear constraint, the dividends are equal by an equation
        { "(assert (= (+ b c) 0))(assert (= d a))(assert (> (mod d c) (mod a b)))", l_false },
        // consequences of the equal remainders: c*div(a,c) = b*div(a,b), and rem(a, -b) = -rem(a, b) for b != 0
        { "(assert (= c (- b)))(assert (not (= b 0)))(assert (distinct (* c (div a c)) (* b (div a b))))", l_false },
        { "(assert (= c (- b)))(assert (not (= b 0)))(assert (distinct (rem a c) (- (rem a b))))", l_false },
        // the quotients are not equal, they are opposite
        { "(assert (= c (- b)))(assert (distinct (div a c) (div a b)))", l_true },
        // b = c = 0: both terms are (div a 0), and a non-zero value differs from its negation
        { "(assert (= c (- b)))(assert (distinct (div a c) (- (div a b))))", l_true },
        // different dividends
        { "(assert (= c (- b)))(assert (distinct (mod a c) (mod (+ a 1) b)))", l_true },
        // the divisors are not opposite
        { "(assert (= c (- 1 b)))(assert (> b 2))(assert (distinct (mod a c) (mod a b)))", l_true },
        // the remainders are equal, not opposite: rem(a, b) = -mod(a, c) for c = -b > 1
        { "(assert (or (= c (- b)) (= c b)))(assert (> c 1))(assert (distinct (rem a b) (mod a c)))", l_true },
        { "(assert (or (= c (- b)) (= c b)))(assert (= d a))(assert (< a 0))(assert (>= (rem d b) (div d c)))(assert (< (rem d b) (mod d c)))(assert (distinct (rem d b) (+ (div d 2) (- 1))))", l_true },
        { "(assert (= c (- b)))(assert (= d a))(assert (distinct (rem a c) (mod a b)))", l_true },
        // the divisors are opposite in some models only
        { "(assert (<= (+ b c) 0))(assert (< (rem (* 2 a) (- c)) (+ (mod (* 2 a) (- c b)) (- 1))))(assert (> (+ (mod c b) b) 0))", l_true },
        // the dividends are equal in some models only
        { "(assert (= c (- b)))(assert (> b 2))(assert (or (= d a) (= d (+ a 1))))(assert (distinct (mod a b) (mod d c)))", l_true },
        { "(assert (= c (- b)))(assert (> b 2))(assert (or (= d a) (= d (+ a 1))))(assert (= (mod d c) (+ (mod a b) 1)))", l_true },
    };
    for (auto const& test : cases) {
        for (unsigned seed = 0; seed < 5; ++seed) {
            ast_manager m;
            reg_decl_plugins(m);
            cmd_context cmd(false, &m);
            std::istringstream is(decls + test.script);
            VERIFY(parse_smt2_commands(cmd, is));
            params_ref p;
            p.set_uint("random_seed", seed);
            ref<solver> slv = mk_smt2_solver(m, p, symbol::null);
            slv->push();
            for (expr* e : cmd.assertions())
                slv->assert_expr(e);
            scoped_rlimit limit(m.limit(), 5000000);
            VERIFY(test.expected == slv->check_sat(0, nullptr));
            if (test.expected != l_true)
                continue;
            model_ref model;
            slv->get_model(model);
            VERIFY(model);
            for (expr* e : cmd.assertions())
                VERIFY(model->is_true(e));
        }
    }
}

static void check_unary_concat_rewrite() {
    // (concat t) with one argument used to crash the bit-vector rewriter
    // (bvashr) or make it loop (bvxnor).
    ast_manager m;
    reg_decl_plugins(m);
    cmd_context cmd(false, &m);
    cmd.set_solver_factory(mk_smt_strategic_solver_factory());
    std::ostringstream out;
    cmd.set_regular_stream(out);
    std::istringstream is(
        "(declare-const k (_ BitVec 1))\n"
        "(declare-const c (_ BitVec 1))\n"
        "(push 1)\n"
        "(assert (= (bvashr (concat #b0) k) #b0))\n"
        "(check-sat)\n"
        "(pop 1)\n"
        "(simplify (bvxnor c (concat #b1)))\n"
        "(assert (distinct (bvxnor c (concat #b1)) c))\n"
        "(check-sat)\n");
    ENSURE(parse_smt2_commands(cmd, is));
    ENSURE(out.str() == "sat\nc\nunsat\n");
}

static void check_bv1_blast_single_bits() {
    // One-bit results of extract, ite and bvxor are bits, not unary concats.
    ast_manager m;
    reg_decl_plugins(m);
    cmd_context cmd(false, &m);
    std::ostringstream out;
    cmd.set_regular_stream(out);
    std::istringstream is(
        "(declare-const x (_ BitVec 2))\n"
        "(declare-const c Bool)\n"
        "(declare-fun f ((_ BitVec 1)) Bool)\n"
        "(assert (f ((_ extract 0 0) x)))\n"
        "(assert (f (ite c ((_ extract 1 1) x) #b1)))\n"
        "(assert (f (bvxor ((_ extract 1 1) x) ((_ extract 0 0) x))))\n"
        "(apply bv1-blast)\n");
    ENSURE(parse_smt2_commands(cmd, is));
    ENSURE(out.str().find("(f k!") != std::string::npos);
    ENSURE(out.str().find("concat") == std::string::npos);
}

static std::string run_bv1_blast_commands(char const* script) {
    ast_manager m;
    reg_decl_plugins(m);
    cmd_context cmd(false, &m);
    cmd.set_solver_factory(mk_smt_strategic_solver_factory());
    std::ostringstream out;
    cmd.set_regular_stream(out);
    std::istringstream is(script);
    ENSURE(parse_smt2_commands(cmd, is));
    return out.str();
}

static std::string run_pb2bv_commands(char const* script) {
    ast_manager m;
    reg_decl_plugins(m);
    cmd_context cmd(false, &m);
    cmd.set_solver_factory(mk_smt_strategic_solver_factory());
    std::ostringstream out;
    cmd.set_regular_stream(out);
    std::istringstream is(script);
    ENSURE(parse_smt2_commands(cmd, is));
    return out.str();
}

static void check_pb2bv_cardinality_boundaries() {
    scoped_set_gparam saved_encoding("sat.cardinality.encoding", "grouped");
    scoped_set_gparam saved_solver("sat.cardinality.solver", "false");
    for (char const* encoding : {"circuit", "unate"}) {
        gparams::set("sat.cardinality.encoding", encoding);
        ENSURE(run_pb2bv_commands(
            "(declare-const a Bool)\n"
            "(declare-const b Bool)\n"
            "(push)\n"
            "(assert ((_ pbeq 0 1 1) a b))\n"
            "(assert a)\n"
            "(check-sat-using (then pb2bv smt))\n"
            "(pop)\n"
            "(push)\n"
            "(assert ((_ pbeq 0 1 1) a b))\n"
            "(assert (not a))\n"
            "(assert (not b))\n"
            "(check-sat-using (then pb2bv smt))\n"
            "(pop)\n"
            "(push)\n"
            "(assert ((_ pbeq 2 1 1) a b))\n"
            "(assert (not a))\n"
            "(check-sat-using (then pb2bv smt))\n"
            "(pop)\n"
            "(push)\n"
            "(assert ((_ pbeq 2 1 1) a b))\n"
            "(assert a)\n"
            "(assert b)\n"
            "(check-sat-using (then pb2bv smt))\n"
            "(pop)\n") == "unsat\nsat\nunsat\nsat\n");
    }
}

static void check_pb2bv_regressions() {
    check_pb2bv_cardinality_boundaries();
    // A numeral other than zero or one on the left of an equality cannot be
    // equal to a Boolean-valued integer variable.
    ENSURE(run_pb2bv_commands(
        "(declare-const x Int)\n"
        "(assert (<= 0 x 1))\n"
        "(assert (not (= 5 x)))\n"
        "(assert (= x 1))\n"
        "(check-sat-using (then simplify pb2bv smt))\n") == "sat\n");
    ENSURE(run_pb2bv_commands(
        "(declare-const x Int)\n"
        "(declare-const b Bool)\n"
        "(assert (<= 0 x 1))\n"
        "(assert (or b (= 5 x)))\n"
        "(assert (not b))\n"
        "(check-sat-using (then simplify pb2bv smt))\n") == "unsat\n");

    // Strict inequalities over 0/1 variables are normalized to their
    // equivalent non-strict integer bounds before PB conversion.
    ENSURE(run_pb2bv_commands(
        "(declare-const x Int)\n"
        "(declare-const y Int)\n"
        "(assert (>= x 0))\n"
        "(assert (<= x 1))\n"
        "(assert (>= y 0))\n"
        "(assert (<= y 1))\n"
        "(assert (< (+ x y) 1))\n"
        "(assert (>= (+ x y) 1))\n"
        "(check-sat-using (then pb2bv smt))\n") == "unsat\n");
    ENSURE(run_pb2bv_commands(
        "(declare-const x Int)\n"
        "(declare-const y Int)\n"
        "(assert (<= 0 x 1))\n"
        "(assert (<= 0 y 1))\n"
        "(assert (< 2 (+ x y)))\n"
        "(check-sat-using (then pb2bv smt))\n") == "unsat\n");
    ENSURE(run_pb2bv_commands(
        "(declare-const x Int)\n"
        "(assert (<= 0 x 1))\n"
        "(assert (> 1 x))\n"
        "(check-sat-using (then pb2bv smt))\n") == "sat\n");

    // The bound can be at least the sum of the coefficients.
    ENSURE(run_pb2bv_commands(
        "(set-option :sat.pb.solver totalizer)\n"
        "(declare-const a Bool)\n"
        "(declare-const b Bool)\n"
        "(assert (<= (+ (ite a 1 0) (ite b 2 0)) 3))\n"
        "(assert a)\n"
        "(assert b)\n"
        "(check-sat-using (then card2bv smt))\n") == "sat\n");
    ENSURE(run_pb2bv_commands(
        "(set-option :sat.pb.solver totalizer)\n"
        "(declare-const a Bool)\n"
        "(declare-const b Bool)\n"
        "(assert (>= (+ (ite a 1 0) (ite b 2 0)) 4))\n"
        "(assert a)\n"
        "(assert b)\n"
        "(check-sat-using (then card2bv smt))\n") == "unsat\n");
}

static void check_pb_resolve_rounding() {
    // Resolving on a pseudo-Boolean constraint with sat.pb.resolve=rounding
    // must keep the sign of the rounded coefficient.
    ENSURE(run_pb2bv_commands(
        "(set-option :sat.pb.resolve rounding)\n"
        "(declare-const b0 Bool)\n"
        "(declare-const b1 Bool)\n"
        "(declare-const b2 Bool)\n"
        "(declare-const b3 Bool)\n"
        "(assert ((_ pbge 1 1 1) b0 b3))\n"
        "(assert ((_ pble 2 2 3 2 1) (not b2) b1 b3 b0))\n"
        "(assert (or b3 b0))\n"
        "(check-sat-using sat)\n") == "sat\n");
}

static void check_pb_rounding_theory_explanations() {
    ENSURE(run_pb2bv_commands(
        "(set-option :tactic.default_tactic smt)\n"
        "(set-option :sat.euf true)\n"
        "(set-option :sat.pb.resolve rounding)\n"
        "(declare-const b0 Bool)\n"
        "(declare-const x0 Int)\n"
        "(declare-const x1 Int)\n"
        "(assert (<= x1 3))\n"
        "(assert ((_ pbge 2 2) b0))\n"
        "(assert (or (not (>= x0 2)) (not (= x1 3))))\n"
        "(assert (= (+ x0 1) x1))\n"
        "(assert (<= x0 3))\n"
        "(check-sat)\n") == "sat\n");
    ENSURE(run_pb2bv_commands(
        "(set-option :tactic.default_tactic smt)\n"
        "(set-option :sat.euf true)\n"
        "(set-option :sat.pb.resolve rounding)\n"
        "(declare-const x0 Int)\n"
        "(declare-const x1 Int)\n"
        "(assert ((_ pbeq 2 1 1 1) (= x0 x1) (>= x0 2) (= (+ x0 1) x1)))\n"
        "(check-sat)\n") == "sat\n");
}

static void check_bv1_blast_scopes() {
    // The bits of x blasted inside a scope must not be reused after pop,
    // where x is no longer defined by them.
    ENSURE(run_bv1_blast_commands(
        "(set-option :model_validate true)\n"
        "(set-simplifier bv1-blast)\n"
        "(declare-const x (_ BitVec 2))\n"
        "(push 1)\n"
        "(assert (= x #b01))\n"
        "(check-sat)\n"
        "(pop 1)\n"
        "(assert (= x #b10))\n"
        "(check-sat-assuming ((= x #b01)))\n"
        "(check-sat)\n"
        "(get-value (x))\n") == "sat\nunsat\nsat\n((x #b10))\n");
    // y is blasted at the base level and keeps its bits across the inner scopes.
    ENSURE(run_bv1_blast_commands(
        "(set-option :model_validate true)\n"
        "(set-simplifier bv1-blast)\n"
        "(declare-const x (_ BitVec 2))\n"
        "(declare-const y (_ BitVec 2))\n"
        "(assert (= y #b11))\n"
        "(push 1)\n"
        "(assert (= x y))\n"
        "(push 1)\n"
        "(assert (= ((_ extract 0 0) x) #b0))\n"
        "(check-sat)\n"
        "(pop 2)\n"
        "(assert (= x #b00))\n"
        "(check-sat)\n"
        "(get-value (x y))\n") == "unsat\nsat\n((x #b00)\n (y #b11))\n");
}

static void check_bv1_blast_undecomposed_terms() {
    // Extracts of terms that bv1-blast does not decompose used to take the whole
    // term as a single bit, give wrong answers or read outside the bits.
    ENSURE(run_bv1_blast_commands(
        "(set-logic QF_BV)\n"
        "(declare-const x (_ BitVec 2))\n"
        "(assert (= ((_ extract 1 1) (bvadd x x)) (_ bv0 1)))\n"
        "(check-sat-using bv1-blast)\n") == "unknown\n");
    struct {
        char const* term;
        char const* value;
        unsigned high;
    } cases[] = {
        {"(bvadd x y)", "#b11", 1},
        {"(bvsub x y)", "#b11", 1},
        {"(bvmul x y)", "#b10", 1},
        {"(bvor x y)", "#b11", 1},
        {"(bvand x y)", "#b00", 1},
        {"((_ zero_extend 1) x)", "#b001", 2},
        {"((_ sign_extend 1) y)", "#b110", 2},
    };
    for (auto const& c : cases) {
        for (auto tactic : {"(then bv1-blast smt)", "(then bv1-blast qfbv)"}) {
            for (unsigned high = 0; high <= c.high; ++high) {
                for (unsigned low = 0; low <= high; ++low) {
                    std::ostringstream script;
                    script << "(set-logic QF_BV)\n"
                           << "(declare-const x (_ BitVec 2))\n"
                           << "(declare-const y (_ BitVec 2))\n"
                           << "(assert (= x #b01))\n"
                           << "(assert (= y #b10))\n"
                           << "(push)\n"
                           << "(assert (= ((_ extract " << high << " " << low << ") " << c.term
                           << ") ((_ extract " << high << " " << low << ") " << c.value << ")))\n"
                           << "(check-sat-using " << tactic << ")\n"
                           << "(pop)\n"
                           << "(assert (distinct ((_ extract " << high << " " << low << ") " << c.term
                           << ") ((_ extract " << high << " " << low << ") " << c.value << ")))\n"
                           << "(check-sat-using " << tactic << ")\n";
                    ENSURE(run_bv1_blast_commands(script.str().c_str()) == "sat\nunsat\n");
                }
            }
        }
    }
    ENSURE(run_bv1_blast_commands(
        "(declare-const x (_ BitVec 2))\n"
        "(declare-const y (_ BitVec 2))\n"
        "(assert (= x #b01))\n"
        "(assert (= y #b00))\n"
        "(assert (= ((_ extract 0 0) (bvadd x x)) ((_ extract 0 0) (bvadd y y))))\n"
        "(check-sat-using (then bv1-blast smt))\n") == "sat\n");
    ENSURE(run_bv1_blast_commands(
        "(set-option :model_validate true)\n"
        "(declare-const z (_ BitVec 2))\n"
        "(declare-const w (_ BitVec 2))\n"
        "(assert (= z #b01))\n"
        "(assert (= ((_ extract 1 1) (bvadd z w)) #b0))\n"
        "(assert (= ((_ extract 0 0) (bvadd z w)) #b0))\n"
        "(check-sat-using (then bv1-blast smt))\n"
        "(get-value (w))\n") == "sat\n((w #b11))\n");
    // Bound bit-vector variables are split into extracts as well.
    ENSURE(run_bv1_blast_commands(
        "(declare-const x (_ BitVec 2))\n"
        "(assert (= x #b10))\n"
        "(assert (exists ((z (_ BitVec 2))) (= ((_ extract 1 1) z) ((_ extract 0 0) x))))\n"
        "(assert (forall ((z (_ BitVec 2))) (not (= ((_ extract 1 1) z) (bvnot ((_ extract 1 1) z))))))\n"
        "(check-sat-using (then bv1-blast smt))\n") == "sat\n");
}

// Regression for #12347: pure-literal elimination must not assign theory atoms
// when the SAT EUF extension is responsible for constraining them.
static void check_pb_euf_pure_literal() {
    ast_manager m;
    reg_decl_plugins(m);
    cmd_context cmd(false, &m);
    cmd.set_solver_factory(mk_smt_strategic_solver_factory());
    std::ostringstream out;
    cmd.set_regular_stream(out);
    std::istringstream is(R"(
(set-option :tactic.default_tactic smt)
(set-option :sat.euf true)
(set-option :sat.enable_pre_simplify true)
(declare-const y Int)
(declare-const a Bool)
(declare-const b Bool)
(assert ((_ at-least 2) a b (= y 2)))
(assert ((_ at-least 2) a b (= y 3)))
(check-sat)
)");
    ENSURE(parse_smt2_commands(cmd, is));
    ENSURE(out.str() == "sat\n");
}

// Regression for #12260: disequality propagation must explain the class equalities.
static void check_bv_ne2bit_antecedents() {
    ast_manager m;
    reg_decl_plugins(m);
    cmd_context cmd(false, &m);
    cmd.set_solver_factory(mk_smt_strategic_solver_factory());
    std::ostringstream out;
    cmd.set_regular_stream(out);
    std::istringstream is(R"(
(set-option :sat.euf true)
(set-option :tactic.default_tactic smt)
(declare-const g1 Bool)
(declare-const r2 Bool)
(declare-const a Bool)
(declare-const g2 Bool)
(declare-const d Bool)
(declare-const k0 Bool)
(declare-const r1 Bool)
(declare-const x (_ BitVec 2))
(declare-const y (_ BitVec 2))
(declare-const A (Array (_ BitVec 2) (_ BitVec 2)))
(assert (or (not a) (= (select A x) y)))
(assert (or (not (= ((_ extract 1 1) y) #b1)) (not d)))
(assert (or (not d) (not (= (select A x) #b00))))
(assert (or (not (= ((_ extract 0 0) y) #b1)) r1))
(assert (or (not (= ((_ extract 0 0) y) #b1)) r2))
(assert (or (not r1) (not r2) (not d)))
(assert (or d (not k0)))
(assert (or d k0))
(assert (or a g2 g1))
(check-sat)
)");
    ENSURE(parse_smt2_commands(cmd, is));
    ENSURE(out.str() == "sat\n");
}

void tst_smt_context_long() {
    check_ematching_parent_rlimit();
    check_intblast_signed_mod();
    check_nseq_nested_index_replace();
    check_nseq_binary_digit_reconciliation();
    check_unknown_array_domains();
    check_issue_12040_ncontains();
    check_issue_12066_negated_divisor();
}

// #12349: instantiation can rewrite subset into a quantified ITE condition.
static void check_lra_quantified_ite() {
    cmd_context cmd;
    cmd.set_solver_factory(mk_smt_strategic_solver_factory());
    std::ostringstream out;
    cmd.set_regular_stream(out);
    std::istringstream is(R"(
(assert (forall ((x0 (Set Int)) (x1 (Set Int)))
  (not (and
    (select (store x1 (- (ite (select x1 1) 1 2)
                         (ite (subset x1 x0) 3 4)) true) 0)
    (select x0 2)))))
(check-sat)
)");
    ENSURE(parse_smt2_commands(cmd, is));
    ENSURE(out.str() == "unsat\n");
}

// #12354: Spacer needs a proof of x != x + 1 to rule out a spurious model.
static void check_spacer_arith_distinct_proof() {
    cmd_context cmd;
    std::ostringstream out;
    cmd.set_regular_stream(out);
    cmd.set_solver_factory(mk_smt_strategic_solver_factory());
    std::istringstream is(R"(
(set-logic HORN)
(declare-fun P ((Array Int Int) Int Bool Int) Bool)

(assert (forall ((a (Array Int Int)) (x Int) (b Bool) (c Int))
  (=> (= c 0) (P a x b c))))

(assert (forall ((a (Array Int Int)) (x Int) (b Bool) (c Int))
  (=> (and (P a x b c)
           (= x (select a 0))
           (= b (distinct a (store a 0 (+ x 1)))))
      (P a x b (+ c 1)))))

(assert (forall ((a (Array Int Int)) (x Int) (b Bool) (c Int))
  (=> (and (P a x b c) (>= c 1) (or (not b) (= x 0)))
      false)))

(check-sat)
)");
    ENSURE(parse_smt2_commands(cmd, is));
    ENSURE(out.str() == "unsat\n");
}

static void check_eq2bv_under_integer_logic() {
    for (char const* logic : {"QF_LIA", "QF_AUFLIA"}) {
        ast_manager m;
        reg_decl_plugins(m);
        cmd_context cmd(false, &m);
        cmd.set_solver_factory(mk_smt_strategic_solver_factory());
        std::ostringstream out;
        cmd.set_regular_stream(out);
        std::istringstream input(std::string("(set-logic ") + logic + R"()
(set-option :model_validate true)
(declare-const x Int)
(assert (distinct x 0))
(check-sat-using (then eq2bv smt))
(get-value ((distinct x 0)))
)");
        ENSURE(parse_smt2_commands(cmd, input));
        ENSURE(out.str() == "sat\n(((distinct x 0) true))\n");
    }
}

static void check_regex_precheck_with_word_constraints() {
    scoped_set_gparam restore_eq2ineq("rewriter.eq2ineq", "true");
    ast_manager m;
    reg_decl_plugins(m);
    cmd_context cmd(false, &m);
    cmd.set_solver_factory(mk_smt_strategic_solver_factory());
    std::ostringstream out;
    cmd.set_regular_stream(out);
    std::istringstream input(R"(
(set-option :model_validate true)
(declare-fun v4 () Bool)
(declare-fun v7 () Bool)
(declare-fun v8 () Bool)
(declare-fun str0 () String)
(declare-fun str1 () String)
(declare-fun str3 () String)
(declare-fun str4 () String)
(declare-fun str5 () String)
(declare-fun str7 () String)
(assert (and v8 (str.in_re (str.++ str5 str4 str3 str7 str3) (re.+ (str.to_re "rl")))))
(assert (str.contains str0 str5))
(push)
(declare-fun v49 () Bool)
(assert (not (str.in_re str7 (str.to_re str3))))
(assert (and v7 (str.prefixof str1 str3) (= v4 v49)))
(check-sat)
)");
    ENSURE(parse_smt2_commands(cmd, input));
    ENSURE(out.str() == "sat\n");
}

static void check_bounded_string_preprocessing() {
    ast_manager m;
    reg_decl_plugins(m);
    cmd_context cmd(false, &m);
    cmd.set_solver_factory(mk_smt_strategic_solver_factory());
    std::ostringstream out;
    cmd.set_regular_stream(out);
    std::istringstream input(R"(
(set-logic ALL)
(set-option :model_validate true)
(declare-fun s () String)
(declare-fun generated_1 () String)
(assert (not (= (str.len (str.++
  (str.replace
    (str.substr (str.substr (str.replace s "9" s) (str.to_code s) (+ 12 0))
      (div (ite true 255 12) (* 255 1))
      (seq.last_indexof (ite false s "-") (str.replace "-" "0" s)))
    (ite (<= (str.to_int s) (seq.last_indexof "0" "-"))
      (ite (str.suffixof s generated_1) (str.++ "-" "9") (str.replace s s "9"))
      (str.replace (ite false "9" s) (ite true s "9") (ite false s "-")))
    (str.++ (str.substr (str.substr "0" 12 12) (abs 0) (- 3 1))
      (str.replace (str.replace "0" s s) (ite false s "-") (str.at "-" 0))))
  (str.replace
    (str.++ (str.replace (str.++ "0" "-") (str.replace "9" s "0") "-")
      (str.replace s (str.++ s s) (str.at "-" 1)))
    (str.from_int (str.len s))
    (str.replace (str.from_code 3)
      (str.at (str.substr "0" 255 0) (str.indexof "0" "-" 12))
      (str.at (str.at s 1) (* 12 0)))))) 1)))
(assert (<= (- (- (- (str.len s) 1) (+ 1 1)) (+ (+ 1 1) 1)) 3))
(assert (> (- (- (- (str.len s) 1) (+ 1 1)) (+ (+ 1 1) 1)) 0))
(assert (not (> (str.len s) 12)))
(assert (not (= (str.len s) 0)))
(assert (= (str.at (str.substr s 6 (- (str.len s) 6)) 0) "0"))
(assert (str.contains generated_1 "228208082"))
(check-sat)
)");
    ENSURE(parse_smt2_commands(cmd, input));
    ENSURE(out.str() == "sat\n");
}

void tst_smt_context()
{
    check_bv_ne2bit_antecedents();
    check_pb_euf_pure_literal();
    check_pb2bv_regressions();
    check_pb_resolve_rounding();
    check_pb_rounding_theory_explanations();
    check_bv_roundtrip_propagation();
    check_regex_precheck_with_word_constraints();
    check_bounded_string_preprocessing();
    check_eq2bv_under_integer_logic();
    check_lra_quantified_ite();
    check_spacer_arith_distinct_proof();
    check_nseq_bounded_replace_search();
    check_const_array_store_chain(false);
    check_const_array_store_chain(true);
    check_as_array_late_select();
    check_elim_predicates_named_assertions();
    check_nseq_incremental_length_model();
    check_nseq_fresh_value_model();
    check_nseq_ambient_literal_proof();
    check_nseq_ambient_bound_dependencies();
    check_optinf_itos_length();
    check_reason_unknown_lifetime();
    check_sequence_solver_aliases();
    check_arithmetic_normalization();
    check_nseq_symbolic_ncontains();
    check_nseq_ground_arithmetic_replay();
    check_nseq_fixed_itos();
    check_nseq_quantified_decompositions();
    check_nseq_quantified_reverse_append();
    check_nseq_quantified_word_scopes();
    check_inactive_nseq();
    check_euf_completion_canonical();
    check_euf_completion_user_scopes();
    check_polymorphic_instance_chain();
    check_polymorphic_sorts();
    check_quantifier_free_labels();
    VERIFY(check_sat_smt_result(
        "(declare-const x Int)\n"
        "(assert (<= x 4))\n"
        "(assert (distinct 0 (div x 5)))\n") == l_true);
    VERIFY(check_sat_smt_result(
        "(set-logic QF_NIA)\n"
        "(declare-const x Int)(declare-const y Int)\n"
        "(assert (< x 0))(assert (<= (- 4) y))(assert (<= y 4))\n"
        "(assert (=> (<= 0 (div y 7)) (< y 0)))\n"
        "(assert (=> (not (<= 0 (div y 7))) (< (* y x) 0)))\n") != l_true);

    check_late_equality_justification();
    check_proof_mode_guards();
    check_ctx_solver_simplify_unsat_core();
    check_solver2tactic_proof_mode();
    check_horn_proof_mode();
    check_horn_uninterpreted_as_array();
    check_proof_mode_compositions();
    check_proof_mode_sls();
    check_proof_mode_fallbacks();
    check_integer_power(false);
    check_integer_power(true);
    check_case_split_relevant_first();
    check_intblast_constant_multiple_index();
    check_qsat_proofs();
    check_qe_rec_proofs();
    check_legacy_arith_zero_product();
    check_arithmetic_propagation_cancellation();
    check_lp_cancellation_recovery();
    check_mul_overflow_rlimits();
    check_recfun_rlimits();
    check_solve_eqs_nested_equation_replay();
    check_recfun_unfold_limit();
    check_mbqi_division_by_zero();
    check_mbqi_lambda_arrays();
    check_special_relation_logic();
    check_nla_propagation_rlimits();
    check_nonlinear_to_int();
    check_nonlinear_to_int_nra_model();
    check_qe2_false_answer();
    check_real_power_bounds();
    check_get_consequences_at_a_limit();
    check_symbolic_regex_substring();
    check_array_map_of_ite();
    check_nseq_shared_ite_model();
    check_nseq_decimal_bound_regex();
    check_nseq_generic_contains_regex();
    check_sequence_last_index();
    check_array_index_dependencies();
    check_generated_quantifiers();
    check_stored_lambdas();
    check_patterned_lambda_store();
    check_uninterpreted_lambda_arguments();
    check_array_definitions_in_uninterpreted_arguments();
    check_sat_array_lambdas();
    check_singleton_array_defaults();
    check_singleton_array_range_cardinality();
    check_expand_store_eq();
    check_issue_12040_seq_validate();
    check_issue_12040_nth_patterns();
    check_issue_12040_non_ground_regex();
    check_issue_12040_rejected_leaf();

    smt_params params;

    ast_manager m;
    reg_decl_plugins(m);

    smt::context ctx(m, params);

    {
        cmd_context cmd(false, &m);
        std::istringstream is(
            "(declare-const a (Array Int Int))\n"
            "(declare-const b (Array Int Int))\n"
            "(declare-const i Int)\n"
            "(assert (distinct a b))\n"
            "(assert (= (select a i) 0))\n"
            "(assert (= (select b i) 1))\n");
        VERIFY(parse_smt2_commands(cmd, is));
        smt::context qctx(m, params);
        for (expr* assertion : cmd.assertions())
            qctx.assert_expr(assertion);
        VERIFY(l_true == qctx.check());
        statistics st;
        qctx.collect_statistics(st);
        char const* array_ext_axiom_stat = "array ext ax";
        unsigned num_array_ext_axioms = 0;
        VERIFY(get_uint_stat(st, array_ext_axiom_stat, num_array_ext_axioms));
        VERIFY(num_array_ext_axioms > 0);
    }

    app_ref a1(m.mk_const(symbol("a"), m.mk_bool_sort()), m);
    app_ref b1(m.mk_const(symbol("b"), m.mk_bool_sort()), m);
    app_ref c1(m.mk_const(symbol("c"), m.mk_bool_sort()), m);
    app_ref na1(m.mk_not(a1), m);
    ctx.assert_expr(na1);

    app_ref b_or_c(m.mk_or(c1.get(), b1.get()), m);
    ctx.assert_expr(b_or_c);

    {
        app_ref nc(m.mk_not(c1), m);
        ptr_vector<expr> assumptions;
        assumptions.push_back(nc.get());

        ctx.check(assumptions.size(), assumptions.data());
    }

    ctx.check();

    {
        arith_util a(m);
        expr_ref x(m.mk_var(2, a.mk_int()), m);
        expr_ref x4(m.mk_var(1, a.mk_int()), m);
        expr_ref y(m.mk_var(0, a.mk_int()), m);
        expr_ref zero(a.mk_int(0), m);
        expr_ref two(a.mk_int(2), m);
        expr_ref_vector conjs(m);
        conjs.push_back(a.mk_gt(x, y));
        conjs.push_back(a.mk_gt(zero, x4));
        conjs.push_back(a.mk_gt(zero, a.mk_uminus(y)));
        conjs.push_back(a.mk_lt(zero, a.mk_uminus(a.mk_mul(two, y))));
        expr_ref body(m.mk_and(conjs), m);

        sort* y_sort = a.mk_int();
        symbol y_name("y");
        body = m.mk_exists(1, &y_sort, &y_name, body);

        sort* sorts[2] = { a.mk_int(), a.mk_int() };
        symbol names[2] = { symbol("x"), symbol("x4") };
        expr_ref q(m.mk_forall(2, sorts, names, body), m);

        smt::context qctx(m, params);
        qctx.assert_expr(q);
        VERIFY(l_false == qctx.check());
    }

    {
        cmd_context cmd(false, &m);
        std::istringstream is(
            "(set-logic ALL)\n"
            "(declare-datatypes ((Node 0)) (((base) (wrapped (payload Float32)))))\n"
            "(define-fun measure ((node Node) (fallback Int)) Int\n"
            "  (ite ((_ is wrapped) node) 1 fallback))\n"
            "(assert\n"
            "  (forall ((other Node))\n"
            "    (= (measure base 0)\n"
            "       (measure other 0))))\n");
        VERIFY(parse_smt2_commands(cmd, is));
        smt::context qctx(m, params);
        for (expr* a : cmd.assertions())
            qctx.assert_expr(a);
        VERIFY(l_false == qctx.check());
    }

    {
        cmd_context cmd(false, &m);
        std::istringstream is(
            "(declare-sort Element)\n"
            "(declare-sort Index)\n"
            "(declare-fun e6 () Element)\n"
            "(declare-fun i6 () Index)\n"
            "(declare-fun i2 () Index)\n"
            "(declare-fun i4 () Index)\n"
            "(declare-fun e9 () Element)\n"
            "(declare-fun i8 () Index)\n"
            "(declare-fun i10 () Index)\n"
            "(declare-fun a1 () (Array Index Element))\n"
            "(assert (exists ((i3 Index)) (and (= i3 i8) (= i6 i10) "
            "(not (= (store (store (store a1 i4 e9) i2 e6) i10 e6) "
            "(store (store (store a1 i6 e9) i8 e6) i10 e9))))))\n");
        VERIFY(parse_smt2_commands(cmd, is));
        params_ref p;
        p.set_bool("rewriter.expand_nested_stores", true);
        tactic_ref t = mk_lira_tactic(m, p);
        goal_ref g = alloc(goal, m, false, true, false);
        for (expr* a : cmd.assertions())
            g->assert_expr(a);
        model_ref md;
        labels_vec labels;
        proof_ref pr(m);
        expr_dependency_ref core(m);
        std::string reason_unknown;
        VERIFY(l_true == check_sat(*t, g, md, labels, pr, core, reason_unknown));
    }

    {
        cmd_context cmd(false, &m);
        std::istringstream is(
            "(set-logic ALL)\n"
            "(declare-const y (_ BitVec 1))\n"
            "(assert\n"
            "  (exists ((V (_ BitVec 8)))\n"
            "    (= (_ bv1 8)\n"
            "       ((_ extract 7 0)\n"
            "         (bvlshr\n"
            "           (concat V (_ bv0 8))\n"
            "           ((_ zero_extend 15) y))))))\n");
        VERIFY(parse_smt2_commands(cmd, is));
        params_ref p;
        p.set_bool("smt", true);
        p.set_uint("bv.solver", 2);
        ref<solver> slv = mk_smt2_solver(m, p, symbol::null);
        for (expr* a : cmd.assertions())
            slv->assert_expr(a);
        VERIFY(l_false == slv->check_sat(0, nullptr));
    }

    {
        ast_manager m2;
        reg_decl_plugins(m2);
        cmd_context cmd(false, &m2);
        std::istringstream is(
            "(set-logic ALL)\n"
            "(assert\n"
            "  (exists ((V (_ BitVec 1)))\n"
            "    (= (_ bv0 1) (bvashr (_ bv1 1) V))))\n");
        VERIFY(parse_smt2_commands(cmd, is));
        params_ref p;
        p.set_bool("smt", true);
        p.set_uint("bv.solver", 2);
        ref<solver> slv = mk_smt2_solver(m2, p, symbol::null);
        for (expr* a : cmd.assertions())
            slv->assert_expr(a);
        VERIFY(l_false == slv->check_sat(0, nullptr));
    }

    {
        cmd_context cmd(false, &m);
        std::istringstream is(
            "(declare-const x (_ FloatingPoint 5 11))\n"
            "(declare-const y (_ FloatingPoint 5 11))\n"
            "(declare-const xb (_ BitVec 16))\n"
            "(declare-const yb (_ BitVec 16))\n"
            "(assert (= x ((_ to_fp 5 11) xb)))\n"
            "(assert (= y ((_ to_fp 5 11) yb)))\n"
            "(assert (= xb #b1000001111000111))\n"
            "(assert (= yb #b0011110111000000))\n"
            "(assert (not (= ((_ fp.to_ieee_bv 16) (fp.fma RNE x y x)) #x889b)))\n");
        VERIFY(parse_smt2_commands(cmd, is));
        goal_ref g = alloc(goal, m, false, true, false);
        for (expr* a : cmd.assertions())
            g->assert_expr(a);
        tactic_ref t = and_then(mk_fpa2bv_tactic(m), mk_simplify_tactic(m), mk_bit_blaster_tactic(m), mk_smt_tactic(m));
        model_ref md;
        labels_vec labels;
        proof_ref pr(m);
        expr_dependency_ref core(m);
        std::string reason_unknown;
        VERIFY(l_false == check_sat(*t, g, md, labels, pr, core, reason_unknown));
    }

    {
        cmd_context cmd(false, &m);
        std::istringstream is(
            "(declare-fun length ((Array Int Int)) Int)\n"
            "(declare-const lindx2 (Array Int Int))\n"
            "(declare-const indx1 (Array Int Int))\n"
            "(declare-const orig_findx1 (Array Int Int))\n"
            "(assert (and\n"
            "  (forall ((i Int) (j Int))\n"
            "    (let ((a!1 (and (<= 0 i)\n"
            "                    (<= i (- (length indx1) 1))\n"
            "                    (<= 0 j)\n"
            "                    (<= j (- (length orig_findx1) 1))\n"
            "                    (= i j))))\n"
            "      (=> a!1 (= (select indx1 i) (select orig_findx1 j)))))\n"
            "  (= (length lindx2) 11)\n"
            "  (forall ((i Int)) (=> (and (<= 3 i) (<= i 25)) (= (select indx1 i) (- 1))))))\n");
        VERIFY(parse_smt2_commands(cmd, is));
        cmd.set_solver_factory(mk_smt_strategic_solver_factory());
        cmd.check_sat(0, nullptr);
        // Preprocessing may introduce a lambda argument to length, which is unsupported.
        VERIFY(cmd.cs_state() == cmd_context::css_sat || cmd.cs_state() == cmd_context::css_unknown);
    }

    check_sat_smt_recfun(
        "(declare-sort I 0)\n"
        "(declare-fun isI (I) Bool)\n"
        "(declare-datatype L1 ((n1) (c1 (h1 I) (t1 L1))))\n"
        "(declare-datatype L2 ((n2) (c2 (h2 L1) (t2 L2))))\n"
        "(define-fun-rec isL1 ((x L1)) Bool (ite (is-c1 x) (and (isI (h1 x)) (isL1 (t1 x))) true))\n"
        "(declare-fun isL2 (L2) Bool)\n"
        "(define-fun-rec isL2_rec ((x L2)) Bool (ite (is-c2 x) (and (isL1 (h2 x)) (isL2_rec (t2 x))) true))\n"
        "(assert (forall ((x L2)) (! (= (isL2_rec x) (isL2 x)) :pattern ((isL2 x)))))\n");

    {
        cmd_context cmd(false, &m);
        std::istringstream is(
            "(define-fun-rec g ((x Int)) Int (ite (<= x 0) 0 (+ 1 (g (- x 1)))))\n"
            "(define-fun-rec h ((x Int)) Int (g x))\n"
            "(define-fun-rec f ((x Int)) Int (h x))\n"
            "(assert (= (f 3) 3))\n");
        VERIFY(parse_smt2_commands(cmd, is));
        model mdl(m);
        expr_ref value(m);
        VERIFY(mdl.eval_expr(cmd.assertions()[0], value));
        VERIFY(m.is_true(value));
    }

    // Regression: a non-Boolean (Int) recursive function whose recursive step contains a
    // real quantifier nested inside an `ite` used to be misreified as a Boolean fresh
    // constant (mk_bool_sort() instead of rhs->get_sort()), producing an ill-typed
    // definitional axiom and a spurious `unsat`. t(1) = -1 is satisfiable: pick s == 0.
    check_sat_smt_recfun(
        "(declare-fun s (Int) Int)\n"
        "(define-fun-rec t ((p Int)) Int\n"
        "  (ite (<= p 0) 0 (+ (t (- p 1)) (ite (exists ((y Int)) (= (s y) (- p 1))) (- 1) 0))))\n"
        "(assert (= (t 1) (- 1)))\n");

    // Regression: guards of recursive functions defined inside a push/pop scope
    // must not leak past pop. Stale guards caused a spurious `unsat` when f was
    // redefined, and a crash when the popped f was referenced as an assumption.
    {
        ast_manager m2;
        reg_decl_plugins(m2);
        cmd_context cmd(false, &m2);
        cmd.set_solver_factory(mk_smt_strategic_solver_factory());
        std::istringstream is(
            "(declare-const x Int)\n"
            "(assert (or (= x 1) (= x 2)))\n"
            "(push)\n"
            "(define-fun-rec f ((n Int)) Int (ite (<= n 0) 0 (+ 1 (f (- n 1)))))\n"
            "(assert (= (f x) 0))\n"
            "(check-sat)\n"
            "(pop)\n"
            "(define-fun-rec f ((n Int)) Int (ite (<= n 5) 42 (+ 1 (f (- n 1)))))\n"
            "(define-fun-rec g ((n Int)) Int (ite (<= n 0) 0 (+ 1 (g (- n 1)))))\n"
            "(assert (= (f x) 42))\n"
            "(assert (>= (g x) 1))\n"
            "(check-sat)\n");
        VERIFY(parse_smt2_commands(cmd, is));
        VERIFY(cmd.cs_state() == cmd_context::css_sat);
    }

    {
        ast_manager m2;
        reg_decl_plugins(m2);
        cmd_context cmd(false, &m2);
        cmd.set_solver_factory(mk_smt_strategic_solver_factory());
        std::istringstream is(
            "(declare-const x Int)\n"
            "(assert (or (= x 1) (= x 2)))\n"
            "(push)\n"
            "(define-fun-rec f ((n Int)) Int (ite (<= n 0) 0 (+ 1 (f (- n 1)))))\n"
            "(assert (= (f x) 0))\n"
            "(check-sat)\n"
            "(pop)\n"
            "(define-fun-rec g ((n Int)) Int (ite (<= n 0) 0 (+ 1 (g (- n 1)))))\n"
            "(assert (= (g x) 1))\n"
            "(check-sat)\n");
        VERIFY(parse_smt2_commands(cmd, is));
        VERIFY(cmd.cs_state() == cmd_context::css_sat);
    }

    check_recfun_redefined_after_simplifier_pop();
    check_sat_core_recfun_user_pop();
    check_smt_recfun_user_pop_enabled_guards();
    check_recfun_redefined_after_user_pop();

    check_sat_smt_model(
        "(declare-sort H 0)\n"
        "(declare-const h H)\n"
        "(assert (partial-order h h))\n");

    {
        cmd_context cmd(false, &m);
        cmd.set_solver_factory(mk_smt_strategic_solver_factory());
        cmd.params().set_rlimit(1000000);
        std::istringstream is(
            "(set-option :smt.distribute_forall true)\n"
            "(declare-fun a () (Array (_ BitVec 11) (_ BitVec 8)))\n"
            "(declare-fun b () (Array (_ BitVec 11) (_ BitVec 8)))\n"
            "(declare-fun c () (Array (_ BitVec 11) (_ BitVec 16)))\n"
            "(declare-fun d () (Array (_ BitVec 11) (_ BitVec 8)))\n"
            "(declare-fun e () (Array (_ BitVec 11) (_ BitVec 8)))\n"
            "(declare-fun f () (Array (_ BitVec 11) (_ BitVec 8)))\n"
            "(declare-fun g () (Array (_ BitVec 11) (_ BitVec 8)))\n"
            "(declare-fun h () (Array (_ BitVec 11) (_ BitVec 16)))\n"
            "(declare-fun k () (Array (_ BitVec 11) (_ BitVec 16)))\n"
            "(assert (forall ((i (_ BitVec 11)))\n"
            "  (and (= (select e i) (select b #b00000000000))\n"
            "       (= (select f i) (select a i))\n"
            "       (= (select g i) (select d i))\n"
            "       (= (select h i) (select c #b00000000000))\n"
            "       (= (select k i) (select h i)))))\n"
            "(assert (= (select d #b00000000000) #x00))\n");
        VERIFY(parse_smt2_commands(cmd, is));
        cmd.check_sat(0, nullptr);
        VERIFY(cmd.cs_state() == cmd_context::css_sat);
    }

    {
        arith_util a(m);
        sort* s = a.mk_int();
        symbol name("x");
        expr_ref x(m.mk_var(0, s), m);
        expr_ref first(m.mk_eq(x, a.mk_int(0)), m);
        expr_ref second(m.mk_eq(x, a.mk_int(1)), m);
        expr_ref lhs(m.mk_not(first), m);
        expr_ref rhs1(m.mk_not(second), m);
        expr_ref body(m.mk_not(m.mk_or(lhs, rhs1)), m);
        quantifier_ref q(m.mk_forall(1, &s, &name, body), m);
        distribute_forall distribute(m);
        expr_ref result(m);
        distribute(q, result);
        VERIFY(result != q && !is_quantifier(result));

        base_dependent_expr_state state(m);
        state.add(dependent_expr(m, q, nullptr, nullptr));
        distribute_forall_simplifier simplifier(m, params_ref(), state);
        simplifier.reduce();
        VERIFY(state[0].fml() != q);

        func_decl_ref f(m.mk_fresh_func_decl("f", 1, &s, s), m);
        app_ref term(m.mk_app(f.get(), x.get()), m);
        app_ref pattern(m.mk_pattern(term), m);
        expr* pat = pattern;
        quantifier_ref patterned(m.mk_forall(1, &s, &name, body, 0, symbol::null,
                                            symbol::null, 1, &pat), m);
        distribute(patterned, result);
        VERIFY(result == patterned);
        state.add(dependent_expr(m, patterned, nullptr, nullptr));
        simplifier.reduce();
        VERIFY(state[1].fml() == patterned);

        expr* no_pat = term;
        quantifier_ref no_pattern(m.mk_forall(1, &s, &name, body, 0, symbol::null,
                                             symbol::null, 0, nullptr, 1, &no_pat), m);
        distribute(no_pattern, result);
        VERIFY(result == no_pattern);
        state.add(dependent_expr(m, no_pattern, nullptr, nullptr));
        simplifier.reduce();
        VERIFY(state[2].fml() == no_pattern);
    }
    // Regression (issue #10981): two extensionally equal arrays over a Bit-Vector 1
    // (2-element) domain, built as stores over `const` arrays with different default
    // values, used to be reported unsat due to a reversed default/select pairing (and
    // a missing diagonal axiom) in the small-domain default-store axiom.
    check_sat_smt_model(
        "(assert (= (store ((as const (Array (_ BitVec 1) (_ BitVec 1))) #b0) #b0 #b1)\n"
        "           (store ((as const (Array (_ BitVec 1) (_ BitVec 1))) #b1) #b1 #b0)))\n");

    // Regression (issue #11069): an uninterpreted array domain may be a singleton.
    char const* const_array =
        "(declare-sort S 0)\n"
        "(declare-const s S)\n"
        "(assert (= (store ((as const (Array S (_ BitVec 8))) #x00) s #x01)\n"
        "           ((as const (Array S (_ BitVec 8))) #x01)))\n";
    check_array_domain(const_array, l_true);
    std::string two_elements = std::string(const_array) +
        "(declare-const t S)\n(assert (distinct s t))\n";
    check_array_domain(two_elements.c_str(), l_false);

    char const* quantified_arrays =
        "(declare-sort S 0)\n"
        "(declare-const s S)\n"
        "(declare-const a (Array S (_ BitVec 2)))\n"
        "(declare-const b (Array S (_ BitVec 2)))\n"
        "(assert (forall ((x S)) (= (select a x) #b00)))\n"
        "(assert (forall ((x S)) (= (select b x) #b01)))\n"
        "(assert (= (store a s #b01) (store b s #b01)))\n";
    check_array_domain(quantified_arrays, l_true);
    two_elements = std::string(quantified_arrays) +
        "(declare-const t S)\n(assert (distinct s t))\n";
    check_array_domain(two_elements.c_str(), l_false);

    check_array_domain(
        "(declare-datatype S ((s)))\n"
        "(assert (= (store ((as const (Array S (_ BitVec 8))) #x00) s #x01)\n"
        "           ((as const (Array S (_ BitVec 8))) #x01)))\n", l_true);
    check_array_domain(
        "(declare-const s Int)\n"
        "(assert (= (store ((as const (Array Int (_ BitVec 8))) #x00) s #x01)\n"
        "           ((as const (Array Int (_ BitVec 8))) #x01)))\n", l_false);
    check_array_domain(
        "(declare-sort S 0)\n"
        "(declare-const s S)\n"
        "(assert (= (store (store ((as const (Array S Bool (_ BitVec 8))) #x00)\n"
        "                         s false #x01) s true #x01)\n"
        "           ((as const (Array S Bool (_ BitVec 8))) #x01)))\n", l_true);
    check_array_domain(
        "(declare-sort S 0)\n"
        "(declare-const s S)\n"
        "(assert (= (store ((as const (Array S Int (_ BitVec 8))) #x00) s 0 #x01)\n"
        "           ((as const (Array S Int (_ BitVec 8))) #x01)))\n", l_false);
    check_array_domain(
        "(declare-sort S 0)\n"
        "(assert (forall ((s S))\n"
        "  (= (store ((as const (Array S (_ BitVec 8))) #x00) s #x01)\n"
        "     ((as const (Array S (_ BitVec 8))) #x01))))\n", l_true);

    // Regression (issue #11156): MBQI must not give up on array model values over uninterpreted sorts.
    check_array_domain(
        "(declare-datatypes ((x5 0)) (((x3) (x4))))\n"
        "(declare-sort x31)\n"
        "(declare-datatypes ((x36 0)) (((x35))))\n"
        "(declare-sort x6)\n"
        "(declare-datatypes ((x29 0)) (((x28 (x23 x5)))))\n"
        "(declare-sort x30)\n"
        "(declare-datatypes ((x45 0)) (((x44 (x38 x5) (x39 x6) (x40 x6) (x41 x6) (x42 x36) (x43 x31)))))\n"
        "(declare-fun x63 () x30)\n"
        "(declare-fun x70 () (Array x30 x45))\n"
        "(declare-fun x68 () (Array x30 x45))\n"
        "(declare-fun z3name!0 (x30) x29)\n"
        "(declare-fun l51 () Bool)\n"
        "(assert (= l51 (forall ((x73 x30)) (or (= x3 (x23 (z3name!0 x73))) (= x3 (x38 (select x70 x73)))))))\n"
        "(assert (not (= x70 (store x70 x63 (x44 x4 (x39 (select x70 x63)) (x40 (select x70 x63)) (x41 (select x70 x63)) (x42 (select x70 x63)) (x43 (select x70 x63)))))))\n"
        "(assert (not (= x70 x68)))\n"
        "(assert l51)\n", l_true);

    // Regression (issue #10996, bug A): the equality atom (= x (ite p x y)) is first
    // internalized in a gate context by the ite-term axioms, and must still be merged
    // with true/false when it occurs as an argument of an uninterpreted function.
    {
        cmd_context cmd(false, &m);
        std::istringstream is(
            "(declare-sort U 0)\n"
            "(declare-const x U)\n"
            "(declare-const y U)\n"
            "(declare-const p Bool)\n"
            "(declare-fun g (Bool) Bool)\n"
            "(assert (distinct (g (= x (ite p x y))) (g true)))\n");
        VERIFY(parse_smt2_commands(cmd, is));
        smt::context qctx(m, params);
        for (expr* a : cmd.assertions())
            qctx.assert_expr(a);
        expr_ref p(m.mk_const(symbol("p"), m.mk_bool_sort()), m);
        expr* assumption = p;
        VERIFY(l_false == qctx.check(1, &assumption));
    }

    // Regression (issue #10996, bug B): an n-ary distinct assigned while it is
    // internalized must propagate its value to the e-graph.
    {
        cmd_context cmd(false, &m);
        std::istringstream is(
            "(declare-sort U 0)\n"
            "(declare-const x U)\n"
            "(declare-const c U)\n"
            "(declare-fun h (U) U)\n"
            "(declare-fun g (Bool) Bool)\n"
            "(assert (= (h x) x))\n"
            "(assert (distinct (g (distinct (h (h x)) c x)) (g false)))\n");
        VERIFY(parse_smt2_commands(cmd, is));
        smt::context qctx(m, params);
        for (expr* a : cmd.assertions())
            qctx.assert_expr(a);
        VERIFY(l_false == qctx.check());
    }
    check_unary_concat_rewrite();
    check_bv1_blast_single_bits();
    check_bv1_blast_scopes();
    check_bv1_blast_undecomposed_terms();
}
