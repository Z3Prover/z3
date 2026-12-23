/*++
Copyright (c) 2026 Microsoft Corporation

--*/

#include "ast/ast_translation.h"
#include "ast/converters/expr_inverter.h"
#include "ast/rewriter/seq_rewriter.h"
#include "ast/reg_decl_plugins.h"
#include "ast/simplifiers/elim_unconstrained.h"
#include "cmd_context/cmd_context.h"
#include "parsers/smt2/smt2parser.h"
#include "smt/smt_solver.h"
#include "solver/simplifier_solver.h"
#include "solver/solver.h"
#include "tactic/core/elim_uncnstr_tactic.h"
#include "tactic/core/elim_uncnstr2_tactic.h"
#include "smt/tactic/smt_tactic_core.h"
#include "tactic/tactical.h"
#include "tactic/portfolio/default_tactic.h"
#include <sstream>

namespace {
    void check_regex_budget() {
        ast_manager m;
        reg_decl_plugins(m);
        seq_util seq(m);
        expr_ref x(m.mk_const(symbol("x"), seq.str.mk_string_sort()), m);
        expr_ref re(seq.re.mk_full_seq(seq.re.mk_re(x->get_sort())), m);
        for (char const* letter : {"a", "b", "c", "d", "e", "f", "g"}) {
            expr_ref word(seq.str.mk_string(zstring(letter)), m);
            expr_ref part(seq.re.mk_to_re(word), m);
            expr_ref any(seq.re.mk_full_seq(re->get_sort()), m);
            part = seq.re.mk_concat(any, part);
            part = seq.re.mk_concat(part, any);
            re = seq.re.mk_inter(re, part);
        }
        expr_inverter inverter(m);
        std::function<bool(expr*)> is_var = [&](expr* e) { return e == x; };
        inverter.set_is_var(is_var);
        app_ref membership(seq.re.mk_in_re(x, re), m);
        expr_ref result(m);
        ENSURE(!inverter(membership->get_decl(), membership->get_num_args(), membership->get_args(), result));

        re = seq.re.mk_complement(re);
        membership = seq.re.mk_in_re(x, re);
        ENSURE(!inverter(membership->get_decl(), membership->get_num_args(), membership->get_args(), result));

        expr_ref word(seq.str.mk_string(zstring("a")), m);
        re = seq.re.mk_to_re(word);
        membership = seq.re.mk_in_re(x, re);
        ENSURE(inverter(membership->get_decl(), membership->get_num_args(), membership->get_args(), result));

        seq_rewriter rw(m);
        for (unsigned length : {63u, 64u}) {
            zstring expected(std::string(length, 'a').c_str());
            word = seq.str.mk_string(expected);
            re = seq.re.mk_to_re(word);
            zstring previous_witness;
            ENSURE(rw.some_string_in_re(re, previous_witness) == l_true);
            ENSURE(previous_witness == expected);
            membership = seq.re.mk_in_re(x, re);
            ENSURE(inverter(membership->get_decl(), membership->get_num_args(), membership->get_args(), result) ==
                   (length < 64));
        }
    }

    void check_contains_model(char const* input, lbool expected = l_true) {
        ast_manager m;
        reg_decl_plugins(m);
        cmd_context ctx(false, &m);
        std::istringstream stream(input);
        ENSURE(parse_smt2_commands(ctx, stream));
        params_ref p;
        p.set_sym("string_solver", symbol("nseq"));
        simplifier_factory factory = [](ast_manager& m, params_ref const&, dependent_expr_state& state) {
            return alloc(elim_unconstrained, m, state);
        };
        solver_ref s(mk_simplifier_solver(mk_smt_solver(m, p, symbol()), &factory));
        for (expr* f : ctx.assertions())
            s->assert_expr(f);
        ENSURE(s->check_sat() == expected);
        if (expected == l_true) {
            model_ref md;
            s->get_model(md);
            ENSURE(md);
            md->set_model_completion(true);
            for (expr* f : ctx.assertions())
                ENSURE(md->is_true(f));
        }
    }

    void check_rewrite(char const* input, bool changed, bool freeze = false, bool translate = false) {
        ast_manager m;
        ast_manager other;
        reg_decl_plugins(m);
        reg_decl_plugins(other);
        cmd_context ctx(false, &m);
        std::istringstream stream(input);
        ENSURE(parse_smt2_commands(ctx, stream));
        goal_ref g = alloc(goal, m);
        expr_ref_vector original(m);
        original.append(ctx.assertions().size(), ctx.assertions().data());
        for (expr* f : original)
            g->assert_expr(f);
        tactic_ref t = mk_elim_uncnstr_seq_concat_tactic(m);
        if (freeze) {
            expr* concat = to_app(original.get(0))->get_arg(1);
            t->user_propagate_register_expr(to_app(concat)->get_arg(0));
        }
        if (translate) {
            ast_translation tr(m, other);
            g = g->translate(tr);
            t = t->translate(other);
        }
        expr_ref_vector before(g->m());
        g->get_formulas(before);
        goal_ref_buffer result;
        (*t)(g, result);
        ENSURE(result.size() == 1 && result[0]->size() == before.size());
        bool modified = false;
        for (unsigned i = 0; i < before.size(); ++i)
            modified |= before[i] != result[0]->form(i);
        ENSURE(modified == changed);
        if (changed)
            for (unsigned i = 1; i < before.size(); ++i)
                ENSURE(before[i] == result[0]->form(i));
    }

    void check_model(char const* input, bool proofs = false, bool elim2 = false) {
        ast_manager m(ast_config{proofs ? PGM_ENABLED : PGM_DISABLED});
        reg_decl_plugins(m);
        cmd_context ctx(false, &m);
        std::istringstream stream(input);
        ENSURE(parse_smt2_commands(ctx, stream));
        goal_ref g = alloc(goal, m, proofs, true, false);
        for (expr* f : ctx.assertions())
            g->assert_expr(f);
        tactic_ref t = elim2 ? and_then(mk_elim_uncnstr2_tactic(m), mk_smt_tactic_core(m)) : mk_default_tactic(m);
        model_ref md;
        labels_vec labels;
        proof_ref pr(m);
        expr_dependency_ref core(m);
        std::string reason;
        lbool result = check_sat(*t, g, md, labels, pr, core, reason);
        if (proofs) {
            ENSURE(result == l_false && pr);
        }
        else {
            ENSURE(result == l_true && md);
            md->set_model_completion(true);
            for (expr* f : ctx.assertions())
                ENSURE(md->is_true(f));
        }
    }
}

void tst_elim_uncnstr() {
    check_regex_budget();
    check_contains_model(R"(
        (declare-const x String)
        (assert (str.in_re x (str.to_re "a")))
    )");
    check_contains_model(R"(
        (declare-const x String)
        (assert (not (str.in_re x (str.to_re "a"))))
    )");
    check_contains_model(R"(
        (declare-const x String)
        (declare-const y String)
        (assert (not (str.contains x y)))
    )");
    check_contains_model(R"(
        (declare-const x String)
        (assert (not (str.contains x "a")))
    )");
    check_contains_model(R"(
        (declare-const x String)
        (assert (not (str.contains x "")))
    )", l_false);
    check_contains_model(R"(
        (declare-const x String)
        (assert (str.contains x ""))
    )");
    char const* definition = R"(
        (declare-const x String)
        (declare-const a String)
        (declare-const b String)
        (assert (= x (str.++ a b)))
    )";
    check_rewrite(definition, true);
    check_rewrite(definition, false, true);
    check_rewrite(definition, true, false, true);
    check_rewrite(R"(
        (declare-const p Int)
        (declare-const q Int)
        (assert (> (+ p q) 1))
    )", false, false, true);
    check_rewrite(R"(
        (declare-const x String)
        (declare-const a String)
        (declare-const b String)
        (declare-const p Int)
        (declare-const q Int)
        (assert (= x (str.++ a b)))
        (assert (> (+ p q) 1))
    )", true);
    check_rewrite(R"(
        (declare-const x String)
        (declare-const a String)
        (assert (= x (str.++ a a)))
    )", false);
    check_rewrite(R"(
        (declare-const x String)
        (declare-const a String)
        (declare-const b String)
        (assert (= x (str.++ a b)))
        (assert (> (str.len a) 0))
    )", false);
    check_rewrite(R"(
        (declare-const x String)
        (declare-const a String)
        (assert (= x (str.++ a "c")))
    )", false);
    check_rewrite(R"(
        (declare-const x String)
        (declare-const a String)
        (declare-const b String)
        (declare-fun p (String Int) Bool)
        (assert (= x (str.++ a b)))
        (assert (forall ((i Int)) (p (str.++ a b) i)))
    )", false);
    for (char const* sort : {"Int", "Bool"}) {
        std::string seq = std::string("(Seq ") + sort + ")";
        std::string input =
            "(declare-const x " + seq + ")(declare-const a " + seq + ")"
            "(declare-const b " + seq + ")(assert (= x (seq.++ a b)))";
        check_rewrite(input.c_str(), true);
    }
    check_model(R"(
        (declare-const x String)
        (declare-const a String)
        (declare-const b String)
        (declare-const p Int)
        (declare-const q Int)
        (assert (= x (str.++ a b)))
        (assert (str.in_re x (str.to_re "ab")))
        (assert (> (+ p q) 1))
    )");
    check_model(R"(
        (declare-const a String)
        (declare-const b String)
        (assert (= (str.++ a b) "a"))
        (assert (= (str.++ a b) "b"))
    )", true);
    // x * K for even K = J * 2^sh: x is defined as J^-1 * fresh, not J^-1 * (fresh << sh).
    check_model(R"(
        (declare-const a (_ BitVec 8))
        (declare-const b (_ BitVec 8))
        (assert (= (bvmul #x04 a) b))
        (assert (= b #x10))
    )", false, true);
    check_model(R"(
        (declare-const a (_ BitVec 8))
        (declare-const b (_ BitVec 8))
        (assert (= (bvmul #x0c a) b))
        (assert (= b #x24))
    )", false, true);
    // (bvule t a) is replaced by (or k (= t #x00)), which is as deep as its parent
    // (not (bvule t a)). reconstruct_terms visits the parent first, which already
    // reconstructs the or, and then reaches the or itself, no longer a root. Debug
    // builds failed SASSERT(n.is_root()) in reconstruct_term. From the command line:
    //   (assert (bvult a (bvand b (bvmul #x80 c)))) with
    //   tactic.default_tactic=smt sat.smt=true
    check_contains_model(R"(
        (declare-const a (_ BitVec 8))
        (declare-const b (_ BitVec 8))
        (declare-const c (_ BitVec 8))
        (assert (not (bvule (bvnot (bvor (bvnot b) (bvnot (bvmul #x80 c)))) a)))
    )");
}
