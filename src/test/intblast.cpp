/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    intblast.cpp

Abstract:

    Regression tests for the bit-vector to integer translation (smt.bv.solver=2)
    in the SMT core (theory_intblast) and the SAT core (intblast_solver).

    - bvlshr by a variable amount divided the unreduced dividend: for
      (bvlshr (bvsub #x7f u) u) the dividend is 127 + 255 * u, and
      (127 + 255 * u) div 2^u is not (127 - u) mod 256 div 2^u.
      The SMT core answered sat on an unsat input; the SAT core aborted.
    - To arithmetic, ubv2int(e) is a variable whose name is the term e, and the
      rewriter must treat it as one (rewriter.opaque_ubv2int). Otherwise it loses
      variables: (= (ubv_to_int b) 0) became (= b #x00), and simplifying the
      argument of f in ubv2int(f(int2bv(n))) replaced a variable with bounds by one
      without. The results were wrong sat and invalid models.
    - Arithmetic tells the other theories that x & y = z through ubv2int(x & y) and
      ubv2int(z). These did not exist for operations below functions and arrays
      with a result that is not a bit-vector: wrong sat, and aborts in the SAT core.
    - The SAT core did not tell arithmetic about bit-vectors that the e-graph found to be
      equal without an equality atom, for example by array axioms: wrong sat.
    - The SAT core built the model value of f(c) from ubv2int(f(c)), which need not
      exist, and of a bit-vector operation from arguments without a value yet.
    - if_eq folded only bit-vector numerals, never the integer ones it is
      called with, so a shift by a constant became a chain of ite.
    - The SMT core read arithmetic values for intblast from the LP solver
      even when nlsat had certified the model, so the bit-vector model did not
      match the integer one (theory_lra::get_value ignored use_nra_model).
    - Plain (check-sat) dropped smt.bv.solver=2 for bit-vector goals: the default
      tactic, the tactics for QF_BV, QF_ABV, QF_AUFBV and QF_UFBV, and the
      incremental solver for QF_BV sent them to the SAT solver.
    - Known answers for band and shifts, whose operands are no longer wrapped in
      mod 2^sz when they are already in range.

--*/
#include "api/z3.h"
#include "ast/arith_decl_plugin.h"
#include "ast/ast_pp.h"
#include "ast/bv_decl_plugin.h"
#include "ast/reg_decl_plugins.h"
#include "ast/rewriter/bv2int_translator.h"
#include "ast/rewriter/expr_safe_replace.h"
#include "ast/rewriter/th_rewriter.h"
#include "params/theory_bv_params.h"
#include "util/debug.h"
#include <iostream>
#include <string>

namespace {

    void ignore_error(Z3_context, Z3_error_code) {}

    // The output of the script, followed by the error message if there is one
    // (for example an invalid model under model_validate), instead of exiting.
    std::string eval(Z3_context ctx, char const* script) {
        Z3_set_error_handler(ctx, ignore_error);
        std::string r = Z3_eval_smtlib2_string(ctx, script);
        if (Z3_get_error_code(ctx) != Z3_OK)
            r += std::string("error: ") + Z3_get_error_msg(ctx, Z3_get_error_code(ctx)) + "\n";
        return r;
    }

    // Runs an SMT-LIB script with intblast, in the SMT core or the SAT core,
    // and with model validation on.
    std::string run(char const* script, bool sat_core, char const* seed = nullptr) {
        Z3_global_param_reset_all();
        if (seed) {
            Z3_global_param_set("smt.random_seed", seed);
            Z3_global_param_set("smt.elim_unconstrained", "false");
        }
        Z3_global_param_set("tactic.default_tactic", "smt");
        Z3_global_param_set("smt.bv.solver", "2");
        Z3_global_param_set("sat.smt", sat_core ? "true" : "false");
        Z3_global_param_set("model_validate", "true");
        Z3_config cfg = Z3_mk_config();
        Z3_context ctx = Z3_mk_context(cfg);
        Z3_del_config(cfg);
        std::string r = eval(ctx, script);
        Z3_del_context(ctx);
        Z3_global_param_reset_all();
        return r;
    }

    // All cases run in the SMT core before any runs in the SAT core: the
    // SAT core checks its own models and exits the process on an invalid one
    // (euf::solver::validate_model), so a SAT-core failure ends the test
    // without the report that an SMT-core failure prints.
    bool g_sat_core = false;

    void check(char const* script, char const* expected) {
        std::string r = run(script, g_sat_core);
        if (r != expected)
            std::cerr << (g_sat_core ? "sat core" : "SMT core") << ": expected\n" << expected
                      << "got\n" << r << "on\n" << script << "\n";
        ENSURE(r == expected);
    }

    // Answers of the bit-blaster, for the same scripts.
    void check_bitblast(char const* script, char const* expected) {
        Z3_global_param_reset_all();
        Z3_config cfg = Z3_mk_config();
        Z3_context ctx = Z3_mk_context(cfg);
        Z3_del_config(cfg);
        std::string r = eval(ctx, script);
        Z3_del_context(ctx);
        if (r != expected)
            std::cerr << "bit-blaster: expected\n" << expected << "got\n" << r << "on\n" << script << "\n";
        ENSURE(r == expected);
    }

    void check_both(char const* script, char const* expected) {
        if (!g_sat_core)
            check_bitblast(script, expected);
        check(script, expected);
    }

    void test_lshr_dividend() {
        // (bvsub #x7f u) is 127 + 255 * u in the translation. For u = 4 the old
        // translation computed 1147 div 16 = 71 = #x47 instead of 123 div 16 = 7.
        check_both(R"(
            (declare-const u (_ BitVec 8))
            (assert (= (bvlshr (bvsub #x7f u) u) #x47))
            (check-sat)
        )", "unsat\n");
        check_both(R"(
            (declare-const u (_ BitVec 8))
            (assert (= (bvlshr (bvsub #x7f u) u) #x07))
            (check-sat)
            (eval (= (bvlshr (bvsub #x7f u) u) #x07))
        )", "sat\ntrue\n");
        check_both(R"(
            (declare-const u (_ BitVec 8))
            (assert (bvslt (bvmul #x06 u) (bvlshr (bvsub #x7f u) u)))
            (check-sat)
            (eval (bvslt (bvmul #x06 u) (bvlshr (bvsub #x7f u) u)))
        )", "sat\ntrue\n");
    }

    void test_binding_stays_int() {
        // The rewriter folds (= (ubv_to_int b) 0) to (= b #x00) by default,
        // and keeps it if ubv_to_int is opaque. Terms below ubv_to_int stay as they are.
        if (!g_sat_core)
            check_bitblast(R"(
            (declare-const b (_ BitVec 8))
            (simplify (= (ubv_to_int b) 0))
            (simplify (= (ubv_to_int b) 0) :opaque_ubv2int true)
            (simplify (+ 1 (ubv_to_int (bvadd b #x00)) 1))
            (simplify (+ 1 (ubv_to_int (bvadd b #x00)) 1) :opaque_ubv2int true)
        )", "(= b #x00)\n(= (ubv_to_int b) 0)\n(+ 2 (ubv_to_int b))\n(+ 2 (ubv_to_int (bvadd b #x00)))\n");
        // Unsat only if the atom (= b #x00) is tied to the integer value of b.
        check_both(R"(
            (declare-const b (_ BitVec 8))
            (assert (not (= b #x00)))
            (assert (bvult b #x01))
            (check-sat)
        )", "unsat\n");
        check_both(R"(
            (declare-const b (_ BitVec 8))
            (declare-const c (_ BitVec 8))
            (assert (or (= b #x07) (= c #x07)))
            (assert (bvugt b #x07))
            (assert (bvugt c #x07))
            (check-sat)
        )", "unsat\n");
    }

    void test_mul_by_even_constant_model() {
        // elim-unconstrained replaces 2 * a by a fresh value shifted left by one
        // and must define a from the fresh value, not from the shifted one.
        check_both(R"(
            (declare-const a (_ BitVec 8))
            (declare-const b (_ BitVec 8))
            (assert (bvsge (bvmul #x02 a) b))
            (check-sat)
            (eval (bvsge (bvmul #x02 a) b))
        )", "sat\ntrue\n");
    }

    void test_band_and_shifts() {
        check_both(R"(
            (declare-const a (_ BitVec 8))
            (declare-const b (_ BitVec 8))
            (assert (= (bvand a b) #xff))
            (assert (not (= a #xff)))
            (check-sat)
        )", "unsat\n");
        check_both(R"(
            (declare-const a (_ BitVec 8))
            (declare-const b (_ BitVec 8))
            (assert (= (bvashr a b) #xff))
            (assert (bvsge a #x00))
            (check-sat)
        )", "unsat\n");
        check_both(R"(
            (declare-const a (_ BitVec 8))
            (declare-const b (_ BitVec 8))
            (assert (= (bvlshr a b) #x80))
            (assert (not (= b #x00)))
            (check-sat)
        )", "unsat\n");
        check_both(R"(
            (declare-const a (_ BitVec 8))
            (declare-const b (_ BitVec 8))
            (assert (= (bvand (bvshl a b) #x0f) #x0a))
            (assert (= (bvand (bvlshr a b) #x03) #x02))
            (check-sat)
            (eval (and (= (bvand (bvshl a b) #x0f) #x0a) (= (bvand (bvlshr a b) #x03) #x02)))
        )", "sat\ntrue\n");
    }

    void test_nra_model_values() {
        // urem by a variable becomes x = q * c + r. When nlsat certifies the
        // nonlinear part, intblast must read the value of (ubv_to_int c) from the
        // NRA model, as arith's own model does, not the LP value. The failing
        // search depends on the seed.
        char const* script = R"(
            (declare-const a (_ BitVec 8))
            (declare-const c (_ BitVec 8))
            (assert (bvsle (bvurem (bvmul #x10 c) c) a))
            (check-sat)
            (eval (bvsle (bvurem (bvmul #x10 c) c) a))
        )";
        for (char const* seed : { "0", "1", "2", "3", "4", "5", "6", "7" }) {
            std::string r = run(script, g_sat_core, seed);
            if (r != "sat\ntrue\n")
                std::cerr << (g_sat_core ? "sat core" : "SMT core") << " seed " << seed << ": got\n" << r;
            ENSURE(r == "sat\ntrue\n");
        }
    }

    struct no_trail : public bv2int_translator_trail {
        void push(push_back_vector<expr_ref_vector> const&) override {}
        void push(push_back_vector<ptr_vector<app>> const&) override {}
        void push_idx(set_vector_idx_trail<expr_ref_vector> const&) override {}
    };

    bool has_ite(expr* e) {
        if (!is_app(e))
            return false;
        app* a = to_app(e);
        if (a->get_family_id() == basic_family_id && a->get_decl_kind() == OP_ITE)
            return true;
        for (expr* arg : *a)
            if (has_ite(arg))
                return true;
        return false;
    }

    void test_if_eq_folds_int_numerals() {
        // A shift by the constant 3 selects the case for 3 alone.
        ast_manager m;
        reg_decl_plugins(m);
        bv_util bv(m);
        no_trail trail;
        bv2int_translator t(m, trail);
        expr_ref x(m.mk_const(symbol("x"), bv.mk_sort(8)), m);
        expr_ref three(bv.mk_numeral(3, 8), m);
        // A dividend that is not in range gets a fresh mod term from umod: the
        // expansion must hold a reference to it across the cases it drops.
        expr_ref y(m.mk_const(symbol("y"), bv.mk_sort(8)), m);
        expr_ref sum(bv.mk_bv_add(x, y), m);
        for (expr* e : { bv.mk_bv_lshr(x, three), bv.mk_bv_ashr(x, three), bv.mk_bv_shl(x, three),
                         bv.mk_bv_lshr(sum, three), bv.mk_bv_ashr(sum, three) }) {
            expr_ref keep(e, m);
            t.ensure_translated(e);
            expr* r = t.translated(e);
            if (has_ite(r) && !bv.is_bv_ashr(e))
                std::cerr << mk_pp(e, m) << " -> " << mk_pp(r, m) << "\n";
            // ashr keeps one ite on the sign of x.
            ENSURE(bv.is_bv_ashr(e) || !has_ite(r));
        }
    }

    void test_int2bv_normalization() {
        ast_manager m;
        reg_decl_plugins(m);
        bv_util bv(m);
        arith_util a(m);
        no_trail trail;
        bv2int_translator t(m, trail);
        expr_ref_vector terms(m);
        expr_ref x(m.mk_const(symbol("x"), a.mk_int()), m);
        expr_ref b(m.mk_const(symbol("b"), bv.mk_sort(8)), m);
        expr_ref one(a.mk_int(1), m), zero(a.mk_int(0), m), n(a.mk_int(256), m);
        expr_ref rem(a.mk_mod(one, x), m);
        expr_ref div(a.mk_idiv(one, bv.mk_ubv2int(b)), m);
        expr_ref choice(m.mk_ite(m.mk_const(symbol("p"), m.mk_bool_sort()), rem, one), m);
        expr_ref mod_small(a.mk_mod(x, a.mk_int(7)), m);
        expr_ref mod_full(a.mk_mod(x, n), m);
        expr_ref mod_zero(a.mk_mod(x, zero), m);
        expr_ref mod_large(a.mk_mod(x, a.mk_int(257)), m);
        expr_ref mod_negative(a.mk_mod(x, a.mk_int(-7)), m);
        for (expr* e : { rem.get(), div.get(), choice.get(), mod_zero.get(), mod_large.get(), mod_negative.get() }) {
            expr_ref term(bv.mk_int2bv(8, e), m);
            terms.push_back(term);
            t.ensure_translated(term);
            ENSURE(t.translated(term) == a.mk_mod(t.translated(e), n));
        }
        for (expr* e : { mod_small.get(), mod_full.get() }) {
            expr_ref term(bv.mk_int2bv(8, e), m);
            terms.push_back(term);
            t.ensure_translated(term);
            ENSURE(t.translated(term) == t.translated(e));
        }
        expr_ref negative(a.mk_int(-6), m);
        expr_ref term(bv.mk_int2bv(8, negative), m);
        terms.push_back(term);
        t.ensure_translated(term);
        ENSURE(t.translated(term) == a.mk_int(250));
        expr_ref bounded(bv.mk_ubv2int(b), m);
        term = bv.mk_int2bv(8, bounded);
        t.ensure_translated(term);
        ENSURE(t.translated(term) == t.translated(bounded));
    }

    void test_int2bv_zero_divisor() {
        check_both(R"(
            (declare-const y Int)
            (assert (= y 0))
            (assert (= (mod 1 y) (- 6)))
            (assert (= ((_ int_to_bv 8) (mod 1 y)) #xfa))
            (check-sat)
        )", "sat\n");
        check_both(R"(
            (declare-const y Int)
            (assert (= y 0))
            (assert (= (bv2nat ((_ int2bv 4) (mod 15 y))) 2))
            (assert (bvult ((_ int2bv 4) (mod 15 y)) #x8))
            (assert (> (mod 15 y) 7))
            (check-sat)
        )", "sat\n");
        check_both(R"(
            (declare-const y Int)
            (assert (= y 0))
            (assert (= (div 1 y) 258))
            (assert (= ((_ int_to_bv 8) (div 1 y)) #x02))
            (check-sat)
        )", "sat\n");
        check_both(R"(
            (declare-const y Int)
            (assert (= y 0))
            (assert (= (mod 1 y) (- 6)))
            (assert (= ((_ int_to_bv 8) (mod 1 y)) #x06))
            (check-sat)
        )", "unsat\n");
        check_both(R"(
            (declare-const y Int)
            (assert (= y (- 3)))
            (assert (= ((_ int_to_bv 8) (mod 1 y)) #x01))
            (assert (= ((_ int_to_bv 8) (div 1 y)) #x00))
            (check-sat)
        )", "sat\n");
    }

    // Translates every operator over operands of every shape and compares the
    // value of the translation with the value of the bit-vector term. The
    // terms are not simplified first, so numerals that are out of range, such
    // as 272 for (bvshl #x88 #x01), reach the translator. In a debug or
    // sanitizer build this also finds fresh terms that are not held.
    void test_all_operators() {
        ast_manager m;
        reg_decl_plugins(m);
        bv_util bv(m);
        arith_util a(m);
        th_rewriter rw(m);
        no_trail trail;
        family_id fid = bv.get_family_id();
        unsigned const sz = 8;
        auto num = [&](unsigned n) { return expr_ref(bv.mk_numeral(n, sz), m); };
        expr_ref x(m.mk_const("x", bv.mk_sort(sz)), m), y(m.mk_const("y", bv.mk_sort(sz)), m);

        expr_ref_vector args(m);
        args.push_back(x);
        args.push_back(y);
        for (unsigned n : { 0, 1, 3, 16, 0x88 })
            args.push_back(num(n));
        // 272, 288, 320 and 384: 16, 32, 64 and 128 after reduction.
        for (unsigned n : { 0x88, 0x90, 0xa0, 0xc0 })
            args.push_back(bv.mk_bv_shl(num(n), num(1)));
        args.push_back(bv.mk_bv_add(x, y));
        args.push_back(bv.mk_bv_sub(num(1), num(5)));
        args.push_back(m.mk_ite(bv.mk_ule(x, y), bv.mk_bv_shl(num(0x88), num(1)), bv.mk_bv_sub(x, y)));

        expr_ref_vector terms(m);
        for (expr* s : args) {
            for (decl_kind k : { OP_BNOT, OP_BNEG })
                terms.push_back(m.mk_app(fid, k, s));
            terms.push_back(bv.mk_zero_extend(3, s));
            terms.push_back(bv.mk_sign_extend(3, s));
            terms.push_back(bv.mk_extract(5, 2, s));
            for (decl_kind k : { OP_ROTATE_LEFT, OP_ROTATE_RIGHT }) {
                parameter p(3);
                terms.push_back(m.mk_app(fid, k, 1, &p, 1, &s));
            }
            for (expr* t : args) {
                for (decl_kind k : { OP_BADD, OP_BSUB, OP_BMUL, OP_BUDIV, OP_BUREM, OP_BSDIV, OP_BSREM, OP_BSMOD,
                                     OP_BSHL, OP_BLSHR, OP_BASHR, OP_BAND, OP_BOR, OP_BXOR, OP_BNAND,
                                     OP_BXNOR, OP_CONCAT, OP_BCOMP, OP_EXT_ROTATE_LEFT, OP_EXT_ROTATE_RIGHT,
                                     OP_ULEQ, OP_UGEQ, OP_ULT, OP_UGT, OP_SLEQ, OP_SGEQ, OP_SLT, OP_SGT })
                    terms.push_back(m.mk_app(fid, k, s, t));
                terms.push_back(m.mk_eq(s, t));
            }
        }

        std::pair<unsigned, unsigned> const values[] = { {0, 0}, {200, 5}, {7, 130}, {255, 16} };
        for (expr* e : terms) {
            bv2int_translator t(m, trail);
            t.ensure_translated(e);
            expr_ref r(t.translated(e), m);
            for (auto [vx, vy] : values) {
                expr_safe_replace subst(m);
                subst.insert(x, num(vx));
                subst.insert(y, num(vy));
                expr_ref expected(e, m), actual(r, m);
                subst(expected);
                subst(actual);
                rw(expected);
                rw(actual);
                rational v1, v2;
                unsigned width = 0;
                bool ok = m.is_bool(e) ? expected == actual && (m.is_true(actual) || m.is_false(actual))
                    : bv.is_numeral(expected, v1, width) && a.is_numeral(actual, v2) &&
                      v1 == mod(v2, rational::power_of_two(width));
                if (!ok)
                    std::cerr << mk_pp(e, m) << " for x = " << vx << ", y = " << vy << ": expected " << expected
                              << ", got " << actual << "\nfrom " << r << "\n";
                ENSURE(ok);
            }
        }
    }

    // Functions and arrays: the arguments of a translated application are int2bv terms.
    void test_functions_and_arrays() {
        char const* decls = "(declare-const a (_ BitVec 3))(declare-const b (_ BitVec 3))(declare-const c (_ BitVec 3))"
            "(declare-fun f ((_ BitVec 3)) (_ BitVec 3))(declare-const m (Array (_ BitVec 3) (_ BitVec 3)))";
        struct { char const* fmls; char const* expected; } const goals[] = {
            // SMT core: sat
            { "(assert (bvule (bvshl (bvshl a b) (f #b100)) (bvudiv c c)))"
              "(assert (bvslt (bvshl (bvlshr c a) (f b)) (f b)))"
              "(assert (bvult (f (f b)) (bvlshr #b000 b)))"
              "(assert (bvsle (bvor (bvlshr a a) (bvxor b c)) (bvadd #b010 c)))", "unsat" },
            // SMT core: invalid model
            { "(assert (bvule (f c) a))(push)", "sat" },
            // SMT core: invalid model, from a numeral argument
            { "(assert (bvule (bvadd (bvshl #b000 a) (f b)) (bvmul a #b100)))"
              "(assert (bvslt (f (bvxor a a)) (f a)))"
              "(assert (bvsle (bvudiv (f #b000) (f b)) (bvadd #b111 #b010)))", "sat" },
            // SAT core: no ubv2int term for a class
            { "(assert (bvule (f (bvurem c c)) (f c)))"
              "(assert (distinct (bvmul (bvudiv a b) (f a)) (bvadd a b)))", "sat" },
            // SAT core: an argument without a value
            { "(assert (= (bvadd (bvashr b b) (select m #b000)) (bvand b #b101)))"
              "(assert (= (bvadd (bvsub b #b010) (select m #b101)) (select m a)))", "sat" },
            // SMT core: invalid model, two integer variables for the same select term
            { "(assert (bvsle (select m (bvand #b110 b)) (bvand c a)))"
              "(assert (bvslt (bvmul (bvurem b a) (select m #b110)) (bvmul a #b100)))", "sat" },
            // SMT core: sat, the rewriter renamed the integer variable of f(t) to one without bounds
            { "(define-fun t () (_ BitVec 3) (concat #b0 (bvmul #b10 ((_ extract 1 0) a))))"
              "(assert (bvult (bvadd (f t) #b001) (f t)))(assert (distinct (f t) #b111))", "unsat" },
            { "(declare-const w (_ BitVec 2))(define-fun t () (_ BitVec 3) ((_ zero_extend 1) (bvadd w w)))"
              "(assert (bvult (bvadd (f t) #b001) (f t)))(assert (distinct (f t) #b111))", "unsat" },
            // Shared terms without an integer variable. SMT core: sat, SAT core: abort.
            { "(declare-fun g ((_ BitVec 3)) Int)"
              "(assert (< (g (bvand a b)) (g (bvsub (bvadd a b) (bvor a b)))))", "unsat" },
            { "(declare-fun g ((_ BitVec 3)) Bool)(assert (bvule c (bvand a b)))(assert (bvule (bvand a b) c))"
              "(assert (g c))(assert (not (g (bvand a b))))", "unsat" },
            { "(declare-sort S 0)(declare-fun g ((_ BitVec 3)) S)"
              "(assert (distinct (g (bvand a b)) (g (bvsub (bvadd a b) (bvor a b)))))", "unsat" },
            { "(declare-const n (Array (_ BitVec 3) Int))"
              "(assert (< (select n (bvand a b)) (select n (bvsub (bvadd a b) (bvor a b)))))", "unsat" },
            // SAT core: abort, a was not registered with intblast
            { "(declare-fun p ((_ BitVec 3)) Bool)(assert (p a))", "sat" },
            // SMT core: invalid model, ubv2int(bvurem c a) has its value from an equal integer term
            { "(declare-fun g ((_ BitVec 3)) Int)(assert (distinct a #b000))"
              "(assert (< (g #b000) (g (bvurem c a))))", "sat" },
            // SAT core: sat, arithmetic was not told about equalities found by the e-graph
            { "(push)(assert (= (store m c (bvadd a #b001)) (store m c a)))", "unsat" },
            // SAT core: sat, unless new_eq_eh raises a conflict when mk_eq returns false for a + 1 = a
            { "(push)(declare-fun fa (Int) (Array Int (_ BitVec 3)))(declare-const k Int)"
              "(declare-const m1 (Array Int (_ BitVec 3)))(declare-const m2 (Array Int (_ BitVec 3)))"
              "(assert (= (fa 0) (store m1 k (bvadd a #b001))))(assert (= (fa 0) (store m2 k a)))", "unsat" },
            // the same in the other order: the e-graph reports the pair differently
            { "(push)(declare-fun fa (Int) (Array Int (_ BitVec 3)))(declare-const k Int)"
              "(declare-const m1 (Array Int (_ BitVec 3)))(declare-const m2 (Array Int (_ BitVec 3)))"
              "(assert (= (fa 0) (store m1 k a)))(assert (= (fa 0) (store m2 k (bvadd a #b001))))", "unsat" },
            // SMT core: sat, the axioms that define bvshl were not relevant
            { "(push)(assert (not (bvsle b (bvshl a c))))(assert (bvslt b #b000))(assert (bvslt c #b000))", "unsat" },
            // and the same without a conflict
            { "(declare-fun g ((_ BitVec 3)) Int)(assert (< (g (bvand a b)) (g (bvor a b))))", "sat" } };
        for (auto const& [fmls, expected] : goals) {
            std::string script = std::string(decls) + fmls + "(check-sat)";
            for (bool sat_core : { false, true }) {
                std::string r = run(script.c_str(), sat_core);
                if (r != std::string(expected) + "\n")
                    std::cerr << (sat_core ? "SAT core" : "SMT core") << ": " << fmls << "\nexpected " << expected << ", got " << r << "\n";
                ENSURE(r == std::string(expected) + "\n");
            }
        }
    }

    // The axioms that define bvor and shifts were not relevant, and final check repeated them.
    void test_bv_axioms_are_relevant() {
        std::string r = run(
            "(declare-const a (_ BitVec 3))"
            "(declare-const b (_ BitVec 3))"
            "(declare-const c (_ BitVec 3))"
            "(declare-fun f ((_ BitVec 3)) (_ BitVec 3))"
            "(declare-fun g ((_ BitVec 3)) Int)"
            "(declare-fun h (Int) (_ BitVec 3))"
            "(declare-fun p ((_ BitVec 3)) Bool)"
            "(declare-const m (Array (_ BitVec 3) (_ BitVec 3)))"
            "(declare-const mi (Array Int (_ BitVec 3)))"
            "(declare-const i Int)"
            "(declare-const j Int)"
            "(declare-const q Bool)"
            "(assert (= (select m a) ((_ rotate_left 1) c)))"
            "(assert (forall ((x (_ BitVec 3))) (= (h i) (bvor c x))))"
            "(check-sat)", false);
        ENSURE(r == "sat\n");
    }

    // The class of a term can contain an argument of the term, so that computing model values
    // from the arguments of classes does not terminate. Guards get_value_plugin.
    void test_cyclic_classes() {
        std::string r = run(
            "(declare-const a (_ BitVec 8))"
            "(declare-const b (_ BitVec 8))"
            "(declare-const c (_ BitVec 8))"
            "(declare-const u0 (_ BitVec 8))"
            "(declare-const u1 (_ BitVec 8))"
            "(declare-const u2 (_ BitVec 8))"
            "(declare-const p Bool)"
            "(declare-const q Bool)"
            "(assert (= (bvurem (concat ((_ extract 6 0) u2) #b1) (bvudiv u0 b)) c))"
            "(assert (or p (bvsge (bvsmod (bvand b u1) #x01) (bvmul #x03 #x58))))"
            "(assert (= (bvshl (concat ((_ extract 6 0) a) #b0) (concat ((_ extract 6 0) #x80) #b0)) (bvashr (bvmul #x02 u0) (bvsub u1 u2))))"
            "(check-sat)", true);
        ENSURE(r == "sat\n");
    }

    // Checks a satisfiable bit-vector goal and returns whether the arithmetic solver
    // got bounds, which is the case for intblast and not for bit-blasting.
    bool uses_intblast(char const* logic, char const* decls, bool incremental, bool sat_core, char const* bv_solver) {
        Z3_global_param_reset_all();
        Z3_global_param_set("sat.smt", sat_core ? "true" : "false");
        Z3_global_param_set("smt.bv.solver", bv_solver);
        Z3_config cfg = Z3_mk_config();
        Z3_context ctx = Z3_mk_context(cfg);
        Z3_del_config(cfg);
        Z3_solver s = logic ? Z3_mk_solver_for_logic(ctx, Z3_mk_string_symbol(ctx, logic)) : Z3_mk_solver(ctx);
        Z3_solver_inc_ref(ctx, s);
        Z3_solver_from_string(ctx, s, decls);
        ENSURE(Z3_get_error_code(ctx) == Z3_OK);
        if (incremental)
            Z3_solver_push(ctx, s);
        ENSURE(Z3_solver_check(ctx, s) == Z3_L_TRUE);
        Z3_stats st = Z3_solver_get_statistics(ctx, s);
        Z3_stats_inc_ref(ctx, st);
        bool found = false;
        for (unsigned i = 0; i < Z3_stats_size(ctx, st); ++i)
            found |= std::string(Z3_stats_get_key(ctx, st, i)) == "arith-lower";
        Z3_stats_dec_ref(ctx, st);
        Z3_solver_dec_ref(ctx, s);
        Z3_del_context(ctx);
        Z3_global_param_reset_all();
        return found;
    }

    void test_dispatch() {
        char const* bv =
            "(declare-const a (_ BitVec 8))(declare-const b (_ BitVec 8))"
            "(assert (bvugt (bvmul a b) #x45))(assert (bvult (bvadd a b) #x20))(assert (bvult a b))";
        // the function and the array can be eliminated by ackermannization
        std::string uf = std::string(bv) + "(declare-fun f ((_ BitVec 8)) (_ BitVec 8))(assert (bvult (f a) (f b)))";
        std::string arr = std::string(bv) + "(declare-const m (Array (_ BitVec 8) (_ BitVec 8)))"
            "(assert (bvult (select m a) (select m b)))";
        struct { char const* logic; char const* decls; } const goals[] = {
            { nullptr, bv }, { "QF_BV", bv }, { "QF_UFBV", uf.c_str() }, { "QF_ABV", arr.c_str() },
            { "QF_AUFBV", arr.c_str() }, { nullptr, arr.c_str() } };
        bool all_ok = true;
        for (auto const& [logic, decls] : goals)
            for (bool incremental : { false, true })
                for (bool sat_core : { false, true })
                    for (char const* bv_solver : { "0", "2" }) {
                        bool intblast = bv_solver[0] == '2';
                        if (uses_intblast(logic, decls, incremental, sat_core, bv_solver) == intblast)
                            continue;
                        all_ok = false;
                        std::cerr << "dispatch: logic " << (logic ? logic : "none") << " incremental " << incremental
                                  << " sat_core " << sat_core << " bv.solver " << bv_solver << "\n";
                    }
        ENSURE(all_ok);
    }

    // intblast keeps an unsigned bound whole, unless the user asks for bv_le2extract.
    void test_intblast_rewriter_defaults() {
        ast_manager m;
        reg_decl_plugins(m);
        bv_util bv(m);
        expr_ref x(m.mk_const("x", bv.mk_sort(8)), m);
        expr_ref le(bv.mk_ule(x, bv.mk_numeral(4, 8)), m);
        auto is_kept = [&](params_ref const& p) {
            th_rewriter rw(m, p);
            expr_ref r(le);
            rw(r);
            return r == le;
        };
        params_ref p;
        ENSURE(!is_kept(p));
        theory_bv_params::set_intblast_defaults(p);
        ENSURE(is_kept(p));
        params_ref user;
        user.set_bool("bv_le2extract", true);
        theory_bv_params::set_intblast_defaults(user);
        ENSURE(!is_kept(user));
    }
}

void tst_intblast() {
    test_functions_and_arrays();
    test_bv_axioms_are_relevant();
    test_cyclic_classes();
    test_intblast_rewriter_defaults();
    test_dispatch();
    test_if_eq_folds_int_numerals();
    test_int2bv_normalization();
    test_all_operators();
    for (bool sat_core : { false, true }) {
        g_sat_core = sat_core;
        test_lshr_dividend();
        test_int2bv_zero_divisor();
        test_binding_stays_int();
        test_mul_by_even_constant_model();
        test_band_and_shifts();
        test_nra_model_values();
    }
}
