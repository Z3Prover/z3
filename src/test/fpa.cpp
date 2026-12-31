
/*++
Copyright (c) 2026 Microsoft Corporation

--*/

#include "api/z3.h"
#include "ast/fpa_decl_plugin.h"
#include "ast/reg_decl_plugins.h"
#include "util/debug.h"
#include <iostream>
#include <string>
#include <vector>

static void test_rem_subnormal_divisor() {
    Z3_config cfg = Z3_mk_config();
    Z3_context ctx = Z3_mk_context(cfg);
    Z3_del_config(cfg);

    char const* spec =
        "(declare-const x (_ FloatingPoint 5 11))\n"
        "(declare-const y (_ FloatingPoint 5 11))\n"
        "(assert (= x ((_ to_fp 5 11) #b1110100000101010)))\n"
        "(assert (= y ((_ to_fp 5 11) #b1000000000010101)))\n"
        "(assert (not (= ((_ fp.to_ieee_bv 16) (fp.rem x y)) #x000a)))\n"
        "(check-sat-using (then fpa2bv simplify bit-blast smt))\n";

    std::string response = Z3_eval_smtlib2_string(ctx, spec);
    if (response.find("unsat") == std::string::npos)
        std::cout << response << "\n";
    ENSURE(response.find("unsat") != std::string::npos);

    Z3_del_context(ctx);
}

static void test_is_inf_large_significand() {
    Z3_config cfg = Z3_mk_config();
    Z3_context ctx = Z3_mk_context(cfg);
    Z3_del_config(cfg);

    char const* constant_spec =
        "(set-logic ALL)\n"
        "(assert (not (fp.isInfinite ((_ to_fp 2 65535) RNE (to_real 4)))))\n"
        "(check-sat)\n";

    std::string response = Z3_eval_smtlib2_string(ctx, constant_spec);
    if (response.find("unsat") == std::string::npos)
        std::cout << response << "\n";
    ENSURE(response.find("unsat") != std::string::npos);

    char const* symbolic_spec =
        "(declare-const x Int)\n"
        "(assert (= x 4))\n"
        "(assert (not (fp.isInfinite ((_ to_fp 2 65535) RNE (to_real x)))))\n"
        "(check-sat)\n";

    response = Z3_eval_smtlib2_string(ctx, symbolic_spec);
    if (response.find("unsat") == std::string::npos)
        std::cout << response << "\n";
    ENSURE(response.find("unsat") != std::string::npos);

    Z3_del_context(ctx);
}

static void ignore_error(Z3_context, Z3_error_code) {}

static void test_significand_out_of_range() {
    Z3_config cfg = Z3_mk_config();
    Z3_context ctx = Z3_mk_context(cfg);
    Z3_del_config(cfg);
    Z3_set_error_handler(ctx, ignore_error);

    // mpf cannot represent formats with more than MPF_MAX_SBITS significand
    // bits; such formats have to be rejected instead of silently truncated.
    char const* spec =
        "(declare-const x (_ FloatingPoint 2 65536))\n"
        "(check-sat)\n";

    std::string response = Z3_eval_smtlib2_string(ctx, spec);
    ENSURE(response.find("maximum number of significand bits") != std::string::npos);

    Z3_del_context(ctx);
}

static void test_inexact_symbolic_to_fp_real() {
    Z3_config cfg = Z3_mk_config();
    Z3_context ctx = Z3_mk_context(cfg);
    Z3_del_config(cfg);

    // Converting a symbolic real to a float is inexact in general; requiring an
    // exact round-trip used to produce a spurious unsat.
    char const* inexact_spec =
        "(set-logic ALL)\n"
        "(declare-const x Real)\n"
        "(declare-const rounded (_ FloatingPoint 5 11))\n"
        "(assert (not (fp.isNaN rounded)))\n"
        "(assert (not (fp.isInfinite rounded)))\n"
        "(assert (fp.eq rounded ((_ to_fp 5 11) RNE x)))\n"
        "(assert (distinct (fp.to_real rounded) x))\n"
        "(check-sat)\n";

    std::string response = Z3_eval_smtlib2_string(ctx, inexact_spec);
    if (response.find("sat") == std::string::npos || response.find("unsat") != std::string::npos)
        std::cout << response << "\n";
    ENSURE(response.find("unsat") == std::string::npos);
    ENSURE(response.find("sat") != std::string::npos);

    // The rounding of a symbolic real still has to agree with the rounding of the
    // corresponding numeral, for every rounding mode.
    char const* rounding_spec =
        "(reset)\n"
        "(declare-const y Real)\n"
        "(assert (= y (/ 23.0 128.0)))\n"
        "(assert (or (not (= ((_ to_fp 3 4) RNE y) ((_ to_fp 3 4) RNE (/ 23.0 128.0))))\n"
        "            (not (= ((_ to_fp 3 4) RNA y) ((_ to_fp 3 4) RNA (/ 23.0 128.0))))\n"
        "            (not (= ((_ to_fp 3 4) RTP y) ((_ to_fp 3 4) RTP (/ 23.0 128.0))))\n"
        "            (not (= ((_ to_fp 3 4) RTN y) ((_ to_fp 3 4) RTN (/ 23.0 128.0))))\n"
        "            (not (= ((_ to_fp 3 4) RTZ y) ((_ to_fp 3 4) RTZ (/ 23.0 128.0))))))\n"
        "(check-sat)\n";

    response = Z3_eval_smtlib2_string(ctx, rounding_spec);
    if (response.find("unsat") == std::string::npos)
        std::cout << response << "\n";
    ENSURE(response.find("unsat") != std::string::npos);
    Z3_del_context(ctx);
}

static void test_to_fp_real_zero_sign() {
    Z3_config cfg = Z3_mk_config();
    Z3_context ctx = Z3_mk_context(cfg);
    Z3_del_config(cfg);

    // Converting the mathematical real 0 must always yield +0, never -0,
    // regardless of rounding mode: a real number carries no sign bit for
    // the rounding mode to act on. This used to produce an invalid model
    // (issue #7431) because the old encoding allowed either +0 or -0 when
    // the input was exactly 0.
    char const* zero_spec =
        "(set-logic ALL)\n"
        "(declare-const v Real)\n"
        "(assert (= v 0.0))\n"
        "(assert (= ((_ to_fp 2 6) RTZ v) (fp (_ bv1 1) (_ bv0 2) (_ bv0 5))))\n"
        "(check-sat)\n";

    std::string response = Z3_eval_smtlib2_string(ctx, zero_spec);
    if (response.find("unsat") == std::string::npos)
        std::cout << response << "\n";
    ENSURE(response.find("unsat") != std::string::npos);

    // The original #7431 reproducer uses a *symbolic* free real `v`; whether
    // that query is `sat` in general additionally depends on the (separate,
    // still-open) symbolic-rounding completeness bug tracked by issues
    // #10881/#10931. This test only re-checks the invalid-model regression
    // above. As a sanity check that negative-zero results are still
    // reachable at all post-fix, a concrete small negative numeral (which
    // goes through the unrelated, already-correct numeral-rounding code
    // path) must still round to -0 under RTZ.
    char const* numeral_spec =
        "(reset)\n"
        "(set-logic ALL)\n"
        "(assert (= ((_ to_fp 2 6) RTZ (- 0.0001)) (fp (_ bv1 1) (_ bv0 2) (_ bv0 5))))\n"
        "(check-sat)\n";

    response = Z3_eval_smtlib2_string(ctx, numeral_spec);
    if (response.find("unsat") != std::string::npos || response.find("sat") == std::string::npos)
        std::cout << response << "\n";
    ENSURE(response.find("unsat") == std::string::npos);
    ENSURE(response.find("sat") != std::string::npos);

    // Rounding toward zero saturates at the largest finite value.
    char const* overflow_spec =
        "(reset)\n"
        "(declare-const z Real)\n"
        "(assert (= z 1000.0))\n"
        "(assert (not (= ((_ to_fp 3 4) RTZ z) ((_ to_fp 3 4) RTZ 15.0))))\n"
        "(check-sat)\n";

    response = Z3_eval_smtlib2_string(ctx, overflow_spec);
    if (response.find("unsat") == std::string::npos)
        std::cout << response << "\n";
    ENSURE(response.find("unsat") != std::string::npos);

    Z3_del_context(ctx);
}

static void test_to_fp_real_int_symbolic_rtn() {
    Z3_config cfg = Z3_mk_config();
    Z3_context ctx = Z3_mk_context(cfg);
    Z3_del_config(cfg);

    char const* equivalence_spec =
        "(set-logic ALL)\n"
        "(declare-const m RoundingMode)\n"
        "(assert (not (= ((_ to_fp 5 11) m (- 0.1))\n"
        "                ((_ to_fp 5 11) m (- 0.1) 0))))\n"
        "(check-sat)\n";

    std::string response = Z3_eval_smtlib2_string(ctx, equivalence_spec);
    if (response.find("unsat") == std::string::npos)
        std::cout << response << "\n";
    ENSURE(response.find("unsat") != std::string::npos);

    char const* rtn_spec =
        "(reset)\n"
        "(set-logic ALL)\n"
        "(declare-const m RoundingMode)\n"
        "(assert (distinct m RNE RNA RTP RTZ))\n"
        "(assert (= ((_ to_fp 5 11) m (- 0.1) 0)\n"
        "           (fp #b1 #b01011 #b1001100111)))\n"
        "(check-sat)\n";

    response = Z3_eval_smtlib2_string(ctx, rtn_spec);
    if (response.find("sat") == std::string::npos || response.find("unsat") != std::string::npos)
        std::cout << response << "\n";
    ENSURE(response.find("unsat") == std::string::npos);
    ENSURE(response.find("sat") != std::string::npos);

    Z3_del_context(ctx);
}

static void test_mbqi_nan_arrays() {
    Z3_config cfg = Z3_mk_config();
    Z3_context ctx = Z3_mk_context(cfg);
    Z3_del_config(cfg);

    // Equal array elements can have different user-supplied NaN payloads.
    // Index-only payload functions avoid unsupported lambda arguments after fpa2bv.
    char const* spec = R"(
(set-option :smt.mbqi.max_iterations 10)
(set-option :rlimit 1000000)
(declare-const len Int)
(declare-const a (Array Int (_ FloatingPoint 5 11)))
(declare-const b (Array Int (_ FloatingPoint 5 11)))
(declare-fun nanbits-a (Int) (_ BitVec 16))
(declare-fun nanbits-b (Int) (_ BitVec 16))
(assert (<= 0 len))
(assert (<= len 9223372036854775807))
(assert (forall ((i Int))
  (! (=> (and (<= 0 i) (< i len)) (= (select a i) (select b i)))
     :pattern ((select a i) (select b i)))))
(assert (not (forall ((i Int))
  (! (let ((pa (nanbits-a i)) (pb (nanbits-b i)))
       (let ((sa (ite (= ((_ extract 9 0) pa) #b0000000000)
                      #b0000000001 ((_ extract 9 0) pa)))
             (sb (ite (= ((_ extract 9 0) pb) #b0000000000)
                      #b0000000001 ((_ extract 9 0) pb))))
         (let ((va (ite (fp.isNaN (select a i))
                        (concat ((_ extract 15 15) pa) #b11111 sa)
                        (fp.to_ieee_bv (select a i))))
               (vb (ite (fp.isNaN (select b i))
                        (concat ((_ extract 15 15) pb) #b11111 sb)
                        (fp.to_ieee_bv (select b i)))))
           (=> (and (<= 0 i) (< i len)) (= (ubv_to_int va) (ubv_to_int vb))))))
     :pattern ((select a i) (select b i))))))
(check-sat)
)";
    std::string response = Z3_eval_smtlib2_string(ctx, spec);
    if (response != "sat\n")
        std::cout << response << "\n";
    ENSURE(response == "sat\n");
    Z3_del_context(ctx);
}

static void test_wrapped_rounding_mode_uf() {
    Z3_config cfg = Z3_mk_config();
    Z3_context ctx = Z3_mk_context(cfg);
    Z3_del_config(cfg);

    char const* spec = R"(
(declare-fun mode (Int) RoundingMode)
(assert (= (mode 0) RTP))
(assert (not (= (fp.add (mode 0) ((_ to_fp 5 11) #x3c00) ((_ to_fp 5 11) #x1000))
                ((_ to_fp 5 11) #x3c01))))
(check-sat)
)";
    std::string response = Z3_eval_smtlib2_string(ctx, spec);
    if (response != "unsat\n")
        std::cout << response << "\n";
    ENSURE(response == "unsat\n");
    Z3_del_context(ctx);
}

static void test_nan_datatype_congruence() {
    Z3_config cfg = Z3_mk_config();
    Z3_context ctx = Z3_mk_context(cfg);
    Z3_del_config(cfg);

    char const* spec = R"(
(set-option :rlimit 1000000)
(declare-datatype Expr ((Flt (get-float (_ FloatingPoint 8 24)))))
(declare-const x Expr)
(assert (distinct x (Flt (_ NaN 8 24))))
(assert (fp.isNaN (get-float x)))
(check-sat)
)";
    std::string response = Z3_eval_smtlib2_string(ctx, spec);
    if (response != "unsat\n")
        std::cout << response << "\n";
    ENSURE(response == "unsat\n");
    Z3_del_context(ctx);
}

static void test_to_fp_real_without_rounding_mode() {
    Z3_config cfg = Z3_mk_config();
    Z3_context ctx = Z3_mk_context(cfg);
    Z3_del_config(cfg);
    Z3_set_error_handler(ctx, ignore_error);

    // (_ to_fp eb sb) applied to a single Real is not a supported form; it is
    // rejected with the list of supported forms (it used to read domain[1]).
    char const* no_rm_spec =
        "(declare-const r Real)\n"
        "(assert (fp.isZero ((_ to_fp 8 24) r)))\n"
        "(check-sat)\n";
    std::string response = Z3_eval_smtlib2_string(ctx, no_rm_spec);
    ENSURE(response.find("Unexpected argument combination") != std::string::npos);
    ENSURE(response.find("sort mismatch") == std::string::npos);

    char const* rm_spec =
        "(reset)\n"
        "(declare-const r Real)\n"
        "(assert (fp.isZero ((_ to_fp 8 24) RNE r)))\n"
        "(check-sat)\n";
    response = Z3_eval_smtlib2_string(ctx, rm_spec);
    ENSURE(response == "sat\n");
    Z3_del_context(ctx);
}

static void test_incremental_symbolic_to_fp_real() {
    Z3_config cfg = Z3_mk_config();
    Z3_context ctx = Z3_mk_context(cfg);
    Z3_del_config(cfg);
    char const* input =
        "(set-option :timeout 30000)\n"
        "(set-logic QF_FPLRA)\n"
        "(declare-const rm RoundingMode)\n"
        "(declare-const q Real)\n"
        "(declare-const r Float32)\n"
        "(assert (= r ((_ to_fp 8 24) rm q)))\n"
        "(push)\n(assert (= rm RNE))\n(assert (= q 1.0))\n"
        "(assert (fp.gt r ((_ to_fp 8 24) RNE 2.0)))\n"
        "(check-sat)\n(pop)\n"
        "(check-sat-assuming ((= rm RNE) (= q 1.0)"
        " (not (fp.eq r ((_ to_fp 8 24) RNE 1.0)))))\n"
        "(push)\n(assert (= rm RTZ))\n(assert (= q (/ 1.0 3.0)))\n"
        "(assert (= r ((_ to_fp 8 24) RTZ (/ 1.0 3.0))))\n"
        "(check-sat)\n";
    std::string response = Z3_eval_smtlib2_string(ctx, input);
    if (response != "unsat\nunsat\nsat\n")
        std::cout << input << "\n" << response;
    ENSURE(response == "unsat\nunsat\nsat\n");
    for (char const* mode : {"RNE", "RNA", "RTP", "RTN", "RTZ"}) {
        std::string spec =
            "(reset)\n(set-option :timeout 30000)\n(set-logic QF_FPLRA)\n"
            "(declare-const rm RoundingMode)\n(declare-const q Real)\n"
            "(declare-const r (_ FloatingPoint 3 4))\n"
            "(assert (= r ((_ to_fp 3 4) rm q)))\n";
        std::string expected;
        for (char const* value : {"0.0", "(/ 1.0 64.0)", "(- (/ 1.0 128.0))",
                                 "(/ 15.0 64.0)", "(/ 31.0 32.0)", "(/ 17.0 16.0)",
                                 "(/ 31.0 2.0)", "(- 1000.0)"}) {
            std::string rounded = std::string("((_ to_fp 3 4) ") + mode + " " + value + ")";
            spec += std::string("(push)\n(assert (= rm ") + mode + "))\n(assert (= q " + value + "))\n"
                "(push)\n(assert (distinct r " + rounded + "))\n(check-sat)\n(pop)\n"
                "(assert (= r " + rounded + "))\n(check-sat)\n(pop)\n";
            expected += "unsat\nsat\n";
        }
        response = Z3_eval_smtlib2_string(ctx, spec.c_str());
        if (response != expected)
            std::cout << spec << "\n" << response;
        ENSURE(response == expected);
    }
}

static void check_fp_commands(char const* input, char const* expected) {
    Z3_config cfg = Z3_mk_config();
    Z3_context ctx = Z3_mk_context(cfg);
    Z3_del_config(cfg);
    std::string response = Z3_eval_smtlib2_string(ctx, input);
    if (response != expected)
        std::cout << input << "\n" << response;
    ENSURE(response == expected);
    Z3_del_context(ctx);
}

static void test_incremental_rounding_mode_ite() {
    for (char const* sort : {"Float16", "Float32", "Float64"}) {
        for (char const* mode : {"RNE", "RNA", "RTP", "RTN", "RTZ"}) {
            std::string eq = std::string("(= r ") + mode + ")";
            std::string input =
                std::string("(set-logic QF_FP)\n(declare-const r RoundingMode)\n") +
                "(declare-const x " + sort + ")\n(declare-const y " + sort + ")\n" +
                "(assert (fp.isZero x))\n(assert (not (fp.isZero (ite " + eq + " x y))))\n" +
                "(push)\n(assert " + eq + ")\n(check-sat)\n(pop)\n"
                "(check-sat)\n(check-sat-assuming (" + eq + "))\n"
                "(check-sat-assuming ((not " + eq + ")))\n";
            check_fp_commands(input.c_str(), "unsat\nsat\nunsat\nsat\n");
        }
    }
}

static void test_to_sbv_uf_argument() {
    check_fp_commands(
        "(set-logic ALL)\n"
        "(declare-const r RoundingMode)\n"
        "(declare-const x Float16)\n"
        "(declare-fun f ((_ BitVec 8)) Float16)\n"
        "(assert (fp.isZero (f ((_ fp.to_sbv 8) r x))))\n"
        "(check-sat)\n", "sat\n");
}

static void test_to_fp_real_after_pop() {
    // A pop resets the cache of the conversions, so an atom that is asserted later gets its own copy of the
    // converted term. The copy has to be the rounded value of x also when the atom is false.
    std::string decls =
        "(declare-const x Real)\n"
        "(declare-const y (_ FloatingPoint 3 4))\n"
        "(assert (> x 3.0))\n"
        "(assert (fp.leq ((_ to_fp 3 4) RNE x) y))\n";
    std::string less_than_2 = "(not (fp.geq ((_ to_fp 3 4) RNE x) ((_ to_fp 3 4) RNE 2.0)))";
    std::string less_than_4 = "(not (fp.geq ((_ to_fp 3 4) RNE x) ((_ to_fp 3 4) RNE 4.0)))";
    check_fp_commands((decls + "(push)\n(pop)\n(assert " + less_than_2 + ")\n(check-sat)\n").c_str(), "unsat\n");
    check_fp_commands((decls + "(push)\n(pop)\n(assert " + less_than_4 + ")\n(check-sat)\n").c_str(), "sat\n");
    // a check backtracks, too
    check_fp_commands((decls + "(push)\n(check-sat)\n(pop)\n"
        "(push)\n(assert " + less_than_2 + ")\n(check-sat)\n(pop)\n"
        "(push)\n(assert " + less_than_4 + ")\n(check-sat)\n(pop)\n").c_str(), "sat\nunsat\nsat\n");
    check_fp_commands((decls + "(declare-const p Bool)\n(assert (= p " + less_than_2 + "))\n"
        "(check-sat-assuming ((not p)))\n(check-sat-assuming (p))\n").c_str(), "sat\nunsat\n");
}

static void test_to_fp_real_one_copy() {
    // The conversion of a term is used again after a backtrack. Each new copy would have to be the rounded value, too,
    // and the checks would not end within the limit, which is more than ten times what they need.
    std::string f = "((_ to_fp 5 11) RNE x)";
    std::string input =
        "(set-option :rlimit 1000000)\n"
        "(declare-const x Real)\n(declare-const y (_ FloatingPoint 5 11))\n"
        "(assert (and (<= 0.0 x) (<= x 100.0)))\n(assert (fp.lt " + f + " y))\n(check-sat)\n";
    std::string expected = "sat\n";
    for (char const* c : {"1.5", "2.5", "3.5", "4.5", "5.5"}) {
        input += "(assert (not (fp.leq " + f + " ((_ to_fp 5 11) RNE " + c + "))))\n(check-sat)\n";
        expected += "sat\n";
    }
    input += "(assert (not (fp.geq " + f + " ((_ to_fp 5 11) RNE 5.5))))\n(check-sat)\n";
    check_fp_commands(input.c_str(), (expected + "unsat\n").c_str());
    // the search of one check assigns the atoms again and again
    check_fp_commands(
        "(set-option :rlimit 3000000)\n"
        "(declare-const x Real)\n(declare-const y Real)\n(declare-const z Real)\n"
        "(declare-const a (_ FloatingPoint 4 5))\n"
        "(declare-const b (_ FloatingPoint 4 5))\n"
        "(declare-const c (_ FloatingPoint 4 5))\n"
        "(define-fun fx () (_ FloatingPoint 4 5) ((_ to_fp 4 5) RNE x))\n"
        "(define-fun fy () (_ FloatingPoint 4 5) ((_ to_fp 4 5) RNE y))\n"
        "(define-fun fz () (_ FloatingPoint 4 5) ((_ to_fp 4 5) RNE z))\n"
        "(assert (and (<= 0.0 x 10.0) (<= 0.0 y 10.0) (<= 0.0 z 10.0)))\n"
        "(assert (or (not (fp.leq fx a)) (not (fp.leq fy b)) (not (fp.leq fz c))))\n"
        "(assert (or (not (fp.geq fx b)) (not (fp.geq fy c)) (not (fp.geq fz a))))\n"
        "(assert (or (not (fp.lt fx fy)) (not (fp.lt fy fz)) (not (fp.lt fz fx))))\n"
        "(assert (or (fp.lt fx fy) (fp.lt fy fz)))\n"
        "(assert (not (fp.isNaN a)))\n(assert (not (fp.isNaN b)))\n(assert (not (fp.isNaN c)))\n"
        "(push)\n(check-sat)\n", "sat\n");
}

static void test_qffp_enumeration_probe() {
    struct test_case {
        char const* input;
        bool expected;
    };
    test_case tests[] = {
        {"(assert (= mode A))\n", true},
        {"(assert (= mode (ite p A B)))\n", true},
        {"(assert ((_ is A) mode))\n", true},
        {"(declare-fun f (Mode) Mode)\n(assert (= (f mode) A))\n", false},
        {"(declare-const a (Array Mode Mode))\n(assert (= (select a mode) A))\n", false},
        {"(declare-datatype NodeList ((nil) (cons (tail NodeList))))\n"
         "(declare-const l NodeList)\n(assert ((_ is nil) l))\n", false},
        {"(assert (forall ((m Mode)) (= m A)))\n", false},
    };
    for (auto const& test : tests) {
        Z3_config cfg = Z3_mk_config();
        Z3_context ctx = Z3_mk_context(cfg);
        Z3_del_config(cfg);
        std::string input =
            "(declare-datatype Mode ((A) (B)))\n"
            "(declare-const mode Mode)\n"
            "(declare-const p Bool)\n";
        input += test.input;
        Z3_ast_vector assertions = Z3_parse_smtlib2_string(ctx, input.c_str(), 0, nullptr, nullptr, 0, nullptr, nullptr);
        Z3_ast_vector_inc_ref(ctx, assertions);
        Z3_goal goal = Z3_mk_goal(ctx, true, false, false);
        Z3_goal_inc_ref(ctx, goal);
        for (unsigned i = 0; i < Z3_ast_vector_size(ctx, assertions); ++i)
            Z3_goal_assert(ctx, goal, Z3_ast_vector_get(ctx, assertions, i));
        for (char const* name : {"is-qffp", "is-qffpbv"}) {
            Z3_probe probe = Z3_mk_probe(ctx, name);
            Z3_probe_inc_ref(ctx, probe);
            ENSURE(Z3_probe_apply(ctx, probe, goal) == (test.expected ? 1.0 : 0.0));
            Z3_probe_dec_ref(ctx, probe);
        }
        Z3_goal_dec_ref(ctx, goal);
        Z3_ast_vector_dec_ref(ctx, assertions);
        Z3_del_context(ctx);
    }
}

static void test_default_fp_enumeration_modes() {
    for (unsigned mode : {0u, 1u, 2u}) {
        Z3_config cfg = Z3_mk_config();
        if (mode == 2)
            Z3_set_param_value(cfg, "proof", "true");
        Z3_context ctx = Z3_mk_context(cfg);
        Z3_del_config(cfg);
        Z3_tactic tactic = Z3_mk_tactic(ctx, "default");
        Z3_tactic_inc_ref(ctx, tactic);
        Z3_solver solver = Z3_mk_solver_from_tactic(ctx, tactic);
        Z3_solver_inc_ref(ctx, solver);
        if (mode == 1) {
            Z3_params params = Z3_mk_params(ctx);
            Z3_params_inc_ref(ctx, params);
            Z3_params_set_bool(ctx, params, Z3_mk_string_symbol(ctx, "unsat_core"), true);
            Z3_solver_set_params(ctx, solver, params);
            Z3_params_dec_ref(ctx, params);
        }
        char const* input =
            "(declare-datatype Mode ((A) (B)))\n"
            "(declare-const u Mode)\n"
            "(declare-const v Mode)\n"
            "(declare-const w Mode)\n"
            "(declare-const x (_ FloatingPoint 5 11))\n"
            "(assert (fp.isNaN (fp.sqrt RNE x)))\n"
            "(assert (distinct u v))\n"
            "(assert (distinct v w))\n"
            "(assert (distinct u w))\n";
        Z3_ast_vector assertions = Z3_parse_smtlib2_string(ctx, input, 0, nullptr, nullptr, 0, nullptr, nullptr);
        Z3_ast_vector_inc_ref(ctx, assertions);
        char const* names[] = {"uv", "vw", "uw"};
        auto assert_formula = [&](unsigned i) {
            Z3_ast a = Z3_ast_vector_get(ctx, assertions, i);
            if (mode == 1 && i > 0) {
                Z3_ast label = Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, names[i - 1]), Z3_mk_bool_sort(ctx));
                Z3_solver_assert_and_track(ctx, solver, a, label);
            }
            else
                Z3_solver_assert(ctx, solver, a);
        };
        for (unsigned i = 0; i < 3; ++i)
            assert_formula(i);
        ENSURE(Z3_solver_check(ctx, solver) == Z3_L_TRUE);
        Z3_solver_push(ctx, solver);
        assert_formula(3);
        ENSURE(Z3_solver_check(ctx, solver) == Z3_L_FALSE);
        if (mode == 1)
            ENSURE(Z3_ast_vector_size(ctx, Z3_solver_get_unsat_core(ctx, solver)) == 3);
        if (mode == 2)
            ENSURE(Z3_solver_get_proof(ctx, solver) != nullptr);
        Z3_solver_pop(ctx, solver, 1);
        ENSURE(Z3_solver_check(ctx, solver) == Z3_L_TRUE);
        Z3_ast_vector_dec_ref(ctx, assertions);
        Z3_solver_dec_ref(ctx, solver);
        Z3_tactic_dec_ref(ctx, tactic);
        Z3_del_context(ctx);
    }
}

static void test_default_fp_with_finite_enumeration() {
    // An independent enum constraint must not hide the floating-point fragment
    // from the default strategy. Use a resource budget, not a wall-clock bound.
    check_fp_commands(R"(
(set-option :rlimit 2000000)
(declare-const x (_ FloatingPoint 8 24))
(declare-datatypes () ((Mode A B C D E F)))
(declare-const mode Mode)
(assert (= mode F))
(assert (fp.isNaN (fp.sqrt roundNearestTiesToAway x)))
(check-sat-using default)
)", "sat\n");

    check_fp_commands(R"(
(declare-const x (_ FloatingPoint 8 24))
(declare-datatypes () ((Mode A B C D E F)))
(declare-const mode Mode)
(assert (= mode F))
(assert (fp.isNaN (fp.sqrt roundNearestTiesToAway x)))
(check-sat-using default)
(get-value (mode))
)", "sat\n((mode F))\n");

    check_fp_commands(R"(
(declare-const x (_ FloatingPoint 5 11))
(declare-datatypes () ((Mode A B C D E F)))
(declare-const mode Mode)
(assert (distinct mode A B C D E))
(assert (fp.isNaN x))
(check-sat-using qffp)
(get-value (mode))
)", "sat\n((mode F))\n");

    // No fixed constructor: UNSAT requires the enum's finite domain, including
    // exclusion of the two unused three-bit encodings for this six-value sort.
    check_fp_commands(R"(
(declare-const x (_ FloatingPoint 8 24))
(declare-datatypes () ((Mode A B C D E F)))
(declare-const mode Mode)
(assert (distinct mode A B C D E F))
(assert (fp.isNaN (fp.sqrt roundNearestTiesToAway x)))
(check-sat-using default)
)", "unsat\n");

    check_fp_commands(R"(
(declare-const x (_ FloatingPoint 5 11))
(declare-datatype Mode ((A) (B)))
(declare-const mode Mode)
(assert (= mode (ite (fp.isNaN x) A B)))
(assert ((_ is A) mode))
(assert (not (fp.isNaN x)))
(check-sat-using default)
)", "unsat\n");

    check_fp_commands(R"(
(declare-const x (_ FloatingPoint 8 24))
(declare-datatypes () ((Mode A B C D E F)))
(declare-const mode Mode)
(assert (= mode F))
(assert (= x ((_ to_fp 8 24) #x3f800000)))
(assert (fp.isNaN (fp.sqrt roundNearestTiesToAway x)))
(check-sat-using default)
)", "unsat\n");
}

static void test_fma_small_significand() {
    char const* input =
        "(set-logic QF_FP)\n"
        "(declare-const x (_ FloatingPoint 2 3))\n"
        "(declare-const y (_ FloatingPoint 2 3))\n"
        "(declare-const z (_ FloatingPoint 2 3))\n"
        "(push)\n"
        "(assert (= x (fp.neg ((_ to_fp 2 3) RNE 3.0))))\n"
        "(assert (= y ((_ to_fp 2 3) RNE 1.0)))\n"
        "(assert (= z ((_ to_fp 2 3) RNE 0.5)))\n"
        "(assert (= (fp.fma RNE x y z) (fp.neg ((_ to_fp 2 3) RNE 2.5))))\n"
        "(check-sat)\n"
        "(pop)\n"
        "(push)\n"
        "(assert (= x (fp.neg ((_ to_fp 2 3) RNE 3.0))))\n"
        "(assert (= y ((_ to_fp 2 3) RNE 1.0)))\n"
        "(assert (= z ((_ to_fp 2 3) RNE 0.5)))\n"
        "(assert (= (fp.fma RNE x y z) (_ -oo 2 3)))\n"
        "(check-sat)\n"
        "(pop)\n"
        "(push)\n"
        "(assert (= x ((_ to_fp 2 3) RNE 0.25)))\n"
        "(assert (= y ((_ to_fp 2 3) RNE 0.25)))\n"
        "(assert (= z ((_ to_fp 2 3) RNE 0.25)))\n"
        "(assert (= (fp.fma RNE x y z) ((_ to_fp 2 3) RNE 1.25)))\n"
        "(check-sat)\n"
        "(pop)\n";
    check_fp_commands(input, "sat\nunsat\nunsat\n");
}

static void test_raw_nan_congruence() {
    char const* prelude =
        "(set-logic ALL)\n"
        "(declare-const b (_ BitVec 16))\n"
        "(declare-const c (_ BitVec 16))\n"
        "(declare-fun f ((_ FloatingPoint 5 11)) (_ BitVec 8))\n"
        "(declare-const a (Array (_ FloatingPoint 5 11) Int))\n";
    for (char const* mismatch : {
            "(assert (distinct (f ((_ to_fp 5 11) b)) (f ((_ to_fp 5 11) c))))\n",
            "(assert (distinct (select a ((_ to_fp 5 11) b)) (select a (_ NaN 5 11))))\n",
            "(assert (distinct (f (fp ((_ extract 15 15) b) ((_ extract 14 10) b) ((_ extract 9 0) b)))"
            " (f (_ NaN 5 11))))\n"}) {
        std::string input = std::string(prelude) +
            "(assert (fp.isNaN ((_ to_fp 5 11) b)))\n"
            "(assert (fp.isNaN ((_ to_fp 5 11) c)))\n" + mismatch + "(check-sat)\n";
        check_fp_commands(input.c_str(), "unsat\n");
    }
    std::string input = std::string(prelude) +
        "(assert (fp.isNaN ((_ to_fp 5 11) b)))\n"
        "(assert (= (f ((_ to_fp 5 11) b)) (f ((_ to_fp 5 11) c))))\n"
        "(push)\n(assert (= b #xffff))\n(assert (= c #x7e02))\n(check-sat)\n(pop)\n"
        "(push)\n(assert (= b #x7c01))\n(assert (= c #xfe00))\n(check-sat)\n";
    check_fp_commands(input.c_str(), "sat\nsat\n");
    input = std::string(prelude) +
        "(assert (= b #x3c00))\n(assert (= c #x4000))\n"
        "(assert (distinct (f ((_ to_fp 5 11) b)) (f ((_ to_fp 5 11) c))))\n(check-sat)\n";
    check_fp_commands(input.c_str(), "sat\n");
}

static void test_elements_of_sequences() {
    // The element outside of the sequence, seq.nth_u, needs the value of its bits in the model.
    std::string decls =
        "(declare-const s (Seq Float32))\n"
        "(declare-const x Float32)\n"
        "(declare-fun p (Int) Bool)\n";
    std::string quantifier = "(assert (forall ((k Int)) (! (p k) :pattern ((p k)))))\n";
    std::string check = "(assert (fp.lt (seq.nth s 0) x))\n(check-sat)\n";
    check_fp_commands((decls + check).c_str(), "sat\n");
    check_fp_commands((decls + quantifier + check).c_str(), "sat\n");

    // E-matching finds the elements also when the quantifier is asserted after them.
    check_fp_commands((decls + "(declare-const i Int)\n(declare-const j Int)\n"
        "(assert (and (<= 0 i) (<= i j) (< j (seq.len s))))\n"
        "(assert (not (fp.leq (seq.nth s i) (seq.nth s j))))\n(check-sat)\n"
        "(assert (forall ((k Int) (l Int)) (=> (and (<= 0 k) (<= k l) (< l (seq.len s)))"
        " (fp.leq (seq.nth s k) (seq.nth s l)))))\n(check-sat)\n").c_str(), "sat\nunsat\n");
}

static void test_null_fp_arguments() {
    Z3_config cfg = Z3_mk_config();
    Z3_context ctx = Z3_mk_context(cfg);
    Z3_del_config(cfg);
    Z3_set_error_handler(ctx, ignore_error);

    // NULL arguments are rejected with Z3_INVALID_ARG instead of dereferenced
    Z3_sort fp_sort = Z3_mk_fpa_sort_32(ctx);
    Z3_ast f = Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, "f"), fp_sort);
    ENSURE(!Z3_fpa_is_numeral_nan(ctx, nullptr));
    ENSURE(Z3_get_error_code(ctx) == Z3_INVALID_ARG);
    ENSURE(!Z3_fpa_is_numeral_inf(ctx, nullptr));
    ENSURE(Z3_get_error_code(ctx) == Z3_INVALID_ARG);
    ENSURE(Z3_mk_fpa_add(ctx, nullptr, f, f) == nullptr);
    ENSURE(Z3_get_error_code(ctx) == Z3_INVALID_ARG);
    ENSURE(Z3_mk_fpa_add(ctx, Z3_mk_fpa_rne(ctx), f, nullptr) == nullptr);
    ENSURE(Z3_get_error_code(ctx) == Z3_INVALID_ARG);
    ENSURE(Z3_mk_fpa_add(ctx, Z3_mk_fpa_rne(ctx), f, f) != nullptr);
    ENSURE(Z3_get_error_code(ctx) == Z3_OK);

    Z3_del_context(ctx);
}

static void test_rounding_mode_uf_terminates() {
    // The arguments of d used to be converted again and again, each time to a new term.
    std::string decls =
        "(set-option :rlimit 1000000)\n"
        "(declare-fun d (RoundingMode) RoundingMode)\n"
        "(declare-const i RoundingMode)\n(declare-const j RoundingMode)\n";
    check_fp_commands((decls + "(assert (= (d i) (d j)))\n(assert (not (= i j)))\n(check-sat)\n").c_str(), "sat\n");
    check_fp_commands((decls + "(assert (not (= (d i) (d j))))\n(assert (= i j))\n(check-sat)\n").c_str(), "unsat\n");
}

static void test_sort_sizes() {
    ast_manager m;
    reg_decl_plugins(m);
    fpa_util fu(m);
    auto size = [&](unsigned ebits, unsigned sbits) { return fu.mk_float_sort(ebits, sbits)->get_num_elements(); };
    ENSURE(size(2, 2).is_finite() && size(2, 2).size() == 15);
    ENSURE(size(3, 2).is_finite() && size(3, 2).size() == 31);
    ENSURE(size(8, 24).is_finite() && size(8, 24).size() == 4278190083ull);
    ENSURE(size(11, 53).is_very_big());
    sort_size rm = fu.mk_rm_sort()->get_num_elements();
    ENSURE(rm.is_finite() && rm.size() == 5);
}

// Overwrite an array that is constant 1 with 2 at the given indices, and compare it with the constant 2.
static std::string eval_stores(std::string const& index, std::vector<std::string> const& values) {
    std::string sort = "(Array " + index + " Int)";
    std::string array = "((as const " + sort + ") 1)";
    for (auto const& v : values)
        array = "(store " + array + " " + v + " 2)";
    std::string input = "(set-option :rlimit 100000)\n(declare-const a " + sort + ")\n(assert (= a " + array + "))\n"
        "(assert (= a ((as const " + sort + ") 2)))\n(check-sat)\n";
    Z3_config cfg = Z3_mk_config();
    Z3_context ctx = Z3_mk_context(cfg);
    Z3_del_config(cfg);
    std::string response = Z3_eval_smtlib2_string(ctx, input.c_str());
    Z3_del_context(ctx);
    return response;
}

// All 15 values of (_ FloatingPoint 2 2)
static std::vector<std::string> small_float_values() {
    std::vector<std::string> values = {"(_ NaN 2 2)", "(_ +oo 2 2)", "(_ -oo 2 2)"};
    for (char const* sgn : {"#b0", "#b1"})
        for (char const* exp : {"#b00", "#b01", "#b10"})
            for (char const* sig : {"#b0", "#b1"})
                values.push_back(std::string("(fp ") + sgn + " " + exp + " " + sig + ")");
    return values;
}

static void test_small_index_sorts() {
    std::vector<std::string> values = {"RNE", "RNA", "RTP", "RTN", "RTZ"};
    ENSURE(eval_stores("RoundingMode", values) == "sat\n");
    values.pop_back();
    ENSURE(eval_stores("RoundingMode", values) == "unsat\n");

    values = small_float_values();
    // satisfiable, but it can take longer than the limit
    ENSURE(eval_stores("(_ FloatingPoint 2 2)", values) != "unsat\n");
    values.pop_back();
    ENSURE(eval_stores("(_ FloatingPoint 2 2)", values) == "unsat\n");

    check_fp_commands(
        "(declare-const a RoundingMode)\n(declare-const b RoundingMode)\n(declare-const c RoundingMode)\n"
        "(declare-const d RoundingMode)\n(declare-const e RoundingMode)\n"
        "(assert (forall ((x RoundingMode)) (or (= x a) (= x b) (= x c) (= x d) (= x e))))\n"
        "(check-sat)\n", "sat\n");
}

static void test_small_index_sorts_terminate() {
    // The array solver used to create new skolem symbols for an index sort whenever the search backtracked,
    // and did not find an answer.
    std::string options = "(set-option :rlimit 1000000)\n(set-option :model_validate true)\n";
    check_fp_commands((options + R"(
(declare-const a RoundingMode)
(declare-const b RoundingMode)
(declare-const m (Array RoundingMode Int))
(assert (= m (store (store (store (store (store ((as const (Array RoundingMode Int)) 1) RTP 0) RNA 0) b 0) a 2) RNA 1)))
(assert (or (not (forall ((q RoundingMode)) (or (= q RNA) (= q RTP)))) (= (select m a) 2)))
(assert (or (forall ((q RoundingMode)) (or (= q a) (= q RTP) (= q RTN) (= q b) (= q RTZ))) (= b RNA)))
(assert (or (not (= (select m RTP) 2))))
(assert (or (= (select m b) 0) (= (select m b) 1)))
(assert (or (not (forall ((q RoundingMode)) (or (= q RNA) (= q a) (= q b) (= q RTZ) (= q RTN))))))
(assert (or (forall ((q RoundingMode)) (or (= q b) (= q RTP) (= q RNE) (= q RNA))) (not (= (select m a) 0))))
(check-sat)
)").c_str(), "sat\n");

    check_fp_commands((options + R"(
(define-sort F () (_ FloatingPoint 2 2))
(declare-const a F)
(declare-const b F)
(declare-const m (Array F Bool))
(assert (= m (store (store (store ((as const (Array F Bool)) true) b false) b false) a false)))
(assert (forall ((q F)) (= (select m q) false)))
(check-sat)
)").c_str(), "unsat\n");

    // Other finite sorts are affected, too.
    check_fp_commands((options + R"(
(declare-datatypes ((E 0)) (((e0) (e1) (e2) (e3) (e4))))
(declare-const a E)
(declare-const m (Array E Int))
(assert (= m (store (store (store ((as const (Array E Int)) 0) e3 1) a 1) a 2)))
(assert (forall ((q E)) (= (select m q) 2)))
(check-sat)
)").c_str(), "unsat\n");
}

static void test_eval_small_index_sorts() {
    // Declare one array for each store and evaluate if the last one is the constant 2.
    auto eval = [](std::vector<std::string> const& values, std::string const& range, bool assert_eq) {
        std::string sort = "(Array (_ FloatingPoint 2 2) " + range + ")";
        std::string v1 = range == "Int" ? "1" : "false", v2 = range == "Int" ? "2" : "true";
        std::string input = "(set-option :rlimit 10000000)\n(declare-const a0 " + sort + ")\n(assert (= a0 ((as const " + sort + ") " + v1 + ")))\n";
        std::string last = "a0";
        for (auto const& v : values) {
            std::string next = "a" + std::to_string(std::stoul(last.substr(1)) + 1);
            input += "(declare-const " + next + " " + sort + ")\n"
                "(assert (= " + next + " (store " + last + " " + v + " " + v2 + ")))\n";
            last = next;
        }
        std::string eq = "(= " + last + " ((as const " + sort + ") " + v2 + "))";
        if (assert_eq)
            input += "(assert " + eq + ")\n";
        return input + "(check-sat)\n(eval " + eq + ")\n";
    };
    std::vector<std::string> values = small_float_values();
    check_fp_commands(eval(values, "Int", true).c_str(), "sat\ntrue\n");
    check_fp_commands(eval(values, "Int", false).c_str(), "sat\ntrue\n");
    check_fp_commands(eval(values, "Bool", false).c_str(), "sat\ntrue\n");

    // The new core validates the model with the same evaluator.
    Z3_global_param_set("sat.euf", "true");
    check_fp_commands(eval(values, "Int", true).c_str(), "sat\ntrue\n");
    Z3_global_param_set("sat.euf", "false");

    // 15 stores, but only 14 different indices
    values.back() = values.front();
    check_fp_commands(eval(values, "Int", false).c_str(), "sat\nfalse\n");
    check_fp_commands(eval(values, "Bool", false).c_str(), "sat\nfalse\n");
}

static void test_float_values_are_distinct() {
    ast_manager m;
    reg_decl_plugins(m);
    fpa_util fu(m);
    bv_util bv(m);
    sort_ref s(fu.mk_float_sort(2, 2), m);
    scoped_mpf one(fu.fm());
    fu.fm().set(one, 2, 2, 1);
    expr_ref_vector values(m);
    values.push_back(fu.mk_nan(s));
    values.push_back(fu.mk_pinf(s));
    values.push_back(fu.mk_ninf(s));
    values.push_back(fu.mk_pzero(s));
    values.push_back(fu.mk_nzero(s));
    values.push_back(fu.mk_value(one));
    for (expr* a : values)
        for (expr* b : values)
            ENSURE(m.are_distinct(a, b) == (a != b));
    // other terms for NaN and 1
    expr_ref sgn0(bv.mk_numeral(0, 1), m);
    expr_ref exp3(bv.mk_numeral(3, 2), m);
    expr_ref sig1(bv.mk_numeral(1, 1), m);
    expr_ref nan(fu.mk_fp(sgn0, exp3, sig1), m);
    expr_ref exp1(bv.mk_numeral(1, 2), m);
    expr_ref sig0(bv.mk_numeral(0, 1), m);
    expr_ref fp_one(fu.mk_fp(sgn0, exp1, sig0), m);
    ENSURE(!m.are_distinct(nan, values.get(0)));
    ENSURE(!m.are_distinct(fp_one, values.back()));
}

static void test_fixedpoint_engine() {
    // These sorts are finite, but the Datalog engine cannot represent their values.
    auto rules = [](std::string const& sort, std::string const& value) {
        return "(declare-rel p (" + sort + " " + sort + " (_ BitVec 2)))\n(declare-rel q ())\n"
            "(declare-var x " + sort + ")\n(declare-var b (_ BitVec 2))\n"
            "(rule (p x x #b00))\n"
            "(rule (=> (and (p x x b) (not (= b #b11))) (p x x (bvadd b #b01))))\n"
            "(rule (=> (p " + value + " " + value + " #b10) q))\n"
            "(query q)\n";
    };
    std::pair<char const*, char const*> tests[] = {
        {"RoundingMode", "RNE"},
        {"(_ FloatingPoint 2 2)", "(_ +zero 2 2)"},
        {"(FiniteSet RoundingMode)", "(as set.empty (FiniteSet RoundingMode))"},
        {"(FiniteSet (_ FloatingPoint 2 2))", "(as set.empty (FiniteSet (_ FloatingPoint 2 2)))"},
    };
    for (auto const& [sort, value] : tests)
        check_fp_commands(rules(sort, value).c_str(), "sat\n");

    Z3_global_param_set("fp.engine", "datalog");
    for (auto const& [sort, value] : tests) {
        Z3_config cfg = Z3_mk_config();
        Z3_context ctx = Z3_mk_context(cfg);
        Z3_del_config(cfg);
        Z3_set_error_handler(ctx, ignore_error);
        std::string response = Z3_eval_smtlib2_string(ctx, rules(sort, value).c_str());
        ENSURE(response.find("Rule contains infinite sorts") != std::string::npos);
        Z3_del_context(ctx);
    }
    check_fp_commands(rules("(_ BitVec 3)", "#b101").c_str(), "sat\n");
    check_fp_commands(rules("Bool", "true").c_str(), "sat\n");
    Z3_global_param_set("fp.engine", "auto-config");
}

void tst_fpa() {
    test_qffp_enumeration_probe();
    test_default_fp_enumeration_modes();
    test_default_fp_with_finite_enumeration();
    test_fma_small_significand();
    test_incremental_symbolic_to_fp_real();
    test_incremental_rounding_mode_ite();
    test_to_sbv_uf_argument();
    test_to_fp_real_after_pop();
    test_to_fp_real_one_copy();
    test_raw_nan_congruence();
    test_elements_of_sequences();
    test_rem_subnormal_divisor();
    test_is_inf_large_significand();
    test_significand_out_of_range();
    test_to_fp_real_zero_sign();
    test_inexact_symbolic_to_fp_real();
    test_to_fp_real_int_symbolic_rtn();
    test_mbqi_nan_arrays();
    test_wrapped_rounding_mode_uf();
    test_nan_datatype_congruence();
    test_to_fp_real_without_rounding_mode();
    test_null_fp_arguments();
    test_rounding_mode_uf_terminates();
    test_sort_sizes();
    test_small_index_sorts();
    test_small_index_sorts_terminate();
    test_eval_small_index_sorts();
    test_float_values_are_distinct();
    test_fixedpoint_engine();
}
