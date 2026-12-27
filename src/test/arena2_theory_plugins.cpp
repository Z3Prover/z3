/*++
Copyright (c) 2026 Microsoft Corporation
--*/
#include "ast/arena2/arena2_fpa_rewriter.h"
#include "ast/arena2/arena2_factor_rewriter.h"
#include "ast/arena2/arena2_dl_rewriter.h"
#include "ast/arena2/arena2_pb_rewriter.h"
#include "ast/arena2/arena2_recfun_rewriter.h"
#include "ast/arena2/arena2_finite_set_rewriter.h"
#include "ast/arena2/arena2_ff_rewriter.h"
#include "ast/arena2/arena2_datatype_rewriter.h"
#include "ast/arena2/arena2_array_rewriter.h"
#include "ast/arena2/arena2_basic_rewriter.h"
#include "ast/arena2/arena2_arith_rewriter.h"
#include "ast/arena2/arena2_bv_rewriter.h"
#include "ast/arena2/arena2_rewriter.h"
#include "ast/arena2/rewrite_arena2.h"
#include "ast/reg_decl_plugins.h"
#include "ast/array_decl_plugin.h"
#include "ast/seq_decl_plugin.h"
#include "ast/rewriter/recfun_replace.h"
#include "ast/rewriter/th_rewriter.h"
#include "ast/rewriter/fpa_rewriter.h"
#include "ast/rewriter/factor_rewriter.h"
#include "ast/rewriter/expr_safe_replace.h"
#include "ast/for_each_expr.h"
#include "ast/proofs/proof_checker.h"
#include "ast/ast_pp.h"
#include "smt/smt_solver.h"
#include "solver/solver.h"
#include <iostream>
#include <string>
#include <utility>

namespace {
void valid(ast_manager& m, expr* formula, params_ref const& params) {
    th_rewriter reference(m, params);
    expr_ref normalized(formula, m);
    reference(normalized);
    if (m.is_true(normalized)) return;
    datalog::dl_decl_util domains(m);
    ptr_vector<expr> variables;
    svector<unsigned> sizes;
    unsigned assignments = 1;
    for (auto* term : subterms::all(normalized)) {
        if (!is_uninterp_const(term) || !domains.is_finite_sort(term->get_sort())) continue;
        auto size = domains.try_get_size(term->get_sort());
        ENSURE(size && *size > 0 && *size <= 256 && assignments <= 256 / *size);
        variables.push_back(term); sizes.push_back(static_cast<unsigned>(*size)); assignments *= static_cast<unsigned>(*size);
    }
    if (!variables.empty()) {
        for (unsigned assignment = 0; assignment < assignments; ++assignment) {
            expr_safe_replace replace(m);
            unsigned digits = assignment;
            for (unsigned i = 0; i < variables.size(); ++i) {
                replace.insert(variables[i], domains.mk_numeral(digits % sizes[i], variables[i]->get_sort()));
                digits /= sizes[i];
            }
            expr_ref instance(normalized, m);
            replace(instance); reference(instance);
            ENSURE(m.is_true(instance));
        }
        return;
    }
    solver_ref solver = mk_smt_solver(m, params_ref(), symbol::null);
    solver->assert_expr(m.mk_not(normalized));
    scoped_rlimit limit(m.limit(), 1000000);
    auto status = solver->check_sat(0, nullptr);
    if (status != l_false) std::cerr << "arena theory equivalence: " << mk_pp(formula, m) << " -> " << mk_pp(normalized, m) << '\n';
    ENSURE(status == l_false);
}

template<class Plugin>
void check(ast_manager& m, expr* source, expr* expected, params_ref const& params = params_ref(), bool exact = true) {
    expr_ref before(source, m), want(expected, m);
    arena2::rewrite_arena a(m);
    arena2::rewrite_builder b(a);
    arena2::rewrite_arena_bridge bridge(a);
    Plugin plugin(b, params);
    auto input = bridge.import_expr(before);
    auto mark = a.mark();
    arena2::rewrite_arena::statistics stats;
    a.set_statistics(&stats);
    arena2::node_id result;
    auto status = m.is_eq(before) ? plugin.reduce_eq(a.arg(input, 0), a.arg(input, 1), result).first : plugin.reduce(input, result).first;
    ENSURE(stats.import_visits == 0 && stats.export_visits == 0 && stats.materializations == 0);
    a.set_statistics(nullptr);
    if (!expected) { ENSURE(status == BR_FAILED); ENSURE(a.check_invariant()); return; }
    ENSURE(status != BR_FAILED);
    expr_ref after = bridge.export_expr(result);
    if (exact) {
        if (after != want) std::cerr << "arena theory result: " << mk_pp(before, m) << " -> " << mk_pp(after, m) << ", expected " << mk_pp(want, m) << '\n';
        ENSURE(after == want);
    }
    else {
        ENSURE(after != before);
        expr_ref expected_equality(m.mk_eq(after, want), m);
        valid(m, expected_equality, params);
    }
    // Independent legacy normalization checks the equality, not just the chosen shape.
    expr_ref equality(m.mk_eq(before, after), m);
    valid(m, equality, params);
    a.replace(input, result, symbol("arena.theory.plugin"));
    if (m.proofs_enabled()) {
        proof_ref proof = a.extract_proof(input);
        ENSURE(m.get_fact(proof) == equality);
        proof_checker checker(m);
        expr_ref_vector conditions(m);
        ENSURE(checker.check(proof, conditions));
        for (auto* condition : conditions) valid(m, condition, params);
    }
    ENSURE(a.check_invariant());
    a.rollback(mark);
    ENSURE(bridge.export_expr(input) == before);
}

void arithmetic_equality_isolation(ast_manager& m) {
    arith_util u(m);
    for (bool integer : {true, false}) {
        sort* s = integer ? u.mk_int() : u.mk_real();
        expr_ref x(m.mk_const("isolate_x", s), m), y(m.mk_const("isolate_y", s), m);
        expr_ref zero(u.mk_numeral(rational(0), integer), m);
        expr_ref negative(u.mk_uminus(x), m);
        expr_ref sum(u.mk_add(negative, y), m);
        expr_ref source(m.mk_eq(sum, zero), m), expected(m.mk_eq(x, y), m);
        params_ref params;
        params.set_bool("arena_arith_eq_isolate", true);
        check<arena2::arith_rewriter>(m, source, expected, params);
        {
            arena2::arena_rewriter rewriter(m, params);
            expr_ref after(m), again(m);
            proof_ref proof(m);
            rewriter(source, after, proof);
            ENSURE(after == expected);
            if (m.proofs_enabled()) ENSURE(m.get_fact(proof) == m.mk_eq(source, after));
            rewriter(after, again);
            ENSURE(after == again);
        }
        expr_ref two(u.mk_numeral(rational(2), integer), m);
        expr_ref three(u.mk_numeral(rational(3), integer), m);
        expr_ref twice(u.mk_mul(two, x), m), thrice(u.mk_mul(three, y), m);
        expr_ref scaled(u.mk_add(twice, thrice), m);
        expr_ref scaled_source(m.mk_eq(scaled, three), m);
        arena2::arena_rewriter isolated(m, params);
        expr_ref after(m), again(m);
        isolated(scaled_source, after);
        isolated(after, again);
        ENSURE(after == again);
        ENSURE(m.is_eq(after));
        if (integer) { ENSURE(u.is_numeral(to_app(after)->get_arg(1))); }
        else { ENSURE(to_app(after)->get_arg(0) == x); }
        expr_ref equivalence(m.mk_eq(scaled_source, after), m);
        valid(m, equivalence, params);
        params.set_bool("sort_eq", true);
        arena2::arena_rewriter sorted(m, params);
        sorted(scaled_source, after);
        sorted(after, again);
        ENSURE(after == again);
        params.set_bool("sort_eq", false);
        params.set_bool("arith_lhs", true);
        check<arena2::arith_rewriter>(m, source, expected, params, false);
        arena2::arena_rewriter lhs(m, params);
        lhs(source, after);
        ENSURE(m.is_eq(after) && u.is_numeral(to_app(after)->get_arg(1)));
        params.set_bool("arith_lhs", false);
        params.set_bool("eq2ineq", true);
        arena2::arena_rewriter inequalities(m, params);
        inequalities(source, after);
        ENSURE(m.is_and(after));
        params.set_bool("eq2ineq", false);
        params.set_bool("arena_arith_eq_isolate", false);
        // Without isolation the sides are split by sign, which keeps x = y without -1 multipliers.
        arena2::arena_rewriter unchanged(m, params);
        unchanged(source, after);
        ENSURE(m.is_eq(after) && !u.is_numeral(to_app(after)->get_arg(1)) && !u.is_mul(to_app(after)->get_arg(1)));
        valid(m, m.mk_eq(source, after), params);
    }
}

void fpa_rules(ast_manager& m) {
    fpa_util u(m);
    sort_ref s(u.mk_float_sort(8, 24), m);
    expr_ref x(m.mk_const("fp_x", s), m), pz(u.mk_pzero(s), m), nz(u.mk_nzero(s), m), nan(u.mk_nan(s), m);
    expr_ref pos_inf(u.mk_pinf(s), m), neg_inf(u.mk_ninf(s), m);
    scoped_mpf one(u.fm()), two(u.fm());
    u.fm().set(one, 8, 24, 1); u.fm().set(two, 8, 24, 2);
    expr_ref v1(u.mk_value(one), m), v2(u.mk_value(two), m);
    expr_ref_vector modes(m);
    modes.push_back(u.mk_round_nearest_ties_to_even()); modes.push_back(u.mk_round_nearest_ties_to_away());
    modes.push_back(u.mk_round_toward_positive()); modes.push_back(u.mk_round_toward_negative()); modes.push_back(u.mk_round_toward_zero());
    for (auto* rm : modes) {
        check<arena2::fpa_rewriter>(m, u.mk_add(rm, v1, v1), v2);
        check<arena2::fpa_rewriter>(m, u.mk_sub(rm, v2, v1), v1);
        check<arena2::fpa_rewriter>(m, u.mk_sub(rm, pos_inf, pos_inf), nan);
        check<arena2::fpa_rewriter>(m, u.mk_sub(rm, nz, pz), nz);
    }
    scoped_mpf big(u.fm()), next(u.fm());
    u.fm().set(big, 8, 24, 16777216); u.fm().set(next, 8, 24, 16777218);
    expr_ref vb(u.mk_value(big), m), vn(u.mk_value(next), m);
    check<arena2::fpa_rewriter>(m, u.mk_add(modes.get(0), vb, v1), vb);
    check<arena2::fpa_rewriter>(m, u.mk_add(modes.get(2), vb, v1), vn);
    check<arena2::fpa_rewriter>(m, u.mk_neg(pos_inf), neg_inf);
    check<arena2::fpa_rewriter>(m, u.mk_abs(nz), pz);
    check<arena2::fpa_rewriter>(m, u.mk_neg(u.mk_neg(x)), x);
    check<arena2::fpa_rewriter>(m, u.mk_is_nan(nan), m.mk_true());
    check<arena2::fpa_rewriter>(m, m.mk_app(u.get_family_id(), OP_FPA_EQ, pz, nz), m.mk_true());
    check<arena2::fpa_rewriter>(m, m.mk_eq(pz, nz), m.mk_false());
    check<arena2::fpa_rewriter>(m, m.mk_eq(nan, nan), m.mk_true());
    check<arena2::fpa_rewriter>(m, m.mk_app(u.get_family_id(), OP_FPA_EQ, nan, x), m.mk_false());
    check<arena2::fpa_rewriter>(m, u.mk_lt(x, x), m.mk_false());
    check<arena2::fpa_rewriter>(m, u.mk_add(modes.get(0), x, v1), nullptr);
    check<arena2::fpa_rewriter>(m, m.mk_app(u.get_family_id(), OP_FPA_EQ, x, x), nullptr);
    check<arena2::fpa_rewriter>(m, m.mk_app(u.get_family_id(), OP_FPA_MIN, pz, nz), nullptr);
    check<arena2::fpa_rewriter>(m, m.mk_eq(modes.get(0), modes.get(1)), m.mk_false());
    bv_util bv(m);
    arith_util arith(m);
    expr_ref sign(bv.mk_numeral(rational(0), 1), m);
    expr_ref exponent(bv.mk_numeral(rational(127), 8), m);
    expr_ref significand(bv.mk_numeral(rational(0), 23), m);
    expr_ref bits(bv.mk_numeral(rational(1065353216), 32), m);
    check<arena2::fpa_rewriter>(m, u.mk_fp(sign, exponent, significand), v1);
    check<arena2::fpa_rewriter>(m, u.mk_to_ieee_bv(v1), bits);
    check<arena2::fpa_rewriter>(m, u.mk_to_ieee_bv(nan), nullptr);
    check<arena2::fpa_rewriter>(m, u.mk_to_real(v1), arith.mk_real(1));
    check<arena2::fpa_rewriter>(m, u.mk_to_real(pos_inf), nullptr);
    check<arena2::fpa_rewriter>(m, m.mk_app(u.get_family_id(), OP_FPA_MIN, v2, v1), v1);
    check<arena2::fpa_rewriter>(m, m.mk_app(u.get_family_id(), OP_FPA_MAX, v2, v1), v2);
    check<arena2::fpa_rewriter>(m, m.mk_app(u.get_family_id(), OP_FPA_MIN, nan, x), x);
    expr_ref negative(u.mk_neg(v1), m);
    check<arena2::fpa_rewriter>(m, u.mk_sub(modes.get(0), x, v1), u.mk_add(modes.get(0), x, negative));
}

void check_fpa_port(ast_manager& m, expr* source, params_ref const& params = params_ref()) {
    expr_ref before(source, m), expected(m);
    ::fpa_rewriter reference(m, params);
    auto* application = to_app(before);
    ENSURE(reference.mk_app_core(application->get_decl(), application->get_num_args(),
                                 application->get_args(), expected) != BR_FAILED);
    check<arena2::fpa_rewriter>(m, before, expected, params);
}

void fpa_conversion_rules(ast_manager& m) {
    fpa_util u(m);
    bv_util bv(m);
    arith_util arith(m);
    sort_ref s(u.mk_float_sort(8, 24), m);
    auto numeral = [&](int value) {
        scoped_mpf fp(u.fm());
        u.fm().set(fp, 8, 24, value);
        return expr_ref(u.mk_value(fp), m);
    };
    expr_ref one(numeral(1)), negative(numeral(-1)), six(numeral(6)), byte(numeral(255));
    expr_ref real(arith.mk_real(1), m), fraction(arith.mk_real(rational(3, 2)), m), exponent(arith.mk_int(2), m);
    expr_ref bits(bv.mk_numeral(rational(1065353216), 32), m), all_ones(bv.mk_numeral(rational(255), 8), m);
    expr_ref rm(u.mk_round_nearest_ties_to_even(), m);
    check<arena2::fpa_rewriter>(m, u.mk_to_fp(s, bits), one);
    check<arena2::fpa_rewriter>(m, u.mk_to_fp(s, rm, real), one);
    check<arena2::fpa_rewriter>(m, u.mk_to_fp(s, rm, one), one);
    check<arena2::fpa_rewriter>(m, u.mk_to_fp(s, rm, all_ones), negative);
    check<arena2::fpa_rewriter>(m, u.mk_to_fp_unsigned(s, rm, all_ones), byte);
    check<arena2::fpa_rewriter>(m, u.mk_to_fp(s, rm, fraction, exponent), six);
    check<arena2::fpa_rewriter>(m, u.mk_to_fp(s, rm, exponent, fraction), six);
    check<arena2::fpa_rewriter>(m, u.mk_to_sbv(rm, negative, 8), all_ones);
    expr_ref bv_one(bv.mk_numeral(rational(1), 8), m);
    check<arena2::fpa_rewriter>(m, u.mk_to_ubv(rm, one, 8), bv_one);
    expr_ref unknown(m.mk_const("fpa_unknown_rm", u.mk_rm_sort()), m);
    check<arena2::fpa_rewriter>(m, u.mk_to_fp(s, unknown, real), nullptr);
    check<arena2::fpa_rewriter>(m, u.mk_to_sbv(unknown, one, 8), nullptr);
    expr_ref nan(u.mk_nan(s), m), infinity(u.mk_pinf(s), m), out_of_range(numeral(256));
    scoped_mpf huge(u.fm());
    u.fm().set(huge, 63, 24, false, mpf_exp_t(1) << 40, uint64_t(0));
    expr_ref huge_value(u.mk_value(huge), m);
    params_ref hardware;
    hardware.set_bool("hi_fp_unspecified", true);
    expr_ref zero(bv.mk_numeral(rational(0), 8), m);
    for (expr* value : {nan.get(), infinity.get(), out_of_range.get(), huge_value.get()}) {
        check<arena2::fpa_rewriter>(m, u.mk_to_ubv(rm, value, 8), nullptr);
        check<arena2::fpa_rewriter>(m, u.mk_to_ubv(rm, value, 8), zero, hardware);
    }
    expr_ref nan_bits(bv.mk_numeral(rational(2139095041), 32), m);
    check<arena2::fpa_rewriter>(m, u.mk_to_ieee_bv(nan), nan_bits, hardware);
    check_fpa_port(m, u.mk_to_real(nan), hardware);
    for (auto kind : {OP_FPA_TO_SBV_I, OP_FPA_TO_UBV_I}) {
        parameter width(8);
        expr* args[] = {rm, one};
        expr_ref source(m.mk_app(u.get_family_id(), kind, 1, &width, 2, args), m);
        check<arena2::fpa_rewriter>(m, source, bv_one);
    }
    check_fpa_port(m, m.mk_app(u.get_family_id(), OP_FPA_TO_IEEE_BV_I, one.get()));
    check_fpa_port(m, m.mk_app(u.get_family_id(), OP_FPA_TO_REAL_I, one.get()));
    for (unsigned value = 0; value < 8; ++value) {
        expr_ref encoded(bv.mk_numeral(rational(value), 3), m);
        check_fpa_port(m, u.mk_bv2rm(encoded));
    }
    expr_ref packed(m.mk_const("fpa_packed_bits", bv.mk_sort(32)), m);
    expr_ref sign(bv.mk_extract(31, 31, packed), m), exp(bv.mk_extract(30, 23, packed), m);
    expr_ref sig(bv.mk_extract(22, 0, packed), m);
    expr_ref constructor(u.mk_fp(sign, exp, sig), m);
    expr_ref wrapped(m.mk_app(u.get_family_id(), OP_FPA_BVWRAP, constructor.get()), m);
    check<arena2::fpa_rewriter>(m, wrapped, packed);
    sign = bv.mk_extract(0, 0, packed);
    constructor = u.mk_fp(sign, exp, sig);
    wrapped = m.mk_app(u.get_family_id(), OP_FPA_BVWRAP, constructor.get());
    check<arena2::fpa_rewriter>(m, wrapped, nullptr);
}

void fpa_symbolic_rules(ast_manager& m) {
    fpa_util u(m);
    arith_util arith(m);
    sort_ref s(u.mk_float_sort(8, 24), m);
    expr_ref x(m.mk_const("fpa_port_x", s), m), y(m.mk_const("fpa_port_y", s), m);
    expr_ref rm(u.mk_round_nearest_ties_to_even(), m), unknown(m.mk_const("fpa_port_rm", u.mk_rm_sort()), m);
    expr_ref pzero(u.mk_pzero(s), m), nzero(u.mk_nzero(s), m), nan(u.mk_nan(s), m);
    expr_ref positive(u.mk_pinf(s), m), negative(u.mk_ninf(s), m);
    expr_ref real(m.mk_const("fpa_port_real", arith.mk_real()), m), integer(m.mk_const("fpa_port_int", arith.mk_int()), m);
    expr_ref converted(u.mk_to_fp(s, unknown, real), m), lifted(arith.mk_to_real(integer), m);
    check_fpa_port(m, u.mk_add(unknown, y, x));
    check_fpa_port(m, u.mk_gt(x, y));
    check_fpa_port(m, u.mk_ge(x, y));
    for (expr* infinity : {positive.get(), negative.get()}) {
        check_fpa_port(m, u.mk_lt(x, infinity));
        check_fpa_port(m, u.mk_lt(infinity, x));
    }
    check_fpa_port(m, u.mk_is_nan(converted));
    converted = u.mk_to_fp(s, unknown, integer);
    check_fpa_port(m, u.mk_is_nan(converted));
    check<arena2::fpa_rewriter>(m, u.mk_is_inf(converted), nullptr);
    converted = u.mk_to_fp(s, rm, real);
    check<arena2::fpa_rewriter>(m, u.mk_is_inf(converted), nullptr);
    expr_ref c(m.mk_const("fpa_port_condition", m.mk_bool_sort()), m);
    expr_ref choice(m.mk_ite(c, nan, positive), m);
    check_fpa_port(m, u.mk_is_nan(choice));
    check_fpa_port(m, u.mk_is_inf(choice));
    check_fpa_port(m, u.mk_is_normal(choice));
    scoped_mpf value(u.fm());
    u.fm().set(value, 8, 24, 1);
    expr_ref one(u.mk_value(value), m);
    u.fm().set(value, 8, 24, -1);
    expr_ref minus_one(u.mk_value(value), m);
    for (expr* zero : {pzero.get(), nzero.get()}) {
        check_fpa_port(m, u.mk_fma(rm, zero, x, one));
        check_fpa_port(m, u.mk_fma(rm, zero, x, y));
        check_fpa_port(m, u.mk_fma(rm, x, zero, y));
        check_fpa_port(m, u.mk_fma(rm, zero, one, y));
        check_fpa_port(m, u.mk_fma(rm, zero, minus_one, y));
        check_fpa_port(m, u.mk_fma(rm, zero, positive, y));
        check_fpa_port(m, u.mk_fma(rm, zero, negative, y));
        check_fpa_port(m, u.mk_fma(rm, zero, x, nan));
        check<arena2::fpa_rewriter>(m, u.mk_fma(unknown, zero, x, y), nullptr);
    }
    expr_ref_vector modes(m);
    modes.push_back(rm);
    modes.push_back(u.mk_round_nearest_ties_to_away());
    modes.push_back(u.mk_round_toward_positive());
    modes.push_back(u.mk_round_toward_negative());
    modes.push_back(u.mk_round_toward_zero());
    for (expr* mode : modes) {
        converted = u.mk_to_fp(s, mode, lifted);
        check_fpa_port(m, u.mk_is_inf(converted));
        check_fpa_port(m, u.mk_is_normal(converted));
        for (expr* zero : {pzero.get(), nzero.get()}) {
            check_fpa_port(m, u.mk_fma(mode, zero, x, pzero));
            check_fpa_port(m, u.mk_fma(mode, x, zero, nzero));
        }
    }
    sort_ref wide(u.mk_float_sort(63, 24), m);
    converted = u.mk_to_fp(wide, rm, lifted);
    check<arena2::fpa_rewriter>(m, u.mk_is_inf(converted), nullptr);
    check<arena2::fpa_rewriter>(m, u.mk_is_normal(converted), nullptr);
}

void fpa_integer_boundaries(ast_manager& m) {
    fpa_util u(m);
    arith_util arith(m);
    expr_ref integer(m.mk_const("fpa_boundary_int", arith.mk_int()), m);
    expr_ref lifted(arith.mk_to_real(integer), m);
    expr_ref_vector modes(m);
    modes.push_back(u.mk_round_nearest_ties_to_even());
    modes.push_back(u.mk_round_nearest_ties_to_away());
    modes.push_back(u.mk_round_toward_positive());
    modes.push_back(u.mk_round_toward_negative());
    modes.push_back(u.mk_round_toward_zero());
    for (auto format : {std::pair{2u, 2u}, std::pair{2u, 5u}, std::pair{3u, 3u}, std::pair{5u, 11u}}) {
        sort_ref s(u.mk_float_sort(format.first, format.second), m);
        for (expr* mode : modes) {
            mpf_rounding_mode rm;
            ENSURE(u.is_rm_numeral(mode, rm));
            expr_ref converted(u.mk_to_fp(s, mode, lifted), m);
            for (auto kind : {OP_FPA_IS_INF, OP_FPA_IS_NORMAL}) {
                expr_ref source(m.mk_app(u.get_family_id(), kind, converted.get()), m), reduced(m);
                arena2::arena_rewriter rewriter(m);
                rewriter(source, reduced);
                ENSURE(reduced != source);
                for (int input : {-65536, -65521, -65520, -65519, -65505, -65504, -17, -16, -15, -14, -4, -3,
                                  -1, 0, 1, 3, 4, 14, 15, 16, 17, 65504, 65505, 65519, 65520, 65521, 65536}) {
                    scoped_mpf value(u.fm());
                    rational rational_input(input);
                    u.fm().set(value, format.first, format.second, rm, rational_input.to_mpq());
                    bool expected = kind == OP_FPA_IS_INF ? u.fm().is_inf(value) : u.fm().is_normal(value);
                    expr_ref numeral(arith.mk_int(input), m), instance(reduced, m);
                    expr_safe_replace substitute(m);
                    substitute.insert(integer, numeral);
                    substitute(instance);
                    th_rewriter reference(m);
                    reference(instance);
                    ENSURE(m.is_true(instance) == expected && m.is_false(instance) != expected);
                }
            }
        }
    }
}

void fpa_rounding_boundaries(ast_manager& m) {
    fpa_util u(m);
    bv_util bv(m);
    arith_util arith(m);
    expr_ref_vector modes(m);
    modes.push_back(u.mk_round_nearest_ties_to_even());
    modes.push_back(u.mk_round_nearest_ties_to_away());
    modes.push_back(u.mk_round_toward_positive());
    modes.push_back(u.mk_round_toward_negative());
    modes.push_back(u.mk_round_toward_zero());
    struct conversion_case {
        int twice;
        bool is_signed;
        int rounded[5];
    };
    conversion_case cases[] = {
        {5, true, {2, 3, 3, 2, 2}},
        {-5, true, {-2, -3, -2, -3, -2}},
        {255, true, {128, 128, 128, 127, 127}},
        {-257, true, {-128, -129, -128, -129, -128}},
        {5, false, {2, 3, 3, 2, 2}},
        {511, false, {256, 256, 256, 255, 255}},
        {-1, false, {0, -1, 0, -1, 0}}
    };
    params_ref hardware;
    hardware.set_bool("hi_fp_unspecified", true);
    expr_ref zero(bv.mk_numeral(rational(0), 8), m);
    for (auto const& test : cases) {
        scoped_mpf value(u.fm());
        rational input(test.twice, 2);
        u.fm().set(value, 8, 24, MPF_ROUND_NEAREST_TEVEN, input.to_mpq());
        expr_ref fp(u.mk_value(value), m);
        for (unsigned i = 0; i < modes.size(); ++i) {
            expr_ref source(test.is_signed ? u.mk_to_sbv(modes.get(i), fp, 8) :
                                            u.mk_to_ubv(modes.get(i), fp, 8), m);
            int rounded = test.rounded[i];
            bool in_range = test.is_signed ? -128 <= rounded && rounded <= 127 :
                                            0 <= rounded && rounded <= 255;
            if (in_range) {
                expr_ref expected(bv.mk_numeral(rational(rounded), 8), m);
                check<arena2::fpa_rewriter>(m, source, expected);
            }
            else {
                check<arena2::fpa_rewriter>(m, source, nullptr);
                check<arena2::fpa_rewriter>(m, source, zero, hardware);
            }
        }
    }
    sort_ref small(u.mk_float_sort(2, 2), m);
    expr_ref input(arith.mk_real(rational(7, 2)), m), infinity(u.mk_pinf(small), m);
    scoped_mpf maximum(u.fm());
    u.fm().set(maximum, 2, 2, 3);
    expr_ref finite(u.mk_value(maximum), m);
    for (unsigned i = 0; i < modes.size(); ++i)
        check<arena2::fpa_rewriter>(m, u.mk_to_fp(small, modes.get(i), input), i < 3 ? infinity : finite);

    expr_ref quarter(arith.mk_real(rational(1, 4)), m), negative_quarter(arith.mk_real(rational(-1, 4)), m);
    expr_ref pzero(u.mk_pzero(small), m), nzero(u.mk_nzero(small), m);
    scoped_mpf subnormal(u.fm());
    rational half_value(1, 2);
    u.fm().set(subnormal, 2, 2, MPF_ROUND_NEAREST_TEVEN, half_value.to_mpq());
    expr_ref positive_half(u.mk_value(subnormal), m);
    u.fm().neg(subnormal, subnormal);
    expr_ref negative_half(u.mk_value(subnormal), m);
    for (unsigned i = 0; i < modes.size(); ++i) {
        check<arena2::fpa_rewriter>(m, u.mk_to_fp(small, modes.get(i), quarter),
                                  i == 1 || i == 2 ? positive_half : pzero);
        check<arena2::fpa_rewriter>(m, u.mk_to_fp(small, modes.get(i), negative_quarter),
                                  i == 1 || i == 3 ? negative_half : nzero);
    }

    sort_ref single(u.mk_float_sort(8, 24), m);
    sort_ref half(u.mk_float_sort(5, 11), m);
    scoped_mpf precise(u.fm()), down(u.fm()), up(u.fm());
    u.fm().set(precise, 8, 24, 2049);
    u.fm().set(down, 5, 11, 2048);
    u.fm().set(up, 5, 11, 2050);
    expr_ref precise_value(u.mk_value(precise), m), down_value(u.mk_value(down), m), up_value(u.mk_value(up), m);
    for (unsigned i = 0; i < modes.size(); ++i)
        check<arena2::fpa_rewriter>(m, u.mk_to_fp(half, modes.get(i), precise_value),
                                  i == 1 || i == 2 ? up_value : down_value);
    expr_ref sign(bv.mk_numeral(rational(1), 1), m), exponent(bv.mk_numeral(rational(127), 8), m);
    expr_ref significand(bv.mk_numeral(rational(0), 23), m);
    scoped_mpf negative(u.fm());
    u.fm().set(negative, 8, 24, -1);
    expr_ref expected(u.mk_value(negative), m);
    check<arena2::fpa_rewriter>(m, u.mk_to_fp(single, sign, exponent, significand), expected);
}

void fpa_fallback_rules(ast_manager& m) {
    fpa_util u(m);
    arith_util arith(m);
    sort_ref s(u.mk_float_sort(8, 24), m);
    expr_ref x(m.mk_const("fpa_fallback_x", s), m), y(m.mk_const("fpa_fallback_y", s), m);
    expr_ref rm(u.mk_round_nearest_ties_to_even(), m), unknown(m.mk_const("fpa_fallback_rm", u.mk_rm_sort()), m);
    expr_ref real(m.mk_const("fpa_fallback_real", arith.mk_real()), m);
    expr_ref c(m.mk_const("fpa_fallback_condition", m.mk_bool_sort()), m);
    expr_ref pzero(u.mk_pzero(s), m), nzero(u.mk_nzero(s), m), nan(u.mk_nan(s), m);
    expr_ref_vector sources(m);
    sources.push_back(u.mk_to_fp(s, unknown, real));
    sources.push_back(u.mk_to_sbv(rm, nan, 8));
    sources.push_back(u.mk_is_inf(u.mk_to_fp(s, rm, real)));
    sources.push_back(u.mk_is_normal(u.mk_to_fp(s, rm, real)));
    sources.push_back(u.mk_is_nan(m.mk_ite(c, nan, x)));
    sources.push_back(u.mk_float_eq(x, x));
    sources.push_back(u.mk_div(rm, x, x));
    sources.push_back(u.mk_mul(rm, x, pzero));
    sources.push_back(u.mk_fma(rm, x, y, x));
    sources.push_back(u.mk_min(pzero, nzero));
    sources.push_back(u.mk_max(nzero, pzero));
    for (expr* source : sources) {
        check<arena2::fpa_rewriter>(m, source, nullptr);
        arena2::arena_rewriter rewriter(m);
        expr_ref after(m);
        proof_ref proof(m);
        rewriter(source, after, proof);
        if (after != source)
            std::cerr << "FP fallback: " << mk_pp(source, m) << " -> " << mk_pp(after, m) << '\n';
        ENSURE(after == source);
        if (m.proofs_enabled()) {
            ENSURE(m.is_reflexivity(proof));
            ENSURE(m.get_fact(proof) == m.mk_eq(source, source));
        }
    }
}

void factor_rules(ast_manager& m) {
    arith_util arith(m);
    ::factor_rewriter reference(m);
    auto port = [&](expr* source) {
        expr_ref before(source, m), expected(m);
        auto* app = to_app(before);
        ENSURE(reference.mk_app_core(app->get_decl(), app->get_num_args(), app->get_args(), expected) != BR_FAILED);
        check<arena2::factor_rewriter>(m, before, expected, params_ref(), false);
    };
    for (bool integer : {false, true}) {
        sort* s = integer ? arith.mk_int() : arith.mk_real();
        expr_ref x(m.mk_const("factor_x", s), m), y(m.mk_const("factor_y", s), m);
        expr_ref z(m.mk_const("factor_z", s), m), zero(arith.mk_numeral(rational(0), s), m);
        expr_ref minus_two(arith.mk_numeral(rational(-2), s), m);
        expr_ref xx(arith.mk_mul(x, x), m), xy(arith.mk_mul(x, y), m), xz(arith.mk_mul(x, z), m);
        expr_ref xxy(arith.mk_mul(xx, y), m), sum(arith.mk_add(xy, xz), m);
        expr_ref negative(arith.mk_mul(minus_two, xy), m);
        port(m.mk_eq(xy, zero));
        port(m.mk_eq(sum, zero));
        port(m.mk_eq(xy, xz));
        port(m.mk_eq(xy, xy));
        expr_ref difference(arith.mk_sub(sum, xy), m), negated(arith.mk_uminus(difference), m);
        port(m.mk_eq(negated, zero));
        for (auto kind : {OP_LE, OP_GE, OP_LT, OP_GT}) {
            port(m.mk_app(arith.get_family_id(), kind, xx.get(), zero.get()));
            port(m.mk_app(arith.get_family_id(), kind, xxy.get(), zero.get()));
            port(m.mk_app(arith.get_family_id(), kind, sum.get(), zero.get()));
            port(m.mk_app(arith.get_family_id(), kind, xy.get(), xz.get()));
            port(m.mk_app(arith.get_family_id(), kind, negative.get(), zero.get()));
        }
        check<arena2::factor_rewriter>(m, arith.mk_le(x, zero), nullptr);
        expr_ref unmatched(arith.mk_add(x, y), m);
        check<arena2::factor_rewriter>(m, m.mk_eq(unmatched, z), nullptr);
        check<arena2::factor_rewriter>(m, arith.mk_mul(x, y), nullptr);
        check<arena2::factor_rewriter>(m, arith.mk_lt(zero, zero), m.mk_false());
        check<arena2::factor_rewriter>(m, arith.mk_le(zero, zero), m.mk_true());
    }
    expr_ref p(m.mk_const("factor_p", m.mk_bool_sort()), m), q(m.mk_const("factor_q", m.mk_bool_sort()), m);
    check<arena2::factor_rewriter>(m, m.mk_eq(p, q), nullptr);
}

void dl_rules(ast_manager& m) {
    datalog::dl_decl_util u(m);
    sort_ref s(u.mk_sort(symbol("arena_domain"), 4), m);
    expr_ref zero(u.mk_numeral(0, s), m), one(u.mk_numeral(1, s), m), three(u.mk_numeral(3, s), m);
    expr_ref x(m.mk_const("fd_x", s), m), y(m.mk_const("fd_y", s), m);
    check<arena2::dl_rewriter>(m, u.mk_lt(one, three), m.mk_true());
    check<arena2::dl_rewriter>(m, u.mk_lt(x, x), m.mk_false());
    check<arena2::dl_rewriter>(m, u.mk_lt(x, zero), m.mk_false());
    check<arena2::dl_rewriter>(m, u.mk_lt(zero, x), m.mk_not(m.mk_eq(zero, x)));
    check<arena2::dl_rewriter>(m, m.mk_eq(one, three), m.mk_false());
    check<arena2::dl_rewriter>(m, u.mk_lt(x, y), nullptr);
}

void pb_rules(ast_manager& m) {
    pb_util u(m);
    expr_ref p(m.mk_const("pb_p", m.mk_bool_sort()), m), q(m.mk_const("pb_q", m.mk_bool_sort()), m);
    expr_ref yes(m.mk_true(), m), no(m.mk_false(), m);
    expr* args[] = {yes, no, p};
    check<arena2::pb_rewriter>(m, u.mk_at_most_k(3, args, 1), m.mk_not(p));
    check<arena2::pb_rewriter>(m, u.mk_at_least_k(3, args, 2), p);
    check<arena2::pb_rewriter>(m, u.mk_at_least_k(3, args, 4), no);
    check<arena2::pb_rewriter>(m, u.mk_at_most_k(3, args, 3), yes);
    expr* weighted[] = {p, q};
    rational coeffs[] = {rational(-2), rational(3)};
    check<arena2::pb_rewriter>(m, u.mk_le(2, coeffs, weighted, rational(-3)), no);
    check<arena2::pb_rewriter>(m, u.mk_ge(2, coeffs, weighted, rational(-2)), yes);
    expr* single[] = {p};
    rational negative[] = {rational(-2)};
    check<arena2::pb_rewriter>(m, u.mk_eq(1, negative, single, rational(-2)), p);
    expr* residual_args[] = {yes, p, q};
    expr_ref not_p(m.mk_not(p), m), not_q(m.mk_not(q), m);
    expr* variables[] = {not_p, not_q};
    check<arena2::pb_rewriter>(m, u.mk_at_most_k(3, residual_args, 2),
        m.mk_or(2, variables));
    expr* mixed[] = {not_q, p};
    check<arena2::pb_rewriter>(m, u.mk_le(2, coeffs, weighted, rational(1)),
        m.mk_or(2, mixed));
}

void ff_rules(ast_manager& m) {
    ff_util u(m);
    sort_ref s(u.mk_sort(rational(7)), m);
    expr_ref x(m.mk_const("ff_x", s), m), y(m.mk_const("ff_y", s), m);
    expr_ref zero(u.mk_numeral(rational(0), s), m), one(u.mk_numeral(rational(1), s), m);
    expr_ref three(u.mk_numeral(rational(3), s), m), five(u.mk_numeral(rational(5), s), m), six(u.mk_numeral(rational(6), s), m);
    check<arena2::ff_rewriter>(m, u.mk_add(five, five), three);
    check<arena2::ff_rewriter>(m, u.mk_mul(three, five), one);
    check<arena2::ff_rewriter>(m, u.mk_neg(one), six);
    check<arena2::ff_rewriter>(m, u.mk_neg(u.mk_neg(x)), x);
    check<arena2::ff_rewriter>(m, u.mk_add(x, zero), x);
    check<arena2::ff_rewriter>(m, u.mk_mul(x, one), x);
    check<arena2::ff_rewriter>(m, u.mk_mul(x, zero), zero);
    expr* bits[] = {one, zero, one};
    check<arena2::ff_rewriter>(m, u.mk_bitsum(3, bits), five);
    check<arena2::ff_rewriter>(m, m.mk_eq(one, six), m.mk_false());
    check<arena2::ff_rewriter>(m, u.mk_add(x, y), nullptr);
    expr* unknown_bits[] = {one, x, zero};
    check<arena2::ff_rewriter>(m, u.mk_bitsum(3, unknown_bits), nullptr);
    check<arena2::ff_rewriter>(m, m.mk_eq(u.mk_mul(x, y), u.mk_mul(x, one)), nullptr);
}

void finite_set_rules(ast_manager& m) {
    finite_set_util u(m);
    arith_util ar(m);
    sort_ref s(u.mk_finite_set_sort(ar.mk_int()), m);
    expr_ref x(m.mk_const("set_x", s), m), y(m.mk_const("set_y", s), m);
    expr_ref one(ar.mk_int(1), m), two(ar.mk_int(2), m), empty(u.mk_empty(s), m), single(u.mk_singleton(one), m);
    check<arena2::finite_set_rewriter>(m, u.mk_union(x, empty), x);
    check<arena2::finite_set_rewriter>(m, u.mk_intersect(x, empty), empty);
    check<arena2::finite_set_rewriter>(m, u.mk_difference(x, x), empty);
    check<arena2::finite_set_rewriter>(m, u.mk_union(x, u.mk_intersect(x, y)), x);
    check<arena2::finite_set_rewriter>(m, u.mk_in(one, empty), m.mk_false());
    check<arena2::finite_set_rewriter>(m, u.mk_in(one, single), m.mk_eq(one, one));
    check<arena2::finite_set_rewriter>(m, u.mk_size(single), one);
    check<arena2::finite_set_rewriter>(m, u.mk_size(empty), ar.mk_int(0));
    check<arena2::finite_set_rewriter>(m, m.mk_eq(single, u.mk_singleton(two)), m.mk_eq(one, two));
    check<arena2::finite_set_rewriter>(m, m.mk_eq(single, empty), m.mk_false());
    check<arena2::finite_set_rewriter>(m, u.mk_subset(empty, x), m.mk_true());
    array_util arrays(m);
    sort_ref map_sort(arrays.mk_array_sort(ar.mk_int(), ar.mk_int()), m);
    sort_ref predicate_sort(arrays.mk_array_sort(ar.mk_int(), m.mk_bool_sort()), m);
    expr_ref map(m.mk_const("set_map", map_sort), m), predicate(m.mk_const("set_predicate", predicate_sort), m);
    check<arena2::finite_set_rewriter>(m, u.mk_map(map, empty), empty);
    check<arena2::finite_set_rewriter>(m, u.mk_map(map, single), u.mk_singleton(arrays.mk_select(map, one)));
    check<arena2::finite_set_rewriter>(m, u.mk_filter(predicate, single),
        m.mk_ite(arrays.mk_select(predicate, one), single, empty));
    expr_ref range(u.mk_range(one, two), m);
    expr_ref inclusive(ar.mk_add(ar.mk_sub(two, one), ar.mk_int(1)), m);
    check<arena2::finite_set_rewriter>(m, u.mk_size(range), m.mk_ite(ar.mk_le(one, two), inclusive, ar.mk_int(0)));
    check<arena2::finite_set_rewriter>(m, u.mk_range(two, one), nullptr);
    check<arena2::finite_set_rewriter>(m, u.mk_union(x, y), nullptr);
    check<arena2::finite_set_rewriter>(m, u.mk_in(one, x), nullptr);
}

void datatype_rules(ast_manager& m) {
    datatype::util u(m);
    arith_util ar(m);
    func_decl_ref cons(m), is_cons(m), head(m), tail(m), nil(m), is_nil(m);
    sort_ref list = u.mk_list_datatype(ar.mk_int(), symbol("arena_list"), cons, is_cons, head, tail, nil, is_nil);
    expr_ref one(ar.mk_int(1), m), two(ar.mk_int(2), m), empty(m.mk_const(nil), m);
    expr_ref a(m.mk_app(cons.get(), one.get(), empty.get()), m), c(m.mk_app(cons.get(), two.get(), empty.get()), m);
    check<arena2::datatype_rewriter>(m, m.mk_app(head.get(), a.get()), one);
    check<arena2::datatype_rewriter>(m, m.mk_app(tail.get(), a.get()), empty);
    check<arena2::datatype_rewriter>(m, m.mk_app(is_cons.get(), a.get()), m.mk_true());
    check<arena2::datatype_rewriter>(m, m.mk_app(is_nil.get(), a.get()), m.mk_false());
    check<arena2::datatype_rewriter>(m, m.mk_eq(a, empty), m.mk_false());
    check<arena2::datatype_rewriter>(m, m.mk_eq(a, c), m.mk_false());
    expr_ref x(m.mk_const("arena_list_x", ar.mk_int()), m);
    expr_ref symbolic(m.mk_app(cons.get(), x.get(), empty.get()), m);
    expr* eqs[] = {m.mk_eq(one, x), m.mk_eq(empty, empty)};
    check<arena2::datatype_rewriter>(m, m.mk_eq(a, symbolic), m.mk_and(eqs[0], eqs[1]));
    parameter update(head.get());
    expr* update_args[] = {a, two};
    check<arena2::datatype_rewriter>(m, m.mk_app(u.get_family_id(), OP_DT_UPDATE_FIELD, 1, &update, 2, update_args), c);
    update_args[0] = empty;
    check<arena2::datatype_rewriter>(m, m.mk_app(u.get_family_id(), OP_DT_UPDATE_FIELD, 1, &update, 2, update_args), empty);
    check<arena2::datatype_rewriter>(m, m.mk_app(head.get(), empty.get()), nullptr);
    check<arena2::datatype_rewriter>(m, a, nullptr);
}

// More than eight symbolic operands use the hashed candidate filter in bitwise.
void wide_bitwise_rules(ast_manager& m) {
    bv_util bv(m);
    sort* s = bv.mk_sort(8);
    expr_ref_vector xs(m);
    for (unsigned i = 0; i < 10; ++i) xs.push_back(m.mk_const(symbol(("wide_x" + std::to_string(i)).c_str()), s));
    auto with = [&](expr* extra) {
        ptr_vector<expr> args(xs.size(), xs.data());
        args.push_back(extra);
        return args;
    };
    auto without = [&](unsigned skip) {
        ptr_vector<expr> args;
        for (unsigned i = 0; i < xs.size(); ++i) if (i != skip) args.push_back(xs.get(i));
        return args;
    };
    auto app = [&](decl_kind k, ptr_vector<expr> const& args) {
        return expr_ref(m.mk_app(bv.get_fid(), k, args.size(), args.data()), m);
    };
    expr_ref not3(bv.mk_bv_not(xs.get(3)), m), not4(bv.mk_bv_not(xs.get(4)), m);
    check<arena2::bv_rewriter>(m, app(OP_BAND, with(not3)), bv.mk_numeral(rational(0), 8));
    check<arena2::bv_rewriter>(m, app(OP_BOR, with(not3)), bv.mk_numeral(rational(255), 8));
    check<arena2::bv_rewriter>(m, app(OP_BOR, with(xs.get(2))), app(OP_BOR, without(10)), params_ref(), false);
    check<arena2::bv_rewriter>(m, app(OP_BXOR, with(xs.get(4))), app(OP_BXOR, without(4)), params_ref(), false);
    expr_ref complemented(bv.mk_bv_not(app(OP_BXOR, without(4))), m);
    check<arena2::bv_rewriter>(m, app(OP_BXOR, with(not4)), complemented, params_ref(), false);
}

void distinct_values(ast_manager& m) {
    datatype_util dt(m);
    arith_util ar(m);
    seq_util seq(m);
    array_util arrays(m);
    finite_set_util sets(m);
    func_decl_ref cons(m), is_cons(m), head(m), tail(m), nil(m), is_nil(m);
    sort_ref list = dt.mk_list_datatype(ar.mk_int(), symbol("arena_distinct_list"), cons, is_cons, head, tail, nil, is_nil);
    expr_ref one(ar.mk_int(1), m), two(ar.mk_int(2), m), x(m.mk_const("distinct_x", ar.mk_int()), m);
    expr_ref y(m.mk_const("distinct_y", ar.mk_int()), m), empty(m.mk_const(nil), m);
    expr_ref first(m.mk_app(cons.get(), x.get(), empty.get()), m);
    expr_ref second(m.mk_app(cons.get(), y.get(), empty.get()), m);
    expr_ref longer(m.mk_app(cons.get(), y.get(), second.get()), m);
    expr_ref v1(m.mk_app(cons.get(), one.get(), empty.get()), m);
    expr_ref v2(m.mk_app(cons.get(), two.get(), empty.get()), m);
    expr_ref s1(seq.str.mk_string(zstring("a")), m), s2(seq.str.mk_string(zstring("b")), m);
    expr_ref unit1(seq.str.mk_unit(v1), m), unit2(seq.str.mk_unit(v2), m);
    expr_ref empty_seq(seq.str.mk_empty(unit1->get_sort()), m);
    expr_ref singleton1(sets.mk_singleton(v1), m), singleton2(sets.mk_singleton(v2), m);
    expr_ref empty_set(sets.mk_empty(singleton1->get_sort()), m);
    sort_ref array_sort(arrays.mk_array_sort(list, ar.mk_int()), m);
    expr_ref constant1(arrays.mk_const_array(array_sort, one), m), constant2(arrays.mk_const_array(array_sort, two), m);
    func_decl_ref function(m.mk_func_decl(symbol("distinct_f"), ar.mk_int(), ar.mk_int()), m);
    expr_ref f1(m.mk_app(function, one.get()), m), f2(m.mk_app(function, two.get()), m);
    arena2::rewrite_arena a(m);
    arena2::rewrite_builder b(a);
    arena2::rewrite_arena_bridge bridge(a);
    arena2::rewrite_arena::statistics stats;
    a.set_statistics(&stats);
    auto verify = [&](expr* lhs, expr* rhs, bool distinct) {
        auto left = bridge.import_expr(lhs), right = bridge.import_expr(rhs);
        stats = {};
        ENSURE(b.distinct(left, right) == distinct && b.distinct(right, left) == distinct);
        ENSURE(stats.import_visits == 0 && stats.export_visits == 0 && stats.materializations == 0);
        if (distinct) {
            expr_ref equality(m.mk_eq(lhs, rhs), m), disequality(m.mk_not(equality), m);
            valid(m, disequality, params_ref());
        }
    };
    verify(one, two, true);
    verify(s1, s2, true);
    verify(empty, first, true);
    verify(first, longer, true);
    verify(v1, v2, true);
    verify(unit1, unit2, true);
    verify(empty_seq, unit1, true);
    verify(singleton1, singleton2, true);
    verify(empty_set, singleton1, true);
    verify(constant1, constant2, true);
    verify(first, second, false);
    verify(f1, f2, false);
    verify(x, y, false);
    verify(first, first, false);
    verify(one, empty, false);
    auto left = bridge.import_expr(first), right = bridge.import_expr(v2);
    auto variable = bridge.import_expr(x), value = bridge.import_expr(one), same = bridge.import_expr(two);
    auto mark = a.mark();
    a.replace(variable, value, symbol("test.distinct"));
    ENSURE(b.distinct(left, right));
    a.rollback(mark);
    ENSURE(!b.distinct(left, right));
    a.replace(variable, same, symbol("test.equal"));
    ENSURE(!b.distinct(left, right));
    a.rollback(mark);
    for (unsigned i = 0; i < 128; ++i) {
        left = b.mk_app(cons, {variable, left});
        right = b.mk_app(cons, {variable, right});
    }
    bool canceled = false;
    {
        scoped_rlimit limit(m.limit(), 1);
        try { b.distinct(left, right); }
        catch (rewriter_exception const&) { canceled = true; }
    }
    ENSURE(canceled && !b.distinct(left, right));
    a.set_statistics(nullptr);

    expr_ref base(m.mk_const("distinct_array", array_sort), m);
    expr* store_args[] = {base, first, one};
    expr_ref stored(arrays.mk_store(3, store_args), m);
    expr_ref read(arrays.mk_select(stored, longer), m), fallback(arrays.mk_select(base, longer), m);
    params_ref params;
    params.set_bool("expand_select_store", false);
    check<arena2::array_rewriter>(m, read, fallback, params);
    read = arrays.mk_select(stored, empty);
    fallback = arrays.mk_select(base, empty);
    check<arena2::array_rewriter>(m, read, fallback, params);
    read = arrays.mk_select(stored, second);
    check<arena2::array_rewriter>(m, read, nullptr, params);
    expr* distinct_args[] = {empty, first, longer};
    expr_ref distinct(m.mk_distinct(3, distinct_args), m);
    check<arena2::basic_rewriter>(m, distinct, m.mk_true());
    distinct_args[2] = second;
    distinct = m.mk_distinct(3, distinct_args);
    check<arena2::basic_rewriter>(m, distinct, nullptr);
}

void recfun_rules(ast_manager& m) {
    recfun::util u(m);
    recfun_replace replace(m);
    arith_util ar(m);
    sort* domain[] = {ar.mk_int(), ar.mk_int()};
    auto definition = u.get_plugin().mk_def(symbol("arena_second"), 2, domain, ar.mk_int(), false);
    var_ref x(m.mk_var(0, ar.mk_int()), m), y(m.mk_var(1, ar.mk_int()), m);
    var* variables[] = {y, x};
    u.get_plugin().set_definition(replace, definition, true, 2, variables, x);
    expr_ref one(ar.mk_int(1), m), two(ar.mk_int(2), m);
    auto* f = definition.get_def()->get_decl();
    // De Bruijn index zero denotes the last declaration argument.
    check<arena2::recfun_rewriter>(m, m.mk_app(f, one, two), two);
    params_ref disabled;
    disabled.set_uint("max_recfun_unfoldings", 0);
    check<arena2::recfun_rewriter>(m, m.mk_app(f, one, two), nullptr, disabled);
    auto missing = u.get_plugin().mk_def(symbol("arena_missing"), 1, domain, ar.mk_int(), false);
    check<arena2::recfun_rewriter>(m, m.mk_app(missing.get_def()->get_decl(), one), nullptr);

    auto recursive = u.get_plugin().mk_def(symbol("arena_countdown"), 1, domain, ar.mk_int(), false);
    func_decl* countdown = recursive.get_def()->get_decl();
    expr_ref zero(ar.mk_int(0), m), smaller(ar.mk_sub(x, one), m);
    expr_ref body(m.mk_ite(ar.mk_le(x, zero), zero, m.mk_app(countdown, smaller)), m);
    var* variable[] = {x};
    u.get_plugin().set_definition(replace, recursive, true, 1, variable, body);
    expr_ref call(m.mk_app(countdown, one), m);
    expr_ref expected(m.mk_ite(ar.mk_le(one, zero), zero, m.mk_app(countdown, ar.mk_sub(one, one))), m);
    check<arena2::recfun_rewriter>(m, call, expected);
    expr_ref symbolic(m.mk_const("recfun_symbolic", ar.mk_int()), m);
    check<arena2::recfun_rewriter>(m, m.mk_app(countdown, symbolic), nullptr);

    arena2::rewrite_arena a(m);
    arena2::rewrite_builder builder(a);
    arena2::rewrite_arena_bridge bridge(a);
    params_ref bounded;
    bounded.set_uint("max_recfun_unfoldings", 1);
    arena2::recfun_rewriter native(builder, bounded);
    ENSURE(!native.prepare(bridge));
    auto input = bridge.import_expr(call);
    auto mark = a.mark();
    arena2::node_id result;
    ENSURE(native.reduce(input, result).first != BR_FAILED);
    ENSURE(native.reduce(input, result).first == BR_FAILED);
    a.rollback(mark);
    ENSURE(!native.prepare(bridge));
    ENSURE(native.reduce(input, result).first != BR_FAILED);

    auto late = u.get_plugin().mk_def(symbol("arena_late"), 1, domain, ar.mk_int(), false);
    u.get_plugin().set_definition(replace, late, true, 1, variable, x);
    expr_ref late_call(m.mk_app(late.get_def()->get_decl(), one), m);
    auto late_input = bridge.import_expr(late_call);
    ENSURE(native.reduce(late_input, result).first == BR_FAILED);
    ENSURE(native.prepare(bridge));
    ENSURE(native.reduce(late_input, result).first != BR_FAILED);
    ENSURE(bridge.export_expr(result) == one);
    ENSURE(!native.prepare(bridge));
    ENSURE(native.reduce(late_input, result).first != BR_FAILED);

    u.get_plugin().set_definition(replace, missing, true, 1, variable, two);
    auto completed = bridge.import_expr(m.mk_app(missing.get_def()->get_decl(), one));
    ENSURE(native.prepare(bridge));
    ENSURE(native.reduce(completed, result).first != BR_FAILED);
    ENSURE(bridge.export_expr(result) == two);
    ENSURE(!native.prepare(bridge));

    u.get_plugin().erase_def(late.get_def()->get_decl());
    ENSURE(native.prepare(bridge));
    ENSURE(native.reduce(late_input, result).first == BR_FAILED);
    ENSURE(!native.prepare(bridge));

    auto quantified = u.get_plugin().mk_def(symbol("arena_quantified"), 1, domain, m.mk_bool_sort(), false);
    sort* bool_sort = m.mk_bool_sort();
    symbol bound_name("b");
    expr_ref bound(m.mk_var(0, bool_sort), m);
    expr_ref quantified_body(m.mk_forall(1, &bool_sort, &bound_name, m.mk_or(bound, m.mk_not(bound))), m);
    u.get_plugin().set_definition(replace, quantified, true, 1, variable, quantified_body);
    check<arena2::recfun_rewriter>(m, m.mk_app(quantified.get_def()->get_decl(), one), nullptr);
    // Definitions are compiled on first reduction; an interrupted compilation is not
    // cached and is retried without another refresh.
    ENSURE(native.prepare(bridge));
    bool interrupted = false;
    {
        scoped_rlimit limit(m.limit(), 2);
        try { native.reduce(input, result); }
        catch (rewriter_exception const&) { interrupted = true; }
    }
    ENSURE(interrupted);
    ENSURE(native.reduce(input, result).first != BR_FAILED);
    u.get_plugin().erase_def(quantified.get_def()->get_decl());
    ENSURE(native.prepare(bridge));
    ENSURE(!native.prepare(bridge));
}

void recfun_cache_context(ast_manager& m) {
    recfun::util u(m);
    recfun_replace replace(m);
    arith_util ar(m);
    sort* domain[] = {ar.mk_int()};
    auto definition = u.get_plugin().mk_def(symbol("arena_cached_definition"), 1, domain, ar.mk_int(), false);
    func_decl* f = definition.get_def()->get_decl();
    expr_ref one(ar.mk_int(1), m), two(ar.mk_int(2), m), source(m.mk_app(f, one), m), result(m);
    params_ref params;
    params.set_bool("cache_all", true);
    arena2::arena_rewriter rewrite(m, params);
    rewrite(source, result);
    ENSURE(result == source && rewrite.get_cache_size() > 0);
    rewrite(source, result);
    ENSURE(result == source && rewrite.get_num_steps() == 0);

    var_ref x(m.mk_var(0, ar.mk_int()), m);
    var* variables[] = {x};
    expr_ref body(ar.mk_add(x, one), m);
    u.get_plugin().set_definition(replace, definition, true, 1, variables, body);
    rewrite(source, result);
    ENSURE(result == two && rewrite.get_num_steps() > 0);
    rewrite(source, result);
    ENSURE(result == two && rewrite.get_num_steps() == 0);

    u.get_plugin().erase_def(f);
    rewrite(source, result);
    ENSURE(result == source);
    rewrite(source, result);
    ENSURE(result == source && rewrite.get_num_steps() == 0);
}
}

void tst_arena2_theory_plugins() {
    for (auto mode : {PGM_DISABLED, PGM_ENABLED}) {
        ast_manager m(ast_config{mode});
        reg_decl_plugins(m);
        fpa_rules(m); dl_rules(m); pb_rules(m); ff_rules(m);
        arithmetic_equality_isolation(m);
        finite_set_rules(m); datatype_rules(m); distinct_values(m); wide_bitwise_rules(m); recfun_rules(m); recfun_cache_context(m);
    }
}

void tst_arena2_fpa_rewriter() {
    for (auto mode : {PGM_DISABLED, PGM_ENABLED}) {
        ast_manager m(ast_config{mode});
        reg_decl_plugins(m);
        fpa_rules(m);
        fpa_conversion_rules(m);
        fpa_symbolic_rules(m);
        fpa_integer_boundaries(m);
        fpa_rounding_boundaries(m);
        fpa_fallback_rules(m);
    }
}

void tst_arena2_factor_rewriter() {
    for (auto mode : {PGM_DISABLED, PGM_ENABLED}) {
        ast_manager m(ast_config{mode});
        reg_decl_plugins(m);
        factor_rules(m);
    }
}
