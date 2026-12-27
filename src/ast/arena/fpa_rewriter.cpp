/*++
Copyright (c) 2026 Microsoft Corporation
--*/
#include "ast/arena/fpa_rewriter.h"
#include "params/fpa_rewriter_params.hpp"

namespace arena {
bool fpa_rewriter::literal(node_id n, mpf& value) {
    if (b.a.get_kind(n) != AST_APP || b.a.get_decl(n)->get_family_id() != get_family_id() ||
        !u.is_float(b.a.get_sort(n))) return false;
    auto* f = b.a.get_decl(n);
    auto& fm = u.fm();
    unsigned e = u.get_ebits(b.a.get_sort(n)), s = u.get_sbits(b.a.get_sort(n));
    if (s > 0xffffu) return false;
    switch (f->get_decl_kind()) {
    case OP_FPA_NUM: fm.set(value, u.plugin().get_value(f->get_parameter(0).get_ext_id())); return true;
    case OP_FPA_NAN: fm.mk_nan(e, s, value); return true;
    case OP_FPA_PLUS_INF: fm.mk_pinf(e, s, value); return true;
    case OP_FPA_MINUS_INF: fm.mk_ninf(e, s, value); return true;
    case OP_FPA_PLUS_ZERO: fm.mk_pzero(e, s, value); return true;
    case OP_FPA_MINUS_ZERO: fm.mk_nzero(e, s, value); return true;
    default: return false;
    }
}

bool fpa_rewriter::rounding(node_id n, mpf_rounding_mode& value) const {
    if (b.a.get_kind(n) != AST_APP || b.a.get_decl(n)->get_family_id() != get_family_id()) return false;
    switch (b.a.get_decl(n)->get_decl_kind()) {
    case OP_FPA_RM_NEAREST_TIES_TO_EVEN: value = MPF_ROUND_NEAREST_TEVEN; return true;
    case OP_FPA_RM_NEAREST_TIES_TO_AWAY: value = MPF_ROUND_NEAREST_TAWAY; return true;
    case OP_FPA_RM_TOWARD_POSITIVE: value = MPF_ROUND_TOWARD_POSITIVE; return true;
    case OP_FPA_RM_TOWARD_NEGATIVE: value = MPF_ROUND_TOWARD_NEGATIVE; return true;
    case OP_FPA_RM_TOWARD_ZERO: value = MPF_ROUND_TOWARD_ZERO; return true;
    default: return false;
    }
}

node_id fpa_rewriter::number(mpf const& value) {
    func_decl_ref f(u.plugin().mk_numeral_decl(value), b.m);
    return b.mk_app(f, {});
}

node_id fpa_rewriter::special(decl_kind kind, sort* s) {
    return b.mk(get_family_id(), kind, {}, s->get_num_parameters(), s->get_parameters());
}

br_status fpa_rewriter::to_fp(node_id n, node_id& result) {
    auto args = b.args_view(n);
    auto* s = b.a.get_sort(n);
    unsigned ebits = u.get_ebits(s), sbits = u.get_sbits(s);
    if (sbits > 0xffffu) return BR_FAILED;
    auto& fm = u.fm();
    scoped_mpf value(fm), converted(fm);
    rational first, second;
    mpf_rounding_mode rm;
    if (args.size() == 1) {
        if (!b.bv_numeral(args[0], first)) return BR_FAILED;
        auto& zm = fm.mpz_manager();
        scoped_mpz bits(zm), significand(zm), exponent(zm);
        bits = first.to_mpq().numerator();
        zm.rem(bits, fm.m_powers2(sbits - 1), significand);
        zm.div(bits, fm.m_powers2(sbits - 1), bits);
        zm.rem(bits, fm.m_powers2(ebits), exponent);
        zm.div(bits, fm.m_powers2(ebits), bits);
        if (!zm.is_int64(exponent)) return BR_FAILED;
        fm.set(converted, ebits, sbits, !zm.is_zero(bits),
               fm.unbias_exp(ebits, zm.get_int64(exponent)), significand);
    }
    else if (args.size() == 2) {
        if (!rounding(args[0], rm)) return BR_FAILED;
        bool is_unsigned = b.a.get_decl(n)->get_decl_kind() == OP_FPA_TO_FP_UNSIGNED;
        if (b.bv_numeral(args[1], first)) {
            if (!is_unsigned)
                first = b.bv.norm(first, b.bv.get_bv_size(b.a.get_sort(args[1])), true);
            fm.set(converted, ebits, sbits, rm, first.to_mpq());
        }
        else if (is_unsigned) return BR_FAILED;
        else if (b.numeral(args[1], first))
            fm.set(converted, ebits, sbits, rm, first.to_mpq());
        else if (literal(args[1], value))
            fm.set(converted, ebits, sbits, rm, value);
        else return BR_FAILED;
    }
    else if (args.size() == 3 && rounding(args[0], rm) &&
             b.numeral(args[1], first) && b.numeral(args[2], second)) {
        if (b.arith.is_int(b.a.get_sort(args[1])))
            fm.set(converted, ebits, sbits, rm, first.to_mpq().numerator(), second.to_mpq());
        else
            fm.set(converted, ebits, sbits, rm, second.to_mpq().numerator(), first.to_mpq());
    }
    else return BR_FAILED;
    result = number(converted);
    return BR_DONE;
}

br_status fpa_rewriter::to_bv(node_id n, bool is_signed, node_id& result) {
    auto args = b.args_view(n);
    auto& fm = u.fm();
    scoped_mpf value(fm);
    mpf_rounding_mode rm;
    if (!rounding(args[0], rm) || !literal(args[1], value)) return BR_FAILED;
    unsigned width = b.bv.get_bv_size(b.a.get_sort(n));
    auto unspecified = [&]() {
        if (!fpa_params().hi_fp_unspecified()) return BR_FAILED;
        result = b.bv_number(rational(0), width);
        return BR_DONE;
    };
    if (fm.is_nan(value) || fm.is_inf(value) || fm.exp(value) >= static_cast<mpf_exp_t>(width))
        return unspecified();
    scoped_mpq integer(fm.mpq_manager());
    fm.to_sbv_mpq(rm, value, integer);
    rational rounded(integer), lower(0), upper(fm.m_powers2.m1(width));
    if (is_signed) {
        lower = -rational(fm.m_powers2(width - 1));
        upper = rational(fm.m_powers2.m1(width - 1));
    }
    if (rounded < lower || rounded > upper) return unspecified();
    result = b.bv_number(rounded, width);
    return BR_DONE;
}

node_id fpa_rewriter::integer_overflow(mpf_rounding_mode rm, sort* s, node_id integer) {
    auto& fm = u.fm();
    unsigned ebits = u.get_ebits(s), sbits = u.get_sbits(s);
    if (sbits > 0xffffu) return {};
    mpf_exp_t max_exp = fm.mk_max_exp(ebits);
    auto bound = [&](decl_kind kind, rational const& value) {
        auto numeral = b.number(value, b.arith.mk_int());
        return b.mk_arith(kind, {integer, numeral});
    };
    auto magnitude = [&](rational const& value) {
        auto positive = bound(OP_GE, value);
        auto negative = bound(OP_LE, -value);
        return b.mk_basic(OP_OR, {positive, negative});
    };
    if (static_cast<mpf_exp_t>(sbits) > max_exp) {
        rational threshold = rational::power_of_two(static_cast<unsigned>(max_exp + 1));
        switch (rm) {
        case MPF_ROUND_NEAREST_TEVEN:
        case MPF_ROUND_NEAREST_TAWAY: return magnitude(threshold);
        case MPF_ROUND_TOWARD_POSITIVE: return bound(OP_GE, threshold);
        case MPF_ROUND_TOWARD_NEGATIVE: return bound(OP_LE, -threshold);
        case MPF_ROUND_TOWARD_ZERO: return b.boolean(false);
        }
    }
    mpf_exp_t half_ulp_exp = max_exp - static_cast<mpf_exp_t>(sbits);
    if (half_ulp_exp > UINT_MAX) return {};
    scoped_mpf maximum(fm);
    fm.mk_max_value(ebits, sbits, false, maximum);
    scoped_mpq maximum_q(fm.mpq_manager());
    fm.to_rational(maximum, maximum_q);
    rational max_finite(maximum_q);
    switch (rm) {
    case MPF_ROUND_NEAREST_TEVEN:
    case MPF_ROUND_NEAREST_TAWAY:
        return magnitude(max_finite + rational::power_of_two(static_cast<unsigned>(half_ulp_exp)));
    case MPF_ROUND_TOWARD_POSITIVE: return bound(OP_GT, max_finite);
    case MPF_ROUND_TOWARD_NEGATIVE: return bound(OP_LT, -max_finite);
    case MPF_ROUND_TOWARD_ZERO: return b.boolean(false);
    }
    UNREACHABLE();
    return {};
}

br_status fpa_rewriter::predicate(decl_kind kind, node_id arg, node_id& result) {
    auto& fm = u.fm();
    auto evaluate = [&](mpf const& value) {
        switch (kind) {
        case OP_FPA_IS_NAN: return fm.is_nan(value);
        case OP_FPA_IS_INF: return fm.is_inf(value);
        case OP_FPA_IS_ZERO: return fm.is_zero(value);
        case OP_FPA_IS_NORMAL: return fm.is_normal(value);
        case OP_FPA_IS_SUBNORMAL: return fm.is_denormal(value);
        case OP_FPA_IS_NEGATIVE: return !fm.is_nan(value) && fm.is_neg(value);
        case OP_FPA_IS_POSITIVE: return !fm.is_nan(value) && fm.is_pos(value);
        default: UNREACHABLE(); return false;
        }
    };
    scoped_mpf value(fm);
    if (literal(arg, value)) { result = b.boolean(evaluate(value)); return BR_DONE; }
    if (kind != OP_FPA_IS_NAN && kind != OP_FPA_IS_INF && kind != OP_FPA_IS_NORMAL)
        return BR_FAILED;
    if (b.is_basic(arg, OP_ITE)) {
        scoped_mpf other(fm);
        if (literal(b.a.arg(arg, 1), value) && literal(b.a.arg(arg, 2), other)) {
            auto t = b.boolean(evaluate(value));
            auto e = b.boolean(evaluate(other));
            result = b.mk_basic(OP_ITE, {b.a.arg(arg, 0), t, e});
            return BR_REWRITE2;
        }
    }
    if (!b.is(arg, get_family_id(), OP_FPA_TO_FP) || b.a.num_args(arg) != 2)
        return BR_FAILED;
    auto source = b.a.arg(arg, 1);
    auto* s = b.a.get_sort(source);
    if (!b.arith.is_int(s) && !b.arith.is_real(s)) return BR_FAILED;
    if (kind == OP_FPA_IS_NAN) { result = b.boolean(false); return BR_DONE; }
    if (b.is_arith(source, OP_TO_REAL)) source = b.a.arg(source, 0);
    mpf_rounding_mode rm;
    if (!b.arith.is_int(b.a.get_sort(source)) || !rounding(b.a.arg(arg, 0), rm))
        return BR_FAILED;
    auto overflow = integer_overflow(rm, b.a.get_sort(arg), source);
    if (overflow == node_id{}) return BR_FAILED;
    if (kind == OP_FPA_IS_INF) result = overflow;
    else {
        auto zero = b.number(rational(0), b.arith.mk_int());
        auto equal_zero = b.mk_basic(OP_EQ, {source, zero});
        auto nonzero = b.negate(equal_zero);
        auto finite = b.mk_basic(OP_NOT, {overflow});
        result = b.mk_basic(OP_AND, {nonzero, finite});
    }
    return BR_REWRITE_FULL;
}

br_status fpa_rewriter::zero_fma(argument_view args, node_id& result) {
    auto& fm = u.fm();
    scoped_mpf zero(fm), other(fm), addend(fm), product(fm);
    node_id multiplicand;
    if (literal(args[1], zero) && fm.is_zero(zero)) multiplicand = args[2];
    else if (literal(args[2], zero) && fm.is_zero(zero)) multiplicand = args[1];
    else return BR_FAILED;
    auto* s = b.a.get_sort(args[3]);
    auto nan = special(OP_FPA_NAN, s);
    bool concrete_other = literal(multiplicand, other);
    bool concrete_addend = literal(args[3], addend);
    if ((concrete_addend && fm.is_nan(addend)) ||
        (concrete_other && (fm.is_nan(other) || fm.is_inf(other)))) {
        result = nan;
        return BR_DONE;
    }
    if (concrete_other) {
        mpf_rounding_mode rm;
        VERIFY(rounding(args[0], rm));
        fm.mul(rm, zero, other, product);
        auto product_zero = number(product);
        result = b.mk(get_family_id(), OP_FPA_ADD, {args[0], product_zero, args[3]});
        return BR_REWRITE2;
    }
    auto is_nan = b.mk(get_family_id(), OP_FPA_IS_NAN, {multiplicand});
    auto is_inf = b.mk(get_family_id(), OP_FPA_IS_INF, {multiplicand});
    auto exceptional = b.mk_basic(OP_OR, {is_nan, is_inf});
    auto finite = b.negate(exceptional);
    if (concrete_addend && !fm.is_zero(addend)) {
        result = b.mk_basic(OP_ITE, {finite, args[3], nan});
        return BR_REWRITE_FULL;
    }
    auto positive = special(OP_FPA_PLUS_ZERO, s);
    auto negative = special(OP_FPA_MINUS_ZERO, s);
    auto sign = b.mk(get_family_id(), OP_FPA_IS_NEGATIVE, {multiplicand});
    auto product_zero = fm.is_neg(zero) ? b.mk_basic(OP_ITE, {sign, positive, negative}) :
        b.mk_basic(OP_ITE, {sign, negative, positive});
    auto sum = b.mk(get_family_id(), OP_FPA_ADD, {args[0], product_zero, args[3]});
    result = b.mk_basic(OP_ITE, {finite, sum, nan});
    return BR_REWRITE_FULL;
}

std::pair<br_status, symbol> fpa_rewriter::reduce(node_id n, node_id& result) {
    if (b.a.get_kind(n) != AST_APP || b.a.get_decl(n)->get_family_id() != get_family_id()) return {BR_FAILED, symbol::null};
    if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
    auto args = b.args_view(n);
    auto k = b.a.get_decl(n)->get_decl_kind();
    if (args.empty()) return {BR_FAILED, symbol::null};
    auto& fm = u.fm();
    scoped_mpf x(fm), y(fm), z(fm), out(fm);
    mpf_rounding_mode rm;
    if (k == OP_FPA_TO_FP || k == OP_FPA_TO_FP_UNSIGNED) {
        if (args.size() == 3 && b.bv.is_bv_sort(b.a.get_sort(args[0]))) k = OP_FPA_FP;
        else return {to_fp(n, result), symbol::null};
    }
    if (k == OP_FPA_TO_UBV || k == OP_FPA_TO_UBV_I ||
        k == OP_FPA_TO_SBV || k == OP_FPA_TO_SBV_I)
        return {to_bv(n, k == OP_FPA_TO_SBV || k == OP_FPA_TO_SBV_I, result), symbol::null};
    if (k == OP_FPA_BV2RM) {
        rational value;
        if (!b.bv_numeral(args[0], value)) return {BR_FAILED, symbol::null};
        decl_kind rm_kind;
        switch (value.get_uint64()) {
        case BV_RM_TIES_TO_EVEN: rm_kind = OP_FPA_RM_NEAREST_TIES_TO_EVEN; break;
        case BV_RM_TIES_TO_AWAY: rm_kind = OP_FPA_RM_NEAREST_TIES_TO_AWAY; break;
        case BV_RM_TO_POSITIVE: rm_kind = OP_FPA_RM_TOWARD_POSITIVE; break;
        case BV_RM_TO_NEGATIVE: rm_kind = OP_FPA_RM_TOWARD_NEGATIVE; break;
        default: rm_kind = OP_FPA_RM_TOWARD_ZERO; break;
        }
        result = b.mk(get_family_id(), rm_kind, {});
        return {BR_DONE, symbol::null};
    }
    if (k == OP_FPA_BVWRAP) {
        if (!b.is(args[0], get_family_id(), OP_FPA_FP)) return {BR_FAILED, symbol::null};
        unsigned width = b.bv.get_bv_size(b.a.get_sort(n)), remaining = width;
        node_id bits;
        for (auto field : b.args_view(args[0])) {
            if (!b.is_bv(field, OP_EXTRACT)) return {BR_FAILED, symbol::null};
            auto* decl = b.a.get_decl(field);
            unsigned field_width = b.bv.get_bv_size(b.a.get_sort(field));
            auto source = b.a.arg(field, 0);
            if (field_width > remaining ||
                decl->get_parameter(0).get_int() != static_cast<int>(remaining - 1) ||
                decl->get_parameter(1).get_int() != static_cast<int>(remaining - field_width) ||
                b.bv.get_bv_size(b.a.get_sort(source)) != width ||
                (bits != node_id{} && !b.equal(bits, source))) return {BR_FAILED, symbol::null};
            bits = source;
            remaining -= field_width;
        }
        if (remaining) return {BR_FAILED, symbol::null};
        result = bits;
        return {BR_DONE, symbol::null};
    }
    if (k == OP_FPA_SUB) {
        if (rounding(args[0], rm) && literal(args[1], x) && literal(args[2], y)) {
            fm.sub(rm, x, y, out);
            result = number(out);
            return {BR_DONE, symbol::null};
        }
        auto negative = b.mk(get_family_id(), OP_FPA_NEG, {args[2]});
        result = b.mk(get_family_id(), OP_FPA_ADD, {args[0], args[1], negative});
        return {BR_REWRITE_FULL, symbol::null};
    }
    if (k == OP_FPA_FP) {
        rational sign, exponent, significand;
        if (!b.bv_numeral(args[0], sign) || !b.bv_numeral(args[1], exponent) ||
            !b.bv_numeral(args[2], significand) || !exponent.is_int64())
            return {BR_FAILED, symbol::null};
        unsigned ebits = b.bv.get_bv_size(b.a.get_sort(args[1]));
        unsigned sbits = b.bv.get_bv_size(b.a.get_sort(args[2])) + 1;
        if (sbits > 0xffffu) return {BR_FAILED, symbol::null};
        fm.set(out, ebits, sbits, sign.is_one(),
               fm.unbias_exp(ebits, exponent.get_int64()), significand.to_mpq().numerator());
        result = number(out);
        return {BR_DONE, symbol::null};
    }
    if (k == OP_FPA_MIN || k == OP_FPA_MAX || k == OP_FPA_MIN_I || k == OP_FPA_MAX_I) {
        bool lx = literal(args[0], x), ly = literal(args[1], y);
        if (lx && fm.is_nan(x)) { result = args[1]; return {BR_DONE, symbol::null}; }
        if (ly && fm.is_nan(y)) { result = args[0]; return {BR_DONE, symbol::null}; }
        if (!lx || !ly || (fm.is_zero(x) && fm.is_zero(y) && fm.sgn(x) != fm.sgn(y)))
            return {BR_FAILED, symbol::null};
        if (k == OP_FPA_MIN || k == OP_FPA_MIN_I) fm.minimum(x, y, out);
        else fm.maximum(x, y, out);
        result = number(out);
        return {BR_DONE, symbol::null};
    }
    if (k == OP_FPA_TO_IEEE_BV || k == OP_FPA_TO_IEEE_BV_I) {
        if (!literal(args[0], x)) return {BR_FAILED, symbol::null};
        if (fm.is_nan(x)) {
            if (!fpa_params().hi_fp_unspecified()) return {BR_FAILED, symbol::null};
            unsigned sbits = x.get().get_sbits(), ebits = x.get().get_ebits();
            auto value = rational::power_of_two(ebits + sbits - 1) -
                rational::power_of_two(sbits - 1) + rational(1);
            result = b.bv_number(value, ebits + sbits);
            return {BR_DONE, symbol::null};
        }
        scoped_mpz value(fm.mpq_manager());
        fm.to_ieee_bv_mpz(x, value);
        result = b.bv_number(rational(value), x.get().get_ebits() + x.get().get_sbits());
        return {BR_DONE, symbol::null};
    }
    if (k == OP_FPA_TO_REAL || k == OP_FPA_TO_REAL_I) {
        if (!literal(args[0], x)) return {BR_FAILED, symbol::null};
        if (fm.is_nan(x) || fm.is_inf(x)) {
            if (!fpa_params().hi_fp_unspecified()) return {BR_FAILED, symbol::null};
            result = b.number(rational(0), b.arith.mk_real());
        }
        else {
            scoped_mpq value(fm.mpq_manager());
            fm.to_rational(x, value);
            result = b.number(rational(value.get()), b.arith.mk_real());
        }
        return {BR_DONE, symbol::null};
    }
    if (k == OP_FPA_NEG || k == OP_FPA_ABS) {
        if (literal(args[0], x)) {
            if (k == OP_FPA_NEG) fm.neg(x, out); else fm.abs(x, out);
            result = number(out); return {BR_DONE, symbol::null};
        }
        if (b.is(args[0], get_family_id(), k)) {
            result = k == OP_FPA_NEG ? b.a.arg(args[0], 0) : args[0]; return {BR_DONE, symbol::null};
        }
        return {BR_FAILED, symbol::null};
    }
    if (k >= OP_FPA_IS_NAN && k <= OP_FPA_IS_POSITIVE)
        return {predicate(k, args[0], result), symbol::null};
    if (k == OP_FPA_GT || k == OP_FPA_GE) {
        result = b.mk(get_family_id(), k == OP_FPA_GT ? OP_FPA_LT : OP_FPA_LE, {args[1], args[0]});
        return {BR_REWRITE1, symbol::null};
    }
    if (k >= OP_FPA_EQ && k <= OP_FPA_GE) {
        bool lx = literal(args[0], x), ly = literal(args[1], y);
        if ((lx && fm.is_nan(x)) || (ly && fm.is_nan(y))) { result = b.boolean(false); return {BR_DONE, symbol::null}; }
        if (!lx || !ly) {
            if ((k == OP_FPA_LT || k == OP_FPA_GT) && b.equal(args[0], args[1])) {
                result = b.boolean(false); return {BR_DONE, symbol::null};
            }
            if (k == OP_FPA_LT) {
                if ((lx && fm.is_pinf(x)) || (ly && fm.is_ninf(y))) {
                    result = b.boolean(false);
                    return {BR_DONE, symbol::null};
                }
                if ((lx && fm.is_ninf(x)) || (ly && fm.is_pinf(y))) {
                    auto symbolic = lx ? args[1] : args[0];
                    auto infinity = lx ? args[0] : args[1];
                    auto nan = special(OP_FPA_NAN, b.a.get_sort(symbolic));
                    auto equal_infinity = b.mk_basic(OP_EQ, {symbolic, infinity});
                    auto equal_nan = b.mk_basic(OP_EQ, {symbolic, nan});
                    auto not_infinity = b.negate(equal_infinity);
                    auto not_nan = b.negate(equal_nan);
                    result = b.mk_basic(OP_AND, {not_infinity, not_nan});
                    return {BR_REWRITE3, symbol::null};
                }
            }
            return {BR_FAILED, symbol::null};
        }
        bool value = k == OP_FPA_EQ ? fm.eq(x, y) : k == OP_FPA_LT ? fm.lt(x, y) :
            k == OP_FPA_GT ? fm.gt(x, y) : k == OP_FPA_LE ? fm.le(x, y) : fm.ge(x, y);
        result = b.boolean(value); return {BR_DONE, symbol::null};
    }
    if (k == OP_FPA_REM) {
        if (!literal(args[0], x) || !literal(args[1], y)) return {BR_FAILED, symbol::null};
        fm.rem(x, y, out); result = number(out); return {BR_DONE, symbol::null};
    }
    bool known_rm = rounding(args[0], rm);
    if (k == OP_FPA_ADD && (!known_rm || !literal(args[1], x) || !literal(args[2], y)) &&
        b.compare(args[2], args[1]) < 0) {
        result = b.mk(get_family_id(), OP_FPA_ADD, {args[0], args[2], args[1]});
        return {BR_REWRITE2, symbol::null};
    }
    if (!known_rm) return {BR_FAILED, symbol::null};
    if (k == OP_FPA_ADD || k == OP_FPA_MUL || k == OP_FPA_DIV || k == OP_FPA_FMA) {
        if (!literal(args[1], x) || !literal(args[2], y))
            return {k == OP_FPA_FMA ? zero_fma(args, result) : BR_FAILED, symbol::null};
        switch (k) {
        case OP_FPA_ADD: fm.add(rm, x, y, out); break;
        case OP_FPA_MUL: fm.mul(rm, x, y, out); break;
        case OP_FPA_DIV: fm.div(rm, x, y, out); break;
        case OP_FPA_FMA:
            if (!literal(args[3], z)) return {zero_fma(args, result), symbol::null};
            fm.fma(rm, x, y, z, out); break;
        }
        result = number(out); return {BR_DONE, symbol::null};
    }
    if (k == OP_FPA_SQRT || k == OP_FPA_ROUND_TO_INTEGRAL) {
        if (!literal(args[1], x)) return {BR_FAILED, symbol::null};
        if (k == OP_FPA_SQRT) fm.sqrt(rm, x, out); else fm.round_to_integral(rm, x, out);
        result = number(out); return {BR_DONE, symbol::null};
    }
    return {BR_FAILED, symbol::null};
}

std::pair<br_status, symbol> fpa_rewriter::reduce_eq(node_id lhs, node_id rhs, node_id& result) {
    if (b.a.get_sort(lhs) != b.a.get_sort(rhs)) return {BR_FAILED, symbol::null};
    if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
    if (u.is_rm(b.a.get_sort(lhs))) {
        mpf_rounding_mode x, y;
        if (!rounding(lhs, x) || !rounding(rhs, y)) return {BR_FAILED, symbol::null};
        result = b.boolean(x == y); return {BR_DONE, symbol::null};
    }
    scoped_mpf x(u.fm()), y(u.fm());
    if (!literal(lhs, x) || !literal(rhs, y)) return {BR_FAILED, symbol::null};
    // SMT equality distinguishes signed zeros and identifies all NaNs, unlike fp.eq.
    result = b.boolean((u.fm().is_nan(x) && u.fm().is_nan(y)) || u.fm().eq_core(x, y));
    return {BR_DONE, symbol::null};
}
}
