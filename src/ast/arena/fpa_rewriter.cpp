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

br_status fpa_rewriter::reduce(node_id n, node_id& result) {
    if (b.a.get_kind(n) != AST_APP || b.a.get_decl(n)->get_family_id() != get_family_id()) return BR_FAILED;
    if (!b.m.limit().inc()) throw rewriter_exception(Z3_CANCELED_MSG);
    auto args = b.args_view(n);
    auto k = b.a.get_decl(n)->get_decl_kind();
    if (args.empty()) return BR_FAILED;
    auto& fm = u.fm();
    scoped_mpf x(fm), y(fm), z(fm), out(fm);
    if (k == OP_FPA_SUB) {
        mpf_rounding_mode rm;
        if (rounding(args[0], rm) && literal(args[1], x) && literal(args[2], y)) {
            fm.sub(rm, x, y, out);
            result = number(out);
            return BR_DONE;
        }
        auto negative = b.mk(get_family_id(), OP_FPA_NEG, {args[2]});
        result = b.mk(get_family_id(), OP_FPA_ADD, {args[0], args[1], negative});
        return BR_REWRITE_FULL;
    }
    if (k == OP_FPA_FP) {
        rational sign, exponent, significand;
        if (!b.bv_numeral(args[0], sign) || !b.bv_numeral(args[1], exponent) ||
            !b.bv_numeral(args[2], significand) || !exponent.is_int64())
            return BR_FAILED;
        unsigned ebits = b.bv.get_bv_size(b.a.get_sort(args[1]));
        unsigned sbits = b.bv.get_bv_size(b.a.get_sort(args[2])) + 1;
        if (sbits > 0xffffu) return BR_FAILED;
        fm.set(out, ebits, sbits, sign.is_one(),
               fm.unbias_exp(ebits, exponent.get_int64()), significand.to_mpq().numerator());
        result = number(out);
        return BR_DONE;
    }
    if (k == OP_FPA_MIN || k == OP_FPA_MAX || k == OP_FPA_MIN_I || k == OP_FPA_MAX_I) {
        bool lx = literal(args[0], x), ly = literal(args[1], y);
        if (lx && fm.is_nan(x)) { result = args[1]; return BR_DONE; }
        if (ly && fm.is_nan(y)) { result = args[0]; return BR_DONE; }
        if (!lx || !ly || (fm.is_zero(x) && fm.is_zero(y) && fm.sgn(x) != fm.sgn(y)))
            return BR_FAILED;
        if (k == OP_FPA_MIN || k == OP_FPA_MIN_I) fm.minimum(x, y, out);
        else fm.maximum(x, y, out);
        result = number(out);
        return BR_DONE;
    }
    if (k == OP_FPA_TO_IEEE_BV || k == OP_FPA_TO_IEEE_BV_I) {
        if (!literal(args[0], x) || fm.is_nan(x)) return BR_FAILED;
        scoped_mpz value(fm.mpq_manager());
        fm.to_ieee_bv_mpz(x, value);
        result = b.bv_number(rational(value), x.get().get_ebits() + x.get().get_sbits());
        return BR_DONE;
    }
    if (k == OP_FPA_TO_REAL || k == OP_FPA_TO_REAL_I) {
        if (!literal(args[0], x)) return BR_FAILED;
        if (fm.is_nan(x) || fm.is_inf(x)) {
            if (!fpa_rewriter_params(*m_params).hi_fp_unspecified()) return BR_FAILED;
            result = b.number(rational(0), b.arith.mk_real());
        }
        else {
            scoped_mpq value(fm.mpq_manager());
            fm.to_rational(x, value);
            result = b.number(rational(value.get()), b.arith.mk_real());
        }
        return BR_DONE;
    }
    if (k == OP_FPA_NEG || k == OP_FPA_ABS) {
        if (literal(args[0], x)) {
            if (k == OP_FPA_NEG) fm.neg(x, out); else fm.abs(x, out);
            result = number(out); return BR_DONE;
        }
        if (b.is(args[0], get_family_id(), k)) {
            result = k == OP_FPA_NEG ? b.a.arg(args[0], 0) : args[0]; return BR_DONE;
        }
        return BR_FAILED;
    }
    if (k >= OP_FPA_IS_NAN && k <= OP_FPA_IS_POSITIVE) {
        if (!literal(args[0], x)) return BR_FAILED;
        bool value = false;
        switch (k) {
        case OP_FPA_IS_NAN: value = fm.is_nan(x); break;
        case OP_FPA_IS_INF: value = fm.is_inf(x); break;
        case OP_FPA_IS_ZERO: value = fm.is_zero(x); break;
        case OP_FPA_IS_NORMAL: value = fm.is_normal(x); break;
        case OP_FPA_IS_SUBNORMAL: value = fm.is_denormal(x); break;
        case OP_FPA_IS_NEGATIVE: value = !fm.is_nan(x) && fm.is_neg(x); break;
        case OP_FPA_IS_POSITIVE: value = !fm.is_nan(x) && fm.is_pos(x); break;
        }
        result = b.boolean(value); return BR_DONE;
    }
    if (k >= OP_FPA_EQ && k <= OP_FPA_GE) {
        bool lx = literal(args[0], x), ly = literal(args[1], y);
        if ((lx && fm.is_nan(x)) || (ly && fm.is_nan(y))) { result = b.boolean(false); return BR_DONE; }
        if (!lx || !ly) {
            if ((k == OP_FPA_LT || k == OP_FPA_GT) && b.equal(args[0], args[1])) {
                result = b.boolean(false); return BR_DONE;
            }
            return BR_FAILED;
        }
        bool value = k == OP_FPA_EQ ? fm.eq(x, y) : k == OP_FPA_LT ? fm.lt(x, y) :
            k == OP_FPA_GT ? fm.gt(x, y) : k == OP_FPA_LE ? fm.le(x, y) : fm.ge(x, y);
        result = b.boolean(value); return BR_DONE;
    }
    if (k == OP_FPA_REM) {
        if (!literal(args[0], x) || !literal(args[1], y)) return BR_FAILED;
        fm.rem(x, y, out); result = number(out); return BR_DONE;
    }
    mpf_rounding_mode rm;
    if (!rounding(args[0], rm)) return BR_FAILED;
    if (k == OP_FPA_ADD || k == OP_FPA_SUB || k == OP_FPA_MUL || k == OP_FPA_DIV || k == OP_FPA_FMA) {
        if (!literal(args[1], x) || !literal(args[2], y)) return BR_FAILED;
        switch (k) {
        case OP_FPA_ADD: fm.add(rm, x, y, out); break;
        case OP_FPA_SUB: fm.sub(rm, x, y, out); break;
        case OP_FPA_MUL: fm.mul(rm, x, y, out); break;
        case OP_FPA_DIV: fm.div(rm, x, y, out); break;
        case OP_FPA_FMA:
            if (!literal(args[3], z)) return BR_FAILED;
            fm.fma(rm, x, y, z, out); break;
        }
        result = number(out); return BR_DONE;
    }
    if (k == OP_FPA_SQRT || k == OP_FPA_ROUND_TO_INTEGRAL) {
        if (!literal(args[1], x)) return BR_FAILED;
        if (k == OP_FPA_SQRT) fm.sqrt(rm, x, out); else fm.round_to_integral(rm, x, out);
        result = number(out); return BR_DONE;
    }
    return BR_FAILED;
}

br_status fpa_rewriter::reduce_eq(node_id lhs, node_id rhs, node_id& result) {
    if (b.a.get_sort(lhs) != b.a.get_sort(rhs)) return BR_FAILED;
    if (!b.m.limit().inc()) throw rewriter_exception(Z3_CANCELED_MSG);
    if (u.is_rm(b.a.get_sort(lhs))) {
        mpf_rounding_mode x, y;
        if (!rounding(lhs, x) || !rounding(rhs, y)) return BR_FAILED;
        result = b.boolean(x == y); return BR_DONE;
    }
    scoped_mpf x(u.fm()), y(u.fm());
    if (!literal(lhs, x) || !literal(rhs, y)) return BR_FAILED;
    // SMT equality distinguishes signed zeros and identifies all NaNs, unlike fp.eq.
    result = b.boolean((u.fm().is_nan(x) && u.fm().is_nan(y)) || u.fm().eq_core(x, y));
    return BR_DONE;
}
}
