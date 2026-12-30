/*++
Copyright (c) 2026 Microsoft Corporation
--*/
#include "ast/arena/arena_cross_theory_rewriter.h"
#include "params/rewriter_params.hpp"

namespace arena {

bool cross_theory_rewriter::bit_test(node_id n, node_id& word, unsigned& value) {
    bool negative = b.is_basic(n, OP_NOT);
    if (negative) n = b.a.arg(n, 0);
    if (b.is_bv(n, OP_BIT2BOOL) &&
        b.a.get_decl(n)->get_parameter(0).get_int() == 0) {
        word = b.a.arg(n, 0);
        value = 1;
    }
    else if (b.is_basic(n, OP_EQ)) {
        word = b.a.arg(n, 0);
        auto literal = b.a.arg(n, 1);
        rational r;
        if (!b.bv_numeral(literal, r)) std::swap(word, literal);
        if (!b.bv_numeral(literal, r) || !r.is_unsigned() || r > rational(1)) return false;
        value = r.get_unsigned();
    }
    else return false;
    if (!b.bv.is_bv_sort(b.a.get_sort(word)) || b.bv.get_bv_size(b.a.get_sort(word)) != 1)
        return false;
    if (negative) value = 1 - value;
    return true;
}

br_status cross_theory_rewriter::equality(node_id lhs, node_id rhs, node_id& result) {
    if (b.is_bool(lhs)) {
        node_id word;
        unsigned value;
        auto condition = rhs;
        if (!bit_test(lhs, word, value)) {
            if (!bit_test(rhs, word, value)) return BR_FAILED;
            condition = lhs;
        }
        auto yes = b.bv_number(rational(value), 1);
        auto no = b.bv_number(rational(1 - value), 1);
        auto choice = b.mk_basic(OP_ITE, {condition, yes, no});
        result = b.mk_basic(OP_EQ, {word, choice});
        return BR_REWRITE_FULL;
    }
    rational r;
    if (b.numeral(lhs, r)) std::swap(lhs, rhs);
    if (!b.is_bv(lhs, OP_UBV2INT)) return BR_FAILED;
    auto x = b.a.arg(lhs, 0);
    unsigned width = b.bv.get_bv_size(b.a.get_sort(x));
    if (b.numeral(rhs, r)) {
        if (!r.is_int() || r.is_neg() || r >= rational::power_of_two(width))
            result = b.boolean(false);
        else {
            auto value = b.bv_number(r, width);
            result = b.mk_basic(OP_EQ, {x, value});
        }
        return BR_REWRITE_FULL;
    }
    if (!b.is_bv(rhs, OP_UBV2INT)) return BR_FAILED;
    auto y = b.a.arg(rhs, 0);
    unsigned other_width = b.bv.get_bv_size(b.a.get_sort(y));
    if (width != other_width) {
        parameter amount(width < other_width ? other_width - width : width - other_width);
        if (width < other_width) x = b.mk_bv(OP_ZERO_EXT, {x}, 1, &amount);
        else y = b.mk_bv(OP_ZERO_EXT, {y}, 1, &amount);
    }
    result = b.mk_basic(OP_EQ, {x, y});
    return BR_REWRITE_FULL;
}

br_status cross_theory_rewriter::conditional(node_id n, node_id& result, bool push_ite_arith, bool push_ite_bv) {
    auto c = b.a.arg(n, 0), t = b.a.arg(n, 1), e = b.a.arg(n, 2);
    if (b.bv.is_bv_sort(b.a.get_sort(t))) {
        node_id word;
        unsigned value;
        rational yes, no;
        if (bit_test(c, word, value) && b.bv_numeral(t, yes) && b.bv_numeral(e, no) &&
            b.bv.get_bv_size(b.a.get_sort(t)) == 1 && yes != no) {
            result = yes == rational(value) ? word : b.mk_bv(OP_BNOT, {word});
            return BR_REWRITE_FULL;
        }
        if (b.is_bv(t, OP_CONCAT) && b.is_bv(e, OP_CONCAT) &&
            b.a.num_args(t) == 2 && b.a.num_args(e) == 2 &&
            b.equal(b.a.arg(t, 0), b.a.arg(e, 0)) &&
            b.a.get_sort(b.a.arg(t, 1)) == b.a.get_sort(b.a.arg(e, 1))) {
            auto choice = b.mk_basic(OP_ITE, {c, b.a.arg(t, 1), b.a.arg(e, 1)});
            result = b.mk_bv(OP_CONCAT, {b.a.arg(t, 0), choice});
            return BR_REWRITE_FULL;
        }
    }
    // Like legacy unify_core, only binary applications: pushing a conditional out of unary
    // extracts would undo extract's distribution over the conditional, and so on.
    if (b.is_bool(t) || b.a.get_kind(t) != AST_APP || b.a.get_kind(e) != AST_APP ||
        b.a.get_decl(t) != b.a.get_decl(e) || b.a.num_args(t) != 2 || b.a.num_args(e) != 2)
        return BR_FAILED;
    auto* f = b.a.get_decl(t);
    if (!((f->get_family_id() == b.arith.get_family_id() && push_ite_arith) ||
          (f->get_family_id() == b.bv.get_family_id() && push_ite_bv)))
        return BR_FAILED;
    unsigned different = UINT_MAX;
    for (unsigned i = 0; i < b.a.num_args(t); ++i) {
        if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
        if (b.equal(b.a.arg(t, i), b.a.arg(e, i))) continue;
        if (different != UINT_MAX) return BR_FAILED;
        different = i;
    }
    if (different == UINT_MAX) return BR_FAILED;
    auto args = b.copy_args(t);
    args[different] = b.mk_basic(OP_ITE, {c, args[different], b.a.arg(e, different)});
    result = b.mk_app(f, args);
    return BR_REWRITE_FULL;
}

br_status cross_theory_rewriter::reduce(node_id n, node_id& result, bool pull_cheap_ite,
                                        bool push_ite_arith, bool push_ite_bv) {
    if (b.is_basic(n, OP_EQ)) {
        auto status = equality(b.a.arg(n, 0), b.a.arg(n, 1), result);
        if (status != BR_FAILED) return status;
    }
    if (b.is_basic(n, OP_ITE)) {
        auto status = conditional(n, result, push_ite_arith, push_ite_bv);
        if (status != BR_FAILED) return status;
    }
    if (!pull_cheap_ite || !b.is_bool(n) || b.a.num_args(n) != 2)
        return BR_FAILED;
    auto lhs = b.a.arg(n, 0), rhs = b.a.arg(n, 1);
    if (b.is_bool(lhs) || !b.is_basic(lhs, OP_ITE) || !b.is_basic(rhs, OP_ITE) ||
        !b.equal(b.a.arg(lhs, 0), b.a.arg(rhs, 0)))
        return BR_FAILED;
    auto* f = b.a.get_decl(n);
    auto yes = b.mk_app(f, {b.a.arg(lhs, 1), b.a.arg(rhs, 1)});
    auto no = b.mk_app(f, {b.a.arg(lhs, 2), b.a.arg(rhs, 2)});
    result = b.mk_basic(OP_ITE, {b.a.arg(lhs, 0), yes, no});
    return BR_REWRITE_FULL;
}

}
