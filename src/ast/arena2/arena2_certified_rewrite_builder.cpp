/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    arena2_certified_rewrite_builder.cpp

Abstract:

    Port of arena/certified_rewrite_builder.cpp to arena2 nodes (ARENA2_PLAN.md 19.5,
    N5.2): packet encoding to the certified Protocol ABI and plan decoding through
    the arena2 builder. The encoding must stay identical to arena1's, since the
    generated kernels and their proofs fix the tags.

--*/
#include "params/bool_rewriter_params.hpp"
#include "params/bv_rewriter_params.hpp"
#include "ast/arena2/arena2_certified_rewrite_builder.h"
#include "ast/arena/generated/Z3_Arena_Protocol.h"
#include "ast/seq_decl_plugin.h"
#include "ast/finite_set_decl_plugin.h"
#include <algorithm>
#include <stdexcept>

namespace arena2 {

static decl_kind bv_operator(unsigned op) {
    switch (op) {
    case 9: return OP_BNOT;
    case 10: return OP_BNEG;
    case 11: return OP_BADD;
    case 12: return OP_BSUB;
    case 13: return OP_BMUL;
    case 14: return OP_BAND;
    case 15: return OP_BOR;
    case 16: return OP_BXOR;
    case 17: return OP_CONCAT;
    case 18: return OP_ZERO_EXT;
    case 19: return OP_SIGN_EXT;
    case 20: return OP_BSHL;
    case 21: return OP_BLSHR;
    case 22: return OP_BASHR;
    case 28: return OP_ULT;
    case 29: return OP_ULEQ;
    case 30: return OP_UGT;
    case 31: return OP_UGEQ;
    case 32: return OP_SLT;
    case 33: return OP_SLEQ;
    case 34: return OP_SGT;
    case 35: return OP_SGEQ;
    case 36: return OP_BUDIV;
    case 37: return OP_BUREM;
    case 38: return OP_BSDIV;
    case 39: return OP_BSREM;
    case 40: return OP_BSMOD;
    case 41: return OP_BUDIV_I;
    case 42: return OP_BUREM_I;
    case 43: return OP_BSDIV_I;
    case 44: return OP_BSREM_I;
    case 45: return OP_BSMOD_I;
    case 46: return OP_BIT2BOOL;
    case 48: return OP_INT2BV;
    case 49: return OP_UBV2INT;
    case 50: return OP_SBV2INT;
    default: throw std::invalid_argument("invalid certified BV operator tag");
    }
}

Z3_Arena_Protocol_node certified_rewrite_builder::view(node_id n) const {
    Z3_Arena_Protocol_node result{};
    result.id = result.arg0 = result.arg1 = result.arg2 = node_id::null_index;
    result.sort_tag = 4;
    if (n.index == node_id::null_index) return result;
    n = b.a.find(n);
    result.id = n.index;
    auto* s = b.a.get_sort(n);
    if (b.is_bool(n)) result.sort_tag = 0;
    else if (b.arith.is_int(s)) result.sort_tag = 1;
    else if (b.arith.is_real(s)) result.sort_tag = 2;
    else if (b.bv.is_bv_sort(s)) {
        result.sort_tag = 3;
        result.width = b.bv.get_bv_size(s);
    }
    else if (m_seq_family != null_family_id && s->get_family_id() == m_seq_family) {
        if (s->get_decl_kind() == SEQ_SORT) result.sort_tag = 5;
        else if (s->get_decl_kind() == RE_SORT) {
            result.sort_tag = 6;
            result.high = to_sort(s->get_parameter(0).get_ast())->get_id();
        }
        result.width = s->get_id();
    }
    else if (m_finite_set_family != null_family_id && s->get_family_id() == m_finite_set_family) {
        result.sort_tag = 7;
        result.width = to_sort(s->get_parameter(0).get_ast())->get_id();
    }
    else result.width = s->get_id();
    result.arity = b.a.num_args(n);
    if (result.arity > 0) result.arg0 = b.a.arg(n, 0).index;
    if (result.arity > 1) result.arg1 = b.a.arg(n, 1).index;
    if (result.arity > 2) result.arg2 = b.a.arg(n, 2).index;
    if (b.a.get_kind(n) != AST_APP) return result;
    auto* decl = b.a.get_decl(n);
    result.parameters = decl->get_num_parameters();
    // Test the declaration directly rather than re-reading the node for each operator.
    auto is = [&](family_id f, decl_kind k) { return is_decl_of(decl, f, k); };
    family_id basic = basic_family_id, arith = b.arith.get_family_id();
    if (is(basic, OP_NOT)) result.op = 1;
    else if (is(arith, OP_ADD)) result.op = 2;
    else if (is(arith, OP_MUL)) result.op = 3;
    else if (is(arith, OP_LT)) result.op = 4;
    else if (is(arith, OP_LE)) result.op = 7;
    else if (is(arith, OP_SUB)) result.op = 80;
    else if (is(arith, OP_UMINUS)) result.op = 81;
    else if (is(arith, OP_POWER) && result.sort_tag == 1 && decl->get_arity() == 2 &&
             b.arith.is_int(decl->get_domain(0)) && b.arith.is_int(decl->get_domain(1)))
        result.op = 117;
    else if (is(basic, OP_EQ)) result.op = 51;
    else if (is(basic, OP_ITE)) result.op = 52;
    else if (is(basic, OP_TRUE)) result.op = 82;
    else if (is(basic, OP_FALSE)) result.op = 83;
    else if (is(basic, OP_AND)) result.op = 84;
    else if (is(basic, OP_OR)) result.op = 85;
    else if (is(basic, OP_XOR)) result.op = 86;
    else if (is(basic, OP_IMPLIES)) result.op = 87;
    else if (is(b.bv.get_family_id(), OP_EXTRACT) && result.parameters == 2 &&
             decl->get_parameter(0).is_int() && decl->get_parameter(1).is_int() &&
             decl->get_parameter(0).get_int() >= 0 && decl->get_parameter(1).get_int() >= 0) {
        result.op = 8;
        result.high = decl->get_parameter(0).get_int();
        result.low = decl->get_parameter(1).get_int();
    }
    else if (decl->get_family_id() == b.bv.get_family_id()) {
        switch (decl->get_decl_kind()) {
        case OP_BNOT: result.op = 9; break;
        case OP_BNEG: result.op = 10; break;
        case OP_BADD: result.op = 11; break;
        case OP_BSUB: result.op = 12; break;
        case OP_BMUL: result.op = 13; break;
        case OP_BAND: result.op = 14; break;
        case OP_BOR: result.op = 15; break;
        case OP_BXOR: result.op = 16; break;
        case OP_CONCAT: result.op = 17; break;
        case OP_ZERO_EXT: result.op = 18; break;
        case OP_SIGN_EXT: result.op = 19; break;
        case OP_BSHL: result.op = 20; break;
        case OP_BLSHR: result.op = 21; break;
        case OP_BASHR: result.op = 22; break;
        case OP_ROTATE_LEFT: result.op = 23; break;
        case OP_ROTATE_RIGHT: result.op = 24; break;
        case OP_EXT_ROTATE_LEFT: result.op = 25; break;
        case OP_EXT_ROTATE_RIGHT: result.op = 26; break;
        case OP_REPEAT: result.op = 27; break;
        case OP_ULT: result.op = 28; break;
        case OP_ULEQ: result.op = 29; break;
        case OP_UGT: result.op = 30; break;
        case OP_UGEQ: result.op = 31; break;
        case OP_SLT: result.op = 32; break;
        case OP_SLEQ: result.op = 33; break;
        case OP_SGT: result.op = 34; break;
        case OP_SGEQ: result.op = 35; break;
        case OP_BUDIV: result.op = 36; break;
        case OP_BUREM: result.op = 37; break;
        case OP_BSDIV: result.op = 38; break;
        case OP_BSREM: result.op = 39; break;
        case OP_BSMOD: result.op = 40; break;
        case OP_BUDIV_I: result.op = 41; break;
        case OP_BUREM_I: result.op = 42; break;
        case OP_BSDIV_I: result.op = 43; break;
        case OP_BSREM_I: result.op = 44; break;
        case OP_BSMOD_I: result.op = 45; break;
        case OP_BIT2BOOL: result.op = 46; break;
        case OP_MKBV: result.op = 47; break;
        case OP_INT2BV: result.op = 48; break;
        case OP_UBV2INT: result.op = 49; break;
        case OP_SBV2INT: result.op = 50; break;
        case OP_BCOMP: result.op = 55; break;
        case OP_BREDOR: result.op = 56; break;
        case OP_BREDAND: result.op = 57; break;
        case OP_BNEG_OVFL: result.op = 58; break;
        case OP_BSDIV_OVFL: result.op = 59; break;
        case OP_BUADD_OVFL: result.op = 60; break;
        case OP_BUSUB_OVFL: result.op = 61; break;
        case OP_BSADD_OVFL: result.op = 62; break;
        case OP_BSSUB_OVFL: result.op = 63; break;
        case OP_BUMUL_NO_OVFL: result.op = 64; break;
        case OP_BUMUL_OVFL: result.op = 65; break;
        case OP_BSMUL_NO_OVFL: result.op = 66; break;
        case OP_BSMUL_NO_UDFL: result.op = 67; break;
        case OP_BSMUL_OVFL: result.op = 68; break;
        case OP_CARRY: result.op = 74; break;
        case OP_XOR3: result.op = 75; break;
        case OP_BNAND: result.op = 77; break;
        case OP_BNOR: result.op = 78; break;
        case OP_BXNOR: result.op = 79; break;
        default: break;
        }
        if (result.parameters == 1 && decl->get_parameter(0).is_int() && decl->get_parameter(0).get_int() >= 0)
            result.high = decl->get_parameter(0).get_int();
        else if (result.parameters != 0 && result.op != 0)
            result.op = 0;
    }
    else if (m_seq_family != null_family_id && decl->get_family_id() == m_seq_family) {
        switch (decl->get_decl_kind()) {
        case OP_SEQ_EMPTY: result.op = 88; break;
        case OP_SEQ_UNIT: result.op = 89; break;
        case OP_SEQ_CONCAT: result.op = 90; break;
        case OP_SEQ_LENGTH: result.op = 91; break;
        case OP_RE_EMPTY_SET: result.op = 92; break;
        case OP_RE_FULL_SEQ_SET: result.op = 93; break;
        case OP_RE_UNION: result.op = 94; break;
        case OP_RE_INTERSECT: result.op = 95; break;
        case OP_RE_COMPLEMENT: result.op = 96; break;
        case OP_RE_DIFF: result.op = 97; break;
        case OP_RE_CONCAT: result.op = 98; break;
        case OP_RE_XOR: result.op = 99; break;
        case OP_SEQ_EXTRACT: result.op = 100; break;
        case OP_SEQ_AT: result.op = 101; break;
        case OP_SEQ_NTH: result.op = 102; break;
        case OP_SEQ_NTH_I: result.op = 103; break;
        case OP_SEQ_IN_RE: result.op = 104; break;
        case OP_SEQ_TO_RE: result.op = 105; break;
        case OP_SEQ_CONTAINS: result.op = 106; break;
        case OP_SEQ_PREFIX: result.op = 107; break;
        case OP_SEQ_SUFFIX: result.op = 108; break;
        case OP_RE_STAR: result.op = 109; break;
        case OP_RE_PLUS: result.op = 110; break;
        case OP_RE_OPTION: result.op = 111; break;
        case OP_SEQ_POWER: result.op = 112; break;
        case OP_SEQ_INDEX: result.op = 113; break;
        case OP_SEQ_LAST_INDEX: result.op = 114; break;
        case OP_STRING_LT: result.op = 115; break;
        case OP_STRING_LE: result.op = 116; break;
        case OP_SEQ_MAP: result.op = 117; break;
        case OP_SEQ_MAPI: result.op = 118; break;
        case OP_SEQ_REPLACE_ALL: result.op = 129; break;
        case OP_SEQ_REPLACE: result.op = 132; break;
        case OP_STRING_ITOS: result.op = 130; break;
        case OP_STRING_STOI: result.op = 131; break;
        case OP_RE_REVERSE: result.op = 119; break;
        case OP_RE_FULL_CHAR_SET: result.op = 128; break;
        case OP_RE_LOOP:
            if (result.parameters == 2 &&
                decl->get_parameter(0).is_int() && decl->get_parameter(1).is_int() &&
                decl->get_parameter(0).get_int() >= 0 && decl->get_parameter(1).get_int() >= 0) {
                result.op = 127;
                result.high = decl->get_parameter(0).get_int();
                result.low = decl->get_parameter(1).get_int();
            }
            else if (result.parameters == 1 && decl->get_parameter(0).is_int() &&
                     decl->get_parameter(0).get_int() >= 0) {
                result.op = 127;
                result.high = decl->get_parameter(0).get_int();
                result.low = 0;
            }
            break;
        case OP_STRING_CONST:
            if (decl->get_parameter(0).get_zstring().empty()) result.op = 88;
            break;
        default: break;
        }
    }
    else if (m_finite_set_family != null_family_id && decl->get_family_id() == m_finite_set_family) {
        switch (decl->get_decl_kind()) {
        case OP_FINITE_SET_EMPTY: result.op = 120; break;
        case OP_FINITE_SET_SINGLETON: result.op = 121; break;
        case OP_FINITE_SET_UNION: result.op = 122; break;
        case OP_FINITE_SET_INTERSECT: result.op = 123; break;
        case OP_FINITE_SET_DIFFERENCE: result.op = 124; break;
        case OP_FINITE_SET_SUBSET: result.op = 125; break;
        case OP_FINITE_SET_IN: result.op = 126; break;
        default: break;
        }
    }
    rational value;
    if (is(arith, OP_NUM) && b.numeral(n, value)) {
        result.op = value.is_zero() ? 5 : 6;
        result.number_valid = value.is_int32();
        if (result.number_valid) result.number = value.get_int32();
    }
    else if (decl->get_family_id() == b.bv.get_family_id() && b.bv_numeral(n, value)) {
        result.op = 76;
        result.value_valid = value.is_unsigned();
        if (result.value_valid) result.value = value.get_unsigned();
        if (value.is_zero()) result.constant |= 1;
        if (value.is_one()) result.constant |= 2;
        unsigned shift;
        if (value.is_power_of_two(shift)) {
            result.constant |= 32;
            result.power = shift;
            if (shift == result.width - 1) result.constant |= 8;
        }
        auto next = value + rational(1);
        if (next.is_power_of_two(shift)) {
            if (shift == result.width) result.constant |= 4;
            if (shift == result.width - 1) result.constant |= 16;
        }
    }
    return result;
}

Z3_Arena_Protocol_request certified_rewrite_builder::describe(node_id source, node_id target) const {
    Z3_Arena_Protocol_request p{};
    p.source = view(source);
    p.target = view(target);
    p.left = view({p.source.arg0});
    p.right = view({p.source.arg1});
    p.factor = view({p.left.arg0});
    p.atom = view({p.left.arg1});
    p.bound = view({p.target.arg1});
    p.third = view({p.source.arg2});
    p.right0 = view({p.right.arg0});
    p.right1 = view({p.right.arg1});
    return p;
}

Z3_Arena_Protocol_request certified_rewrite_builder::input(node_id source) const {
    auto p = describe(source, source);
    if (p.source.op == 100)
        p.bound = view({p.third.arg0});
    else if (p.source.op == 91 && (p.left.op == 100 || p.left.op == 118))
        p.bound = view({p.left.arg2});
    else if ((p.source.op == 102 || p.source.op == 103) && p.left.op == 90) {
        if (p.atom.op == 90 && p.atom.arity == 2) {
            p.third = view({p.atom.arg0});
            p.bound = view({p.third.arg0});
            p.right0 = view({p.atom.arg1});
        }
        else {
            p.bound = view({p.atom.arg0});
            p.third = view({p.left.arg2});
        }
    }
    return p;
}

certified_options::certified_options(params_ref const& params) {
    bool_rewriter_params boolean(params);
    bv_rewriter_params bv(params);
    flat = boolean.flat();
    extract_prop = bv.bv_extract_prop();
    elim_sign_ext = bv.elim_sign_ext();
    not_simpl = bv.bv_not_simpl();
    hi_div0 = bv.hi_div0();
    bit2bool = bv.bit2bool();
    split_concat_eq = bv.split_concat_eq();
}

Z3_Arena_Protocol_request certified_rewrite_builder::input(node_id source, certified_options const& options) const {
    auto p = input(source);
    p.flat = options.flat;
    for (auto child : b.args_view(source))
        if (!b.can_flatten(child)) p.flat = false;
    p.extract_prop = options.extract_prop;
    p.elim_sign_ext = options.elim_sign_ext;
    p.not_simpl = options.not_simpl;
    p.hi_div0 = options.hi_div0;
    p.bit2bool = options.bit2bool;
    p.split_concat_eq = options.split_concat_eq;
    return p;
}

Z3_Arena_Protocol_request certified_rewrite_builder::input_eq(node_id lhs, node_id rhs, certified_options const& options) const {
    auto p = input(lhs, options);
    p.source = {};
    p.left = view(lhs);
    p.right = view(rhs);
    p.source.id = p.left.id;
    p.source.op = 51;
    p.source.sort_tag = 0;
    p.source.arity = 2;
    p.source.arg0 = p.left.id;
    p.source.arg1 = p.right.id;
    p.factor = view({p.left.arg0});
    p.atom = view({p.left.arg1});
    p.right0 = view({p.right.arg0});
    p.right1 = view({p.right.arg1});
    return p;
}

br_status certified_rewrite_builder::apply(node_id source, Z3_Arena_Protocol_plan const& plan, node_id& result, symbol& rule) {
    if (plan.kind == 0) return BR_FAILED;
    if ((plan.kind == 100 || plan.kind == 102) && !b.can_flatten({plan.operand})) return BR_FAILED;
    if (plan.kind == 1) result = b.a.find({plan.result});
    else if (plan.kind == 2) {
        auto operand = b.a.find({plan.operand});
        auto bound = b.number(rational(plan.number), b.arith.mk_int());
        result = b.mk_arith(OP_LE, {operand, bound});
    }
    else if (plan.kind == 302)
        result = b.number(rational(plan.number), b.a.get_sort(source));
    else if (plan.kind == 304)
        result = b.mk(m_seq_family, plan.number == 0 ? OP_RE_EMPTY_SET : OP_RE_FULL_SEQ_SET,
                      {}, 0, nullptr, b.a.get_sort(source));
    else if (plan.kind == 309)
        result = b.mk(m_seq_family, OP_SEQ_EMPTY, {}, 0, nullptr, b.a.get_sort(source));
    else if (plan.kind == 310)
        result = b.mk_basic(OP_EQ, {{plan.operand}, {plan.second}});
    else if (plan.kind == 312) {
        auto length = b.mk(m_seq_family, OP_SEQ_LENGTH, {{plan.operand}});
        node_id count{plan.second};
        auto condition = b.mk_arith(OP_LE, {length, count});
        result = b.mk_basic(OP_ITE, {condition, length, count});
    }
    else if (plan.kind == 313)
        result = b.mk(m_seq_family, OP_SEQ_LENGTH, {{plan.operand}});
    else if (plan.kind == 314) {
        auto word = b.mk(m_seq_family, OP_SEQ_CONCAT, {{plan.operand}, {plan.second}});
        result = b.mk(m_seq_family, OP_SEQ_TO_RE, {word}, 0, nullptr, b.a.get_sort(source));
    }
    else if (plan.kind == 400) {
        parameter s(b.a.get_sort(source));
        result = b.mk(m_finite_set_family, OP_FINITE_SET_EMPTY, {}, 1, &s);
    }
    else if (plan.kind == 402) {
        auto intersection = b.mk(m_finite_set_family, OP_FINITE_SET_INTERSECT,
                                 {{plan.operand}, {plan.second}});
        result = b.mk_basic(OP_EQ, {intersection, {plan.operand}});
    }
    else if (plan.kind == 403) {
        auto left = b.mk(m_finite_set_family, OP_FINITE_SET_IN, {{plan.third}, {plan.operand}});
        auto right = b.mk(m_finite_set_family, OP_FINITE_SET_IN, {{plan.third}, {plan.second}});
        if (plan.opcode == 124) right = b.negate(right);
        result = b.mk_basic(plan.opcode == 122 ? OP_OR : OP_AND, {left, right});
    }
    else if (plan.kind == 315) {
        if (plan.opcode != 107 && plan.opcode != 108)
            throw std::invalid_argument("invalid certified sequence boundary tag");
        result = b.mk(m_seq_family, plan.opcode == 107 ? OP_SEQ_PREFIX : OP_SEQ_SUFFIX,
                      {{plan.operand}, {plan.second}});
    }
    else if (plan.kind == 311) {
        auto* sort = b.a.get_sort(source);
        auto* sequence_sort = to_sort(sort->get_parameter(0).get_ast());
        auto empty = b.mk(m_seq_family, OP_SEQ_EMPTY, {}, 0, nullptr, sequence_sort);
        result = b.mk(m_seq_family, OP_SEQ_TO_RE, {empty}, 0, nullptr, sort);
    }
    else if (plan.kind >= 305 && plan.kind <= 308) {
        auto* sort = b.a.get_sort(source);
        auto complement = [&](node_id n) {
            return b.mk(m_seq_family, OP_RE_COMPLEMENT, {n}, 0, nullptr, sort);
        };
        auto binary = [&](unsigned op, node_id x, node_id y) {
            decl_kind k;
            switch (op) {
            case 94: k = OP_RE_UNION; break;
            case 95: k = OP_RE_INTERSECT; break;
            case 99: k = OP_RE_XOR; break;
            default: throw std::invalid_argument("invalid certified regex operator tag");
            }
            return b.mk(m_seq_family, k, {x, y}, 0, nullptr, sort);
        };
        node_id x{plan.operand}, y{plan.second};
        if (plan.kind == 305) result = complement(x);
        else if (plan.kind == 306) result = binary(plan.opcode, x, y);
        else if (plan.kind == 307) {
            auto left = complement(x);
            auto right = complement(y);
            result = binary(plan.opcode, left, right);
        }
        else {
            auto right = complement(y);
            result = binary(95, x, right);
        }
    }
    else if (plan.kind == 303) {
        auto left = b.mk_arith(OP_MUL, {{plan.operand}, {plan.second}});
        auto right = b.mk_arith(OP_MUL, {{plan.operand}, {plan.third}});
        result = b.mk_arith(OP_ADD, {left, right});
    }
    else {
        node_id x{plan.operand}, y{plan.second};
        auto width = [&](node_id n) { return b.bv.get_bv_size(b.a.get_sort(n)); };
        auto numeral = [&](int value, unsigned w) { return b.bv_number(rational(value), w); };
        auto extract = [&](unsigned high, unsigned low, node_id n) {
            if (low == 0 && high + 1 == width(n)) return n;
            parameter ps[] = {parameter(high), parameter(low)};
            return b.mk_bv(OP_EXTRACT, {n}, 2, ps);
        };
        auto extend = [&](bool sign, unsigned count, node_id n) {
            if (count == 0) return n;
            parameter p(count);
            return b.mk_bv(sign ? OP_SIGN_EXT : OP_ZERO_EXT, {n}, 1, &p);
        };
        auto bit = [&](node_id n, unsigned index) {
            parameter p(index);
            return b.mk_bv(OP_BIT2BOOL, {n}, 1, &p);
        };
        auto concat = [&](argument_view args) {
            if (args.empty()) throw std::invalid_argument("empty certified concatenation");
            return args.size() == 1 ? args[0] : b.mk_bv(OP_CONCAT, args);
        };
        auto repeat = [&](unsigned count, node_id n) {
            if (count == 1) return n;
            parameter p(count);
            return b.mk_bv(OP_REPEAT, {n}, 1, &p);
        };
        auto int2bv = [&](node_id n, unsigned w) {
            parameter p(w);
            return b.mk_bv(OP_INT2BV, {n}, 1, &p);
        };
        auto equality = [&](node_id lhs, node_id rhs) { return b.mk_basic(OP_EQ, {lhs, rhs}); };
        switch (plan.kind) {
        case 3: result = numeral(plan.number, plan.width); break;
        case 4: result = b.boolean(plan.number != 0); break;
        case 5: result = b.mk_bv(bv_operator(plan.opcode), {x}); break;
        case 6: result = b.mk_bv(bv_operator(plan.opcode), {x, y}); break;
        case 7: result = extract(plan.high, plan.low, x); break;
        case 8: result = extend(plan.opcode == 19, plan.high, x); break;
        case 100: {
            sbuffer<node_id, 3> args;
            for (auto child : b.args_view(x)) args.push_back(child);
            auto original = b.args_view({plan.result});
            for (unsigned i = 1; i < original.size(); ++i) args.push_back(original[i]);
            result = b.mk_bv(bv_operator(plan.opcode), args);
            break;
        }
        case 101: {
            auto negative = b.mk_bv(OP_BNEG, {y});
            result = b.mk_bv(OP_BADD, {x, negative});
            break;
        }
        case 102: {
            sbuffer<node_id, 3> args;
            for (auto child : b.args_view(x)) args.push_back(b.mk_bv(OP_BNEG, {child}));
            result = b.mk_bv(OP_BADD, args);
            break;
        }
        case 105: {
            sbuffer<node_id, 3> pieces;
            unsigned offset = width(x);
            for (auto child : b.args_view(x)) {
                unsigned w = width(child);
                offset -= w;
                if (offset > plan.high || offset + w <= plan.low) continue;
                unsigned high = std::min(plan.high, offset + w - 1) - offset;
                unsigned low = std::max(plan.low, offset) - offset;
                pieces.push_back(extract(high, low, child));
            }
            result = concat(pieces);
            break;
        }
        case 108: {
            node_id fill;
            if (plan.opcode == 19) {
                auto msb = extract(width(x) - 1, width(x) - 1, x);
                fill = repeat(plan.high, msb);
            }
            else fill = numeral(0, plan.high);
            result = concat({fill, x});
            break;
        }
        case 109: {
            auto child = b.a.arg(x, 0);
            auto w = width(child);
            auto count = plan.high - std::max(plan.low, w) + 1;
            node_id fill;
            if (b.is_bv(x, OP_SIGN_EXT)) {
                auto msb = extract(w - 1, w - 1, child);
                fill = repeat(count, msb);
            }
            else fill = numeral(0, count);
            if (plan.low >= w) result = fill;
            else {
                auto lower = extract(w - 1, plan.low, child);
                result = concat({fill, lower});
            }
            break;
        }
        case 110: {
            auto t = extract(plan.high, plan.low, b.a.arg(x, 1));
            auto e = extract(plan.high, plan.low, b.a.arg(x, 2));
            result = b.mk_basic(OP_ITE, {b.a.arg(x, 0), t, e});
            break;
        }
        case 111: {
            sbuffer<node_id, 3> args;
            for (auto child : b.args_view(x)) args.push_back(extract(plan.high, plan.low, child));
            result = b.mk_bv(b.a.get_decl(x)->get_decl_kind(), args);
            break;
        }
        case 112: {
            auto comparison = b.mk_bv(bv_operator(plan.opcode), {x, y});
            result = b.mk_basic(OP_NOT, {comparison});
            break;
        }
        case 113: result = equality(x, y); break;
        case 114: {
            auto lower = extract(plan.width - plan.high - 1, 0, x);
            auto zero = numeral(0, plan.high);
            result = concat({lower, zero});
            break;
        }
        case 115: {
            auto zero = numeral(0, plan.high);
            auto upper = extract(plan.width - 1, plan.high, x);
            result = concat({zero, upper});
            break;
        }
        case 148: {
            auto sign = extract(plan.width - 1, plan.width - 1, x);
            auto fill = repeat(plan.high, sign);
            auto upper = extract(plan.width - 1, plan.high, x);
            result = concat({fill, upper});
            break;
        }
        case 116: case 137: {
            auto sign = bit(x, width(x) - 1);
            auto t = numeral(plan.kind == 137 ? 1 : -1, width(x));
            auto e = numeral(plan.kind == 137 ? -1 : 0, width(x));
            result = b.mk_basic(OP_ITE, {sign, t, e});
            break;
        }
        case 117: {
            auto lower = extract(plan.width - plan.high - 1, 0, x);
            auto upper = extract(plan.width - 1, plan.width - plan.high, x);
            result = concat({lower, upper});
            break;
        }
        case 118: {
            sbuffer<node_id, 3> args(plan.high, x);
            result = concat(args);
            break;
        }
        case 119: {
            auto lower = extract(plan.high - 1, 0, x);
            auto upper = extract(plan.width - 1, plan.high, x);
            result = concat({lower, upper});
            break;
        }
        case 120: result = b.a.arg(x, plan.high); break;
        case 121: result = bit(x, plan.high); break;
        case 122: {
            auto child = bit(b.a.arg(x, 0), plan.high);
            result = b.mk_basic(OP_NOT, {child});
            break;
        }
        case 123: {
            auto args = b.args_view(x);
            unsigned index = plan.high;
            result = {};
            for (unsigned i = args.size(); i > 0; --i) {
                if (index < width(args[i - 1])) { result = bit(args[i - 1], index); break; }
                index -= width(args[i - 1]);
            }
            if (result.index == node_id::null_index) throw std::invalid_argument("invalid certified bit index");
            break;
        }
        case 124: {
            auto t = bit(b.a.arg(x, 1), plan.high);
            auto e = bit(b.a.arg(x, 2), plan.high);
            result = b.mk_basic(OP_ITE, {b.a.arg(x, 0), t, e});
            break;
        }
        case 125: {
            auto kind = b.is_bv(x, OP_BAND) ? OP_AND : b.is_bv(x, OP_BOR) ? OP_OR : OP_XOR;
            if (kind == OP_XOR) {
                result = bit(b.a.arg(x, 0), plan.high);
                for (unsigned i = 1, count = b.a.num_args(x); i < count; ++i) {
                    auto next = bit(b.a.arg(x, i), plan.high);
                    result = b.mk_basic(OP_XOR, {result, next});
                }
            }
            else {
                sbuffer<node_id, 3> args;
                for (auto child : b.args_view(x)) args.push_back(bit(child, plan.high));
                result = b.mk_basic(kind, args);
            }
            break;
        }
        case 126: {
            auto args = b.args_view({source.index == node_id::null_index ? plan.result : source.index});
            sbuffer<node_id, 3> pieces;
            auto one = numeral(1, 1), zero = numeral(0, 1);
            for (unsigned i = args.size(); i > 0; --i) pieces.push_back(b.mk_basic(OP_ITE, {args[i - 1], one, zero}));
            result = concat(pieces);
            break;
        }
        case 127: {
            bool left = b.is_bv(x, OP_CONCAT);
            auto parts = b.args_view(left ? x : y);
            auto opposite = left ? y : x;
            unsigned offset = width(opposite);
            sbuffer<node_id, 3> conjuncts;
            for (auto part : parts) {
                unsigned w = width(part);
                offset -= w;
                auto other = extract(offset + w - 1, offset, opposite);
                conjuncts.push_back(equality(part, other));
            }
            result = b.mk_basic(OP_AND, conjuncts);
            break;
        }
        case 128: {
            auto value = bit(x, 0);
            rational number;
            b.bv_numeral(y, number);
            result = number.is_one() ? value : b.mk_basic(OP_NOT, {value});
            break;
        }
        case 129: {
            node_id condition;
            if (plan.opcode == 55) condition = equality(x, y);
            else {
                auto constant = numeral(plan.opcode == 56 ? 0 : -1, width(x));
                condition = equality(x, constant);
                if (plan.opcode == 56) condition = b.mk_basic(OP_NOT, {condition});
            }
            auto one = numeral(1, 1), zero = numeral(0, 1);
            result = b.mk_basic(OP_ITE, {condition, one, zero});
            break;
        }
        case 130: {
            sbuffer<node_id, 3> args;
            for (auto child : b.args_view(x)) args.push_back(int2bv(child, plan.width));
            auto op = b.a.get_decl(x)->get_decl_kind();
            result = b.mk_bv(op == OP_ADD ? OP_BADD : op == OP_MUL ? OP_BMUL : op == OP_SUB ? OP_BSUB : OP_BNEG, args);
            break;
        }
        case 131: {
            auto value = b.mk_bv(OP_UBV2INT, {x});
            auto modulus = b.number(rational::power_of_two(width(x)), b.arith.mk_int());
            auto negative = b.mk_arith(OP_SUB, {value, modulus});
            auto sign = bit(x, width(x) - 1);
            result = b.mk_basic(OP_ITE, {sign, negative, value});
            break;
        }
        case 132: {
            unsigned offset = width(x);
            sbuffer<node_id, 3> summands;
            for (auto child : b.args_view(x)) {
                offset -= width(child);
                auto value = b.mk_bv(OP_UBV2INT, {child});
                if (offset) {
                    auto coefficient = b.number(rational::power_of_two(offset), b.arith.mk_int());
                    value = b.mk_arith(OP_MUL, {coefficient, value});
                }
                summands.push_back(value);
            }
            result = summands.size() == 1 ? summands[0] : b.mk_arith(OP_ADD, summands);
            break;
        }
        case 133: case 134: {
            auto zero_kind = plan.opcode == 36 ? OP_BUDIV0 : plan.opcode == 37 ? OP_BUREM0 :
                             plan.opcode == 38 ? OP_BSDIV0 : plan.opcode == 39 ? OP_BSREM0 : OP_BSMOD0;
            auto undefined = b.mk_bv(zero_kind, {x});
            if (plan.kind == 134) result = undefined;
            else {
                auto fixed = b.mk_bv(bv_operator(plan.opcode + 5), {x, y});
                auto zero = numeral(0, width(x));
                auto condition = equality(y, zero);
                result = b.mk_basic(OP_ITE, {condition, undefined, fixed});
            }
            break;
        }
        case 135: {
            auto mask = b.bv_number(rational::power_of_two(plan.high) - rational(1), width(x));
            result = b.mk_bv(OP_BAND, {x, mask});
            break;
        }
        case 138: case 139: {
            auto minimum = b.bv_number(-rational::power_of_two(width(x) - 1), width(x));
            auto lhs = equality(x, minimum);
            if (plan.kind == 138) result = lhs;
            else {
                auto all = numeral(-1, width(y));
                auto rhs = equality(y, all);
                result = b.mk_basic(OP_AND, {lhs, rhs});
            }
            break;
        }
        case 140: {
            auto sum = b.mk_bv(OP_BADD, {x, y});
            result = b.mk_bv(OP_ULT, {sum, x});
            break;
        }
        case 142: {
            auto value = b.mk_bv(plan.opcode == 62 ? OP_BADD : OP_BSUB, {x, y});
            unsigned msb = width(x) - 1;
            auto sx = bit(x, msb), sy = bit(y, msb), sr = bit(value, msb);
            auto same_sign = equality(sx, sy);
            auto same_result = equality(sx, sr);
            auto changed = b.mk_basic(OP_NOT, {same_result});
            if (plan.opcode == 63) same_sign = b.mk_basic(OP_NOT, {same_sign});
            result = b.mk_basic(OP_AND, {same_sign, changed});
            break;
        }
        case 143: {
            unsigned w = width(x);
            bool sign = plan.opcode != 64 && plan.opcode != 65;
            auto lhs = extend(sign, w, x), rhs = extend(sign, w, y);
            auto product = b.mk_bv(OP_BMUL, {lhs, rhs});
            if (!sign) {
                auto high = extract(2 * w - 1, w, product);
                auto zero = numeral(0, w);
                result = equality(high, zero);
                if (plan.opcode == 65) result = b.mk_basic(OP_NOT, {result});
            }
            else {
                auto lower = b.bv_number(-rational::power_of_two(w - 1), 2 * w);
                auto upper = b.bv_number(rational::power_of_two(w - 1) - rational(1), 2 * w);
                auto above = b.mk_bv(OP_SLEQ, {product, upper});
                auto below = b.mk_bv(OP_SLEQ, {lower, product});
                if (plan.opcode == 66) result = above;
                else if (plan.opcode == 67) result = below;
                else {
                    auto both = b.mk_basic(OP_AND, {above, below});
                    result = b.mk_basic(OP_NOT, {both});
                }
            }
            break;
        }
        case 144: {
            auto z = b.a.find({plan.third});
            auto xy = b.mk_basic(OP_AND, {x, y});
            auto xz = b.mk_basic(OP_AND, {x, z});
            auto yz = b.mk_basic(OP_AND, {y, z});
            result = b.mk_basic(OP_OR, {xy, xz, yz});
            break;
        }
        case 145: {
            auto xy = b.mk_basic(OP_XOR, {x, y});
            result = b.mk_basic(OP_XOR, {xy, {plan.third}});
            break;
        }
        case 146: {
            sbuffer<node_id, 3> pieces;
            for (auto child : b.args_view(x)) pieces.push_back(b.mk_bv(OP_BNOT, {child}));
            result = concat(pieces);
            break;
        }
        case 147: {
            auto op = plan.opcode == 77 ? OP_BAND : plan.opcode == 78 ? OP_BOR : OP_BXOR;
            auto value = b.mk_bv(op, {x, y});
            result = b.mk_bv(OP_BNOT, {value});
            break;
        }
        default: throw std::invalid_argument("invalid certified construction plan");
        }
    }
    if (source.index != node_id::null_index) rule = b.a.get_decl(source)->get_name();
    return BR_REWRITE_FULL;
}

verified_rule certified_rewrite_builder::check(node_id source, node_id target) const {
    return static_cast<verified_rule>(Z3_Arena_Protocol_check(describe(source, target)));
}

}
