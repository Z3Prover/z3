/*++
Copyright (c) 2026 Microsoft Corporation

--*/
#include "ast/arena/certified_finite_set_rewriter.h"
#include "ast/arena/generated/Z3_Arena_FiniteSet_Rewriter.h"
#include "ast/array_decl_plugin.h"
#include "ast/finite_set_decl_plugin.h"

namespace arena {

br_status certified_finite_set_rewriter::reduce(node_id n, node_id& result, symbol& rule) {
    if (b.a.get_kind(n) != AST_APP || b.a.get_decl(n)->get_family_id() != get_family_id())
        return BR_FAILED;
    auto input = m_builder.input(n);
    auto sort_id = [&](Z3_Arena_Protocol_node const& v) {
        return v.id < 3758096384u ? b.a.get_sort({v.id})->get_id() : 0;
    };
    Z3_Arena_FiniteSet_Rewriter_sort_ids ids{
        sort_id(input.source), sort_id(input.left), sort_id(input.right), sort_id(input.factor),
        sort_id(input.atom), sort_id(input.right0), sort_id(input.right1)};
    auto plan = Z3_Arena_FiniteSet_Rewriter_transport(input, ids);
    auto status = m_builder.apply(n, plan, result, rule);
    return status == BR_FAILED ? extend(n, {}, false, result, rule) : status;
}

br_status certified_finite_set_rewriter::reduce_eq(node_id lhs, node_id rhs, node_id& result, symbol& rule) {
    return extend(lhs, rhs, true, result, rule);
}

br_status certified_finite_set_rewriter::extend(node_id lhs, node_id rhs, bool equality,
                                               node_id& result, symbol& rule) {
    finite_set_util fs(b.m);
    array_util arrays(b.m);
    auto view = [&](node_id id) {
        Z3_Arena_FiniteSet_Rewriter_node n{};
        n.id = n.arg0 = n.arg1 = node_id::null_index;
        if (id.index == node_id::null_index) return n;
        id = b.a.find(id);
        n.id = id.index;
        auto* s = b.a.get_sort(id);
        n.sort_id = s->get_id();
        n.sort_tag = b.m.is_bool(s) ? 0 : b.arith.is_int(s) ? 1 :
            fs.is_finite_set(s) ? 7 : arrays.is_array(s) ? 8 : 2;
        sort* element = nullptr;
        if (fs.is_finite_set(s, element)) n.width = element->get_id();
        n.arity = b.a.num_args(id);
        if (n.arity) n.arg0 = b.a.arg(id, 0).index;
        if (n.arity > 1) n.arg1 = b.a.arg(id, 1).index;
        if (b.a.get_kind(id) == AST_APP) {
            auto* decl = b.a.get_decl(id);
            n.parameters = decl->get_num_parameters();
            if (decl->get_family_id() == get_family_id()) {
                switch (decl->get_decl_kind()) {
                case OP_FINITE_SET_EMPTY: n.op = 120; break;
                case OP_FINITE_SET_SINGLETON: n.op = 121; break;
                case OP_FINITE_SET_UNION: n.op = 122; break;
                case OP_FINITE_SET_INTERSECT: n.op = 123; break;
                case OP_FINITE_SET_DIFFERENCE: n.op = 124; break;
                case OP_FINITE_SET_IN: n.op = 126; break;
                case OP_FINITE_SET_RANGE: n.op = 127; break;
                case OP_FINITE_SET_SIZE: n.op = 128; break;
                case OP_FINITE_SET_MAP: n.op = 129; break;
                case OP_FINITE_SET_FILTER: n.op = 130; break;
                default: break;
                }
            }
        }
        return n;
    };
    auto child = [&](Z3_Arena_FiniteSet_Rewriter_node const& n, unsigned index) {
        return index < n.arity ? b.a.arg({n.id}, index) : node_id{};
    };
    Z3_Arena_FiniteSet_Rewriter_extension p{};
    auto& q = p.packet;
    q.source = view(lhs);
    q.left = view(equality ? lhs : child(q.source, 0));
    q.right = view(equality ? rhs : child(q.source, 1));
    q.factor = view(child(q.left, 0));
    q.atom = view(child(q.left, 1));
    q.right0 = view(child(q.right, 0));
    q.right1 = view(child(q.right, 1));
    p.integer_sort = b.arith.mk_int()->get_id();
    p.boolean_sort = b.m.mk_bool_sort()->get_id();
    if (q.left.id != node_id::null_index) {
        auto* s = b.a.get_sort({q.left.id});
        if (arrays.is_array(s)) {
            p.function_dims = get_array_arity(s);
            if (p.function_dims == 1) {
                p.function_domain = get_array_domain(s, 0)->get_id();
                p.function_range = get_array_range(s)->get_id();
            }
        }
    }
    if (equality) {
        q.source.op = 131;
        q.source.sort_tag = 0;
        q.source.sort_id = p.boolean_sort;
        q.source.arity = 2;
        q.source.parameters = 0;
        q.source.arg0 = q.left.id;
        q.source.arg1 = q.right.id;
    }
    auto code = Z3_Arena_FiniteSet_Rewriter_classify_extension(p);
    if (!code) return BR_FAILED;
    if (!b.m.limit().inc()) throw rewriter_exception(Z3_CANCELED_MSG);
    node_id left{q.left.id}, right{q.right.id};
    node_id lo{q.factor.id}, hi{q.atom.id}, r0{q.right0.id}, r1{q.right1.id};
    auto mk = [&](decl_kind op, std::initializer_list<node_id> args) {
        return b.mk(get_family_id(), op, args);
    };
    auto empty = [&]() {
        parameter s(b.a.get_sort({q.source.id}));
        return b.mk(get_family_id(), OP_FINITE_SET_EMPTY, {}, 1, &s);
    };
    auto number = [&](unsigned value) {
        return b.number(rational(value), b.arith.mk_int());
    };
    auto select = [&](node_id value) {
        return b.mk(arrays.get_family_id(), OP_SELECT, {left, value});
    };
    switch (code) {
    case 1: {
        auto lower_test = b.mk_arith(OP_LE, {lo, r0});
        auto lower = b.mk_basic(OP_ITE, {lower_test, r0, lo});
        auto upper_test = b.mk_arith(OP_LE, {hi, r1});
        auto upper = b.mk_basic(OP_ITE, {upper_test, hi, r1});
        result = mk(OP_FINITE_SET_RANGE, {lower, upper});
        break;
    }
    case 2: {
        auto lower = b.mk_arith(OP_LE, {r0, left});
        auto upper = b.mk_arith(OP_LE, {left, r1});
        result = b.mk_basic(OP_AND, {lower, upper});
        break;
    }
    case 3: result = number(q.left.op == 120 ? 0 : 1); break;
    case 4: {
        auto condition = b.mk_arith(OP_LE, {lo, hi});
        auto distance = b.mk_arith(OP_SUB, {hi, lo});
        auto one = number(1);
        auto count = b.mk_arith(OP_ADD, {distance, one});
        auto zero = number(0);
        result = b.mk_basic(OP_ITE, {condition, count, zero});
        break;
    }
    case 5:
        if (q.right.op == 120) result = empty();
        else {
            auto value = select(r0);
            result = mk(OP_FINITE_SET_SINGLETON, {value});
        }
        break;
    case 6: {
        auto first = mk(OP_FINITE_SET_MAP, {left, r0});
        auto second = mk(OP_FINITE_SET_MAP, {left, r1});
        result = mk(OP_FINITE_SET_UNION, {first, second});
        break;
    }
    case 7: result = right; break;
    case 8: {
        auto condition = select(r0);
        auto absent = empty();
        result = b.mk_basic(OP_ITE, {condition, right, absent});
        break;
    }
    case 9: {
        auto first = mk(OP_FINITE_SET_FILTER, {left, r0});
        auto second = mk(OP_FINITE_SET_FILTER, {left, r1});
        auto op = q.right.op == 122 ? OP_FINITE_SET_UNION :
                  q.right.op == 123 ? OP_FINITE_SET_INTERSECT : OP_FINITE_SET_DIFFERENCE;
        result = mk(op, {first, second});
        break;
    }
    case 10: result = b.mk_basic(OP_EQ, {lo, r0}); break;
    default: UNREACHABLE(); return BR_FAILED;
    }
    rule = equality ? symbol("=") : b.a.get_decl(lhs)->get_name();
    return code == 3 || code == 7 ? BR_DONE : BR_REWRITE_FULL;
}

}
