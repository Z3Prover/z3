/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    arena2_certified_array_rewriter.cpp

Abstract:

    Certified array rewriter for arena2_rewriter; a port of
    arena/certified_array_rewriter.cpp (ARENA2_PLAN.md 19.5, N5.8). Only the namespace
    and includes differ.

--*/
#include "ast/arena2/arena2_certified_array_rewriter.h"
#include "ast/arena/generated/Z3_Arena_Array_Rewriter.h"
#include "params/array_rewriter_params.hpp"

namespace arena2 {

std::pair<br_status, symbol> certified_array_rewriter::reduce(node_id n, node_id& result) {
    symbol rule;
    if (b.a.get_kind(n) != AST_APP || b.a.get_decl(n)->get_family_id() != get_family_id())
        return {BR_FAILED, symbol::null};
    auto br = rewrite(n, {}, false, result, rule);
    return {br, rule};
}

std::pair<br_status, symbol> certified_array_rewriter::reduce_eq(node_id lhs, node_id rhs, node_id& result) {
    symbol rule;
    if (!b.is(lhs, get_family_id(), OP_CONST_ARRAY) && !b.is(lhs, get_family_id(), OP_STORE))
        std::swap(lhs, rhs);
    auto br = rewrite(lhs, rhs, true, result, rule);
    return {br, rule};
}

br_status certified_array_rewriter::rewrite(node_id lhs, node_id rhs, bool equality, node_id& result, symbol& rule) {
    auto view = [&](node_id id) {
        Z3_Arena_Array_Rewriter_node n{};
        n.id = n.arg0 = n.arg1 = n.arg2 = n.last = node_id::null_index;
        n.kind = n.domain_kind = n.domain2_kind = n.range_kind = 3;
        if (id.index == node_id::null_index) return n;
        id = b.a.find(id);
        n.id = id.index;
        auto* sort = b.a.get_sort(id);
        n.sort = sort->get_id();
        n.kind = b.m.is_bool(sort) ? 0 : b.arith.is_int(sort) ? 1 : arrays.is_array(sort) ? 2 : 3;
        if (arrays.is_array(sort)) {
            n.dims = get_array_arity(sort);
            auto* domain = get_array_domain(sort, 0);
            auto* range = get_array_range(sort);
            n.domain = domain->get_id();
            n.domain_kind = b.m.is_bool(domain) ? 0 : b.arith.is_int(domain) ? 1 : 3;
            if (n.dims > 1) {
                auto* second = get_array_domain(sort, 1);
                n.domain2 = second->get_id();
                n.domain2_kind = b.m.is_bool(second) ? 0 : b.arith.is_int(second) ? 1 : 3;
            }
            n.range = range->get_id();
            n.range_kind = b.m.is_bool(range) ? 0 : 3;
        }
        n.arity = b.a.num_args(id);
        if (n.arity) n.arg0 = b.a.arg(id, 0).index;
        if (n.arity > 1) n.arg1 = b.a.arg(id, 1).index;
        if (n.arity > 2) n.arg2 = b.a.arg(id, 2).index;
        if (n.arity) n.last = b.a.arg(id, n.arity - 1).index;
        if (b.a.get_kind(id) == AST_APP) {
            auto* decl = b.a.get_decl(id);
            n.parameters = decl->get_num_parameters();
            if (decl->get_family_id() == get_family_id()) {
                switch (decl->get_decl_kind()) {
                case OP_SELECT: n.op = 1; break;
                case OP_STORE: n.op = 2; break;
                case OP_CONST_ARRAY: n.op = 3; break;
                case OP_ARRAY_MAP:
                case OP_AS_ARRAY: {
                    n.op = decl->get_decl_kind() == OP_ARRAY_MAP ? 4 : 12;
                    auto* f = n.op == 4 ? arrays.get_map_func_decl(decl) : arrays.get_as_array_func_decl(decl);
                    n.function_id = f->get_id();
                    n.function_arity = f->get_arity();
                    if (f->get_arity()) n.function_domain = f->get_domain(0)->get_id();
                    if (f->get_arity() > 1) n.function_domain2 = f->get_domain(1)->get_id();
                    n.function_range = f->get_range()->get_id();
                    if (f->get_family_id() == b.m.get_basic_family_id() &&
                        ((f->get_decl_kind() == OP_NOT && f->get_arity() == 1) ||
                         ((f->get_decl_kind() == OP_AND || f->get_decl_kind() == OP_OR) &&
                          f->get_arity() == 2))) {
                        bool boolean = b.m.is_bool(f->get_range());
                        for (unsigned i = 0; i < f->get_arity(); ++i)
                            boolean &= b.m.is_bool(f->get_domain(i));
                        if (boolean)
                            n.function_op = f->get_decl_kind() == OP_NOT ? 1 :
                                            f->get_decl_kind() == OP_AND ? 2 : 3;
                    }
                    break;
                }
                case OP_SET_UNION: n.op = 10; break;
                case OP_SET_INTERSECT: n.op = 11; break;
                case OP_SET_DIFFERENCE: n.op = 13; break;
                case OP_SET_SUBSET: n.op = 14; break;
                default: break;
                }
            }
        }
        if (b.is_basic(id, OP_ITE)) n.op = 5;
        else if (b.is_true(id)) n.op = 7;
        else if (b.is_false(id)) n.op = 8;
        else {
            rational value;
            if (b.arith.is_int(sort) && b.numeral(id, value) && value.is_int32()) {
                n.op = 9;
                n.number_valid = true;
                n.number = value.get_int32();
            }
        }
        return n;
    };
    auto child = [&](Z3_Arena_Array_Rewriter_node const& n, unsigned index) {
        return index < n.arity ? b.a.arg({n.id}, index) : node_id{};
    };
    Z3_Arena_Array_Rewriter_request p{};
    p.source = view(lhs);
    p.a = view(equality ? lhs : child(p.source, 0));
    p.i = view(equality ? rhs : child(p.source, 1));
    p.v = view(equality || !p.source.arity ? node_id{} : child(p.source, p.source.arity - 1));
    p.base = view(child(p.a, 0));
    p.si = view(child(p.a, 1));
    p.sv = view(child(p.a, p.a.arity ? p.a.arity - 1 : node_id::null_index));
    if (p.source.op == 4 && p.source.arity == 2 &&
        p.a.op == 4 && p.a.function_op == 1 && p.a.arity == 1) {
        p.si = view(child(p.base, 0));
        p.sv = view(child(p.base, 1));
    }
    p.other0 = view(child(equality ? p.i : p.v, 0));
    p.other1 = view(child(p.v, 1));
    auto deep = p.source.op == 4 && p.source.arity == 2 ? p.other0 : p.base;
    p.deep0 = view(child(deep, 0));
    p.deep1 = view(child(deep, 1));
    p.deep2 = view(child(deep, deep.arity ? deep.arity - 1 : node_id::null_index));
    p.j = view(equality ? node_id{} : child(p.source, 2));
    p.sj = view(child(p.a, 2));
    p.oj = view(child(p.v, 2));
    p.dj = view(child(deep, 2));
    if (equality) {
        p.source.op = 6;
        p.source.kind = 0;
        p.source.sort = b.m.mk_bool_sort()->get_id();
        p.source.arity = 2;
        p.source.parameters = 0;
        p.source.arg0 = p.a.id;
        p.source.arg1 = p.i.id;
    }
    array_rewriter_params params(*m_params);
    p.private_store = m_arena_params->private_store();
    p.blast = params.blast_select_store();
    p.expand_store = params.expand_select_store();
    p.expand_ite = params.expand_select_ite();
    p.sort_store = params.sort_store();
    p.index_before = p.sort_store && p.source.op == 2 && p.a.op == 2 &&
        p.i.id != node_id::null_index && p.si.id != node_id::null_index &&
        p.i.arity == 0 && p.si.arity == 0 &&
        (p.source.dims == 1 ||
         (p.j.id != node_id::null_index && p.sj.id != node_id::null_index &&
          p.j.arity == 0 && p.sj.arity == 0)) &&
        (b.compare({p.i.id}, {p.si.id}) < 0 ||
         (p.source.dims == 2 && p.i.id == p.si.id &&
          b.compare({p.j.id}, {p.sj.id}) < 0));
    auto code = Z3_Arena_Array_Rewriter_classify(p);
    auto select = [&](node_id array, node_id first, node_id second) {
        return get_array_arity(b.a.get_sort(array)) == 1 ?
            b.mk(get_family_id(), OP_SELECT, {array, first}) :
            b.mk(get_family_id(), OP_SELECT, {array, first, second});
    };
    auto store = [&](node_id array, node_id first, node_id second, node_id value) {
        return get_array_arity(b.a.get_sort(array)) == 1 ?
            b.mk(get_family_id(), OP_STORE, {array, first, value}) :
            b.mk(get_family_id(), OP_STORE, {array, first, second, value});
    };
    auto boolean_map = [&](decl_kind op, std::initializer_list<node_id> args) {
        ptr_buffer<sort, 2> domain;
        domain.resize(static_cast<unsigned>(args.size()), b.m.mk_bool_sort());
        func_decl_ref f(b.m.mk_func_decl(b.m.get_basic_family_id(), op, 0, nullptr,
                                       domain.size(), domain.data()), b.m);
        parameter function(f.get());
        return b.mk(get_family_id(), OP_ARRAY_MAP, args, 1, &function);
    };
    node_id a{p.a.id}, i{p.i.id}, v{p.v.id}, base{p.base.id}, si{p.si.id}, sv{p.sv.id};
    node_id j{p.j.id}, sj{p.sj.id};
    switch (code) {
    case 0: return BR_FAILED;
    case 1: result = sv; break;
    case 2: result = select(base, i, j); break;
    case 3: {
        auto condition = b.mk_basic(OP_EQ, {si, i});
        if (p.a.dims == 2) {
            auto second = b.mk_basic(OP_EQ, {sj, j});
            condition = b.mk_basic(OP_AND, {condition, second});
        }
        auto fallback = select(base, i, j);
        result = b.mk_basic(OP_ITE, {condition, sv, fallback});
        break;
    }
    case 4: result = base; break;
    case 5: {
        auto yes = select(si, i, j);
        auto no = select(sv, i, j);
        result = b.mk_basic(OP_ITE, {base, yes, no});
        break;
    }
    case 6: result = store(base, i, j, v); break;
    case 7: case 8: case 12: case 28: result = a; break;
    case 9: {
        auto* f = arrays.get_map_func_decl(b.a.get_decl(lhs));
        auto value = p.source.arity == 1 ? b.mk_app(f, {base}) :
                                         b.mk_app(f, {base, {p.other0.id}});
        parameter sort(b.a.get_sort(lhs));
        result = b.mk(get_family_id(), OP_CONST_ARRAY, {value}, 1, &sort);
        break;
    }
    case 10: result = b.mk_basic(OP_EQ, {base, {p.other0.id}}); break;
    case 11: {
        auto selected = select(base, si, sj);
        result = b.mk_basic(OP_EQ, {selected, sv});
        break;
    }
    case 13: {
        auto selected = select(base, i, j);
        auto* f = arrays.get_map_func_decl(b.a.get_decl(a));
        if (p.a.arity == 1)
            result = b.mk_app(f, {selected});
        else {
            auto other = select(si, i, j);
            result = b.mk_app(f, {selected, other});
        }
        break;
    }
    case 14: {
        auto* f = arrays.get_as_array_func_decl(b.a.get_decl(a));
        result = p.a.dims == 1 ? b.mk_app(f, {i}) : b.mk_app(f, {i, j});
        break;
    }
    case 15: {
        auto inner = store(base, i, j, v);
        result = store(inner, si, sj, sv);
        break;
    }
    case 16: {
        auto inner = store({p.deep0.id}, si, sj, sv);
        result = store(inner, i, j, v);
        break;
    }
    case 17: result = base; break;
    case 18:
    case 24: result = i; break;
    case 26: result = a; break;
    case 19:
    case 25: {
        auto value = b.boolean(code == 25);
        parameter sort(b.a.get_sort(lhs));
        result = b.mk(get_family_id(), OP_CONST_ARRAY, {value}, 1, &sort);
        break;
    }
    case 20: {
        node_id other{p.a.id == p.deep0.id ? p.deep1.id : p.deep0.id};
        auto complement = boolean_map(OP_NOT, {other});
        result = boolean_map(OP_AND, {a, complement});
        break;
    }
    case 27: {
        node_id other{p.i.id == p.si.id ? p.sv.id : p.si.id};
        auto complement = boolean_map(OP_NOT, {other});
        result = boolean_map(OP_AND, {i, complement});
        break;
    }
    case 21: result = boolean_map(OP_OR, {a, i}); break;
    case 22: {
        auto complement = boolean_map(OP_NOT, {i});
        result = boolean_map(OP_AND, {a, complement});
        break;
    }
    case 23: {
        auto intersection = boolean_map(OP_AND, {a, i});
        result = b.mk_basic(OP_EQ, {intersection, a});
        break;
    }
    default: throw std::logic_error("invalid certified array rule");
    }
    rule = equality ? symbol("=") : b.a.get_decl(lhs)->get_name();
    return code == 1 || code == 4 || code == 7 || code == 8 || code == 12 ? BR_DONE : BR_REWRITE_FULL;
}

}
