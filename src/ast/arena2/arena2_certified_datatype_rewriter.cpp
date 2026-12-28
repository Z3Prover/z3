/*++
Copyright (c) 2026 Microsoft Corporation

Ported verbatim from ast/arena/certified_datatype_rewriter (N5.9).
--*/
#include "ast/arena2/arena2_certified_datatype_rewriter.h"
#include "ast/arena/generated/Z3_Arena_Datatype_Rewriter.h"

namespace arena2 {

std::pair<br_status, symbol> certified_datatype_rewriter::reduce(node_id n, node_id& result) {
    symbol rule;
    if (b.a.get_kind(n) != AST_APP || b.a.get_decl(n)->get_family_id() != get_family_id())
        return {BR_FAILED, symbol::null};
    auto kind = b.a.get_decl(n)->get_decl_kind();
    if (kind != OP_DT_RECOGNISER && kind != OP_DT_IS && kind != OP_DT_ACCESSOR && kind != OP_DT_UPDATE_FIELD)
        return {BR_FAILED, symbol::null};
    auto br = rewrite(n, {}, false, result, rule);
    return {br, rule};
}

std::pair<br_status, symbol> certified_datatype_rewriter::reduce_eq(node_id lhs, node_id rhs, node_id& result) {
    symbol rule;
    auto br = rewrite(lhs, rhs, true, result, rule);
    return {br, rule};
}

br_status certified_datatype_rewriter::rewrite(node_id source, node_id rhs, bool equality, node_id& result, symbol& rule) {
    auto tick = [&]() { if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG); };
    tick();
    auto child = [&](node_id id, unsigned index) {
        return id.index != node_id::null_index && index < b.a.num_args(id) ?
            b.a.find(b.a.arg(id, index)) : node_id{};
    };
    auto view = [&](node_id id, unsigned selected) {
        Z3_Arena_Datatype_Rewriter_node n{};
        n.id = n.arg0 = n.arg1 = n.field = n.selected = node_id::null_index;
        n.kind = 2;
        if (id.index == node_id::null_index) return n;
        id = b.a.find(id);
        n.id = id.index;
        auto* sort = b.a.get_sort(id);
        n.sort = sort->get_id();
        n.kind = b.m.is_bool(sort) ? 0 : u.is_datatype(sort) ? 1 : 2;
        if (u.is_datatype(sort)) {
            n.domain = n.sort;
            n.count = u.get_datatype_num_constructors(sort);
            if (n.count == 1) {
                auto* sole = (*u.get_datatype_constructors(sort))[0];
                n.sole = sole->get_id();
                n.constructor_arity = sole->get_arity();
            }
        }
        n.arity = b.a.num_args(id);
        n.arg0 = child(id, 0).index;
        n.arg1 = child(id, 1).index;
        n.selected = child(id, selected).index;
        if (b.a.get_kind(id) != AST_APP) return n;
        auto* f = b.a.get_decl(id);
        n.decl = f->get_id();
        if (f->get_family_id() != get_family_id()) return n;
        func_decl* constructor = nullptr;
        func_decl* accessor = nullptr;
        switch (f->get_decl_kind()) {
        case OP_DT_RECOGNISER: n.op = 1; constructor = u.get_recognizer_constructor(f); break;
        case OP_DT_IS: n.op = 2; constructor = u.get_recognizer_constructor(f); break;
        case OP_DT_ACCESSOR: n.op = 3; accessor = f; constructor = u.get_accessor_constructor(f); break;
        case OP_DT_UPDATE_FIELD: n.op = 4; accessor = u.get_update_accessor(f);
            constructor = u.get_accessor_constructor(accessor); break;
        case OP_DT_CONSTRUCTOR: n.op = 5; constructor = f; break;
        default: return n;
        }
        n.constructor = constructor->get_id();
        n.constructor_arity = constructor->get_arity();
        n.domain = constructor->get_range()->get_id();
        auto const& fields = *u.get_constructor_accessors(constructor);
        n.signature = fields.size() == n.constructor_arity && f->get_arity() == n.arity;
        if (accessor) {
            n.accessor = accessor->get_id();
            n.field_sort = accessor->get_range()->get_id();
            for (unsigned i = 0; i < fields.size(); ++i) {
                tick();
                if (fields[i] == accessor) n.field = i;
            }
            n.signature &= n.field < fields.size() && f->get_domain(0)->get_id() == n.domain;
            if (n.op == 3)
                n.signature &= n.sort == n.field_sort && n.arity == 1;
            else
                n.signature &= n.arity == 2 && n.sort == n.domain &&
                    f->get_domain(1)->get_id() == n.field_sort;
        }
        else if (n.op == 5) {
            n.signature &= n.sort == n.domain;
            for (unsigned i = 0; i < fields.size(); ++i) {
                tick();
                n.signature &= constructor->get_domain(i) == fields[i]->get_range() &&
                    b.a.get_sort(child(id, i)) == fields[i]->get_range();
            }
        }
        else n.signature &= n.arity == 1 && n.kind == 0 && f->get_domain(0)->get_id() == n.domain;
        return n;
    };
    Z3_Arena_Datatype_Rewriter_request p{};
    p.source = view(source, node_id::null_index);
    p.a = view(equality ? source : child(source, 0), p.source.field);
    p.r = view(equality ? rhs : node_id{}, node_id::null_index);
    p.base = view(child({p.a.id}, 0), node_id::null_index);
    p.v = view(child(equality || p.source.op != 4 ? node_id{p.a.id} : source, 1), node_id::null_index);
    p.selected = view(child({p.a.id}, p.source.field), node_id::null_index);
    if (equality) {
        p.source.op = 6;
        p.source.kind = 0;
        p.source.sort = b.m.mk_bool_sort()->get_id();
        p.source.arity = 2;
        p.source.arg0 = p.a.id;
        p.source.arg1 = p.r.id;
        p.source.signature = true;
    }
    auto code = Z3_Arena_Datatype_Rewriter_classify(p);
    node_id a{p.a.id}, base{p.base.id}, v{p.v.id};
    switch (code) {
    case 0: return BR_FAILED;
    case 1: {
        auto* f = u.get_constructor_is(u.get_recognizer_constructor(b.a.get_decl(source)));
        result = b.mk_app(f, {a});
        break;
    }
    case 2: result = b.boolean(true); break;
    case 3: case 7: result = b.mk_app(b.a.get_decl(source), {base}); break;
    case 4: result = b.boolean(p.a.constructor == p.source.constructor); break;
    case 5: result = {p.selected.id}; break;
    case 6: result = v; break;
    case 8: {
        vector<node_id> args;
        for (unsigned i = 0; i < p.a.arity; ++i) {
            tick();
            args.push_back(i == p.source.field ? v : child(a, i));
        }
        result = b.mk_app(b.a.get_decl(a), args);
        break;
    }
    case 9: result = a; break;
    case 10: result = b.boolean(false); break;
    case 11: {
        vector<node_id> equalities;
        for (unsigned i = 0; i < p.a.arity; ++i) {
            tick();
            auto left = child(a, i), right = child({p.r.id}, i);
            equalities.push_back(b.mk_basic(OP_EQ, {left, right}));
        }
        result = equalities.empty() ? b.boolean(true) : equalities.size() == 1 ?
            equalities[0] : b.mk_basic(OP_AND, equalities);
        break;
    }
    default: throw std::logic_error("invalid certified datatype rule");
    }
    rule = equality ? symbol("=") : b.a.get_decl(source)->get_name();
    return code == 1 || code == 3 || code == 7 || code == 8 || code == 11 ? BR_REWRITE_FULL : BR_DONE;
}

}
