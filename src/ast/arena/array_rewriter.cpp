/*++
Copyright (c) 2026 Microsoft Corporation

--*/
#include "ast/arena/array_rewriter.h"
#include "ast/arena/arena_der_rewriter.h"
#include "params/array_rewriter_params.hpp"

namespace arena {

lbool array_rewriter::compare_indices(argument_view x, argument_view y, unsigned count) const {
    bool unknown = false;
    for (unsigned i = 1; i <= count; ++i) {
        if (b.equal(x[i], y[i])) continue;
        rational a, c;
        if ((b.numeral(x[i], a) && b.numeral(y[i], c) && a != c) ||
            (b.bv_numeral(x[i], a) && b.bv_numeral(y[i], c) && a != c) ||
            (b.is_true(x[i]) && b.is_false(y[i])) || (b.is_false(x[i]) && b.is_true(y[i])))
            return l_false;
        unknown = true;
    }
    return unknown ? l_undef : l_true;
}

node_id array_rewriter::mk_with_array(decl_kind k, argument_view args, node_id array) {
    sbuffer<node_id, 3> children;
    children.push_back(array);
    for (unsigned i = 1; i < args.size(); ++i) children.push_back(args[i]);
    return mk(k, children);
}

br_status array_rewriter::select(argument_view args, node_id& result) {
    array_rewriter_params p(*m_params);
    auto current = args[0];
    if (b.a.get_kind(current) == AST_QUANTIFIER &&
        is_lambda(b.a.get_quantifier_template(current)) &&
        b.a.num_decls(current) == args.size() - 1) {
        vector<node_id> bindings;
        for (unsigned i = args.size(); --i > 0;) bindings.push_back(args[i]);
        result = arena_der_rewriter(b).instantiate(b.a.arg(current, 0), bindings);
        return BR_REWRITE_FULL;
    }
    while (is(current, OP_STORE)) {
        if (!b.m.limit().inc()) throw rewriter_exception(Z3_CANCELED_MSG);
        auto stored = b.args_view(current);
        auto cmp = compare_indices(args, stored, args.size() - 1);
        if (cmp == l_true) { result = stored.back(); return BR_DONE; }
        if (cmp == l_false) { current = stored[0]; continue; }
        if (!m_params->get_bool("arena_private_store", false) &&
            (p.blast_select_store() ||
             (p.expand_select_store() && !is(stored[0], OP_STORE)) || is(stored[0], OP_CONST_ARRAY))) {
            vector<node_id> equalities;
            for (unsigned i = 1; i < args.size(); ++i)
                equalities.push_back(b.mk_basic(OP_EQ, {stored[i], args[i]}));
            auto condition = equalities.size() == 1 ? equalities[0] : b.mk_basic(OP_AND, equalities);
            auto fallback = mk_with_array(OP_SELECT, args, stored[0]);
            result = b.mk_basic(OP_ITE, {condition, stored.back(), fallback});
            return BR_REWRITE_FULL;
        }
        break;
    }
    if (is(current, OP_CONST_ARRAY)) { result = b.a.arg(current, 0); return BR_DONE; }
    if (is(current, OP_ARRAY_MAP)) {
        auto mapped = current;
        auto* f = arrays.get_map_func_decl(b.a.get_decl(mapped));
        vector<node_id> values;
        for (auto array : b.args_view(mapped)) {
            values.push_back(mk_with_array(OP_SELECT, args, array));
        }
        result = b.mk_app(f, values);
        return BR_REWRITE_FULL;
    }
    if (is(current, OP_AS_ARRAY)) {
        auto* f = arrays.get_as_array_func_decl(b.a.get_decl(current));
        sbuffer<node_id, 3> indices;
        for (auto index : args.subview(1, args.size() - 1)) indices.push_back(index);
        result = b.mk_app(f, indices);
        return BR_REWRITE1;
    }
    if (b.is_basic(current, OP_ITE) && p.expand_select_ite()) {
        auto branch = b.args_view(current);
        auto yes = mk_with_array(OP_SELECT, args, branch[1]);
        auto no = mk_with_array(OP_SELECT, args, branch[2]);
        result = b.mk_basic(OP_ITE, {branch[0], yes, no});
        return BR_REWRITE_FULL;
    }
    if (current != args[0]) { result = mk_with_array(OP_SELECT, args, current); return BR_REWRITE1; }
    return BR_FAILED;
}

br_status array_rewriter::store(argument_view args, node_id& result) {
    if (is(args[0], OP_STORE)) {
        auto nested = b.args_view(args[0]);
        auto cmp = compare_indices(args, nested, args.size() - 2);
        if (cmp == l_true) {
            result = mk_with_array(OP_STORE, args, nested[0]);
            return BR_REWRITE_FULL;
        }
        if (cmp == l_false && array_rewriter_params(*m_params).sort_store()) {
            int order = 0;
            for (unsigned i = 1; !order && i + 1 < args.size(); ++i) order = b.compare(args[i], nested[i]);
            if (order < 0) {
                auto inner = mk_with_array(OP_STORE, args, nested[0]);
                result = mk_with_array(OP_STORE, nested, inner);
                return BR_REWRITE_FULL;
            }
        }
    }
    if (is(args[0], OP_CONST_ARRAY) && b.equal(b.a.arg(args[0], 0), args.back())) {
        result = args[0];
        return BR_DONE;
    }
    if (is(args.back(), OP_SELECT)) {
        auto selected = b.args_view(args.back());
        if (selected.size() + 1 == args.size() && b.equal(args[0], selected[0]) &&
            compare_indices(args, selected, args.size() - 2) == l_true) {
            result = args[0];
            return BR_DONE;
        }
    }
    return BR_FAILED;
}

br_status array_rewriter::reduce(node_id n, node_id& result) {
    if (b.a.get_kind(n) != AST_APP || b.a.get_decl(n)->get_family_id() != get_family_id()) return BR_FAILED;
    auto args = b.args_view(n);
    switch (b.a.get_decl(n)->get_decl_kind()) {
    case OP_SELECT: return select(args, result);
    case OP_STORE: return store(args, result);
    case OP_ARRAY_MAP: {
        vector<node_id> values;
        for (auto arg : args) {
            if (!is(arg, OP_CONST_ARRAY)) return BR_FAILED;
            values.push_back(b.a.arg(arg, 0));
        }
        auto value = b.mk_app(arrays.get_map_func_decl(b.a.get_decl(n)), values);
        parameter s(b.a.get_sort(n));
        result = b.mk(get_family_id(), OP_CONST_ARRAY, {value}, 1, &s);
        return BR_REWRITE_FULL;
    }
    case OP_SET_UNION:
    case OP_SET_INTERSECT:
    case OP_SET_COMPLEMENT:
    case OP_SET_DIFFERENCE:
    case OP_SET_SUBSET: {
        auto kind = b.a.get_decl(n)->get_decl_kind();
        if ((kind == OP_SET_UNION || kind == OP_SET_INTERSECT) && args.size() == 1) {
            result = args[0];
            return BR_DONE;
        }
        auto map = [&](decl_kind op, argument_view operands) {
            ptr_buffer<sort, 3> domain;
            domain.resize(operands.size(), b.m.mk_bool_sort());
            func_decl_ref f(b.m.mk_func_decl(b.m.get_basic_family_id(), op, 0, nullptr,
                                           domain.size(), domain.data()), b.m);
            parameter param(f.get());
            return b.mk(get_family_id(), OP_ARRAY_MAP, operands, 1, &param);
        };
        if (kind == OP_SET_DIFFERENCE) {
            auto complement = map(OP_NOT, {args[1]});
            result = map(OP_AND, {args[0], complement});
        }
        else if (kind == OP_SET_SUBSET) {
            auto intersection = map(OP_AND, args);
            result = b.mk_basic(OP_EQ, {intersection, args[0]});
        }
        else result = map(kind == OP_SET_UNION ? OP_OR : kind == OP_SET_INTERSECT ? OP_AND : OP_NOT, args);
        return BR_REWRITE_FULL;
    }
    default: return BR_FAILED;
    }
}

br_status array_rewriter::reduce_eq(node_id lhs, node_id rhs, node_id& result) {
    if (is(lhs, OP_CONST_ARRAY) && is(rhs, OP_CONST_ARRAY)) {
        result = b.mk_basic(OP_EQ, {b.a.arg(lhs, 0), b.a.arg(rhs, 0)});
        return BR_REWRITE1;
    }
    if (!is(lhs, OP_STORE)) std::swap(lhs, rhs);
    if (is(lhs, OP_STORE) && b.equal(b.a.arg(lhs, 0), rhs)) {
        auto args = b.args_view(lhs);
        auto value = args.back();
        auto selected = mk(OP_SELECT, args.subview(0, args.size() - 1));
        result = b.mk_basic(OP_EQ, {selected, value});
        return BR_REWRITE_FULL;
    }
    if (array_rewriter_params(*m_params).expand_store_eq()) {
        auto left = lhs, right = rhs;
        vector<node_id> stores;
        while (is(left, OP_STORE)) { stores.push_back(left); left = b.a.arg(left, 0); }
        while (is(right, OP_STORE)) { stores.push_back(right); right = b.a.arg(right, 0); }
        if (!stores.empty() && b.equal(left, right)) {
            vector<node_id> equalities;
            for (auto st : stores) {
                auto args = b.args_view(st);
                auto indices = args.subview(0, args.size() - 1);
                auto l = mk_with_array(OP_SELECT, indices, lhs);
                auto r = mk_with_array(OP_SELECT, indices, rhs);
                equalities.push_back(b.mk_basic(OP_EQ, {l, r}));
            }
            result = equalities.size() == 1 ? equalities[0] : b.mk_basic(OP_AND, equalities);
            return BR_REWRITE_FULL;
        }
    }
    return BR_FAILED;
}

}
