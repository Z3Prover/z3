/*++
Copyright (c) 2026 Microsoft Corporation

--*/
#include "ast/arena/array_rewriter.h"
#include "params/array_rewriter_params.hpp"

namespace arena {

lbool array_rewriter::compare_indices(vector<node_id> const& x, vector<node_id> const& y, unsigned count) const {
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

br_status array_rewriter::select(vector<node_id> args, node_id& result) {
    array_rewriter_params p(*m_params);
    auto original = args[0];
    while (is(args[0], OP_STORE)) {
        if (!b.m.limit().inc()) throw rewriter_exception(Z3_CANCELED_MSG);
        auto stored = b.args(args[0]);
        auto cmp = compare_indices(args, stored, args.size() - 1);
        if (cmp == l_true) { result = stored.back(); return BR_DONE; }
        if (cmp == l_false) { args[0] = stored[0]; continue; }
        if (!m_params->get_bool("arena_private_store", false) &&
            (p.blast_select_store() ||
             (p.expand_select_store() && !is(stored[0], OP_STORE)) || is(stored[0], OP_CONST_ARRAY))) {
            vector<node_id> equalities;
            for (unsigned i = 1; i < args.size(); ++i)
                equalities.push_back(b.mk_basic(OP_EQ, {stored[i], args[i]}));
            auto condition = equalities.size() == 1 ? equalities[0] : b.mk_basic(OP_AND, equalities);
            args[0] = stored[0];
            auto fallback = mk(OP_SELECT, args);
            result = b.mk_basic(OP_ITE, {condition, stored.back(), fallback});
            return BR_REWRITE_FULL;
        }
        break;
    }
    if (is(args[0], OP_CONST_ARRAY)) { result = b.a.arg(args[0], 0); return BR_DONE; }
    if (is(args[0], OP_ARRAY_MAP)) {
        auto mapped = args[0];
        auto* f = arrays.get_map_func_decl(b.a.get_decl(mapped));
        vector<node_id> values;
        for (auto array : b.args(mapped)) {
            args[0] = array;
            values.push_back(mk(OP_SELECT, args));
        }
        result = b.a.mk_app(f, values);
        return BR_REWRITE_FULL;
    }
    if (is(args[0], OP_AS_ARRAY)) {
        auto* f = arrays.get_as_array_func_decl(b.a.get_decl(args[0]));
        result = b.a.mk_app(f, args.size() - 1, args.data() + 1);
        return BR_REWRITE1;
    }
    if (b.is_basic(args[0], OP_ITE) && p.expand_select_ite()) {
        auto branch = b.args(args[0]);
        args[0] = branch[1];
        auto yes = mk(OP_SELECT, args);
        args[0] = branch[2];
        auto no = mk(OP_SELECT, args);
        result = b.mk_basic(OP_ITE, {branch[0], yes, no});
        return BR_REWRITE_FULL;
    }
    if (original != args[0]) { result = mk(OP_SELECT, args); return BR_REWRITE1; }
    return BR_FAILED;
}

br_status array_rewriter::store(vector<node_id> const& args, node_id& result) {
    if (is(args[0], OP_STORE)) {
        auto nested = b.args(args[0]);
        auto cmp = compare_indices(args, nested, args.size() - 2);
        if (cmp == l_true) {
            auto values = args;
            values[0] = nested[0];
            result = mk(OP_STORE, values);
            return BR_REWRITE_FULL;
        }
        if (cmp == l_false && array_rewriter_params(*m_params).sort_store()) {
            int order = 0;
            for (unsigned i = 1; !order && i + 1 < args.size(); ++i) order = b.compare(args[i], nested[i]);
            if (order < 0) {
                auto inner = args;
                inner[0] = nested[0];
                nested[0] = mk(OP_STORE, inner);
                result = mk(OP_STORE, nested);
                return BR_REWRITE_FULL;
            }
        }
    }
    if (is(args[0], OP_CONST_ARRAY) && b.equal(b.a.arg(args[0], 0), args.back())) {
        result = args[0];
        return BR_DONE;
    }
    if (is(args.back(), OP_SELECT)) {
        auto selected = b.args(args.back());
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
    auto args = b.args(n);
    switch (b.a.get_decl(n)->get_decl_kind()) {
    case OP_SELECT: return select(args, result);
    case OP_STORE: return store(args, result);
    case OP_ARRAY_MAP: {
        vector<node_id> values;
        for (auto arg : args) {
            if (!is(arg, OP_CONST_ARRAY)) return BR_FAILED;
            values.push_back(b.a.arg(arg, 0));
        }
        auto value = b.a.mk_app(arrays.get_map_func_decl(b.a.get_decl(n)), values);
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
        auto map = [&](decl_kind op, vector<node_id> const& operands) {
            ptr_vector<sort> domain(operands.size(), b.m.mk_bool_sort());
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
        auto args = b.args(lhs);
        auto value = args.back();
        args.pop_back();
        auto selected = mk(OP_SELECT, args);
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
                auto indices = b.args(st);
                indices.pop_back();
                indices[0] = lhs;
                auto l = mk(OP_SELECT, indices);
                indices[0] = rhs;
                auto r = mk(OP_SELECT, indices);
                equalities.push_back(b.mk_basic(OP_EQ, {l, r}));
            }
            result = equalities.size() == 1 ? equalities[0] : b.mk_basic(OP_AND, equalities);
            return BR_REWRITE_FULL;
        }
    }
    return BR_FAILED;
}

}
