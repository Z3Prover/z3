/*++
Copyright (c) 2026 Microsoft Corporation
--*/
#include "ast/arena2/arena2_datatype_rewriter.h"

namespace arena2 {
std::pair<br_status, symbol> datatype_rewriter::reduce(node_id n, node_id& result) {
    if (b.a.get_kind(n) != AST_APP || b.a.get_decl(n)->get_family_id() != get_family_id()) return {BR_FAILED, symbol::null};
    if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
    auto* f = b.a.get_decl(n);
    auto k = f->get_decl_kind();
    if (k != OP_DT_RECOGNISER && k != OP_DT_IS && k != OP_DT_ACCESSOR && k != OP_DT_UPDATE_FIELD) return {BR_FAILED, symbol::null};
    auto arg = b.a.arg(n, 0);
    if (k == OP_DT_RECOGNISER || k == OP_DT_IS) {
        if (u.get_datatype_num_constructors(b.a.get_sort(arg)) == 1) {
            result = b.boolean(true); return {BR_DONE, symbol::null};
        }
        if (is(arg, OP_DT_UPDATE_FIELD)) {
            result = b.mk_app(f, {b.a.arg(arg, 0)}); return {BR_REWRITE1, symbol::null};
        }
        if (!is(arg, OP_DT_CONSTRUCTOR)) {
            if (k != OP_DT_RECOGNISER) return {BR_FAILED, symbol::null};
            auto* canonical = u.get_constructor_is(u.get_recognizer_constructor(f));
            result = b.mk_app(canonical, {arg});
            return {BR_REWRITE1, symbol::null};
        }
        result = b.boolean(b.a.get_decl(arg) == u.get_recognizer_constructor(f)); return {BR_DONE, symbol::null};
    }
    if (k == OP_DT_ACCESSOR) {
        if (is(arg, OP_DT_UPDATE_FIELD) && u.get_datatype_num_constructors(b.a.get_sort(arg)) == 1) {
            result = f == u.get_update_accessor(b.a.get_decl(arg)) ? b.a.arg(arg, 1) :
                b.mk_app(f, {b.a.arg(arg, 0)});
            return {BR_REWRITE1, symbol::null};
        }
        if (!is(arg, OP_DT_CONSTRUCTOR) || b.a.get_decl(arg) != u.get_accessor_constructor(f)) return {BR_FAILED, symbol::null};
        auto const& accessors = *u.get_constructor_accessors(b.a.get_decl(arg));
        for (unsigned i = 0; i < accessors.size(); ++i)
            if (f == accessors[i]) { result = b.a.arg(arg, i); return {BR_DONE, symbol::null}; }
        return {BR_FAILED, symbol::null};
    }
    if (!is(arg, OP_DT_CONSTRUCTOR)) return {BR_FAILED, symbol::null};
    auto* constructor = b.a.get_decl(arg);
    auto* accessor = u.get_update_accessor(f);
    if (constructor != u.get_accessor_constructor(accessor)) { result = arg; return {BR_DONE, symbol::null}; }
    auto const& accessors = *u.get_constructor_accessors(constructor);
    vector<node_id> args;
    for (unsigned i = 0; i < accessors.size(); ++i) {
        if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
        args.push_back(accessors[i] == accessor ? b.a.arg(n, 1) : b.a.arg(arg, i));
    }
    result = b.mk_app(constructor, args); return {BR_REWRITE1, symbol::null};
}
std::pair<br_status, symbol> datatype_rewriter::reduce_eq(node_id lhs, node_id rhs, node_id& result) {
    if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
    if (b.a.get_sort(lhs) != b.a.get_sort(rhs) || !is(lhs, OP_DT_CONSTRUCTOR) || !is(rhs, OP_DT_CONSTRUCTOR))
        return {BR_FAILED, symbol::null};
    if (b.distinct(lhs, rhs)) { result = b.boolean(false); return {BR_DONE, symbol::null}; }
    vector<node_id> eqs;
    for (unsigned i = 0; i < b.a.num_args(lhs); ++i) {
        if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
        eqs.push_back(b.mk_basic(OP_EQ, {b.a.arg(lhs, i), b.a.arg(rhs, i)}));
    }
    result = eqs.empty() ? b.boolean(true) : eqs.size() == 1 ? eqs[0] : b.mk_basic(OP_AND, eqs);
    return {BR_REWRITE_FULL, symbol::null};
}
}
