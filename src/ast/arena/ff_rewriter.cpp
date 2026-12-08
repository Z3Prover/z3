/*++
Copyright (c) 2026 Microsoft Corporation
--*/
#include "ast/arena/ff_rewriter.h"

namespace arena {
bool ff_rewriter::literal(node_id n, rational& value) const {
    if (!b.is(n, get_family_id(), OP_FF_NUM)) return false;
    value = b.a.get_decl(n)->get_parameter(0).get_rational(); return true;
}
node_id ff_rewriter::number(rational const& value, sort* s) {
    parameter p(mod(value, u.modulus(s)));
    return b.mk(get_family_id(), OP_FF_NUM, {}, 1, &p, s);
}
br_status ff_rewriter::reduce(node_id n, node_id& result) {
    if (b.a.get_kind(n) != AST_APP || b.a.get_decl(n)->get_family_id() != get_family_id()) return BR_FAILED;
    if (!b.m.limit().inc()) throw rewriter_exception(Z3_CANCELED_MSG);
    auto k = b.a.get_decl(n)->get_decl_kind();
    if (k == OP_FF_NUM) return BR_FAILED;
    auto args = b.args_view(n);
    auto* s = b.a.get_sort(n);
    auto const& p = u.modulus(s);
    rational value;
    if (k == OP_FF_NEG) {
        if (literal(args[0], value)) { result = number(-value, s); return BR_DONE; }
        if (b.is(args[0], get_family_id(), OP_FF_NEG)) { result = b.a.arg(args[0], 0); return BR_DONE; }
        return BR_FAILED;
    }
    if (k == OP_FF_BITSUM) {
        rational total(0), weight(1);
        for (auto arg : args) {
            if (!b.m.limit().inc()) throw rewriter_exception(Z3_CANCELED_MSG);
            if (!literal(arg, value)) return BR_FAILED;
            total = mod(total + weight * value, p); weight = mod(weight * rational(2), p);
        }
        result = number(total, s); return BR_DONE;
    }
    if (k != OP_FF_ADD && k != OP_FF_MUL) return BR_FAILED;
    bool add = k == OP_FF_ADD, changed = false;
    rational constant(add ? 0 : 1);
    vector<node_id> todo, symbolic;
    for (unsigned i = args.size(); i-- > 0;) todo.push_back(args[i]);
    while (!todo.empty()) {
        if (!b.m.limit().inc()) throw rewriter_exception(Z3_CANCELED_MSG);
        auto arg = todo.back(); todo.pop_back();
        if (literal(arg, value)) {
            constant = mod(add ? constant + value : constant * value, p); changed = true;
            if (!add && constant.is_zero()) { result = number(constant, s); return BR_DONE; }
        }
        else if (b.is(arg, get_family_id(), k)) {
            auto nested = b.args_view(arg);
            for (unsigned i = nested.size(); i-- > 0;) todo.push_back(nested[i]);
            changed = true;
        }
        else symbolic.push_back(arg);
    }
    if (symbolic.empty()) { result = number(constant, s); return BR_DONE; }
    if (!changed) return BR_FAILED;
    if (add ? !constant.is_zero() : !constant.is_one()) symbolic.push_back(number(constant, s));
    result = symbolic.size() == 1 ? symbolic[0] : b.mk(get_family_id(), k, symbolic);
    return BR_REWRITE1;
}
br_status ff_rewriter::reduce_eq(node_id lhs, node_id rhs, node_id& result) {
    if (!b.m.limit().inc()) throw rewriter_exception(Z3_CANCELED_MSG);
    if (b.a.get_sort(lhs) != b.a.get_sort(rhs)) return BR_FAILED;
    rational x, y;
    if (!literal(lhs, x) || !literal(rhs, y)) return BR_FAILED;
    result = b.boolean(x == y); return BR_DONE;
}
}
