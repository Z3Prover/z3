/*++
Copyright (c) 2026 Microsoft Corporation
--*/
#include "ast/arena2/arena2_ff_rewriter.h"
#include <algorithm>

namespace arena2 {
bool ff_rewriter::literal(node_id n, rational& value) const {
    if (!b.is(n, get_family_id(), OP_FF_NUM)) return false;
    value = b.a.get_decl(n)->get_parameter(0).get_rational();
    return true;
}
node_id ff_rewriter::number(rational const& value, sort* s) {
    parameter p(mod(value, u.modulus(s)));
    return b.mk(get_family_id(), OP_FF_NUM, {}, 1, &p, s);
}
node_id ff_rewriter::product(monomial const& factors, rational const& coefficient, sort* s) {
    if (coefficient.is_zero() || factors.empty()) return number(coefficient, s);
    vector<node_id> args;
    if (!coefficient.is_one()) args.push_back(number(coefficient, s));
    for (auto index : factors) args.push_back({index});
    return args.size() == 1 ? args[0] : b.mk(get_family_id(), OP_FF_MUL, args);
}
node_id ff_rewriter::sum(coefficients const& terms, rational const& constant, sort* s) {
    vector<node_id> args;
    if (!constant.is_zero()) args.push_back(number(constant, s));
    for (auto const& [factors, coefficient] : terms)
        args.push_back(product(factors, coefficient, s));
    return args.empty() ? number(rational(0), s) : args.size() == 1 ? args[0] :
        b.mk(get_family_id(), OP_FF_ADD, args);
}
void ff_rewriter::collect(node_id n, rational scale, rational const& p,
                          coefficients& terms, rational& constant, unsigned& count) {
    std::vector<std::pair<node_id, rational>> todo{{n, scale}};
    while (!todo.empty()) {
        if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
        auto [term, coefficient] = todo.back();
        todo.pop_back();
        term = b.a.find(term);
        if (b.is(term, get_family_id(), OP_FF_ADD)) {
            for (auto arg : b.args_view(term)) todo.emplace_back(arg, coefficient);
            continue;
        }
        vector<node_id> pending;
        pending.push_back(term);
        monomial factors;
        rational value;
        while (!pending.empty()) {
            if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
            auto arg = b.a.find(pending.back());
            pending.pop_back();
            if (literal(arg, value)) coefficient = mod(coefficient * value, p);
            else if (b.is(arg, get_family_id(), OP_FF_NEG)) {
                coefficient = mod(-coefficient, p);
                pending.push_back(b.a.arg(arg, 0));
            }
            else if (b.is(arg, get_family_id(), OP_FF_MUL))
                for (auto nested : b.args_view(arg)) pending.push_back(nested);
            else factors.push_back(arg.index);
        }
        if (factors.empty()) constant = mod(constant + coefficient, p);
        else if (factors.size() == 1 && b.is({factors[0]}, get_family_id(), OP_FF_ADD))
            todo.emplace_back(node_id{factors[0]}, coefficient);
        else {
            ++count;
            std::sort(factors.begin(), factors.end(),
                      [&](unsigned x, unsigned y) { return b.compare({x}, {y}) < 0; });
            auto& c = terms[factors];
            c = mod(c + coefficient, p);
            if (c.is_zero()) terms.erase(factors);
        }
    }
}
bool ff_rewriter::occurs(node_id variable, node_id term) {
    vector<node_id> todo;
    todo.push_back(term);
    while (!todo.empty()) {
        if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
        auto n = b.a.find(todo.back());
        todo.pop_back();
        if (n == variable) return true;
        for (auto arg : b.args_view(n)) todo.push_back(arg);
    }
    return false;
}
std::pair<br_status, symbol> ff_rewriter::reduce(node_id n, node_id& result) {
    if (b.a.get_kind(n) != AST_APP || b.a.get_decl(n)->get_family_id() != get_family_id())
        return {BR_FAILED, symbol::null};
    auto mark = b.a.mark();
    if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
    auto k = b.a.get_decl(n)->get_decl_kind();
    auto args = b.args_view(n);
    auto* s = b.a.get_sort(n);
    auto const& p = u.modulus(s);
    rational value;
    if (k == OP_FF_BITSUM) {
        rational total(0), weight(1);
        for (auto arg : args) {
            if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
            if (!literal(arg, value)) return {BR_FAILED, symbol::null};
            total = mod(total + weight * value, p);
            weight = mod(weight * rational(2), p);
        }
        result = number(total, s);
    }
    else if (k == OP_FF_ADD) {
        coefficients terms(monomial_order{b});
        rational constant(0);
        unsigned count = 0;
        collect(n, rational(1), p, terms, constant, count);
        result = sum(terms, constant, s);
    }
    else if (k == OP_FF_MUL || k == OP_FF_NEG) {
        rational coefficient(k == OP_FF_NEG ? -1 : 1);
        vector<node_id> todo;
        for (auto arg : args) todo.push_back(arg);
        monomial factors;
        while (!todo.empty()) {
            if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
            auto arg = b.a.find(todo.back());
            todo.pop_back();
            if (literal(arg, value)) coefficient = mod(coefficient * value, p);
            else if (b.is(arg, get_family_id(), OP_FF_NEG)) {
                coefficient = mod(-coefficient, p);
                todo.push_back(b.a.arg(arg, 0));
            }
            else if (b.is(arg, get_family_id(), OP_FF_MUL))
                for (auto nested : b.args_view(arg)) todo.push_back(nested);
            else factors.push_back(arg.index);
        }
        std::sort(factors.begin(), factors.end(),
                  [&](unsigned x, unsigned y) { return b.compare({x}, {y}) < 0; });
        result = product(factors, mod(coefficient, p), s);
    }
    else return {BR_FAILED, symbol::null};
    if (b.equal(result, n)) {
        b.a.rollback(mark);
        return {BR_FAILED, symbol::null};
    }
    return {BR_REWRITE1, symbol::null};
}
std::pair<br_status, symbol> ff_rewriter::reduce_eq(node_id lhs, node_id rhs, node_id& result) {
    if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
    auto* s = b.a.get_sort(lhs);
    if (s != b.a.get_sort(rhs) || !u.is_ff(s)) return {BR_FAILED, symbol::null};
    auto mark = b.a.mark();
    auto const& p = u.modulus(s);
    coefficients terms(monomial_order{b});
    rational constant(0);
    unsigned count = 0;
    collect(lhs, rational(1), p, terms, constant, count);
    collect(rhs, rational(-1), p, terms, constant, count);
    if (terms.empty()) {
        result = b.boolean(constant.is_zero());
        return {BR_DONE, symbol::null};
    }
    auto inverse = [&](rational const& c, rational& inv) {
        rational k, g = gcd(c, p, inv, k);
        inv = mod(inv, p);
        return g.is_one();
    };
    if (terms.size() == 1) {
        auto const& [factors, coefficient] = *terms.begin();
        rational inv;
        if (!inverse(coefficient, inv)) return {BR_FAILED, symbol::null};
        auto left = product(factors, rational(1), s);
        auto right = number(-constant * inv, s);
        result = b.mk_basic(OP_EQ, {left, right});
    }
    else {
        auto pivot = terms.end();
        bool unit = false;
        node_id preferred;
        auto variable = [&](node_id id) {
            return b.a.get_kind(id) == AST_APP && b.a.num_args(id) == 0 &&
                b.a.get_decl(id)->get_family_id() == null_family_id;
        };
        if (variable(lhs) != variable(rhs)) {
            auto v = variable(lhs) ? lhs : rhs;
            if (!occurs(v, v == lhs ? rhs : lhs)) preferred = v;
        }
        for (auto it = terms.begin(); it != terms.end(); ++it) {
            if (it->first.size() != 1) continue;
            node_id v{it->first[0]};
            if (!variable(v) || (preferred.index != node_id::null_index && v != preferred)) continue;
            bool candidate_unit = it->second.is_one() || it->second == p - rational(1);
            if (unit && !candidate_unit) continue;
            bool safe = true;
            for (auto const& [factors, coefficient] : terms)
                if (factors != it->first)
                    for (auto factor : factors)
                        if (occurs(v, {factor})) safe = false;
            if (safe) { pivot = it; unit = candidate_unit; }
        }
        if (pivot != terms.end()) {
            node_id v{pivot->first[0]};
            rational inv;
            if (!inverse(pivot->second, inv)) return {BR_FAILED, symbol::null};
            terms.erase(pivot);
            for (auto& [factors, coefficient] : terms) coefficient = mod(-inv * coefficient, p);
            auto right = sum(terms, mod(-inv * constant, p), s);
            result = b.mk_basic(OP_EQ, {v, right});
        }
        else if (terms.size() < count) {
            auto left = sum(terms, rational(0), s);
            auto right = number(-constant, s);
            result = b.mk_basic(OP_EQ, {left, right});
        }
        else return {BR_FAILED, symbol::null};
    }
    auto old = b.mk_basic(OP_EQ, {lhs, rhs});
    if (b.equal(result, old)) {
        b.a.rollback(mark);
        return {BR_FAILED, symbol::null};
    }
    return {BR_REWRITE_FULL, symbol::null};
}
}
