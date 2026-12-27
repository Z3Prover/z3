/*++
Copyright (c) 2026 Microsoft Corporation
--*/
#include "ast/arena2/arena2_factor_rewriter.h"
#include "ast/rewriter/rewriter_types.h"
#include <algorithm>

namespace arena2 {

std::pair<br_status, symbol> factor_rewriter::reduce(node_id n, node_id& result) {
    if (b.a.get_kind(n) != AST_APP || b.a.get_decl(n)->get_family_id() != get_family_id())
        return {BR_FAILED, symbol::null};
    auto kind = b.a.get_decl(n)->get_decl_kind();
    switch (kind) {
    case OP_GE: return {comparison(OP_LE, b.a.arg(n, 1), b.a.arg(n, 0), result), symbol::null};
    case OP_GT: return {comparison(OP_LT, b.a.arg(n, 1), b.a.arg(n, 0), result), symbol::null};
    case OP_LE:
    case OP_LT: return {comparison(kind, b.a.arg(n, 0), b.a.arg(n, 1), result), symbol::null};
    default: return {BR_FAILED, symbol::null};
    }
}

std::pair<br_status, symbol> factor_rewriter::reduce_eq(node_id lhs, node_id rhs, node_id& result) {
    return {comparison(equality_kind, lhs, rhs, result), symbol::null};
}

br_status factor_rewriter::comparison(decl_kind kind, node_id lhs, node_id rhs, node_id& result) {
    auto* s = b.a.get_sort(lhs);
    if (s != b.a.get_sort(rhs) || (!b.arith.is_int(s) && !b.arith.is_real(s))) return BR_FAILED;
    auto step = [&]() {
        if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
    };
    struct term {
        node_id n;
        bool positive;
    };
    vector<term> adds{{lhs, true}, {rhs, false}};
    rational value;
    for (unsigned i = 0; i < adds.size();) {
        step();
        auto [n, positive] = adds[i];
        auto args = b.args_view(n);
        bool sub = b.is_arith(n, OP_SUB);
        if (!args.empty() && (sub || b.is_arith(n, OP_ADD))) {
            adds[i].n = args[0];
            for (unsigned j = 1; j < args.size(); ++j) {
                step();
                adds.push_back({args[j], sub ? !positive : positive});
            }
        }
        else if (b.is_arith(n, OP_UMINUS)) adds[i] = {args[0], !positive};
        else if (b.numeral(n, value) && value.is_zero()) {
            adds[i] = adds.back();
            adds.pop_back();
        }
        else ++i;
    }
    if (adds.empty()) {
        result = b.boolean(kind != OP_LT);
        return BR_DONE;
    }
    vector<vector<node_id>> products;
    for (auto const& add : adds) {
        products.push_back(vector<node_id>{add.n});
        auto& product = products.back();
        for (unsigned i = 0; i < product.size();) {
            step();
            auto n = product[i];
            auto args = b.args_view(n);
            if (b.is_arith(n, OP_MUL) && !args.empty()) {
                product[i] = args[0];
                for (unsigned j = 1; j < args.size(); ++j) {
                    step();
                    product.push_back(args[j]);
                }
            }
            else ++i;
        }
    }
    vector<node_id> factors;
    if (products.size() == 1) {
        if (products[0].size() < 2) return BR_FAILED;
        factors = std::move(products[0]);
        if (!adds[0].positive) {
            bool negated = false;
            for (auto& factor : factors) {
                step();
                if (!b.numeral(factor, value)) continue;
                factor = b.number(-value, s);
                negated = true;
                break;
            }
            if (!negated) factors.push_back(b.number(rational(-1), s));
        }
    }
    else {
        for (unsigned i = 0; i < products[0].size();) {
            step();
            auto factor = products[0][i];
            unsigned_vector positions;
            positions.push_back(i);
            for (unsigned j = 1; j < products.size(); ++j) {
                unsigned k = 0;
                for (; k < products[j].size(); ++k) {
                    step();
                    if (b.equal(factor, products[j][k])) break;
                }
                if (k == products[j].size()) break;
                positions.push_back(k);
            }
            if (positions.size() != products.size()) { ++i; continue; }
            factors.push_back(factor);
            for (unsigned j = 0; j < products.size(); ++j)
                products[j].erase(products[j].begin() + positions[j]);
        }
        if (factors.empty()) return BR_FAILED;
        vector<node_id> residuals;
        for (unsigned i = 0; i < products.size(); ++i) {
            step();
            auto const& product = products[i];
            auto n = product.empty() ? b.number(rational(1), s) :
                product.size() == 1 ? product[0] : b.mk_arith(OP_MUL, product);
            if (!adds[i].positive) n = b.mk_arith(OP_UMINUS, {n});
            residuals.push_back(n);
        }
        factors.push_back(b.mk_arith(OP_ADD, residuals));
    }
    std::sort(factors.begin(), factors.end(), [&](node_id x, node_id y) {
        step();
        return b.compare(x, y) < 0;
    });
    auto zero = b.number(rational(0), s);
    vector<node_id> zeros;
    auto positive = b.boolean(true), negative = b.boolean(false);
    bool first_odd = true;
    for (unsigned i = 0; i < factors.size();) {
        step();
        auto factor = factors[i];
        unsigned j = i + 1;
        while (j < factors.size() && b.equal(factor, factors[j])) { step(); ++j; }
        zeros.push_back(kind == equality_kind ? b.mk_basic(OP_EQ, {factor, zero}) : b.mk_basic(OP_EQ, {zero, factor}));
        if (kind != equality_kind && (j - i) % 2) {
            auto pos = b.mk_arith(OP_LT, {zero, factor});
            auto neg = b.mk_arith(OP_LT, {factor, zero});
            if (first_odd) {
                positive = pos;
                negative = neg;
                first_odd = false;
            }
            else {
                auto pp = b.mk_basic(OP_AND, {pos, positive});
                auto nn = b.mk_basic(OP_AND, {neg, negative});
                auto np = b.mk_basic(OP_AND, {neg, positive});
                auto pn = b.mk_basic(OP_AND, {pos, negative});
                positive = b.mk_basic(OP_OR, {pp, nn});
                negative = b.mk_basic(OP_OR, {np, pn});
            }
        }
        i = j;
    }
    if (kind == equality_kind) result = b.mk_basic(OP_OR, zeros);
    else {
        if (kind == OP_LT)
            for (auto& equal_zero : zeros) { step(); equal_zero = b.negate(equal_zero); }
        zeros.push_back(negative);
        result = b.mk_basic(kind == OP_LT ? OP_AND : OP_OR, zeros);
    }
    return BR_REWRITE_FULL;
}

}
