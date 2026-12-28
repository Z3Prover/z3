/*++
Copyright (c) 2026 Microsoft Corporation

Ported verbatim from ast/arena/certified_ff_rewriter (N5.10).
--*/
#include "ast/arena2/arena2_certified_ff_rewriter.h"
#include "ast/arena/generated/Z3_Arena_FiniteField_Rewriter.h"
#include <algorithm>
#include <functional>
#include <unordered_map>

namespace arena2 {
br_status certified_ff_rewriter::rewrite(node_id lhs, node_id rhs, bool equality,
                                         node_id& result, symbol& rule) {
    auto* s = b.a.get_sort(lhs);
    if (!u.is_ff(s) || (equality && b.a.get_sort(rhs) != s)) return BR_FAILED;
    auto const& modulus = u.modulus(s);
    if (modulus != rational(2) && modulus != rational(3) &&
        modulus != rational(5) && modulus != rational(7)) return BR_FAILED;
    auto mark = b.a.mark();
    try {
        Z3_Arena_FiniteField_Rewriter_packet p{};
        p.modulus = modulus.get_unsigned();
        using node = Z3_Arena_FiniteField_Rewriter_node;
        node* slots[] = {&p.n0, &p.n1, &p.n2, &p.n3, &p.n4, &p.n5, &p.n6, &p.n7,
                         &p.n8, &p.n9, &p.n10, &p.n11, &p.n12, &p.n13, &p.n14, &p.n15};
        for (auto* slot : slots) slot->op = 1;
        unsigned count = 0;
        bool valid = true;
        auto emit = [&](unsigned op, unsigned left, unsigned right, unsigned value) {
            unsigned depth = op == 5 ? slots[left]->depth + 1 :
                op == 3 || op == 4 || op == 8 ? std::max(slots[left]->depth, slots[right]->depth) + 1 : 0;
            if (count == 16 || depth > 8) { valid = false; return 0u; }
            *slots[count] = {op, left, right, value, depth};
            return count++;
        };
        std::unordered_map<unsigned, unsigned> encoded, variables;
        std::function<unsigned(node_id, unsigned)> encode = [&](node_id id, unsigned depth) -> unsigned {
            if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
            id = b.a.find(id);
            if (!valid || depth > 8) { valid = false; return 0; }
            if (auto it = encoded.find(id.index); it != encoded.end()) return it->second;
            unsigned out = 0;
            if (b.is_basic(id, OP_TRUE) || b.is_basic(id, OP_FALSE))
                out = emit(b.is_basic(id, OP_TRUE) ? 6 : 7, 0, 0, 0);
            else if (b.is_basic(id, OP_EQ) && b.a.num_args(id) == 2 &&
                     b.a.get_sort(b.a.arg(id, 0)) == s && b.a.get_sort(b.a.arg(id, 1)) == s) {
                auto left = encode(b.a.arg(id, 0), depth + 1);
                auto right = encode(b.a.arg(id, 1), depth + 1);
                out = emit(8, left, right, 0);
            }
            else if (b.a.get_sort(id) != s) valid = false;
            else if (b.a.get_kind(id) == AST_APP && b.a.get_decl(id)->get_family_id() == get_family_id()) {
                auto* f = b.a.get_decl(id);
                auto k = f->get_decl_kind();
                auto args = b.args_view(id);
                if (k == OP_FF_NUM && args.empty() && f->get_num_parameters() == 1 &&
                    f->get_parameter(0).is_rational()) {
                    auto const& v = f->get_parameter(0).get_rational();
                    if (!v.is_unsigned() || v >= modulus) valid = false;
                    else out = emit(1, 0, 0, v.get_unsigned());
                }
                else if (f->get_num_parameters() != 0) valid = false;
                else if (k == OP_FF_NEG && args.size() == 1) {
                    auto operand = encode(args[0], depth + 1);
                    out = emit(5, operand, 0, 0);
                }
                else if (k == OP_FF_ADD || k == OP_FF_MUL || k == OP_FF_BITSUM) {
                    bool first = true;
                    unsigned weight = 1;
                    for (auto arg : args) {
                        auto operand = encode(arg, depth + 1);
                        if (k == OP_FF_BITSUM) {
                            auto coefficient = emit(1, 0, 0, weight);
                            operand = emit(4, coefficient, operand, 0);
                            weight = (2 * weight) % p.modulus;
                        }
                        out = first ? operand : emit(k == OP_FF_MUL ? 4 : 3, out, operand, 0);
                        first = false;
                    }
                    if (first) out = emit(1, 0, 0, k == OP_FF_MUL ? 1 : 0);
                }
                else valid = false;
            }
            else {
                auto [it, fresh] = variables.emplace(id.index, static_cast<unsigned>(variables.size()));
                if (it->second >= 3) valid = false;
                else out = emit(2, 0, 0, it->second);
            }
            if (valid) encoded.emplace(id.index, out);
            return out;
        };
        auto source = equality ? b.mk_basic(OP_EQ, {lhs, rhs}) : lhs;
        p.source = encode(source, 0);
        auto status = valid ? (equality ? native->reduce_eq(lhs, rhs, result).first : native->reduce(lhs, result).first) : BR_FAILED;
        // The legacy rules may return an unchanged term as final (N6.i); that is no rewrite.
        if (status != BR_FAILED && result == source) status = BR_FAILED;
        if (status != BR_FAILED) {
            p.target = encode(result, 0);
            if (valid && Z3_Arena_FiniteField_Rewriter_check(p)) {
                rule = equality ? symbol("=") : b.a.get_decl(lhs)->get_name();
                return status;
            }
        }
        b.a.rollback(mark);
        return BR_FAILED;
    }
    catch (...) {
        b.a.rollback(mark);
        throw;
    }
}
}
