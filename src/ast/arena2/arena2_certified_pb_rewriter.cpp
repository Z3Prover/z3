/*++
Copyright (c) 2026 Microsoft Corporation

Ported from ast/arena/certified_pb_rewriter.cpp (N5.11). arena2 has no pb rules of its own
(pb is legacy-only, N4), so the candidate producer is the legacy pb_rewriter plugin
(mk_legacy_plugin); the packet encoding and kernel check are unchanged.
--*/
#include "ast/arena2/arena2_certified_pb_rewriter.h"
#include "ast/arena/generated/Z3_Arena_Pb_Rewriter.h"
#include <algorithm>
#include <functional>
#include <unordered_map>

namespace arena2 {
std::pair<br_status, symbol> certified_pb_rewriter::reduce(node_id source, node_id& result) {
    symbol rule;
    if (b.a.get_kind(source) != AST_APP ||
        b.a.get_decl(source)->get_family_id() != get_family_id()) return {BR_FAILED, symbol::null};
    auto mark = b.a.mark();
    try {
        Z3_Arena_Pb_Rewriter_packet p{};
        using node = Z3_Arena_Pb_Rewriter_node;
        node* slots[] = {
            &p.n0, &p.n1, &p.n2, &p.n3, &p.n4, &p.n5, &p.n6, &p.n7,
            &p.n8, &p.n9, &p.n10, &p.n11, &p.n12, &p.n13, &p.n14, &p.n15,
            &p.n16, &p.n17, &p.n18, &p.n19, &p.n20, &p.n21, &p.n22, &p.n23,
            &p.n24, &p.n25, &p.n26, &p.n27, &p.n28, &p.n29, &p.n30, &p.n31
        };
        bool valid = true;
        unsigned count = 0;
        auto emit = [&](unsigned op, unsigned left, unsigned right, unsigned magnitude, bool negative) {
            unsigned depth = op == 3 || (op >= 6 && op <= 8) ? slots[left]->depth + 1 :
                op == 4 || op == 5 || op == 10 ? std::max(slots[left]->depth, slots[right]->depth) + 1 : 0;
            if (count == 32 || depth > 12) { valid = false; return 0u; }
            *slots[count] = {op, left, right, magnitude, negative, depth};
            return count++;
        };
        auto magnitude = [&](rational const& value) {
            auto absolute = value.is_neg() ? -value : value;
            if (!absolute.is_unsigned() || absolute > rational(128)) {
                valid = false;
                return 0u;
            }
            return absolute.get_unsigned();
        };
        std::unordered_map<unsigned, unsigned> encoded, variables;
        std::function<unsigned(node_id, unsigned)> encode = [&](node_id id, unsigned depth) -> unsigned {
            if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
            id = b.a.find(id);
            if (!valid || depth > 12 || !b.m.is_bool(b.a.get_sort(id))) {
                valid = false;
                return 0;
            }
            if (auto it = encoded.find(id.index); it != encoded.end()) return it->second;
            unsigned out = 0;
            if (b.is_basic(id, OP_TRUE) || b.is_basic(id, OP_FALSE)) {
                if (b.a.num_args(id) || b.a.get_decl(id)->get_num_parameters()) valid = false;
                else out = emit(b.is_basic(id, OP_TRUE) ? 1 : 0, 0, 0, 0, false);
            }
            else if (b.is_basic(id, OP_NOT) || b.is_basic(id, OP_AND) || b.is_basic(id, OP_OR)) {
                if (b.a.get_decl(id)->get_num_parameters()) valid = false;
                else if (b.is_basic(id, OP_NOT)) {
                    if (b.a.num_args(id) != 1) valid = false;
                    else {
                        auto arg = encode(b.a.arg(id, 0), depth + 1);
                        out = emit(3, arg, 0, 0, false);
                    }
                }
                else {
                    bool conjunction = b.is_basic(id, OP_AND), first = true;
                    for (auto arg : b.args_view(id)) {
                        auto operand = encode(arg, depth + 1);
                        out = first ? operand : emit(conjunction ? 4 : 5, out, operand, 0, false);
                        first = false;
                    }
                    if (first) out = emit(conjunction ? 1 : 0, 0, 0, 0, false);
                }
            }
            else if (b.a.get_kind(id) == AST_APP && b.a.get_decl(id)->get_family_id() == get_family_id()) {
                auto* f = b.a.get_decl(id);
                auto kind = f->get_decl_kind();
                bool cardinality = kind == OP_AT_MOST_K || kind == OP_AT_LEAST_K;
                auto args = b.args_view(id);
                if ((!cardinality && kind != OP_PB_LE && kind != OP_PB_GE && kind != OP_PB_EQ) ||
                    args.size() > 8 || f->get_num_parameters() != (cardinality ? 1 : args.size() + 1))
                    valid = false;
                for (unsigned i = 0; valid && i < f->get_num_parameters(); ++i)
                    if (!f->get_parameter(i).is_int() && !f->get_parameter(i).is_rational()) valid = false;
                if (valid) {
                    rational bound = u.get_k(f), scale = denominator(bound);
                    for (unsigned i = 0; i < args.size(); ++i)
                        scale = lcm(scale, denominator(u.get_coeff(f, i)));
                    bound *= scale;
                    auto bound_magnitude = magnitude(bound);
                    out = emit(9, 0, 0, 0, false);
                    for (unsigned i = 0; valid && i < args.size(); ++i) {
                        auto arg = encode(args[i], depth + 1);
                        auto coefficient = u.get_coeff(f, i) * scale;
                        auto weight = magnitude(coefficient);
                        out = emit(10, out, arg, weight, coefficient.is_neg());
                    }
                    auto op = kind == OP_PB_EQ ? 8 : kind == OP_AT_MOST_K || kind == OP_PB_LE ? 7 : 6;
                    out = emit(op, out, 0, bound_magnitude, bound.is_neg());
                }
            }
            else {
                auto [it, fresh] = variables.emplace(id.index, static_cast<unsigned>(variables.size()));
                if (it->second >= 3) valid = false;
                else out = emit(2, 0, 0, it->second, false);
            }
            if (valid) encoded.emplace(id.index, out);
            return out;
        };
        p.source = encode(source, 0);
        auto status = valid ? native->reduce(source, result).first : BR_FAILED;
        if (status != BR_FAILED) {
            p.target = encode(result, 0);
            if (valid && Z3_Arena_Pb_Rewriter_check(p)) {
                rule = b.a.get_decl(source)->get_name();
                return {status, rule};
            }
        }
        b.a.rollback(mark);
        return {BR_FAILED, symbol::null};
    }
    catch (...) {
        b.a.rollback(mark);
        throw;
    }
}
}
