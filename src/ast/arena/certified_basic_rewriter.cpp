/*++
Copyright (c) 2026 Microsoft Corporation

--*/
#include "ast/arena/certified_basic_rewriter.h"
#include "ast/arena/generated/Z3_Arena_Bool_Rewriter.h"
#include "ast/arena/generated/Z3_Arena_Pb_Rewriter.h"
#include <algorithm>
#include <functional>
#include <unordered_map>

namespace arena {

br_status certified_basic_rewriter::reduce(node_id n, node_id& result, symbol& rule) {
    auto plan = Z3_Arena_Bool_Rewriter_reduce(m_builder.input(n));
    auto status = m_builder.apply(n, plan, result, rule);
    if (status != BR_FAILED) return status;
    if (b.a.get_kind(n) != AST_APP || b.a.get_decl(n)->get_family_id() != m_family ||
        !b.is_bool(n) || b.a.get_decl(n)->get_num_parameters()) return BR_FAILED;
    switch (b.a.get_decl(n)->get_decl_kind()) {
    case OP_NOT: case OP_AND: case OP_OR: case OP_XOR:
    case OP_IMPLIES: case OP_EQ: case OP_ITE: break;
    default: return BR_FAILED;
    }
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
        auto emit = [&](unsigned op, unsigned left = 0, unsigned right = 0, unsigned atom = 0) {
            if (!valid) return 0u;
            unsigned depth = op == 3 ? slots[left]->depth + 1 :
                op == 4 || op == 5 ? std::max(slots[left]->depth, slots[right]->depth) + 1 : 0;
            if (count == 32 || depth > 12) { valid = false; return 0u; }
            *slots[count] = {op, left, right, atom, false, depth};
            return count++;
        };
        auto equivalent = [&](unsigned x, unsigned y, bool equal) {
            auto nx = emit(3, x), ny = emit(3, y);
            auto left = emit(4, x, equal ? y : ny);
            auto right = emit(4, nx, equal ? ny : y);
            return emit(5, left, right);
        };
        std::unordered_map<unsigned, unsigned> encoded, variables;
        std::function<unsigned(node_id, unsigned)> encode = [&](node_id id, unsigned depth) -> unsigned {
            if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
            id = b.a.find(id);
            if (!valid || depth > 12 || !b.is_bool(id)) { valid = false; return 0; }
            if (auto it = encoded.find(id.index); it != encoded.end()) return it->second;
            unsigned out = 0;
            if (b.a.get_kind(id) == AST_APP && b.a.get_decl(id)->get_family_id() == m_family) {
                if (b.a.get_decl(id)->get_num_parameters()) { valid = false; return 0; }
                auto args = b.args_view(id);
                switch (b.a.get_decl(id)->get_decl_kind()) {
                case OP_TRUE: case OP_FALSE:
                    if (!args.empty()) valid = false;
                    else out = emit(b.is_true(id) ? 1 : 0);
                    break;
                case OP_NOT:
                    if (args.size() != 1) valid = false;
                    else { auto arg = encode(args[0], depth + 1); out = emit(3, arg); }
                    break;
                case OP_AND: case OP_OR: {
                    bool first = true, conjunction = b.is_basic(id, OP_AND);
                    for (auto arg : args) {
                        auto operand = encode(arg, depth + 1);
                        out = first ? operand : emit(conjunction ? 4 : 5, out, operand);
                        first = false;
                        if (!valid) break;
                    }
                    if (first) out = emit(conjunction ? 1 : 0);
                    break;
                }
                case OP_XOR:
                    if (args.empty()) out = emit(0);
                    else {
                        out = encode(args[0], depth + 1);
                        for (unsigned i = 1; valid && i < args.size(); ++i) {
                            auto arg = encode(args[i], depth + 1);
                            out = equivalent(out, arg, false);
                        }
                    }
                    break;
                case OP_EQ: case OP_IMPLIES:
                    if (args.size() != 2) valid = false;
                    else {
                        auto left = encode(args[0], depth + 1);
                        auto right = encode(args[1], depth + 1);
                        if (b.is_basic(id, OP_EQ)) out = equivalent(left, right, true);
                        else { auto negative = emit(3, left); out = emit(5, negative, right); }
                    }
                    break;
                case OP_ITE:
                    if (args.size() != 3) valid = false;
                    else {
                        auto condition = encode(args[0], depth + 1);
                        auto yes = encode(args[1], depth + 1);
                        auto no = encode(args[2], depth + 1);
                        auto negative = emit(3, condition);
                        auto left = emit(4, condition, yes);
                        auto right = emit(4, negative, no);
                        out = emit(5, left, right);
                    }
                    break;
                default: {
                    auto [it, fresh] = variables.emplace(id.index, static_cast<unsigned>(variables.size()));
                    if (it->second >= 3) valid = false;
                    else out = emit(2, 0, 0, it->second);
                    break;
                }
                }
            }
            else {
                auto [it, fresh] = variables.emplace(id.index, static_cast<unsigned>(variables.size()));
                if (it->second >= 3) valid = false;
                else out = emit(2, 0, 0, it->second);
            }
            if (valid) encoded.emplace(id.index, out);
            return out;
        };
        p.source = encode(n, 0);
        status = valid ? m_native.reduce(n, result) : BR_FAILED;
        if (status != BR_FAILED && !b.equal(result, n)) {
            p.target = encode(result, 0);
            if (valid && Z3_Arena_Pb_Rewriter_check(p)) {
                rule = b.a.get_decl(n)->get_name();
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
