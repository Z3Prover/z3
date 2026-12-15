/*++
Copyright (c) 2026 Microsoft Corporation

--*/
#include "ast/arena/certified_basic_rewriter.h"
#include "ast/arena/generated/Z3_Arena_Bool_Rewriter.h"
#include "ast/arena/generated/Z3_Arena_Pb_Rewriter.h"
#include <algorithm>
#include <functional>
#include <unordered_map>

// Custard headers repeat imported record definitions.
namespace choice_kernel {
#include "ast/arena/generated/Z3_Arena_Bool_Choice.h"
}

namespace arena {

br_status certified_basic_rewriter::reduce_choice(node_id n, node_id& result, symbol& rule) {
    using choice_node = choice_kernel::Z3_Arena_Bool_Choice_node;
    if (b.a.get_kind(n) != AST_APP || b.a.get_decl(n)->get_family_id() != m_family)
        return BR_FAILED;
    auto kind = b.a.get_decl(n)->get_decl_kind();
    if (kind != OP_ITE && kind != OP_EQ && kind != OP_DISTINCT) return BR_FAILED;
    auto arity = b.a.num_args(n);
    if (b.a.get_decl(n)->get_num_parameters() ||
        (kind == OP_ITE ? arity != 3 : kind == OP_EQ ? arity != 2 : arity < 2 || arity > 3))
        return BR_FAILED;
    auto describe = [&](node_id id) {
        id = b.a.find(id);
        choice_node out{};
        out.id = id.index;
        out.sort = b.a.get_sort(id)->get_id();
        out.kind = b.is_bool(id) ? 0 : b.arith.is_int(b.a.get_sort(id)) ? 1 : 2;
        out.input_kind = 2;
        if (b.a.get_kind(id) == AST_APP) {
            auto* decl = b.a.get_decl(id);
            auto args = b.args_view(id);
            out.arity = args.size();
            out.parameters = decl->get_num_parameters();
            if (!args.empty()) {
                out.arg0 = b.a.find(args[0]).index;
                bool homogeneous = true;
                for (auto arg : args)
                    homogeneous &= b.a.get_sort(arg) == b.a.get_sort(args[0]);
                if (homogeneous)
                    out.input_kind = b.is_bool(args[0]) ? 0 :
                        b.arith.is_int(b.a.get_sort(args[0])) ? 1 : 2;
            }
            if (args.size() > 1) out.arg1 = b.a.find(args[1]).index;
            if (args.size() > 2) out.arg2 = b.a.find(args[2]).index;
            if (decl->get_family_id() == m_family) {
                switch (decl->get_decl_kind()) {
                case OP_ITE: out.op = 1; break;
                case OP_EQ: out.op = 2; break;
                case OP_DISTINCT: out.op = 3; break;
                case OP_TRUE: out.op = 4; break;
                case OP_FALSE: out.op = 5; break;
                case OP_NOT: out.op = 6; break;
                default: break;
                }
            }
        }
        rational value;
        if (out.kind == 1 && b.numeral(id, value)) {
            out.negative = value.is_neg();
            if (out.negative) value.neg();
            if (value.is_unsigned()) {
                out.literal = true;
                out.magnitude = value.get_unsigned();
            }
        }
        return out;
    };
    auto source = describe(n);
    if (!(source.kind == 1 && source.op == 1) &&
        !(source.kind == 0 &&
          ((source.op == 2 && source.input_kind == 1) ||
           (source.op == 3 && (source.input_kind == 1 ||
                              (source.input_kind == 0 && source.arity == 3)))))) return BR_FAILED;
    auto mark = b.a.mark();
    try {
        auto status = m_native.reduce(n, result);
        if (status == BR_FAILED || b.equal(n, result)) {
            b.a.rollback(mark);
            return BR_FAILED;
        }
        choice_kernel::Z3_Arena_Bool_Choice_packet packet{};
        packet.source = source;
        packet.target = describe(result);
        auto args = b.args_view(n);
        if (args.size() > 1) {
            packet.left = describe(args[0]);
            packet.right = describe(args[1]);
        }
        if (b.is_basic(result, OP_NOT) && b.a.num_args(result) == 1)
            packet.inner = describe(b.args_view(result)[0]);
        bool valid = true;
        if (source.kind == 1) {
            vector<node_id> leaves;
            std::unordered_map<unsigned, unsigned> visited, variables;
            std::function<void(node_id, unsigned)> collect = [&](node_id id, unsigned depth) {
                if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
                id = b.a.find(id);
                if (!valid || depth > 12 || !b.arith.is_int(b.a.get_sort(id))) {
                    valid = false; return;
                }
                if (!visited.emplace(id.index, 0).second) return;
                if (visited.size() > 64) { valid = false; return; }
                if (b.is_basic(id, OP_ITE)) {
                    auto children = b.args_view(id);
                    if (children.size() != 3 || b.a.get_decl(id)->get_num_parameters() ||
                        !b.is_bool(children[0])) { valid = false; return; }
                    collect(children[1], depth + 1);
                    collect(children[2], depth + 1);
                }
                else {
                    leaves.push_back(id);
                    if (leaves.size() > 4) valid = false;
                }
            };
            collect(n, 0);
            collect(result, 0);
            if (leaves.empty()) valid = false;
            choice_kernel::Z3_Arena_Pb_Rewriter_packet* programs[] = {
                &packet.first, &packet.second, &packet.third, &packet.fourth
            };
            unsigned* leaf_ids[] = {&packet.leaf0, &packet.leaf1, &packet.leaf2, &packet.leaf3};
            for (unsigned leaf = 0; valid && leaf < 4; ++leaf) {
                auto selected = leaves[leaf < leaves.size() ? leaf : 0];
                *leaf_ids[leaf] = selected.index;
                auto& program = *programs[leaf];
                using node = choice_kernel::Z3_Arena_Pb_Rewriter_node;
                node* slots[] = {
                    &program.n0, &program.n1, &program.n2, &program.n3,
                    &program.n4, &program.n5, &program.n6, &program.n7,
                    &program.n8, &program.n9, &program.n10, &program.n11,
                    &program.n12, &program.n13, &program.n14, &program.n15,
                    &program.n16, &program.n17, &program.n18, &program.n19,
                    &program.n20, &program.n21, &program.n22, &program.n23,
                    &program.n24, &program.n25, &program.n26, &program.n27,
                    &program.n28, &program.n29, &program.n30, &program.n31
                };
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
                std::unordered_map<unsigned, unsigned> encoded_bool, encoded_int;
                std::function<unsigned(node_id, unsigned)> boolean = [&](node_id id, unsigned depth) -> unsigned {
                    if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
                    id = b.a.find(id);
                    if (!valid || depth > 12 || !b.is_bool(id)) { valid = false; return 0; }
                    if (auto it = encoded_bool.find(id.index); it != encoded_bool.end()) return it->second;
                    if (b.a.get_kind(id) == AST_APP && b.a.get_decl(id)->get_family_id() == m_family &&
                        b.a.get_decl(id)->get_num_parameters()) { valid = false; return 0; }
                    auto children = b.args_view(id);
                    unsigned out = 0;
                    if (b.is_true(id) || b.is_false(id)) out = emit(b.is_true(id) ? 1 : 0);
                    else if (b.is_basic(id, OP_NOT) && children.size() == 1) {
                        auto child = boolean(children[0], depth + 1);
                        out = emit(3, child);
                    }
                    else if (b.is_basic(id, OP_AND) || b.is_basic(id, OP_OR)) {
                        bool first = true, conjunction = b.is_basic(id, OP_AND);
                        for (auto child : children) {
                            auto value = boolean(child, depth + 1);
                            out = first ? value : emit(conjunction ? 4 : 5, out, value);
                            first = false;
                        }
                        if (first) out = emit(conjunction ? 1 : 0);
                    }
                    else if ((b.is_basic(id, OP_EQ) || b.is_basic(id, OP_XOR) ||
                              b.is_basic(id, OP_IMPLIES)) &&
                             children.size() == 2 && b.is_bool(children[0]) && b.is_bool(children[1])) {
                        auto left = boolean(children[0], depth + 1);
                        auto right = boolean(children[1], depth + 1);
                        if (b.is_basic(id, OP_IMPLIES)) {
                            auto negative = emit(3, left);
                            out = emit(5, negative, right);
                        }
                        else out = equivalent(left, right, b.is_basic(id, OP_EQ));
                    }
                    else if (b.is_basic(id, OP_ITE) && children.size() == 3) {
                        auto condition = boolean(children[0], depth + 1);
                        auto yes = boolean(children[1], depth + 1);
                        auto no = boolean(children[2], depth + 1);
                        auto negative = emit(3, condition);
                        auto left = emit(4, condition, yes), right = emit(4, negative, no);
                        out = emit(5, left, right);
                    }
                    else {
                        auto [it, fresh] = variables.emplace(id.index, static_cast<unsigned>(variables.size()));
                        if (it->second >= 3) valid = false;
                        else out = emit(2, 0, 0, it->second);
                    }
                    if (valid) encoded_bool.emplace(id.index, out);
                    return out;
                };
                std::function<unsigned(node_id, unsigned)> integer = [&](node_id id, unsigned depth) -> unsigned {
                    if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
                    id = b.a.find(id);
                    if (!valid || depth > 12) { valid = false; return 0; }
                    if (auto it = encoded_int.find(id.index); it != encoded_int.end()) return it->second;
                    unsigned out;
                    if (b.is_basic(id, OP_ITE)) {
                        auto children = b.args_view(id);
                        auto condition = boolean(children[0], depth + 1);
                        auto yes = integer(children[1], depth + 1);
                        auto no = integer(children[2], depth + 1);
                        auto negative = emit(3, condition);
                        auto left = emit(4, condition, yes), right = emit(4, negative, no);
                        out = emit(5, left, right);
                    }
                    else out = emit(id == selected ? 1 : 0);
                    if (valid) encoded_int.emplace(id.index, out);
                    return out;
                };
                program.source = integer(n, 0);
                program.target = integer(result, 0);
            }
        }
        if (valid && choice_kernel::Z3_Arena_Bool_Choice_check(packet)) {
            rule = b.a.get_decl(n)->get_name();
            return status;
        }
        b.a.rollback(mark);
        return BR_FAILED;
    }
    catch (...) {
        b.a.rollback(mark);
        throw;
    }
}

br_status certified_basic_rewriter::reduce(node_id n, node_id& result, symbol& rule) {
    auto plan = Z3_Arena_Bool_Rewriter_reduce(m_builder.input(n));
    auto status = m_builder.apply(n, plan, result, rule);
    if (status != BR_FAILED) return status;
    status = reduce_choice(n, result, rule);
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
