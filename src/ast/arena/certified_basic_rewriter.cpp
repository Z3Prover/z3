/*++
Copyright (c) 2026 Microsoft Corporation

--*/
#include "ast/arena/certified_basic_rewriter.h"
#include "ast/arena/generated/Z3_Arena_Bool_Rewriter.h"
#include "ast/arena/generated/Z3_Arena_Pb_Rewriter.h"
#include "ast/array_decl_plugin.h"
#include "ast/datatype_decl_plugin.h"
#include "ast/dl_decl_plugin.h"
#include "ast/finite_set_decl_plugin.h"
#include "ast/fpa_decl_plugin.h"
#include "ast/ff_decl_plugin.h"
#include "params/bool_rewriter_params.hpp"
#include <algorithm>
#include <functional>
#include <map>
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
    if (!(source.kind != 0 && source.op == 1) &&
        !(source.kind == 0 &&
          ((source.op == 2 && source.input_kind == 1) ||
           (source.op == 3 && (source.input_kind == 1 ||
                              (source.input_kind == 0 && source.arity == 3)))))) return BR_FAILED;
    auto mark = b.a.mark();
    try {
        auto status = m_native.reduce(n, result);
        bool_rewriter_params params(*m_params);
        if ((status == BR_FAILED || b.equal(n, result)) && source.kind != 0 &&
            params.ite_extra_rules() && params.elim_ite() && !params.elim_and()) {
            b.a.rollback(mark);
            status = BR_FAILED;
            auto c = b.a.arg(n, 0), t = b.a.arg(n, 1), e = b.a.arg(n, 2);
            auto single_use = [&](node_id id) {
                id = b.a.find(id);
                if (!b.can_flatten(id) || b.a.query_uses(id) > 1) return false;
                for (unsigned i = 0; i < b.a.num_root_slots(); ++i)
                    if (b.a.root(i) == id) return false;
                if (b.a.query_uses(id)) return true;
                unsigned uses = 0;
                for (auto const& use : b.a.uses(id)) {
                    (void)use;
                    if (++uses > 1) return false;
                }
                return true;
            };
            if (b.is_basic(t, OP_ITE) && b.a.num_args(t) == 3 && single_use(t)) {
                auto p = b.a.arg(t, 0), x = b.a.arg(t, 1), y = b.a.arg(t, 2);
                if (b.equal(x, e)) {
                    auto negative = b.negate(p);
                    auto condition = b.mk_basic(OP_AND, {c, negative});
                    result = b.mk_basic(OP_ITE, {condition, y, e});
                    status = BR_REWRITE_FULL;
                }
                else if (b.is_basic(e, OP_ITE) && b.a.num_args(e) == 3 && single_use(e)) {
                    auto q = b.a.arg(e, 0), u = b.a.arg(e, 1), v = b.a.arg(e, 2);
                    bool same = b.equal(x, u) && b.equal(y, v);
                    bool exchanged = b.equal(x, v) && b.equal(y, u);
                    if (same || exchanged) {
                        if (exchanged) q = b.negate(q);
                        auto negative = b.negate(c);
                        auto left = b.mk_basic(OP_AND, {c, p});
                        auto right = b.mk_basic(OP_AND, {negative, q});
                        auto condition = b.mk_basic(OP_OR, {left, right});
                        result = b.mk_basic(OP_ITE, {condition, x, y});
                        status = BR_REWRITE_FULL;
                    }
                }
            }
            if (status == BR_FAILED && b.is_basic(e, OP_ITE) &&
                b.a.num_args(e) == 3 && single_use(e) && b.equal(t, b.a.arg(e, 2))) {
                auto negative = b.negate(b.a.arg(e, 0));
                auto condition = b.mk_basic(OP_OR, {c, negative});
                result = b.mk_basic(OP_ITE, {condition, t, b.a.arg(e, 1)});
                status = BR_REWRITE_FULL;
            }
            if (status == BR_FAILED) {
                auto opposite = [&](node_id inner) {
                    if (!b.is_basic(inner, OP_ITE) || b.a.num_args(inner) != 3 || !single_use(inner))
                        return false;
                    auto condition = b.a.arg(inner, 0);
                    return b.is_basic(condition, OP_NOT) && b.a.num_args(condition) == 1 &&
                        b.equal(c, b.a.arg(condition, 0));
                };
                if (opposite(t)) {
                    result = b.mk_basic(OP_ITE, {c, b.a.arg(t, 2), e});
                    status = BR_REWRITE_FULL;
                }
                else if (opposite(e)) {
                    result = b.mk_basic(OP_ITE, {c, t, b.a.arg(e, 1)});
                    status = BR_REWRITE_FULL;
                }
            }
            if (status == BR_FAILED) {
                auto specialize = [&](node_id inner, bool branch, node_id& value) {
                    if (!b.is_basic(inner, OP_ITE) || b.a.num_args(inner) != 3 || !single_use(inner))
                        return false;
                    auto guard = b.a.arg(inner, 0);
                    auto polarity = [&](node_id id) {
                        if (b.equal(c, id)) return 1;
                        if (b.is_basic(id, OP_NOT) && b.a.num_args(id) == 1 && b.equal(c, b.a.arg(id, 0)))
                            return -1;
                        return 0;
                    };
                    if (b.is_basic(guard, OP_NOT) && b.a.num_args(guard) == 1) {
                        auto positive = b.a.arg(guard, 0);
                        if (b.is_basic(positive, OP_ITE) && b.a.num_args(positive) == 3) {
                            auto sign = polarity(b.a.arg(positive, 0));
                            node_id condition;
                            if (sign) {
                                bool truth = sign > 0 ? branch : !branch;
                                condition = b.a.arg(positive, truth ? 1 : 2);
                            }
                            else {
                                auto yes = b.a.arg(positive, 1), no = b.a.arg(positive, 2);
                                auto yes_sign = polarity(yes), no_sign = polarity(no);
                                if (!yes_sign && !no_sign) return false;
                                sign = yes_sign ? yes_sign : no_sign;
                                bool truth = sign > 0 ? branch : !branch;
                                if (yes_sign == no_sign) {
                                    value = b.a.arg(inner, truth ? 2 : 1);
                                    return true;
                                }
                                auto selector = b.a.arg(positive, 0);
                                if (yes_sign && no_sign)
                                    condition = truth ? selector : b.negate(selector);
                                else {
                                    if (yes_sign ? !truth : truth) selector = b.negate(selector);
                                    auto other = yes_sign ? no : yes;
                                    condition = b.mk_basic(truth ? OP_OR : OP_AND, {selector, other});
                                }
                            }
                            condition = b.negate(condition);
                            value = b.mk_basic(OP_ITE, {condition, b.a.arg(inner, 1), b.a.arg(inner, 2)});
                            return true;
                        }
                        if ((b.is_basic(positive, OP_AND) || b.is_basic(positive, OP_OR)) &&
                            b.a.num_args(positive) == 3) {
                            unsigned selected = 0;
                            int sign = 0;
                            for (; selected < 3; ++selected) {
                                sign = polarity(b.a.arg(positive, selected));
                                if (sign) break;
                            }
                            if (!sign) return false;
                            bool truth = sign > 0 ? branch : !branch;
                            bool conjunction = b.is_basic(positive, OP_AND);
                            if (conjunction ? !truth : truth)
                                value = b.a.arg(inner, conjunction ? 1 : 2);
                            else {
                                auto first = b.a.arg(positive, selected == 0 ? 1 : 0);
                                auto second = b.a.arg(positive, selected == 2 ? 1 : 2);
                                auto remaining = b.mk_basic(conjunction ? OP_AND : OP_OR, {first, second});
                                auto condition = b.negate(remaining);
                                value = b.mk_basic(OP_ITE, {condition, b.a.arg(inner, 1), b.a.arg(inner, 2)});
                            }
                            return true;
                        }
                        if (b.a.num_args(positive) != 2 ||
                            !(b.is_basic(positive, OP_AND) || b.is_basic(positive, OP_OR) ||
                              b.is_basic(positive, OP_EQ) || b.is_basic(positive, OP_XOR) ||
                              b.is_basic(positive, OP_IMPLIES) || b.is_basic(positive, OP_DISTINCT)))
                            return false;
                        auto left = b.a.arg(positive, 0), right = b.a.arg(positive, 1);
                        auto sign = polarity(left);
                        bool antecedent = sign != 0;
                        auto other = right;
                        if (!sign) {
                            sign = polarity(right);
                            other = left;
                        }
                        if (!sign) return false;
                        bool truth = sign > 0 ? branch : !branch;
                        bool conjunction = b.is_basic(positive, OP_AND);
                        bool disjunction = b.is_basic(positive, OP_OR);
                        bool implication = b.is_basic(positive, OP_IMPLIES);
                        if (conjunction && !truth)
                            value = b.a.arg(inner, 1);
                        else if ((disjunction && truth) ||
                                 (implication && (antecedent ? !truth : truth)))
                            value = b.a.arg(inner, 2);
                        else {
                            bool negative = conjunction || disjunction ||
                                (b.is_basic(positive, OP_EQ) && truth) ||
                                ((b.is_basic(positive, OP_XOR) || b.is_basic(positive, OP_DISTINCT)) && !truth) ||
                                (implication && antecedent);
                            auto condition = negative ? b.negate(other) : other;
                            value = b.mk_basic(OP_ITE, {condition, b.a.arg(inner, 1), b.a.arg(inner, 2)});
                        }
                        return true;
                    }
                    if (b.is_basic(guard, OP_ITE) && b.a.num_args(guard) == 3) {
                        auto sign = polarity(b.a.arg(guard, 0));
                        node_id condition;
                        if (sign) {
                            bool truth = sign > 0 ? branch : !branch;
                            condition = b.a.arg(guard, truth ? 1 : 2);
                        }
                        else {
                            auto yes = b.a.arg(guard, 1), no = b.a.arg(guard, 2);
                            auto yes_sign = polarity(yes), no_sign = polarity(no);
                            if (!yes_sign && !no_sign) return false;
                            sign = yes_sign ? yes_sign : no_sign;
                            bool truth = sign > 0 ? branch : !branch;
                            if (yes_sign == no_sign) {
                                value = b.a.arg(inner, truth ? 1 : 2);
                                return true;
                            }
                            auto selector = b.a.arg(guard, 0);
                            if (yes_sign && no_sign)
                                condition = truth ? selector : b.negate(selector);
                            else {
                                if (yes_sign ? !truth : truth) selector = b.negate(selector);
                                auto other = yes_sign ? no : yes;
                                condition = b.mk_basic(truth ? OP_OR : OP_AND, {selector, other});
                            }
                        }
                        value = b.mk_basic(OP_ITE, {condition, b.a.arg(inner, 1), b.a.arg(inner, 2)});
                        return true;
                    }
                    if ((b.is_basic(guard, OP_AND) || b.is_basic(guard, OP_OR)) && b.a.num_args(guard) == 3) {
                        unsigned selected = 0;
                        int sign = 0;
                        for (; selected < 3; ++selected) {
                            sign = polarity(b.a.arg(guard, selected));
                            if (sign) break;
                        }
                        if (!sign) return false;
                        bool truth = sign > 0 ? branch : !branch;
                        bool conjunction = b.is_basic(guard, OP_AND);
                        if (conjunction ? !truth : truth)
                            value = b.a.arg(inner, conjunction ? 2 : 1);
                        else {
                            auto first = b.a.arg(guard, selected == 0 ? 1 : 0);
                            auto second = b.a.arg(guard, selected == 2 ? 1 : 2);
                            auto condition = b.mk_basic(conjunction ? OP_AND : OP_OR, {first, second});
                            value = b.mk_basic(OP_ITE, {condition, b.a.arg(inner, 1), b.a.arg(inner, 2)});
                        }
                        return true;
                    }
                    if (b.a.num_args(guard) != 2 ||
                        !(b.is_basic(guard, OP_AND) || b.is_basic(guard, OP_OR) ||
                          b.is_basic(guard, OP_EQ) || b.is_basic(guard, OP_XOR) ||
                          b.is_basic(guard, OP_IMPLIES) || b.is_basic(guard, OP_DISTINCT)))
                        return false;
                    auto left = b.a.arg(guard, 0), right = b.a.arg(guard, 1);
                    auto sign = polarity(left);
                    bool antecedent = sign != 0;
                    auto condition = right;
                    if (!sign) {
                        sign = polarity(right);
                        condition = left;
                    }
                    if (!sign) return false;
                    bool truth = sign > 0 ? branch : !branch;
                    if (b.is_basic(guard, OP_AND) && !truth)
                        value = b.a.arg(inner, 2);
                    else if (b.is_basic(guard, OP_OR) && truth)
                        value = b.a.arg(inner, 1);
                    else if (b.is_basic(guard, OP_IMPLIES) && (antecedent ? !truth : truth))
                        value = b.a.arg(inner, 1);
                    else {
                        if ((b.is_basic(guard, OP_EQ) && !truth) ||
                            ((b.is_basic(guard, OP_XOR) || b.is_basic(guard, OP_DISTINCT)) && truth) ||
                            (b.is_basic(guard, OP_IMPLIES) && !antecedent))
                            condition = b.negate(condition);
                        value = b.mk_basic(OP_ITE, {condition, b.a.arg(inner, 1), b.a.arg(inner, 2)});
                    }
                    return true;
                };
                node_id value;
                if (specialize(t, true, value)) {
                    result = b.mk_basic(OP_ITE, {c, value, e});
                    status = BR_REWRITE_FULL;
                }
                else if (specialize(e, false, value)) {
                    result = b.mk_basic(OP_ITE, {c, t, value});
                    status = BR_REWRITE_FULL;
                }
            }
            if (status == BR_FAILED && b.is_basic(t, OP_ITE) && b.a.num_args(t) == 3 &&
                b.is_basic(e, OP_ITE) && b.a.num_args(e) == 3 && single_use(t) && single_use(e)) {
                auto p = b.a.arg(t, 0), q = b.a.arg(e, 0);
                bool complemented = (b.is_basic(q, OP_NOT) && b.a.num_args(q) == 1 &&
                                     b.equal(p, b.a.arg(q, 0))) ||
                                    (b.is_basic(p, OP_NOT) && b.a.num_args(p) == 1 &&
                                     b.equal(q, b.a.arg(p, 0)));
                auto x = b.a.arg(t, 1), y = b.a.arg(t, 2);
                auto u = b.a.arg(e, complemented ? 2 : 1), v = b.a.arg(e, complemented ? 1 : 2);
                if (b.equal(p, q) || complemented) {
                    if (b.equal(x, u)) {
                        auto other = b.mk_basic(OP_ITE, {c, y, v});
                        result = b.mk_basic(OP_ITE, {p, x, other});
                        status = BR_REWRITE_FULL;
                    }
                    else if (b.equal(y, v)) {
                        auto other = b.mk_basic(OP_ITE, {c, x, u});
                        result = b.mk_basic(OP_ITE, {p, other, y});
                        status = BR_REWRITE_FULL;
                    }
                    else if (b.equal(x, v)) {
                        auto condition = b.mk_basic(OP_EQ, {c, p});
                        auto other = b.mk_basic(OP_ITE, {c, y, u});
                        result = b.mk_basic(OP_ITE, {condition, x, other});
                        status = BR_REWRITE_FULL;
                    }
                    else if (b.equal(y, u)) {
                        auto condition = b.mk_basic(OP_EQ, {c, p});
                        auto other = b.mk_basic(OP_ITE, {c, x, v});
                        result = b.mk_basic(OP_ITE, {condition, other, y});
                        status = BR_REWRITE_FULL;
                    }
                }
                else if (b.equal(x, u) || b.equal(y, v)) {
                    auto condition = b.mk_basic(OP_ITE, {c, p, q});
                    if (b.equal(x, u)) {
                        auto other = b.mk_basic(OP_ITE, {c, y, v});
                        result = b.mk_basic(OP_ITE, {condition, x, other});
                    }
                    else {
                        auto other = b.mk_basic(OP_ITE, {c, x, u});
                        result = b.mk_basic(OP_ITE, {condition, other, y});
                    }
                    status = BR_REWRITE_FULL;
                }
                else if (b.equal(x, v) || b.equal(y, u)) {
                    auto negative = b.negate(q);
                    auto condition = b.mk_basic(OP_ITE, {c, p, negative});
                    if (b.equal(x, v)) {
                        auto other = b.mk_basic(OP_ITE, {c, y, u});
                        result = b.mk_basic(OP_ITE, {condition, x, other});
                    }
                    else {
                        auto other = b.mk_basic(OP_ITE, {c, x, v});
                        result = b.mk_basic(OP_ITE, {condition, other, y});
                    }
                    status = BR_REWRITE_FULL;
                }
            }
        }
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
        if (source.kind != 0) {
            array_util arrays(b.m);
            datatype_util datatypes(b.m);
            finite_set_util sets(b.m);
            fpa_util floats(b.m);
            ff_util fields(b.m);
            vector<node_id> leaves;
            std::unordered_map<unsigned, unsigned> visited, variables;
            std::map<std::pair<unsigned, unsigned>, unsigned> relations;
            unsigned atoms = 0;
            std::function<void(node_id, unsigned)> collect = [&](node_id id, unsigned depth) {
                if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
                id = b.a.find(id);
                if (!valid || depth > 12 || b.a.get_sort(id) != b.a.get_sort(n)) {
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
                auto variable = [&](auto& table, auto key) {
                    auto [it, fresh] = table.emplace(key, atoms);
                    if (fresh) ++atoms;
                    if (it->second >= 3) { valid = false; return 0u; }
                    return emit(2, 0, 0, it->second);
                };
                std::unordered_map<unsigned, unsigned> encoded_bool, encoded_value;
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
                    else if (b.is_basic(id, OP_DISTINCT) && children.size() == 3 &&
                             b.is_bool(children[0]) && b.is_bool(children[1]) && b.is_bool(children[2])) {
                        // Validate operands before applying Boolean pigeonhole.
                        for (auto child : children) boolean(child, depth + 1);
                        out = emit(0);
                    }
                    else if ((b.is_basic(id, OP_EQ) || b.is_basic(id, OP_XOR) ||
                              b.is_basic(id, OP_DISTINCT) ||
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
                    else if ((b.is_basic(id, OP_EQ) || b.is_basic(id, OP_DISTINCT)) && children.size() == 2 &&
                             (b.m.is_uninterp(b.a.get_sort(children[0])) ||
                              arrays.is_array(b.a.get_sort(children[0])) ||
                              datatypes.is_datatype(b.a.get_sort(children[0])) ||
                              sets.is_finite_set(b.a.get_sort(children[0])) ||
                              floats.is_rm(b.a.get_sort(children[0])) ||
                              floats.is_float(b.a.get_sort(children[0])) ||
                              fields.is_ff(b.a.get_sort(children[0]))) &&
                             b.a.get_sort(children[0]) == b.a.get_sort(children[1])) {
                        auto x = b.a.find(children[0]), y = b.a.find(children[1]);
                        auto equal = x == y ? emit(1) : variable(relations, std::minmax(x.index, y.index));
                        out = b.is_basic(id, OP_DISTINCT) ? emit(3, equal) : equal;
                    }
                    else if (b.is_basic(id, OP_ITE) && children.size() == 3) {
                        auto condition = boolean(children[0], depth + 1);
                        auto yes = boolean(children[1], depth + 1);
                        auto no = boolean(children[2], depth + 1);
                        auto negative = emit(3, condition);
                        auto left = emit(4, condition, yes), right = emit(4, negative, no);
                        out = emit(5, left, right);
                    }
                    else out = variable(variables, id.index);
                    if (valid) encoded_bool.emplace(id.index, out);
                    return out;
                };
                std::function<unsigned(node_id, unsigned)> encode_choice = [&](node_id id, unsigned depth) -> unsigned {
                    if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
                    id = b.a.find(id);
                    if (!valid || depth > 12) { valid = false; return 0; }
                    if (auto it = encoded_value.find(id.index); it != encoded_value.end()) return it->second;
                    unsigned out;
                    if (b.is_basic(id, OP_ITE)) {
                        auto children = b.args_view(id);
                        auto condition = boolean(children[0], depth + 1);
                        auto yes = encode_choice(children[1], depth + 1);
                        auto no = encode_choice(children[2], depth + 1);
                        auto negative = emit(3, condition);
                        auto left = emit(4, condition, yes), right = emit(4, negative, no);
                        out = emit(5, left, right);
                    }
                    else out = emit(id == selected ? 1 : 0);
                    if (valid) encoded_value.emplace(id.index, out);
                    return out;
                };
                program.source = encode_choice(n, 0);
                program.target = encode_choice(result, 0);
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
    case OP_IMPLIES: case OP_EQ: case OP_ITE: case OP_DISTINCT: break;
    default: return BR_FAILED;
    }
    auto mark = b.a.mark();
    try {
        array_util arrays(b.m);
        datatype_util datatypes(b.m);
        finite_set_util sets(b.m);
        fpa_util floats(b.m);
        ff_util fields(b.m);
        datalog::dl_decl_util domains(b.m);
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
        std::map<std::pair<unsigned, unsigned>, unsigned> relations;
        unsigned atoms = 0, equality_steps = 0;
        auto variable = [&](auto& table, auto key) {
            auto [it, fresh] = table.emplace(key, atoms);
            if (fresh) ++atoms;
            if (it->second >= 3) { valid = false; return 0u; }
            return emit(2, 0, 0, it->second);
        };
        auto conditional = [&](unsigned condition, unsigned yes, unsigned no) {
            auto negative = emit(3, condition);
            auto left = emit(4, condition, yes), right = emit(4, negative, no);
            return emit(5, left, right);
        };
        std::function<unsigned(node_id, unsigned)> encode;
        std::function<unsigned(node_id, node_id, unsigned)> equality =
            [&](node_id x, node_id y, unsigned depth) -> unsigned {
                if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
                x = b.a.find(x); y = b.a.find(y);
                auto* sort = b.a.get_sort(x);
                if (!valid || depth > 12 || ++equality_steps > 64 ||
                    (!b.is_bool(x) && !b.arith.is_int(sort) && !b.m.is_uninterp(sort) &&
                     !arrays.is_array(sort) && !datatypes.is_datatype(sort) &&
                     !sets.is_finite_set(sort) && !floats.is_float(sort) && !floats.is_rm(sort) &&
                     !fields.is_ff(sort) && !domains.is_finite_sort(sort) && !domains.is_rule_sort(sort) &&
                     !is_sort_of(sort, domains.get_family_id(), datalog::DL_RELATION_SORT)) ||
                    sort != b.a.get_sort(y)) {
                    valid = false; return 0;
                }
                if (b.is_bool(x)) {
                    auto left = encode(x, depth + 1);
                    auto right = encode(y, depth + 1);
                    return equivalent(left, right, true);
                }
                if (x == y) return emit(1);
                rational a, c;
                bool literal_x = b.numeral(x, a), literal_y = b.numeral(y, c);
                auto bounded = [](rational value) {
                    if (value.is_neg()) value.neg();
                    return value.is_unsigned();
                };
                if ((literal_x && !bounded(a)) || (literal_y && !bounded(c))) {
                    valid = false; return 0;
                }
                if (literal_x && literal_y) return emit(a == c ? 1 : 0);
                if (!b.is_basic(x, OP_ITE) && b.is_basic(y, OP_ITE)) std::swap(x, y);
                if (b.is_basic(x, OP_ITE)) {
                    if (b.a.num_args(x) != 3 || b.a.get_decl(x)->get_num_parameters()) {
                        valid = false; return 0;
                    }
                    auto condition = encode(b.a.arg(x, 0), depth + 1);
                    auto yes = equality(b.a.arg(x, 1), y, depth + 1);
                    auto no = equality(b.a.arg(x, 2), y, depth + 1);
                    return conditional(condition, yes, no);
                }
                // Independent symmetric relation atoms overapproximate opaque equality.
                return variable(relations, std::minmax(x.index, y.index));
            };
        encode = [&](node_id id, unsigned depth) -> unsigned {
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
                    else if (b.is_basic(id, OP_EQ) && !b.is_bool(args[0]))
                        out = equality(args[0], args[1], depth + 1);
                    else {
                        auto left = encode(args[0], depth + 1);
                        auto right = encode(args[1], depth + 1);
                        if (b.is_basic(id, OP_EQ)) out = equivalent(left, right, true);
                        else { auto negative = emit(3, left); out = emit(5, negative, right); }
                    }
                    break;
                case OP_DISTINCT:
                    if (args.size() < 2 || args.size() > 3) valid = false;
                    else {
                        out = emit(1);
                        for (unsigned i = 0; valid && i < args.size(); ++i)
                            for (unsigned j = 0; valid && j < i; ++j) {
                                auto equal = equality(args[j], args[i], depth + 1);
                                auto different = emit(3, equal);
                                out = emit(4, out, different);
                            }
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
                    out = variable(variables, id.index);
                    break;
                }
                }
            }
            else {
                out = variable(variables, id.index);
            }
            if (valid) encoded.emplace(id.index, out);
            return out;
        };
        p.source = encode(n, 0);
        status = valid ? m_native.reduce(n, result) : BR_FAILED;
        if (valid && (status == BR_FAILED || b.equal(result, n)) && b.is_basic(n, OP_EQ)) {
            b.a.rollback(mark);
            status = BR_FAILED;
            auto x = b.a.arg(n, 0), y = b.a.arg(n, 1);
            if (b.is_bool(x)) {
                bool left_not = b.is_basic(x, OP_NOT), right_not = b.is_basic(y, OP_NOT);
                if (left_not != right_not) {
                    auto left = b.a.arg(left_not ? x : y, 0);
                    auto right = left_not ? y : x;
                    auto equal = b.mk_basic(OP_EQ, {left, right});
                    result = b.negate(equal);
                    status = BR_REWRITE_FULL;
                }
                else if (b.is_basic(x, OP_EQ) && b.is_basic(y, OP_EQ)) {
                    auto a = b.a.arg(x, 0), c = b.a.arg(x, 1);
                    auto u = b.a.arg(y, 0), v = b.a.arg(y, 1);
                    auto complement = [&](node_id first, node_id second) {
                        return (b.is_basic(first, OP_NOT) && b.equal(b.a.arg(first, 0), second)) ||
                               (b.is_basic(second, OP_NOT) && b.equal(b.a.arg(second, 0), first));
                    };
                    if ((b.equal(a, u) && complement(c, v)) ||
                        (b.equal(a, v) && complement(c, u)) ||
                        (b.equal(c, u) && complement(a, v)) ||
                        (b.equal(c, v) && complement(a, u))) {
                        result = b.boolean(false);
                        status = BR_REWRITE_FULL;
                    }
                }
            }
            else if (bool_rewriter_params(*m_params).ite_extra_rules() &&
                     bool_rewriter_params(*m_params).elim_ite() &&
                     (b.is_basic(x, OP_ITE) || b.is_basic(y, OP_ITE))) {
                bool nested = false, symbolic = false;
                unsigned inspected = 0;
                std::function<void(node_id, unsigned)> inspect = [&](node_id id, unsigned depth) {
                    if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
                    if (!valid) return;
                    if (++inspected > 64) { valid = false; return; }
                    if (b.is_basic(id, OP_ITE)) {
                        // Keep shared opaque choices available to query-local equation extraction.
                        auto* sort = b.a.get_sort(id);
                        if ((b.m.is_uninterp(sort) || arrays.is_array(sort) ||
                             datatypes.is_datatype(sort) || sets.is_finite_set(sort) ||
                             floats.is_float(sort) || floats.is_rm(sort) || fields.is_ff(sort) ||
                             domains.is_finite_sort(sort) || domains.is_rule_sort(sort) ||
                             is_sort_of(sort, domains.get_family_id(), datalog::DL_RELATION_SORT)) &&
                            !b.can_flatten(id)) {
                            valid = false; return;
                        }
                        nested |= depth > 0;
                        inspect(b.a.arg(id, 1), depth + 1);
                        inspect(b.a.arg(id, 2), depth + 1);
                    }
                    else {
                        rational value;
                        symbolic |= !b.numeral(id, value);
                    }
                };
                inspect(x, 0); inspect(y, 0);
                // Preserve fallback for nested choices containing unresolved values.
                if (!valid || (nested && symbolic)) {
                    b.a.rollback(mark);
                    return BR_FAILED;
                }
                auto choose = [&](node_id condition, node_id yes, node_id no) {
                    if (b.equal(yes, no)) return yes;
                    if (b.is_true(yes)) {
                        if (b.is_false(no)) return condition;
                        return b.mk_basic(OP_OR, {condition, no});
                    }
                    if (b.is_false(no)) return b.mk_basic(OP_AND, {condition, yes});
                    auto negative = b.negate(condition);
                    if (b.is_false(yes)) {
                        if (b.is_true(no)) return negative;
                        return b.mk_basic(OP_AND, {negative, no});
                    }
                    if (b.is_true(no)) return b.mk_basic(OP_OR, {negative, yes});
                    return b.mk_basic(OP_ITE, {condition, yes, no});
                };
                unsigned steps = 0;
                std::function<node_id(node_id, node_id)> propose = [&](node_id left, node_id right) {
                    if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
                    if (++steps > 64) { valid = false; return left; }
                    if (b.equal(left, right)) return b.boolean(true);
                    rational a, c;
                    if (b.numeral(left, a) && b.numeral(right, c)) return b.boolean(a == c);
                    if (!b.is_basic(left, OP_ITE) && b.is_basic(right, OP_ITE)) std::swap(left, right);
                    if (!b.is_basic(left, OP_ITE)) return b.mk_basic(OP_EQ, {left, right});
                    auto condition = b.a.arg(left, 0), yes = b.a.arg(left, 1), no = b.a.arg(left, 2);
                    auto yes_equal = propose(yes, right);
                    if (!valid) return left;
                    auto no_equal = propose(no, right);
                    if (!valid) return left;
                    return choose(condition, yes_equal, no_equal);
                };
                bool literal_pair = b.is_basic(x, OP_ITE) && b.is_basic(y, OP_ITE);
                rational values[4];
                node_id conditions[2], leaves[4];
                if (literal_pair) {
                    conditions[0] = b.a.arg(x, 0); conditions[1] = b.a.arg(y, 0);
                    for (unsigned i = 0; i < 2; ++i) {
                        leaves[i] = b.a.arg(x, i + 1);
                        leaves[i + 2] = b.a.arg(y, i + 1);
                    }
                    for (unsigned i = 0; i < 4; ++i)
                        literal_pair &= b.numeral(leaves[i], values[i]);
                }
                if (literal_pair) {
                    vector<node_id> clauses;
                    auto not_left = b.negate(conditions[0]), not_right = b.negate(conditions[1]);
                    for (unsigned i = 0; i < 2; ++i)
                        for (unsigned j = 0; j < 2; ++j)
                            if (values[i] != values[j + 2])
                                clauses.push_back(b.mk_basic(OP_OR, {
                                    i ? conditions[0] : not_left, j ? conditions[1] : not_right}));
                    result = clauses.empty() ? b.boolean(true) : b.mk_basic(OP_AND, clauses);
                }
                else result = propose(x, y);
                status = BR_REWRITE_FULL;
            }
        }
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
