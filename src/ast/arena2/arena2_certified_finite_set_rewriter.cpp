/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    arena2_certified_finite_set_rewriter.cpp

Abstract:

    Certified finite-set rewriter for arena2_rewriter; a port of
    arena/certified_finite_set_rewriter.cpp (ARENA2_PLAN.md 19.5, N5.7). Only the namespace
    and includes differ.

--*/
#include "ast/arena2/arena2_certified_finite_set_rewriter.h"
#include "ast/arena/generated/Z3_Arena_FiniteSet_Rewriter.h"
#include "ast/array_decl_plugin.h"
#include "ast/finite_set_decl_plugin.h"
#include "ast/datatype_decl_plugin.h"

namespace arena2 {

std::pair<br_status, symbol> certified_finite_set_rewriter::reduce(node_id n, node_id& result) {
    symbol rule;
    if (b.a.get_kind(n) != AST_APP || b.a.get_decl(n)->get_family_id() != get_family_id())
        return {BR_FAILED, symbol::null};
    auto input = m_builder.input(n);
    auto sort_id = [&](Z3_Arena_Protocol_node const& v) {
        return v.id < 3758096384u ? b.a.get_sort({v.id})->get_id() : 0;
    };
    Z3_Arena_FiniteSet_Rewriter_sort_ids ids{
        sort_id(input.source), sort_id(input.left), sort_id(input.right), sort_id(input.factor),
        sort_id(input.atom), sort_id(input.right0), sort_id(input.right1)};
    auto plan = Z3_Arena_FiniteSet_Rewriter_transport(input, ids);
    auto status = m_builder.apply(n, plan, result, rule);
    return {status == BR_FAILED ? extend(n, {}, false, result, rule) : status, rule};
}

std::pair<br_status, symbol> certified_finite_set_rewriter::reduce_eq(node_id lhs, node_id rhs, node_id& result) {
    symbol rule;
    auto status = extend(lhs, rhs, true, result, rule);
    return {status == BR_FAILED ? equality(lhs, rhs, result, rule) : status, rule};
}

br_status certified_finite_set_rewriter::equality(node_id lhs, node_id rhs, node_id& result, symbol& rule) {
    finite_set_util fs(b.m);
    array_util arrays(b.m);
    datatype_util datatypes(b.m);
    auto* set_sort = b.a.get_sort(lhs);
    sort* element = nullptr;
    if (set_sort != b.a.get_sort(rhs) || !fs.is_finite_set(set_sort, element))
        return BR_FAILED;
    func_decl* constructor = nullptr;
    func_decl* projection = nullptr;
    bool boxed = !b.arith.is_int(element);
    if (boxed) {
        if (!datatypes.is_datatype(element) || datatypes.get_datatype_num_constructors(element) != 1)
            return BR_FAILED;
        constructor = (*datatypes.get_datatype_constructors(element))[0];
        auto const& fields = *datatypes.get_constructor_accessors(constructor);
        if (constructor->get_arity() != 1 || fields.size() != 1 ||
            !b.arith.is_int(constructor->get_domain(0)) ||
            fields[0]->get_range() != constructor->get_domain(0))
            return BR_FAILED;
        projection = fields[0];
    }
    auto carrier = [&](sort* s) -> unsigned {
        if (b.arith.is_int(s)) return 1;
        if (b.m.is_bool(s)) return 2;
        if (s == set_sort) return boxed ? 5 : 3;
        if (boxed && s == element) return 4;
        if (arrays.is_array(s) && get_array_arity(s) == 1 &&
            get_array_domain(s, 0) == element && b.m.is_bool(get_array_range(s)))
            return boxed ? 7 : 6;
        return 0;
    };
    using eq_node = Z3_Arena_FiniteSet_Rewriter_equality_node;
    eq_node nodes[32]{};
    node_id handles[32];
    vector<sort*> bindings;
    unsigned size = 0, occurrences = 0, literal_count = 0;
    int32_t literals[3]{};
    auto encode = [&](auto&& self, node_id id, unsigned depth) -> unsigned {
        if (++occurrences > 128 || depth > 32)
            return 32;
        if (!b.m.limit().inc()) throw rewriter_exception(Z3_CANCELED_MSG);
        id = b.a.find(id);
        auto kind = b.a.get_kind(id);
        if (kind == AST_VAR) {
            unsigned index = b.a.get_var_index(id);
            if (index >= bindings.size() || b.a.get_sort(id) != bindings[bindings.size() - index - 1])
                return 32;
        }
        eq_node n{};
        n.carrier = carrier(b.a.get_sort(id));
        n.identity = id.index;
        if (!n.carrier) return 32;
        if (kind == AST_VAR) {
            n.operation = 4;
            n.identity = b.a.get_var_index(id);
            if (n.identity > 1) return 32;
        }
        else if (kind == AST_QUANTIFIER) {
            auto* q = b.a.get_quantifier_template(id);
            if (!is_lambda(q) || b.a.num_decls(id) != 1 || b.a.num_args(id) != 1 ||
                (n.carrier != 6 && n.carrier != 7) ||
                q->get_decl_sort(b.a.decl_index(id, 0)) != element)
                return 32;
            n.operation = 20;
            bindings.push_back(element);
            n.left = self(self, b.a.arg(id, 0), depth + 1);
            bindings.pop_back();
            if (n.left == 32) return 32;
        }
        else if (kind == AST_APP) {
            auto* decl = b.a.get_decl(id);
            unsigned arity = b.a.num_args(id);
            if (decl->get_arity() != arity) return 32;
            rational value;
            if (n.carrier == 1 && b.numeral(id, value)) {
                if (!value.is_int32()) return 32;
                n.operation = 5;
                n.literal = value.get_int32();
                unsigned i = 0;
                for (; i < literal_count && literals[i] != n.literal; ++i) {}
                if (i == literal_count) {
                    if (literal_count == 3) return 32;
                    literals[literal_count++] = n.literal;
                }
            }
            else if (decl->get_family_id() == null_family_id && arity == 0 &&
                     decl->get_num_parameters() == 0) {
                n.operation = n.carrier == 1 ? 2 : n.carrier == 2 ? 3 :
                              n.carrier == 3 || n.carrier == 5 ? 1 : 0;
            }
            else if (decl->get_family_id() == arrays.get_family_id() &&
                     decl->get_decl_kind() == OP_CONST_ARRAY &&
                     (n.carrier == 6 || n.carrier == 7) && arity == 1 &&
                     decl->get_num_parameters() == 1 && decl->get_parameter(0).is_ast() &&
                     decl->get_parameter(0).get_ast() == b.a.get_sort(id) &&
                     b.m.is_bool(b.a.get_sort(b.a.arg(id, 0))) &&
                     decl->get_domain(0) == b.a.get_sort(b.a.arg(id, 0))) {
                n.operation = 20;
                n.left = self(self, b.a.arg(id, 0), depth + 1);
                if (n.left == 32 || (nodes[n.left].operation != 3 &&
                                    nodes[n.left].operation != 42 &&
                                    nodes[n.left].operation != 43))
                    return 32;
            }
            else {
                auto op = decl->get_decl_kind();
                if (decl->get_family_id() == fs.get_family_id()) {
                    switch (op) {
                    case OP_FINITE_SET_EMPTY:
                        if (arity != 0 || decl->get_num_parameters() != 1 ||
                            !decl->get_parameter(0).is_ast() ||
                            decl->get_parameter(0).get_ast() != b.a.get_sort(id))
                            return 32;
                        n.operation = 10; break;
                    case OP_FINITE_SET_SINGLETON: n.operation = 11; break;
                    case OP_FINITE_SET_UNION: n.operation = 12; break;
                    case OP_FINITE_SET_INTERSECT: n.operation = 13; break;
                    case OP_FINITE_SET_DIFFERENCE: n.operation = 14; break;
                    case OP_FINITE_SET_FILTER: n.operation = 15; break;
                    default: return 32;
                    }
                }
                else if (decl->get_family_id() == b.m.get_basic_family_id()) {
                    switch (op) {
                    case OP_EQ:
                        if (arity != 2) return 32;
                        n.operation = fs.is_finite_set(b.a.get_sort(b.a.arg(id, 0))) ? 30 : 31;
                        break;
                    case OP_AND: n.operation = 36; break;
                    case OP_OR: n.operation = 37; break;
                    case OP_IMPLIES: n.operation = 38; break;
                    case OP_NOT: n.operation = 39; break;
                    case OP_TRUE: n.operation = 42; break;
                    case OP_FALSE: n.operation = 43; break;
                    default: return 32;
                    }
                }
                else if (decl->get_family_id() == b.arith.get_family_id()) {
                    switch (op) {
                    case OP_LE: n.operation = 32; break;
                    case OP_GE: n.operation = 33; break;
                    case OP_LT: n.operation = 34; break;
                    case OP_GT: n.operation = 35; break;
                    default: return 32;
                    }
                }
                else if (projection && decl == projection) n.operation = 40;
                else if (constructor && decl == constructor) n.operation = 41;
                else return 32;
                if (n.operation != 10) {
                    unsigned expected = n.operation == 11 || n.operation == 39 ||
                        n.operation == 40 || n.operation == 41 ? 1 :
                        n.operation == 42 || n.operation == 43 ? 0 : 2;
                    if (arity != expected || (n.operation != 40 && n.operation != 41 &&
                                             decl->get_num_parameters() != 0)) return 32;
                    for (unsigned i = 0; i < arity; ++i)
                        if (decl->get_domain(i) != b.a.get_sort(b.a.arg(id, i))) return 32;
                    if (arity) n.left = self(self, b.a.arg(id, 0), depth + 1);
                    if (arity > 1) n.right = self(self, b.a.arg(id, 1), depth + 1);
                    if ((arity && n.left == 32) || (arity > 1 && n.right == 32)) return 32;
                }
            }
        }
        else return 32;
        for (unsigned i = 0; i < size; ++i)
            if (handles[i] == id) return i;
        if (!n.operation || size == 32) return 32;
        handles[size] = id;
        nodes[size] = n;
        return size++;
    };
    unsigned left = encode(encode, lhs, 0);
    unsigned right = encode(encode, rhs, 0);
    if (left == 32 || right == 32) return BR_FAILED;
    for (int32_t candidate = 0; literal_count < 3; ++candidate) {
        bool present = false;
        for (unsigned i = 0; i < literal_count; ++i)
            present |= literals[i] == candidate;
        if (!present) literals[literal_count++] = candidate;
    }
    Z3_Arena_FiniteSet_Rewriter_equality_packet packet{
        nodes[0], nodes[1], nodes[2], nodes[3], nodes[4], nodes[5], nodes[6], nodes[7],
        nodes[8], nodes[9], nodes[10], nodes[11], nodes[12], nodes[13], nodes[14], nodes[15],
        nodes[16], nodes[17], nodes[18], nodes[19], nodes[20], nodes[21], nodes[22], nodes[23],
        nodes[24], nodes[25], nodes[26], nodes[27], nodes[28], nodes[29], nodes[30], nodes[31],
        left, right, literals[0], literals[1], literals[2]};
    auto decision = Z3_Arena_FiniteSet_Rewriter_classify_equality(packet);
    if (!decision.kind) {
        std::swap(packet.source, packet.target);
        decision = Z3_Arena_FiniteSet_Rewriter_classify_equality(packet);
    }
    if (!decision.kind) return BR_FAILED;
    auto empty = [&]() {
        parameter s(set_sort);
        return b.mk(fs.get_family_id(), OP_FINITE_SET_EMPTY, {}, 1, &s);
    };
    if (decision.kind == 1 || decision.kind == 2 || decision.kind == 3 || decision.kind == 4)
        result = b.boolean(decision.kind == 2 || decision.kind == 4);
    else {
        node_id domain = handles[decision.domain];
        if (decision.kind == 6 || decision.kind == 7) {
            node_id point = handles[decision.operand];
            if (decision.kind == 7) point = b.a.mk_app(constructor, {point});
            auto member = b.mk(fs.get_family_id(), OP_FINITE_SET_IN, {point, domain});
            result = b.negate(member);
        }
        else if (decision.kind == 5 || decision.kind == 8) {
            auto absent = empty();
            auto equality = b.mk_basic(OP_EQ, {domain, absent});
            result = decision.kind == 8 ? equality :
                b.mk_basic(OP_OR, {handles[decision.guard], equality});
        }
        else {
            node_id body = handles[decision.tail];
            node_id binder = handles[decision.binder];
            node_id args[] = {body};
            auto predicate = b.a.rebuild_quantifier(binder, 1, args, 0);
            auto filtered = b.mk(fs.get_family_id(), OP_FINITE_SET_FILTER, {predicate, domain});
            auto equality = b.mk_basic(OP_EQ, {filtered, domain});
            node_id guard = handles[decision.guard];
            if (decision.kind == 9) guard = b.negate(guard);
            result = b.mk_basic(OP_OR, {guard, equality});
        }
    }
    rule = symbol("=");
    return decision.kind <= 4 ? BR_DONE : BR_REWRITE_FULL;
}

br_status certified_finite_set_rewriter::extend(node_id lhs, node_id rhs, bool equality,
                                               node_id& result, symbol& rule) {
    finite_set_util fs(b.m);
    array_util arrays(b.m);
    auto view = [&](node_id id) {
        Z3_Arena_FiniteSet_Rewriter_node n{};
        n.id = n.arg0 = n.arg1 = node_id::null_index;
        if (id.index == node_id::null_index) return n;
        id = b.a.find(id);
        n.id = id.index;
        auto* s = b.a.get_sort(id);
        n.sort_id = s->get_id();
        n.sort_tag = b.m.is_bool(s) ? 0 : b.arith.is_int(s) ? 1 :
            fs.is_finite_set(s) ? 7 : arrays.is_array(s) ? 8 : 2;
        sort* element = nullptr;
        if (fs.is_finite_set(s, element)) n.width = element->get_id();
        n.arity = b.a.num_args(id);
        if (n.arity) n.arg0 = b.a.arg(id, 0).index;
        if (n.arity > 1) n.arg1 = b.a.arg(id, 1).index;
        if (b.a.get_kind(id) == AST_APP) {
            auto* decl = b.a.get_decl(id);
            n.parameters = decl->get_num_parameters();
            if (decl->get_family_id() == get_family_id()) {
                switch (decl->get_decl_kind()) {
                case OP_FINITE_SET_EMPTY: n.op = 120; break;
                case OP_FINITE_SET_SINGLETON: n.op = 121; break;
                case OP_FINITE_SET_UNION: n.op = 122; break;
                case OP_FINITE_SET_INTERSECT: n.op = 123; break;
                case OP_FINITE_SET_DIFFERENCE: n.op = 124; break;
                case OP_FINITE_SET_IN: n.op = 126; break;
                case OP_FINITE_SET_RANGE: n.op = 127; break;
                case OP_FINITE_SET_SIZE: n.op = 128; break;
                case OP_FINITE_SET_MAP: n.op = 129; break;
                case OP_FINITE_SET_FILTER: n.op = 130; break;
                default: break;
                }
            }
        }
        return n;
    };
    auto child = [&](Z3_Arena_FiniteSet_Rewriter_node const& n, unsigned index) {
        return index < n.arity ? b.a.arg({n.id}, index) : node_id{};
    };
    Z3_Arena_FiniteSet_Rewriter_extension p{};
    auto& q = p.packet;
    q.source = view(lhs);
    q.left = view(equality ? lhs : child(q.source, 0));
    q.right = view(equality ? rhs : child(q.source, 1));
    q.factor = view(child(q.left, 0));
    q.atom = view(child(q.left, 1));
    q.right0 = view(child(q.right, 0));
    q.right1 = view(child(q.right, 1));
    p.integer_sort = b.arith.mk_int()->get_id();
    p.boolean_sort = b.m.mk_bool_sort()->get_id();
    if (q.left.id != node_id::null_index) {
        auto* s = b.a.get_sort({q.left.id});
        if (arrays.is_array(s)) {
            p.function_dims = get_array_arity(s);
            if (p.function_dims == 1) {
                p.function_domain = get_array_domain(s, 0)->get_id();
                p.function_range = get_array_range(s)->get_id();
            }
        }
    }
    if (equality) {
        q.source.op = 131;
        q.source.sort_tag = 0;
        q.source.sort_id = p.boolean_sort;
        q.source.arity = 2;
        q.source.parameters = 0;
        q.source.arg0 = q.left.id;
        q.source.arg1 = q.right.id;
    }
    auto code = Z3_Arena_FiniteSet_Rewriter_classify_extension(p);
    if (!code) return BR_FAILED;
    if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
    node_id left{q.left.id}, right{q.right.id};
    node_id lo{q.factor.id}, hi{q.atom.id}, r0{q.right0.id}, r1{q.right1.id};
    auto mk = [&](decl_kind op, std::initializer_list<node_id> args) {
        return b.mk(get_family_id(), op, args);
    };
    auto empty = [&]() {
        parameter s(b.a.get_sort({q.source.id}));
        return b.mk(get_family_id(), OP_FINITE_SET_EMPTY, {}, 1, &s);
    };
    auto number = [&](unsigned value) {
        return b.number(rational(value), b.arith.mk_int());
    };
    auto select = [&](node_id value) {
        return b.mk(arrays.get_family_id(), OP_SELECT, {left, value});
    };
    switch (code) {
    case 1: {
        auto lower_test = b.mk_arith(OP_LE, {lo, r0});
        auto lower = b.mk_basic(OP_ITE, {lower_test, r0, lo});
        auto upper_test = b.mk_arith(OP_LE, {hi, r1});
        auto upper = b.mk_basic(OP_ITE, {upper_test, hi, r1});
        result = mk(OP_FINITE_SET_RANGE, {lower, upper});
        break;
    }
    case 2: {
        auto lower = b.mk_arith(OP_LE, {r0, left});
        auto upper = b.mk_arith(OP_LE, {left, r1});
        result = b.mk_basic(OP_AND, {lower, upper});
        break;
    }
    case 3: result = number(q.left.op == 120 ? 0 : 1); break;
    case 4: {
        auto condition = b.mk_arith(OP_LE, {lo, hi});
        auto distance = b.mk_arith(OP_SUB, {hi, lo});
        auto one = number(1);
        auto count = b.mk_arith(OP_ADD, {distance, one});
        auto zero = number(0);
        result = b.mk_basic(OP_ITE, {condition, count, zero});
        break;
    }
    case 5:
        if (q.right.op == 120) result = empty();
        else {
            auto value = select(r0);
            result = mk(OP_FINITE_SET_SINGLETON, {value});
        }
        break;
    case 6: {
        auto first = mk(OP_FINITE_SET_MAP, {left, r0});
        auto second = mk(OP_FINITE_SET_MAP, {left, r1});
        result = mk(OP_FINITE_SET_UNION, {first, second});
        break;
    }
    case 7: result = right; break;
    case 8: {
        auto condition = select(r0);
        auto absent = empty();
        result = b.mk_basic(OP_ITE, {condition, right, absent});
        break;
    }
    case 9: {
        auto first = mk(OP_FINITE_SET_FILTER, {left, r0});
        auto second = mk(OP_FINITE_SET_FILTER, {left, r1});
        auto op = q.right.op == 122 ? OP_FINITE_SET_UNION :
                  q.right.op == 123 ? OP_FINITE_SET_INTERSECT : OP_FINITE_SET_DIFFERENCE;
        result = mk(op, {first, second});
        break;
    }
    case 10: result = b.mk_basic(OP_EQ, {lo, r0}); break;
    default: UNREACHABLE(); return BR_FAILED;
    }
    rule = equality ? symbol("=") : b.a.get_decl(lhs)->get_name();
    return code == 3 || code == 7 ? BR_DONE : BR_REWRITE_FULL;
}

}
