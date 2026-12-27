/*++
Copyright (c) 2026 Microsoft Corporation

--*/
#include "params/bool_rewriter_params.hpp"
#include "ast/arena/basic_rewriter.h"
#include "ast/arena/node_set.h"
#include <algorithm>

namespace arena {

node_id basic_rewriter::junction(decl_kind kind, argument_view args, node_id original) {
    bool conjunction = kind == OP_AND;
    sbuffer<node_id, 16> todo;
    for (unsigned i = args.size(); i > 0; --i)
        todo.push_back(args[i - 1]);
    sbuffer<node_id, 16> result;
    identity_index positive(b), negative(b), literals(b);
    while (!todo.empty()) {
        if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
        auto n = todo.back();
        todo.pop_back();
        if (conjunction ? b.is_false(n) : b.is_true(n))
            return b.boolean(!conjunction);
        if (conjunction ? b.is_true(n) : b.is_false(n))
            continue;
        if (bool_params().flat() && b.is_basic(n, kind) && b.can_flatten(n)) {
            for (unsigned i = b.a.num_args(n); i > 0; --i)
                todo.push_back(b.a.arg(n, i - 1));
            continue;
        }
        bool negated = b.is_basic(n, OP_NOT);
        auto atom = negated ? b.a.arg(n, 0) : n;
        if ((negated ? positive : negative).contains(atom))
            return b.boolean(!conjunction);
        if ((negated ? negative : positive).insert(atom)) {
            result.push_back(n);
            literals.insert(n);
        }
    }
    // Flattening can hide the junction complemented by a remaining literal.
    for (auto n : result) {
        if (!b.is_basic(n, OP_NOT) || !b.is_basic(b.a.arg(n, 0), kind)) continue;
        bool covered = true;
        for (auto child : b.args_view(b.a.arg(n, 0))) {
            if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
            if (!literals.contains(child)) { covered = false; break; }
        }
        if (covered) return b.boolean(!conjunction);
    }
    // Absorb an opposite junction containing an existing literal.
    sbuffer<node_id, 16> filtered;
    for (auto n : result) {
        bool absorbed = false;
        if (b.is_basic(n, conjunction ? OP_OR : OP_AND)) {
            for (auto child : b.args_view(n)) {
                if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
                if (literals.contains(child)) { absorbed = true; break; }
            }
        }
        if (!absorbed)
            filtered.push_back(n);
    }
    if (filtered.empty())
        return b.boolean(conjunction);
    if (filtered.size() == 1)
        return filtered[0];
    if (!conjunction && bool_params().sort_disjunctions())
        b.sort_nodes(filtered);
    if (conjunction && bool_params().elim_and()) {
        vector<node_id> negated;
        for (auto n : filtered)
            negated.push_back(b.negate(n));
        auto disjunction = b.mk_basic(OP_OR, negated);
        return b.negate(disjunction);
    }
    return b.mk_like(original, b.m.get_basic_family_id(), kind, filtered);
}

node_id basic_rewriter::equality(node_id x, node_id y, node_id original) {
    if (b.equal(x, y))
        return b.boolean(true);
    rational vx, vy;
    if ((b.numeral(x, vx) && b.numeral(y, vy)) || (b.bv_numeral(x, vx) && b.bv_numeral(y, vy)))
        return b.boolean(vx == vy);
    if (b.distinct(x, y))
        return b.boolean(false);
    if (b.is_bool(x)) {
        if (b.is_true(x)) return y;
        if (b.is_true(y)) return x;
        if (b.is_false(x)) return b.negate(y);
        if (b.is_false(y)) return b.negate(x);
        if (b.is_basic(x, OP_NOT) && b.is_basic(y, OP_NOT))
            return equality(b.a.arg(x, 0), b.a.arg(y, 0));
        if ((b.is_basic(x, OP_NOT) && b.equal(b.a.arg(x, 0), y)) ||
            (b.is_basic(y, OP_NOT) && b.equal(b.a.arg(y, 0), x)))
            return b.boolean(false);
        // (a = b) = a is b, and not(a = b) = a is not b: the shared operand cancels.
        for (unsigned swap = 0; swap < 2; ++swap, std::swap(x, y)) {
            node_id inner = x;
            bool negated = b.is_basic(inner, OP_NOT);
            if (negated) inner = b.a.arg(inner, 0);
            if (!b.is_basic(inner, OP_EQ) || !b.is_bool(b.a.arg(inner, 0))) continue;
            for (unsigned i = 0; i < 2; ++i)
                if (b.equal(b.a.arg(inner, i), y)) {
                    auto other = b.a.arg(inner, 1 - i);
                    return negated ? b.negate(other) : other;
                }
        }
    }
    if (bool_params().ite_extra_rules() && (b.is_basic(x, OP_ITE) || b.is_basic(y, OP_ITE))) {
        unsigned pairs = 0;
        bool shared = false;
        // A shared ite stays in the query, so only a result no larger than the equality is
        // accepted: at most two leaf pairs give a constant, a condition or its negation.
        if (ite_values_fit(x, y, pairs, shared) && pairs <= (shared ? 2u : 4u))
            return ite_values_eq(x, y);
    }
    if (sort_eq() && b.compare(y, x) < 0)
        std::swap(x, y);
    return b.mk_like(original, b.m.get_basic_family_id(), OP_EQ, {x, y});
}

// A value of any sort: a numeral, a Boolean constant or a zero-argument interpreted unique
// value such as a string literal or a nullary datatype constructor.
bool basic_rewriter::value_leaf(node_id n) const {
    rational v;
    if (b.numeral(n, v) || b.bv_numeral(n, v) || b.is_true(n) || b.is_false(n)) return true;
    if (b.a.get_kind(n) != AST_APP || b.a.num_args(n)) return false;
    auto* d = b.a.get_decl(n);
    if (d->get_family_id() == null_family_id) return false;
    app_ref c(b.m.mk_const(d), b.m);
    // Leaf pairs are still required to be identical or provably distinct.
    return b.m.is_value(c);
}

// Whether x = y compares ite trees whose leaves are values, pairing the arms of ites with the
// same condition; counts the compared leaf pairs without building nodes. Leaves must be
// identical or provably distinct.
bool basic_rewriter::ite_values_fit(node_id x, node_id y, unsigned& pairs, bool& shared) const {
    if (value_leaf(x) && value_leaf(y)) return (b.equal(x, y) || b.distinct(x, y)) && ++pairs <= 4;
    if (!b.is_basic(x, OP_ITE)) {
        if (!b.is_basic(y, OP_ITE)) return false;
        std::swap(x, y);
    }
    shared |= !single_use(x);
    auto c = b.a.arg(x, 0);
    node_id yt = y, ye = y;
    if (b.is_basic(y, OP_ITE) && b.equal(c, b.a.arg(y, 0))) {
        shared |= !single_use(y);
        yt = b.a.arg(y, 1);
        ye = b.a.arg(y, 2);
    }
    return ite_values_fit(b.a.arg(x, 1), yt, pairs, shared) && ite_values_fit(b.a.arg(x, 2), ye, pairs, shared);
}

// Decides an equality checked by ite_values_fit as a Boolean term over the ite conditions.
node_id basic_rewriter::ite_values_eq(node_id x, node_id y) {
    if (value_leaf(x) && value_leaf(y))
        return b.boolean(b.equal(x, y));
    if (!b.is_basic(x, OP_ITE)) std::swap(x, y);
    auto c = b.a.arg(x, 0);
    node_id yt = y, ye = y;
    if (b.is_basic(y, OP_ITE) && b.equal(c, b.a.arg(y, 0))) {
        yt = b.a.arg(y, 1);
        ye = b.a.arg(y, 2);
    }
    auto t = ite_values_eq(b.a.arg(x, 1), yt);
    auto e = ite_values_eq(b.a.arg(x, 2), ye);
    return conditional(c, t, e);
}

bool basic_rewriter::single_use(node_id n) const {
    n = b.a.find(n);
    if (b.a.query_uses(n) > 1 || !b.can_flatten(n) || b.a.is_root(n)) return false;
    // Dormant users do not veto a rooted query; rootless facade candidates
    // still need the physical-use fallback and shared-result guard above.
    if (b.a.query_uses(n)) return true;
    unsigned count = 0;
    for (auto const& use : b.a.uses(n)) {
        (void)use;
        if (++count > 1) return false;
    }
    return true;
}

bool basic_rewriter::simple_condition(node_id n) const {
    sbuffer<node_id, 8> todo;
    node_set seen;
    unsigned count = 0;
    todo.push_back(n);
    while (!todo.empty()) {
        if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
        auto current = b.a.find(todo.back()); todo.pop_back();
        if (seen.contains(current)) continue;
        seen.insert(current);
        if (++count > 64 || b.is_basic(current, OP_ITE) || b.a.get_kind(current) == AST_QUANTIFIER)
            return false;
        for (auto child : b.args_view(current)) todo.push_back(child);
    }
    return true;
}

node_id basic_rewriter::conditional(node_id c, node_id t, node_id e) {
    // Legacy ITE rules compare by identity; bound structural equality on unshared copies.
    auto same = [&](node_id x, node_id y) { return b.equal(x, y, 2); };
    if (b.is_true(c)) return t;
    if (b.is_false(c)) return e;
    if (same(t, e)) return t;
    if (b.is_basic(c, OP_NOT))
        return conditional(b.a.arg(c, 0), e, t);
    if (b.is_basic(t, OP_ITE) && same(c, b.a.arg(t, 0)))
        t = b.a.arg(t, 1);
    if (b.is_basic(e, OP_ITE) && same(c, b.a.arg(e, 0)))
        e = b.a.arg(e, 2);
    if (same(t, e)) return t;
    auto const& p = bool_params();
    if (p.ite_extra_rules() && p.elim_ite()) {
        // Retaining the inner ITE elsewhere can turn a local merge into DAG growth.
        if (b.is_basic(t, OP_ITE) && same(e, b.a.arg(t, 2)) &&
            !p.elim_and() && single_use(t) &&
            simple_condition(c) && simple_condition(b.a.arg(t, 0))) {
            auto condition = junction(OP_AND, {c, b.a.arg(t, 0)});
            return b.mk_basic(OP_ITE, {condition, b.a.arg(t, 1), e});
        }
        if (b.is_basic(e, OP_ITE) && same(t, b.a.arg(e, 1)) && single_use(e) &&
            simple_condition(c) && simple_condition(b.a.arg(e, 0))) {
            auto condition = junction(OP_OR, {c, b.a.arg(e, 0)});
            return b.mk_basic(OP_ITE, {condition, t, b.a.arg(e, 2)});
        }
        // Swapped repeated arms: ite(c, t, ite(d, y, t)) and ite(c, ite(d, e, y), e). They need the
        // negation of d, which is free only when d is itself a negation; otherwise the result is
        // one node larger than the input.
        if (b.is_basic(e, OP_ITE) && same(t, b.a.arg(e, 2)) && b.is_basic(b.a.arg(e, 0), OP_NOT) && single_use(e) &&
            simple_condition(c) && simple_condition(b.a.arg(e, 0))) {
            auto condition = junction(OP_OR, {c, b.negate(b.a.arg(e, 0))});
            return b.mk_basic(OP_ITE, {condition, t, b.a.arg(e, 1)});
        }
        if (b.is_basic(t, OP_ITE) && same(e, b.a.arg(t, 1)) && b.is_basic(b.a.arg(t, 0), OP_NOT) &&
            !p.elim_and() && single_use(t) &&
            simple_condition(c) && simple_condition(b.a.arg(t, 0))) {
            auto condition = junction(OP_AND, {c, b.negate(b.a.arg(t, 0))});
            return b.mk_basic(OP_ITE, {condition, b.a.arg(t, 2), e});
        }
    }
    if (b.is_bool(t)) {
        if (b.is_true(t) && b.is_false(e)) return c;
        if (b.is_false(t) && b.is_true(e)) return b.negate(c);
        if (b.is_true(t)) return junction(OP_OR, {c, e});
        if (b.is_false(t)) return junction(OP_AND, {b.negate(c), e});
        if (b.is_true(e)) return junction(OP_OR, {b.negate(c), t});
        if (b.is_false(e)) return junction(OP_AND, {c, t});
        if (same(c, t)) return junction(OP_OR, {c, e});
        if (same(c, e)) return junction(OP_AND, {c, t});
        if (p.elim_ite() &&
            ((b.is_basic(t, OP_NOT) && same(b.a.arg(t, 0), e)) ||
             (b.is_basic(e, OP_NOT) && same(b.a.arg(e, 0), t))))
            return equality(c, t);
        // General ITE identities default on; full Boolean expansion requires opt-in.
        if (p.elim_ite() && (m_params->contains("elim_ite") || p.g.contains("elim_ite"))) {
            auto lhs = junction(OP_AND, {c, t});
            auto rhs = junction(OP_AND, {b.negate(c), e});
            return junction(OP_OR, {lhs, rhs});
        }
    }
    return b.mk_basic(OP_ITE, {c, t, e});
}

std::pair<br_status, symbol> basic_rewriter::reduce(node_id n, node_id& result) {
    if (b.a.get_kind(n) != AST_APP || b.a.get_decl(n)->get_family_id() != b.m.get_basic_family_id())
        return {BR_FAILED, symbol::null};
    auto args = b.args_view(n);
    switch (b.a.get_decl(n)->get_decl_kind()) {
    case OP_NOT:
        if (!b.is_true(args[0]) && !b.is_false(args[0]) && !b.is_basic(args[0], OP_NOT))
            return {BR_FAILED, symbol::null};
        result = b.negate(args[0]);
        break;
    case OP_AND: case OP_OR: result = junction(b.a.get_decl(n)->get_decl_kind(), args, n); break;
    case OP_EQ: result = equality(args[0], args[1], n); break;
    case OP_ITE: result = conditional(args[0], args[1], args[2]); break;
    case OP_IMPLIES: result = junction(OP_OR, {b.negate(args[0]), args[1]}); break;
    case OP_XOR:
        if (args.empty()) result = b.boolean(false);
        else if (args.size() == 1) result = args[0];
        else {
            // Negations and true flip the parity, false is dropped and equal pairs cancel.
            bool parity = false, constant = false;
            sbuffer<node_id, 8> operands;
            for (auto arg : args) {
                arg = b.a.find(arg);
                while (b.is_basic(arg, OP_NOT)) { parity = !parity; arg = b.a.find(b.a.arg(arg, 0)); }
                if (b.is_true(arg)) parity = !parity, constant = true;
                else if (b.is_false(arg)) constant = true;
                else operands.push_back(arg);
            }
            std::sort(operands.begin(), operands.end(), [](node_id x, node_id y) { return x.index < y.index; });
            unsigned j = 0;
            for (unsigned i = 0; i < operands.size(); ++i) {
                if (j > 0 && operands[j - 1] == operands[i]) --j;
                else operands[j++] = operands[i];
            }
            operands.shrink(j);
            if (!constant && operands.size() == args.size()) {
                // Nothing cancelled or folded: keep the input form. Moving negations alone would
                // turn xor(not a, b) into a = b, a new equation for solve-eqs to cost.
                result = args[0];
                for (unsigned i = 1; i < args.size(); ++i) result = b.negate(equality(result, args[i]));
                break;
            }
            if (operands.empty()) result = b.boolean(parity);
            else {
                result = operands[0];
                for (unsigned i = 1; i < operands.size(); ++i) result = b.negate(equality(result, operands[i]));
                if (parity) result = b.negate(result);
            }
        }
        break;
    case OP_DISTINCT: {
        if (args.size() <= 1) { result = b.boolean(true); break; }
        if (b.is_bool(args[0]) && args.size() > 2) { result = b.boolean(false); break; }
        vector<node_id> differences;
        bool all_distinct = true;
        for (unsigned i = 0; i < args.size(); ++i) {
            for (unsigned j = 0; j < i; ++j) {
                rational x, y;
                bool equal_values = (b.numeral(args[i], x) && b.numeral(args[j], y) && x == y) ||
                                    (b.bv_numeral(args[i], x) && b.bv_numeral(args[j], y) && x == y);
                if (b.equal(args[i], args[j]) || equal_values) { result = b.boolean(false); return {BR_REWRITE_FULL, symbol::null}; }
                if (b.distinct(args[i], args[j])) continue;
                all_distinct = false;
                if (bool_params().blast_distinct() || args.size() == 2)
                    differences.push_back(b.negate(equality(args[j], args[i])));
            }
        }
        if (all_distinct) result = b.boolean(true);
        else if (!differences.empty()) result = junction(OP_AND, differences);
        else return {BR_FAILED, symbol::null};
        break;
    }
    default: return {BR_FAILED, symbol::null};
    }
    if (b.a.find(result) == b.a.find(n))
        return {BR_FAILED, symbol::null};
    return {BR_REWRITE_FULL, symbol::null};
}

}
