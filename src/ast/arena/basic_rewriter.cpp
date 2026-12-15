/*++
Copyright (c) 2026 Microsoft Corporation

--*/
#include "params/bool_rewriter_params.hpp"
#include "ast/arena/basic_rewriter.h"
#include "ast/arena/node_set.h"
#include <algorithm>

namespace arena {

node_id basic_rewriter::junction(decl_kind kind, argument_view args) {
    bool conjunction = kind == OP_AND;
    vector<node_id> todo;
    for (unsigned i = args.size(); i > 0; --i)
        todo.push_back(args[i - 1]);
    vector<node_id> result;
    structural_index positive(b), negative(b), literals(b);
    while (!todo.empty()) {
        if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
        auto n = todo.back();
        todo.pop_back();
        if (conjunction ? b.is_false(n) : b.is_true(n))
            return b.boolean(!conjunction);
        if (conjunction ? b.is_true(n) : b.is_false(n))
            continue;
        if (bool_rewriter_params(*m_params).flat() && b.is_basic(n, kind) && b.can_flatten(n)) {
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
    vector<node_id> filtered;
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
    if (!conjunction && bool_rewriter_params(*m_params).sort_disjunctions())
        std::sort(filtered.begin(), filtered.end(), [&](node_id x, node_id y) { return b.compare(x, y) < 0; });
    if (conjunction && bool_rewriter_params(*m_params).elim_and()) {
        vector<node_id> negated;
        for (auto n : filtered)
            negated.push_back(b.negate(n));
        auto disjunction = b.mk_basic(OP_OR, negated);
        return b.negate(disjunction);
    }
    return b.mk_basic(kind, filtered);
}

node_id basic_rewriter::equality(node_id x, node_id y) {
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
    }
    if (m_params->get_bool("sort_eq", false) && b.compare(y, x) < 0)
        std::swap(x, y);
    return b.mk_basic(OP_EQ, {x, y});
}

bool basic_rewriter::single_use(node_id n) const {
    n = b.a.find(n);
    if (b.a.query_uses(n) > 1 || !b.can_flatten(n)) return false;
    for (unsigned i = 0; i < b.a.num_root_slots(); ++i)
        if (b.a.root(i) == n) return false;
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
    if (b.is_true(c)) return t;
    if (b.is_false(c)) return e;
    if (b.equal(t, e)) return t;
    if (b.is_basic(c, OP_NOT))
        return conditional(b.a.arg(c, 0), e, t);
    if (b.is_basic(t, OP_ITE) && b.equal(c, b.a.arg(t, 0)))
        t = b.a.arg(t, 1);
    if (b.is_basic(e, OP_ITE) && b.equal(c, b.a.arg(e, 0)))
        e = b.a.arg(e, 2);
    if (b.equal(t, e)) return t;
    bool_rewriter_params p(*m_params);
    if (p.ite_extra_rules() && p.elim_ite()) {
        // Retaining the inner ITE elsewhere can turn a local merge into DAG growth.
        if (b.is_basic(t, OP_ITE) && b.equal(e, b.a.arg(t, 2)) &&
            !p.elim_and() && single_use(t) &&
            simple_condition(c) && simple_condition(b.a.arg(t, 0))) {
            auto condition = junction(OP_AND, {c, b.a.arg(t, 0)});
            return b.mk_basic(OP_ITE, {condition, b.a.arg(t, 1), e});
        }
        if (b.is_basic(e, OP_ITE) && b.equal(t, b.a.arg(e, 1)) && single_use(e) &&
            simple_condition(c) && simple_condition(b.a.arg(e, 0))) {
            auto condition = junction(OP_OR, {c, b.a.arg(e, 0)});
            return b.mk_basic(OP_ITE, {condition, t, b.a.arg(e, 2)});
        }
    }
    if (b.is_bool(t)) {
        if (b.is_true(t) && b.is_false(e)) return c;
        if (b.is_false(t) && b.is_true(e)) return b.negate(c);
        if (b.is_true(t)) return junction(OP_OR, {c, e});
        if (b.is_false(t)) return junction(OP_AND, {b.negate(c), e});
        if (b.is_true(e)) return junction(OP_OR, {b.negate(c), t});
        if (b.is_false(e)) return junction(OP_AND, {c, t});
        if (b.equal(c, t)) return junction(OP_OR, {c, e});
        if (b.equal(c, e)) return junction(OP_AND, {c, t});
        if (p.elim_ite() &&
            ((b.is_basic(t, OP_NOT) && b.equal(b.a.arg(t, 0), e)) ||
             (b.is_basic(e, OP_NOT) && b.equal(b.a.arg(e, 0), t))))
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

br_status basic_rewriter::reduce(node_id n, node_id& result) {
    if (b.a.get_kind(n) != AST_APP || b.a.get_decl(n)->get_family_id() != b.m.get_basic_family_id())
        return BR_FAILED;
    auto args = b.args_view(n);
    switch (b.a.get_decl(n)->get_decl_kind()) {
    case OP_NOT: result = b.negate(args[0]); break;
    case OP_AND: case OP_OR: result = junction(b.a.get_decl(n)->get_decl_kind(), args); break;
    case OP_EQ: result = equality(args[0], args[1]); break;
    case OP_ITE: result = conditional(args[0], args[1], args[2]); break;
    case OP_IMPLIES: result = junction(OP_OR, {b.negate(args[0]), args[1]}); break;
    case OP_XOR:
        if (args.empty()) result = b.boolean(false);
        else if (args.size() == 1) result = args[0];
        else {
            result = args[0];
            for (unsigned i = 1; i < args.size(); ++i) result = b.negate(equality(result, args[i]));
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
                if (b.equal(args[i], args[j]) || equal_values) { result = b.boolean(false); return BR_REWRITE_FULL; }
                if (b.distinct(args[i], args[j])) continue;
                all_distinct = false;
                if (bool_rewriter_params(*m_params).blast_distinct() || args.size() == 2)
                    differences.push_back(b.negate(equality(args[j], args[i])));
            }
        }
        if (all_distinct) result = b.boolean(true);
        else if (!differences.empty()) result = junction(OP_AND, differences);
        else return BR_FAILED;
        break;
    }
    default: return BR_FAILED;
    }
    return BR_REWRITE_FULL;
}

}
