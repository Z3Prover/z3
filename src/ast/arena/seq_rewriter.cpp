/*++
Copyright (c) 2026 Microsoft Corporation
--*/
#include "ast/arena/seq_rewriter.h"
#include "params/seq_rewriter_params.hpp"
#include <algorithm>

namespace arena {

bool seq_rewriter::value(node_id n, zstring& s) const {
    if (is(n, OP_SEQ_CONCAT)) {
        vector<node_id> todo{n};
        zstring result, chunk;
        while (!todo.empty()) {
            if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
            auto current = todo.back(); todo.pop_back();
            if (is(current, OP_SEQ_CONCAT)) {
                auto args = b.args_view(current);
                for (unsigned i = args.size(); i-- > 0;) todo.push_back(args[i]);
            }
            else if (value(current, chunk)) result += chunk;
            else return false;
        }
        s = result;
        return true;
    }
    if (is(n, OP_STRING_CONST)) {
        s = b.a.get_decl(n)->get_parameter(0).get_zstring();
        return true;
    }
    if (is(n, OP_SEQ_EMPTY) && seq.is_string(b.a.get_sort(n))) {
        s.reset();
        return true;
    }
    if (is(n, OP_SEQ_UNIT) && b.is(b.a.arg(n, 0), seq.get_char_family_id(), OP_CHAR_CONST)) {
        s = zstring(static_cast<unsigned>(b.a.get_decl(b.a.arg(n, 0))->get_parameter(0).get_int()));
        return true;
    }
    return false;
}

bool seq_rewriter::empty(node_id n) const {
    return is(n, OP_SEQ_EMPTY) ||
        (is(n, OP_STRING_CONST) && b.a.get_decl(n)->get_parameter(0).get_zstring().empty());
}

node_id seq_rewriter::string(zstring const& s) {
    if (!s.empty() && !seq_params().coalesce_chars()) {
        vector<node_id> units;
        for (auto c : s) {
            if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
            parameter p(c);
            auto ch = b.mk(seq.get_char_family_id(), OP_CHAR_CONST, {}, 1, &p);
            units.push_back(mk(OP_SEQ_UNIT, {ch}));
        }
        return units.size() == 1 ? units[0] : mk(OP_SEQ_CONCAT, units);
    }
    parameter p(s);
    return b.mk(get_family_id(), OP_STRING_CONST, {}, 1, &p);
}

node_id seq_rewriter::empty_seq(sort* s) {
    return seq.is_string(s) ? string(zstring()) : mk(OP_SEQ_EMPTY, {}, s);
}

br_status seq_rewriter::concat(node_id n, node_id& result) {
    vector<node_id> todo, flat;
    auto args = b.args_view(n);
    for (unsigned i = args.size(); i-- > 0;) todo.push_back(args[i]);
    bool changed = false;
    bool coalesce = seq_params().coalesce_chars();
    zstring pending;
    auto flush = [&]() {
        if (!pending.empty()) { flat.push_back(string(pending)); pending.reset(); }
    };
    while (!todo.empty()) {
        if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
        auto x = todo.back(); todo.pop_back();
        if (is(x, OP_SEQ_CONCAT)) {
            auto nested = b.args_view(x);
            for (unsigned i = nested.size(); i-- > 0;) todo.push_back(nested[i]);
            changed = true;
        }
        else if (empty(x)) changed = true;
        else {
            zstring s;
            if (coalesce && value(x, s)) {
                if (!pending.empty()) changed = true;
                pending += s;
            }
            else { flush(); flat.push_back(x); }
        }
    }
    flush();
    if (flat.empty()) result = empty_seq(b.a.get_sort(n));
    else if (flat.size() == 1) result = flat[0];
    else if (changed) result = mk(OP_SEQ_CONCAT, flat);
    else return BR_FAILED;
    return BR_DONE;
}

// Membership evaluation is deliberately bounded: large or unsupported regexes stay symbolic.
lbool seq_rewriter::matches(node_id re, zstring const& s, unsigned depth, unsigned& budget) const {
    if (!budget || depth > 128) return l_undef;
    --budget;
    if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
    if (b.a.get_kind(re) != AST_APP || b.a.get_decl(re)->get_family_id() != get_family_id()) return l_undef;
    auto args = b.args_view(re);
    auto eval = [&](node_id r, zstring const& text) { return matches(r, text, depth + 1, budget); };
    zstring x, y;
    switch (b.a.get_decl(re)->get_decl_kind()) {
    case OP_RE_EMPTY_SET: return l_false;
    case OP_RE_FULL_SEQ_SET: return l_true;
    case OP_RE_FULL_CHAR_SET: return s.length() == 1 ? l_true : l_false;
    case OP_SEQ_TO_RE: return value(args[0], x) ? (x == s ? l_true : l_false) : l_undef;
    case OP_RE_RANGE:
        if (!value(args[0], x) || !value(args[1], y)) return l_undef;
        return x.length() == 1 && y.length() == 1 && s.length() == 1 && x[0] <= s[0] && s[0] <= y[0] ? l_true : l_false;
    case OP_RE_COMPLEMENT: return ~eval(args[0], s);
    case OP_RE_DIFF: {
        auto l = eval(args[0], s), r = eval(args[1], s);
        return l == l_false || r == l_true ? l_false : l == l_true && r == l_false ? l_true : l_undef;
    }
    case OP_RE_UNION:
    case OP_RE_INTERSECT: {
        bool is_union = is(re, OP_RE_UNION), unknown = false;
        for (auto arg : args) {
            auto v = eval(arg, s);
            if (v == (is_union ? l_true : l_false)) return v;
            unknown |= v == l_undef;
        }
        return unknown ? l_undef : is_union ? l_false : l_true;
    }
    case OP_RE_OPTION:
        return s.empty() ? l_true : eval(args[0], s);
    case OP_RE_CONCAT: {
        if (args.size() != 2) return l_undef;
        bool unknown = false;
        for (unsigned i = 0; i <= s.length(); ++i) {
            auto l = eval(args[0], s.extract(0, i));
            if (l == l_false) continue;
            auto r = eval(args[1], s.extract(i, s.length() - i));
            if (l == l_true && r == l_true) return l_true;
            unknown |= r != l_false;
            if (!budget) return l_undef;
        }
        return unknown ? l_undef : l_false;
    }
    case OP_RE_STAR:
    case OP_RE_PLUS: {
        if (s.empty()) return is(re, OP_RE_STAR) ? l_true : eval(args[0], s);
        if (s.length() > budget) return l_undef;
        svector<lbool> reachable;
        reachable.resize(s.length() + 1, l_false);
        reachable[0] = l_true;
        for (unsigned i = 0; i < s.length(); ++i) {
            if (reachable[i] == l_false) continue;
            for (unsigned j = i + 1; j <= s.length(); ++j) {
                auto v = eval(args[0], s.extract(i, j - i));
                if (v == l_false) continue;
                if (v == l_true && reachable[i] == l_true) reachable[j] = l_true;
                else if (reachable[j] == l_false) reachable[j] = l_undef;
                if (!budget) return l_undef;
            }
        }
        return reachable.back();
    }
    default: return l_undef;
    }
}

br_status seq_rewriter::regex(node_id n, node_id& result) {
    auto args = b.args_view(n);
    auto k = b.a.get_decl(n)->get_decl_kind();
    auto constant = [&](decl_kind op) { return mk(op, {}, b.a.get_sort(n)); };
    bool revisit = false;
    switch (k) {
    case OP_RE_COMPLEMENT:
        if (is(args[0], OP_RE_COMPLEMENT)) result = b.a.arg(args[0], 0);
        else if (is(args[0], OP_RE_EMPTY_SET)) result = constant(OP_RE_FULL_SEQ_SET);
        else if (is(args[0], OP_RE_FULL_SEQ_SET)) result = constant(OP_RE_EMPTY_SET);
        else return BR_FAILED;
        break;
    case OP_RE_STAR:
    case OP_RE_PLUS:
    case OP_RE_OPTION:
        if (k == OP_RE_STAR && is(args[0], OP_RE_UNION)) {
            vector<node_id> todo, alternatives;
            for (auto arg : b.args_view(args[0])) todo.push_back(arg);
            bool changed = false;
            unsigned budget = 4096;
            while (!todo.empty()) {
                if (!budget--) return BR_FAILED;
                if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
                auto arg = todo.back(); todo.pop_back();
                // Under Kleene closure, repetitions within a union add no words.
                if (is(arg, OP_RE_STAR) || is(arg, OP_RE_PLUS)) {
                    todo.push_back(b.a.arg(arg, 0));
                    changed = true;
                }
                else if (is(arg, OP_RE_UNION)) {
                    for (auto child : b.args_view(arg)) todo.push_back(child);
                }
                else alternatives.push_back(arg);
            }
            if (changed) {
                std::reverse(alternatives.begin(), alternatives.end());
                auto body = alternatives.empty() ? constant(OP_RE_EMPTY_SET) : alternatives[0];
                for (unsigned i = 1; i < alternatives.size(); ++i)
                    body = mk(OP_RE_UNION, {body, alternatives[i]});
                result = mk(OP_RE_STAR, {body});
                return BR_REWRITE_FULL;
            }
        }
        if (is(args[0], OP_RE_EMPTY_SET)) {
            if (k == OP_RE_PLUS) result = args[0];
            else result = mk(OP_SEQ_TO_RE, {empty_seq(to_sort(b.a.get_sort(n)->get_parameter(0).get_ast()))});
        }
        else if (is(args[0], OP_RE_STAR) || is(args[0], OP_RE_FULL_SEQ_SET)) result = args[0];
        else if (is(args[0], OP_SEQ_TO_RE) && empty(b.a.arg(args[0], 0))) result = args[0];
        else return BR_FAILED;
        break;
    case OP_RE_DIFF:
        if (b.equal(args[0], args[1]) || is(args[0], OP_RE_EMPTY_SET) || is(args[1], OP_RE_FULL_SEQ_SET))
            result = constant(OP_RE_EMPTY_SET);
        else if (is(args[1], OP_RE_EMPTY_SET)) result = args[0];
        else return BR_FAILED;
        break;
    case OP_RE_RANGE: {
        zstring l, r;
        if (!value(args[0], l) || !value(args[1], r)) return BR_FAILED;
        if (l.length() != 1 || r.length() != 1 || l[0] > r[0]) result = constant(OP_RE_EMPTY_SET);
        else if (l == r) result = mk(OP_SEQ_TO_RE, {args[0]});
        else return BR_FAILED;
        break;
    }
    case OP_RE_CONCAT:
    case OP_RE_UNION:
    case OP_RE_INTERSECT: {
        vector<node_id> kept;
        bool changed = false;
        for (auto arg : args) {
            if ((k != OP_RE_UNION && is(arg, OP_RE_EMPTY_SET)) ||
                (k == OP_RE_UNION && is(arg, OP_RE_FULL_SEQ_SET))) {
                result = arg;
                return BR_DONE;
            }
            if ((k == OP_RE_UNION && is(arg, OP_RE_EMPTY_SET)) ||
                (k == OP_RE_INTERSECT && is(arg, OP_RE_FULL_SEQ_SET)) ||
                (k == OP_RE_CONCAT && is(arg, OP_SEQ_TO_RE) && empty(b.a.arg(arg, 0)))) {
                changed = true;
                continue;
            }
            bool duplicate = false;
            if (k != OP_RE_CONCAT)
                for (auto previous : kept) if (b.equal(arg, previous)) { duplicate = true; break; }
            if (duplicate) changed = true;
            else if (k == OP_RE_CONCAT && !kept.empty() && is(kept.back(), OP_SEQ_TO_RE) && is(arg, OP_SEQ_TO_RE)) {
                auto text = mk(OP_SEQ_CONCAT, {b.a.arg(kept.back(), 0), b.a.arg(arg, 0)});
                kept.back() = mk(OP_SEQ_TO_RE, {text});
                changed = revisit = true;
            }
            else kept.push_back(arg);
        }
        if (!changed && kept.size() != 1) return BR_FAILED;
        if (kept.empty()) {
            if (k == OP_RE_CONCAT)
                result = mk(OP_SEQ_TO_RE, {empty_seq(to_sort(b.a.get_sort(n)->get_parameter(0).get_ast()))});
            else result = constant(k == OP_RE_UNION ? OP_RE_EMPTY_SET : OP_RE_FULL_SEQ_SET);
        }
        else result = kept.size() == 1 ? kept[0] : mk(k, kept);
        break;
    }
    default: return BR_FAILED;
    }
    return revisit ? BR_REWRITE_FULL : BR_DONE;
}

std::pair<br_status, symbol> seq_rewriter::reduce(node_id n, node_id& result) {
    if (b.a.get_kind(n) != AST_APP || b.a.get_decl(n)->get_family_id() != get_family_id()) return {BR_FAILED, symbol::null};
    auto args = b.args_view(n);
    auto k = b.a.get_decl(n)->get_decl_kind();
    zstring s, t, u;
    rational i, len;
    switch (k) {
    case OP_STRING_CONST:
        if (!seq_params().coalesce_chars() && value(n, s) && !s.empty()) {
            result = string(s);
            return {BR_DONE, symbol::null};
        }
        return {BR_FAILED, symbol::null};
    case OP_SEQ_UNIT:
        if (!seq_params().coalesce_chars() || !value(n, s)) return {BR_FAILED, symbol::null};
        result = string(s);
        break;
    case OP_SEQ_CONCAT: return {concat(n, result), symbol::null};
    case OP_SEQ_LENGTH:
        if (value(args[0], s)) result = integer(rational(s.length()));
        else if (empty(args[0])) result = integer(rational(0));
        else if (is(args[0], OP_SEQ_UNIT)) result = integer(rational(1));
        else if (is(args[0], OP_SEQ_CONCAT)) {
            vector<node_id> lengths;
            for (auto arg : b.args_view(args[0])) lengths.push_back(mk(OP_SEQ_LENGTH, {arg}));
            result = b.mk_arith(OP_ADD, lengths);
            return {BR_REWRITE_FULL, symbol::null};
        }
        else return {BR_FAILED, symbol::null};
        break;
    case OP_SEQ_EXTRACT:
    case OP_SEQ_AT: {
        bool vi = b.numeral(args[1], i);
        bool vl = k == OP_SEQ_AT || b.numeral(args[2], len);
        if (k == OP_SEQ_AT) len = rational(1);
        if (empty(args[0]) || (vi && i.is_neg()) || (vl && !len.is_pos())) result = empty_seq(b.a.get_sort(n));
        else if (value(args[0], s) && vi && vl) {
            if (i >= rational(s.length())) result = empty_seq(b.a.get_sort(n));
            else {
                unsigned start = i.get_unsigned();
                unsigned count = len >= rational(s.length() - start) ? s.length() - start : len.get_unsigned();
                result = string(s.extract(start, count));
            }
        }
        else if (vi && i.is_zero() && k == OP_SEQ_EXTRACT &&
                 is(args[2], OP_SEQ_LENGTH) && b.equal(args[0], b.a.arg(args[2], 0))) result = args[0];
        else if (vi && i.is_zero() && is(args[0], OP_SEQ_UNIT) && vl && len.is_pos()) result = args[0];
        else return {BR_FAILED, symbol::null};
        break;
    }
    case OP_SEQ_NTH:
    case OP_SEQ_NTH_I:
        if (!b.numeral(args[1], i) || !i.is_unsigned()) return {BR_FAILED, symbol::null};
        if (is(args[0], OP_SEQ_UNIT) && i.is_zero()) result = b.a.arg(args[0], 0);
        else if (value(args[0], s) && i < rational(s.length())) {
            parameter p(s[i.get_unsigned()]);
            result = b.mk(seq.get_char_family_id(), OP_CHAR_CONST, {}, 1, &p);
        }
        else return {BR_FAILED, symbol::null};
        break;
    case OP_SEQ_CONTAINS:
        if (value(args[1], t) && is(args[0], OP_SEQ_CONCAT)) {
            vector<node_id> todo{args[0]};
            zstring run;
            while (!todo.empty()) {
                if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
                auto arg = todo.back(); todo.pop_back();
                if (is(arg, OP_SEQ_CONCAT)) {
                    auto children = b.args_view(arg);
                    for (unsigned j = children.size(); j-- > 0;) todo.push_back(children[j]);
                }
                else if (value(arg, s)) {
                    run += s;
                    if (run.contains(t)) { result = b.boolean(true); return {BR_DONE, symbol::null}; }
                }
                else run.reset();
            }
        }
        [[fallthrough]];
    case OP_SEQ_PREFIX:
    case OP_SEQ_SUFFIX:
        if (b.equal(args[0], args[1]) || empty(args[k == OP_SEQ_CONTAINS ? 1 : 0])) result = b.boolean(true);
        else if (value(args[0], s) && value(args[1], t))
            result = b.boolean(k == OP_SEQ_CONTAINS ? s.contains(t) : k == OP_SEQ_PREFIX ? s.prefixof(t) : s.suffixof(t));
        else return {BR_FAILED, symbol::null};
        break;
    case OP_SEQ_INDEX:
        if (!b.numeral(args[2], i)) return {BR_FAILED, symbol::null};
        if (i.is_neg()) result = integer(rational(-1));
        else if (value(args[0], s) && value(args[1], t)) {
            result = integer(i > rational(s.length()) ? rational(-1) : rational(s.indexofu(t, i.get_unsigned())));
        }
        else if (i.is_zero() && (empty(args[1]) || b.equal(args[0], args[1]))) result = integer(rational(0));
        else return {BR_FAILED, symbol::null};
        break;
    case OP_SEQ_LAST_INDEX:
        if (!value(args[0], s) || !value(args[1], t)) return {BR_FAILED, symbol::null};
        result = integer(rational(s.last_indexof(t)));
        break;
    case OP_SEQ_REPLACE:
    case OP_SEQ_REPLACE_ALL:
        if (b.equal(args[1], args[2]) || (k == OP_SEQ_REPLACE_ALL && empty(args[1]))) result = args[0];
        else if (k == OP_SEQ_REPLACE && b.equal(args[0], args[1])) result = args[2];
        else if (k == OP_SEQ_REPLACE && empty(args[1])) {
            result = mk(OP_SEQ_CONCAT, {args[2], args[0]});
            return {BR_REWRITE_FULL, symbol::null};
        }
        else if (value(args[0], s) && value(args[1], t) && value(args[2], u)) {
            if (k == OP_SEQ_REPLACE) result = string(s.replace(t, u));
            else {
                zstring out;
                unsigned offset = 0;
                for (int pos; (pos = s.indexofu(t, offset)) >= 0;) {
                    if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
                    out += s.extract(offset, pos - offset);
                    out += u;
                    offset = pos + t.length();
                }
                out += s.extract(offset, s.length() - offset);
                result = string(out);
            }
        }
        else return {BR_FAILED, symbol::null};
        break;
    case OP_STRING_ITOS:
        if (!b.numeral(args[0], i)) return {BR_FAILED, symbol::null};
        result = string(i.is_neg() ? zstring() : zstring(i));
        break;
    case OP_STRING_STOI:
        if (is(args[0], OP_STRING_ITOS)) {
            auto number = b.a.arg(args[0], 0);
            auto zero = integer(rational(0));
            auto nonnegative = b.mk_arith(OP_GE, {number, zero});
            result = b.mk_basic(OP_ITE, {nonnegative, number, integer(rational(-1))});
            return {BR_REWRITE_FULL, symbol::null};
        }
        if (!value(args[0], s)) return {BR_FAILED, symbol::null};
        i = rational(0);
        if (s.empty()) i = rational(-1);
        for (auto c : s) {
            if (c < '0' || c > '9') { i = rational(-1); break; }
            if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
            i = i * rational(10) + rational(c - '0');
        }
        result = integer(i);
        break;
    case OP_STRING_UBVTOS:
    case OP_STRING_SBVTOS:
        if (!b.bv_numeral(args[0], i)) return {BR_FAILED, symbol::null};
        if (k == OP_STRING_SBVTOS) {
            unsigned width = b.bv.get_bv_size(b.a.get_sort(args[0]));
            if (i >= rational::power_of_two(width - 1)) i -= rational::power_of_two(width);
        }
        result = string(zstring(i));
        break;
    case OP_STRING_TO_CODE:
        if (!value(args[0], s)) return {BR_FAILED, symbol::null};
        result = integer(s.length() == 1 ? rational(s[0]) : rational(-1));
        break;
    case OP_STRING_FROM_CODE:
        if (!b.numeral(args[0], i)) return {BR_FAILED, symbol::null};
        result = string(i.is_unsigned() && i <= rational(seq.max_char()) ? zstring(i.get_unsigned()) : zstring());
        break;
    case OP_STRING_IS_DIGIT:
        if (!value(args[0], s)) return {BR_FAILED, symbol::null};
        result = b.boolean(s.length() == 1 && '0' <= s[0] && s[0] <= '9');
        break;
    case OP_STRING_LT:
    case OP_STRING_LE:
        if (b.equal(args[0], args[1])) result = b.boolean(k == OP_STRING_LE);
        else if (value(args[0], s) && value(args[1], t)) result = b.boolean(s < t || (k == OP_STRING_LE && s == t));
        else return {BR_FAILED, symbol::null};
        break;
    case OP_SEQ_IN_RE:
        if (is(args[1], OP_RE_EMPTY_SET)) result = b.boolean(false);
        else if (is(args[1], OP_RE_FULL_SEQ_SET)) result = b.boolean(true);
        else if (is(args[1], OP_SEQ_TO_RE)) {
            result = b.mk_basic(OP_EQ, {args[0], b.a.arg(args[1], 0)});
            return {BR_REWRITE_FULL, symbol::null};
        }
        else if (value(args[0], s)) {
            unsigned budget = 4096;
            auto answer = matches(args[1], s, 0, budget);
            if (answer == l_undef) return {BR_FAILED, symbol::null};
            result = b.boolean(answer == l_true);
        }
        else return {BR_FAILED, symbol::null};
        break;
    default: return {regex(n, result), symbol::null};
    }
    return {BR_DONE, symbol::null};
}

std::pair<br_status, symbol> seq_rewriter::reduce_eq(node_id lhs, node_id rhs, node_id& result) {
    zstring s, t;
    if (value(lhs, s) && value(rhs, t)) result = b.boolean(s == t);
    else if (is(lhs, OP_SEQ_UNIT) && is(rhs, OP_SEQ_UNIT)) {
        result = b.mk_basic(OP_EQ, {b.a.arg(lhs, 0), b.a.arg(rhs, 0)});
        return {BR_REWRITE_FULL, symbol::null};
    }
    else if ((empty(lhs) && is(rhs, OP_SEQ_UNIT)) || (empty(rhs) && is(lhs, OP_SEQ_UNIT))) result = b.boolean(false);
    else return {BR_FAILED, symbol::null};
    return {BR_DONE, symbol::null};
}

}
