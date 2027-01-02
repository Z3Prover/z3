/*++
Copyright (c) 2026 Microsoft Corporation

--*/
#include "params/bool_rewriter_params.hpp"
#include "ast/arena/arena_basic_rewriter.h"
#include "ast/arena/arena_node_set.h"
#include <algorithm>

namespace arena {

node_id basic_rewriter::junction(decl_kind kind, argument_view args, node_id original, bool* final) {
    bool conjunction = kind == OP_AND;
    bool flattened = false;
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
        if (opt().flat && b.is_basic(n, kind) && b.can_flatten(n)) {
            for (unsigned i = b.a.num_args(n); i > 0; --i)
                todo.push_back(b.a.arg(n, i - 1));
            flattened = true;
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
    // A shared junction of the same kind is not flattened, but its operands still hold (and)
    // or fail (or) with it: one complementary to a literal decides the junction, as legacy
    // flattening would (nec-smt: (and (not p) (and p q)) with (and p q) shared).
    for (auto n : result) {
        if (!b.is_basic(n, kind)) continue;
        for (auto child : b.args_view(n)) {
            if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
            bool negated = b.is_basic(child, OP_NOT);
            if ((negated ? positive : negative).contains(negated ? b.a.arg(child, 0) : child))
                return b.boolean(!conjunction);
        }
    }
    // Absorb an opposite junction containing an existing literal. With arena_aig_rules this
    // also applies the two-level AIG rules of aig.cpp (mk_node) in n-ary form. A literal x of
    // the junction (assumed true under and, false under or) decides an operand's child:
    //   x and (or ~x y z) -> x and (or y z)        x and not(and x y z) -> x and not(and y z)
    //   x and not(and ~x y) -> x                   (or a b) and (or a ~b) -> a
    // and dually for or. Dropping an operand or deciding the junction never adds a node.
    // Replacing an operand (by a smaller rebuilt one, its last literal or a resolvent) does
    // only when the operand has no other user, so that requires private_use.
    bool aig = opt().aig_rules;
    decl_kind opposite = conjunction ? OP_OR : OP_AND;
    auto holds = [&](node_id x) {
        return b.is_basic(x, OP_NOT) ? negative.contains(b.a.arg(x, 0)) : positive.contains(x);
    };
    auto refuted = [&](node_id x) {
        return b.is_basic(x, OP_NOT) ? positive.contains(b.a.arg(x, 0)) : negative.contains(x);
    };
    bool strengthened = false;
    sbuffer<node_id, 16> filtered;
    for (auto n : result) {
        bool absorbed = false;
        bool clause = b.is_basic(n, opposite);
        bool negated = aig && !clause && b.is_basic(n, OP_NOT) && b.is_basic(b.a.arg(n, 0), kind);
        if (clause || negated) {
            auto inner = clause ? n : b.a.arg(n, 0);
            sbuffer<node_id, 16> kept;
            for (auto child : b.args_view(inner)) {
                if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
                if (clause ? literals.contains(child) : refuted(child)) { absorbed = true; break; }
                if (aig && (clause ? refuted(child) : holds(child))) continue;
                kept.push_back(child);
            }
            if (!absorbed && kept.size() < b.a.num_args(inner)) {
                // An emptied operand is the unit of its operator, which decides the junction.
                if (kept.empty()) return b.boolean(!conjunction);
                if (private_use(inner) && (clause || private_use(n))) {
                    node_id replacement = kept.size() == 1 ? kept[0] : b.mk_basic(clause ? opposite : kind, kept);
                    filtered.push_back(clause ? replacement : b.negate(replacement));
                    strengthened = true;
                    continue;
                }
            }
        }
        if (!absorbed)
            filtered.push_back(n);
    }
    if (aig && filtered.size() > 1) {
        // Binary resolution: two binary operands that share one literal and disagree on the
        // other are replaced by the shared literal. Keys are (shared literal, pivot atom).
        struct candidate { uint64_t key; bool sign; unsigned position; node_id shared; bool clause; };
        sbuffer<candidate, 16> candidates;
        auto literal = [&](node_id x, bool flip, bool& sign) {
            bool neg = b.is_basic(x, OP_NOT);
            sign = neg != flip;
            return b.a.find(neg ? b.a.arg(x, 0) : x).index;
        };
        for (unsigned i = 0; i < filtered.size(); ++i) {
            auto n = filtered[i];
            bool clause = b.is_basic(n, opposite);
            if (!clause && !(b.is_basic(n, OP_NOT) && b.is_basic(b.a.arg(n, 0), kind))) continue;
            auto inner = clause ? n : b.a.arg(n, 0);
            if (b.a.num_args(inner) != 2) continue;
            for (unsigned p = 0; p < 2; ++p) {
                bool shared_sign, pivot_sign;
                auto shared = b.a.arg(inner, 1 - p);
                uint64_t key = (uint64_t(literal(shared, !clause, shared_sign)) << 33) |
                               (uint64_t(shared_sign) << 32) | literal(b.a.arg(inner, p), !clause, pivot_sign);
                candidates.push_back({key, pivot_sign, i, shared, clause});
            }
        }
        if (candidates.size() > 2) {
            std::sort(candidates.begin(), candidates.end(),
                      [](candidate const& x, candidate const& y) { return x.key < y.key || (x.key == y.key && x.sign < y.sign); });
            sbuffer<bool, 16> dropped;
            dropped.resize(filtered.size(), false);
            sbuffer<node_id, 4> resolvents;
            for (unsigned i = 0; i + 1 < candidates.size(); ++i) {
                auto const& x = candidates[i];
                auto const& y = candidates[i + 1];
                if (x.key != y.key || x.sign == y.sign || x.position == y.position) continue;
                if (dropped[x.position] || dropped[y.position]) continue;
                // On shared operands, e.g. bit-level views of words, resolution breaks sharing
                // with the word-level form (picorv32-pcregs pipeline: 44,587 -> 77,443 nodes).
                if (!private_use(filtered[x.position]) || !private_use(filtered[y.position])) continue;
                dropped[x.position] = dropped[y.position] = true;
                resolvents.push_back(x.clause ? x.shared : b.negate(x.shared));
            }
            if (!resolvents.empty()) {
                unsigned j = 0;
                for (unsigned i = 0; i < filtered.size(); ++i)
                    if (!dropped[i]) filtered[j++] = filtered[i];
                filtered.shrink(j);
                for (auto r : resolvents) filtered.push_back(r);
                strengthened = true;
            }
        }
    }
    // A strengthened operand can enable rules on its siblings: reduce again over the new
    // operands, a bounded number of rounds.
    if (strengthened && m_aig_depth < 4) {
        flet<unsigned> _depth(m_aig_depth, m_aig_depth + 1);
        node_id r = junction(kind, filtered, node_id{}, final);
        if (final) *final = false;
        return r;
    }
    if (filtered.empty())
        return b.boolean(conjunction);
    if (filtered.size() == 1)
        return filtered[0];
    // a2t28 (opt-in): an existing disjunction (original) that only needs reordering is kept.
    // Sorting built a new node per clause on clause-heavy QF_UF inputs (NEQ: 20K of 25K
    // disjunctions, 0.75x time when kept), but it also merges clauses that appear in
    // different orders (QG-classification outputs grow up to 9% without it).
    bool unchanged = original != node_id{} && !flattened && filtered.size() == args.size();
    bool keep = !conjunction && opt().sort_disjunctions && unchanged && opt().sort_changed_only;
    // Without flattening, the operands are a subsequence of the arguments: dropping operands
    // keeps their order, and AIG replacements reach here as the arguments of the recursive
    // call. When clauses merge in any order, such a disjunction keeps its order too: sorting
    // compared deep same-shaped operands of bit-blasted circuits (Sydr predicate_1626: 1e8
    // comparison descents after AIG absorption, 5.2 of 6.9 seconds).
    bool ordered = !conjunction && !flattened && opt().sort_changed_only && opt().merge_clauses;
    if (!conjunction && opt().sort_disjunctions && !keep && !ordered)
        b.sort_nodes(filtered);
    bool merge = !conjunction && opt().sort_disjunctions && opt().sort_changed_only && opt().merge_clauses;
    if (merge) {
        // A kept clause registers itself; a clause built sorted reuses a kept clause over the
        // same operands, so kept and rebuilt clauses still merge.
        auto rep = merge_clause(keep ? original : node_id{}, filtered);
        if (rep != node_id{} && rep != original) {
            if (final) *final = false;
            return rep;
        }
    }
    if (conjunction && opt().elim_and) {
        vector<node_id> negated;
        for (auto n : filtered)
            negated.push_back(b.negate(n));
        auto disjunction = b.mk_basic(OP_OR, negated);
        return b.negate(disjunction);
    }
    if (final) {
        // An operand of the same operator that was not flattened may be an engine chain link,
        // handed up unreduced for this junction to flatten: then the result is not final.
        *final = !flattened;
        for (auto n : filtered)
            if (b.is_basic(n, kind)) { *final = false; break; }
    }
    auto built = b.mk_like(original, b.m.get_basic_family_id(), kind, filtered);
    if (merge && !keep && b.is_basic(built, OP_OR)) merge_clause(built, filtered);
    return built;
}

node_id basic_rewriter::merge_clause(node_id original, sbuffer<node_id, 16> const& operands) {
    sbuffer<unsigned, 16> key;
    for (auto n : operands) key.push_back(n.index);
    std::sort(key.begin(), key.end());
    uint64_t h = 0x9e3779b97f4a7c15ull ^ key.size();
    for (auto id : key) h = (h ^ id) * 0x100000001b3ull + (h >> 29);
    auto& bucket = m_clauses[h];
    for (auto rep : bucket) {
        if (original != node_id{} && rep == original) return original;
        if (!b.a.contains(rep) || !b.is_basic(rep, OP_OR) || b.a.num_args(rep) != key.size()) continue;
        sbuffer<unsigned, 16> other;
        for (auto child : b.args_view(rep)) other.push_back(child.index);
        std::sort(other.begin(), other.end());
        bool same = true;
        for (unsigned i = 0; same && i < key.size(); ++i) same = other[i] == key[i];
        if (same) return rep;
    }
    // Bound the index on very large goals; dropping it only loses merges.
    if (++m_clause_entries > (1u << 20)) {
        m_clauses.clear();
        m_clause_entries = 1;
    }
    if (original == node_id{}) return original;
    m_clauses[h].push_back(original);
    return original;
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
    if (opt().ite_extra_rules && (b.is_basic(x, OP_ITE) || b.is_basic(y, OP_ITE))) {
        // An ite tree whose leaves are all values distinct from a value is never equal to it.
        // The result is a constant, so sharing does not matter (nec-smt program counters:
        // (= (ite c1 (ite c2 27 ..) 26) 762) with shared arms, which legacy try_ite_value folds).
        for (unsigned swap = 0; swap < 2; ++swap)
            if (b.is_basic(swap ? y : x, OP_ITE) && value_leaf(swap ? x : y) &&
                ite_leaves_differ(swap ? y : x, swap ? x : y))
                return b.boolean(false);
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

// not (= x y) over uninterpreted applications of an uninterpreted or datatype sort is a
// normal form: basic equality() already ran, datatype reduce_eq needs constructors on both
// sides, and not/= have no further rule here. Returning it as final saves the revisit of
// both nodes (a2t8; vlsat3 asserts tens of thousands of such binary distinct atoms).
bool basic_rewriter::final_difference(node_id n) const {
    if (!b.is_basic(n, OP_NOT)) return false;
    auto eq = b.a.arg(n, 0);
    if (!b.is_basic(eq, OP_EQ)) return false;
    auto* s = b.a.get_sort(b.a.arg(eq, 0));
    family_id f = s->get_family_id();
    if (m_datatype_family == null_family_id) m_datatype_family = b.m.mk_family_id("datatype");
    // Int/Real (a2t15): arith keeps (= x y) over two uninterpreted atoms in this order (split
    // form: the +1 term left, the -1 term right); the Bouvier vlsat files assert tens of
    // thousands of such binary distinct atoms over Int.
    bool arith = f == b.arith.get_family_id() && b.arith.is_int_real(s);
    if (arith && !opt().arith_difference_done) return false;
    if (f != null_family_id && f != m_datatype_family && !arith) return false;
    for (unsigned i = 0; i < 2; ++i) {
        auto x = b.a.arg(eq, i);
        if (b.a.get_kind(x) != AST_APP || b.a.get_decl(x)->get_family_id() != null_family_id) return false;
    }
    return true;
}

bool basic_rewriter::root_difference_final(expr* e) const {
    if (!opt().distinct_done || !b.m.is_distinct(e) || to_app(e)->get_num_args() != 2) return false;
    expr* x = to_app(e)->get_arg(0);
    expr* y = to_app(e)->get_arg(1);
    if (x == y || b.m.is_bool(x)) return false;
    for (expr* a : {x, y})
        if (!is_app(a) || to_app(a)->get_family_id() != null_family_id) return false;
    sort* s = x->get_sort();
    family_id f = s->get_family_id();
    if (m_datatype_family == null_family_id) m_datatype_family = b.m.mk_family_id("datatype");
    if (f == null_family_id || f == m_datatype_family) return true;
    return f == b.arith.get_family_id() && b.arith.is_int_real(s) && opt().arith_difference_done;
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

// Whether every leaf of the ite DAG x is a value provably distinct from the value v. Shared
// arms are visited once, so the walk is linear in the ite DAG; it gives up after a bounded
// number of ite nodes (legacy simplify_eq_ite is unbounded; nec-smt program counters reach
// several hundred).
bool basic_rewriter::ite_leaves_differ(node_id x, node_id v) const {
    node_set visited;
    sbuffer<node_id, 16> todo;
    todo.push_back(x);
    unsigned budget = 4096;
    while (!todo.empty()) {
        auto n = todo.back();
        todo.pop_back();
        if (visited.contains(n)) continue;
        visited.insert(n);
        if (b.is_basic(n, OP_ITE)) {
            if (budget-- == 0) return false;
            todo.push_back(b.a.arg(n, 1));
            todo.push_back(b.a.arg(n, 2));
            continue;
        }
        if (!value_leaf(n) || !b.distinct(n, v)) return false;
    }
    return true;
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

// Known to be used exactly once in the query: a fresh node (zero query uses) may still gain
// users that are built later, so the physical-use fallback of single_use is not enough to
// drop or rebuild it without risking a second copy (zipcpu-zipmmu: +93 nodes).
bool basic_rewriter::private_use(node_id n) const {
    return single_use(n) && b.a.query_uses(b.a.find(n)) == 1;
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
    if (opt().ite_extra_rules && p.elim_ite()) {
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

// and/or over their new arguments, before the engine builds them: rewriter_tpl reduces
// (f, args) the same way, and building first left an intermediate junction behind every
// rewritten one (a2t20: a third of all allocations on IDL/RDL scheduling files).
br_status basic_rewriter::reduce_args(func_decl* d, argument_view args, node_id& result) {
    if (d->get_family_id() != b.m.get_basic_family_id()) return BR_FAILED;
    auto kind = d->get_decl_kind();
    if (kind != OP_AND && kind != OP_OR) return BR_FAILED;
    bool final = false;
    result = junction(kind, args, node_id{}, &final);
    return final && opt().junction_done ? BR_DONE : BR_REWRITE_FULL;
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
    case OP_AND: case OP_OR: {
        // a2t18: sorting or deduplicating operands builds a new junction that the engine
        // reduced again only to fail (tempo/scen: half of all basic calls). Without
        // flattening its operands are the reduced children, so it is final.
        bool final = false;
        result = junction(b.a.get_decl(n)->get_decl_kind(), args, n, &final);
        if (final && opt().junction_done && b.a.find(result) != b.a.find(n)) return {BR_DONE, symbol::null};
        break;
    }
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
        sbuffer<node_id, 4> differences;
        bool all_distinct = true;
        for (unsigned i = 0; i < args.size(); ++i) {
            for (unsigned j = 0; j < i; ++j) {
                rational x, y;
                bool equal_values = (b.numeral(args[i], x) && b.numeral(args[j], y) && x == y) ||
                                    (b.bv_numeral(args[i], x) && b.bv_numeral(args[j], y) && x == y);
                if (b.equal(args[i], args[j]) || equal_values) { result = b.boolean(false); return {BR_REWRITE_FULL, symbol::null}; }
                if (b.distinct(args[i], args[j])) continue;
                all_distinct = false;
                if (opt().blast_distinct || args.size() == 2)
                    differences.push_back(b.negate(equality(args[j], args[i])));
            }
        }
        if (all_distinct) result = b.boolean(true);
        // junction() over one literal that is not a conjunction returns it unchanged (true and
        // false included); skip its identity indexes, built for every binary distinct (a2t16).
        else if (differences.size() == 1 && opt().arena_distinct_single && !b.is_basic(differences[0], OP_AND))
            result = differences[0];
        else if (!differences.empty()) result = junction(OP_AND, differences);
        else return {BR_FAILED, symbol::null};
        if (args.size() == 2 && opt().distinct_done && final_difference(result)) return {BR_DONE, symbol::null};
        break;
    }
    default: return {BR_FAILED, symbol::null};
    }
    if (b.a.find(result) == b.a.find(n))
        return {BR_FAILED, symbol::null};
    return {BR_REWRITE_FULL, symbol::null};
}

}
