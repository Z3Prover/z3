/*++
Copyright (c) 2026 Microsoft Corporation

--*/
#include "ast/arena/lookahead_rewriter.h"
#include <algorithm>
#include <map>
#include <tuple>

namespace arena {

bool lookahead_rewriter::cost::operator<(cost const& other) const {
    return std::tie(gates, nodes, edges) < std::tie(other.gates, other.nodes, other.edges);
}

lookahead_rewriter::cost lookahead_rewriter::measure(node_id root, u_map<bool>* frontier,
        svector<unsigned>* shape, ast_ref_vector* declarations) {
    auto add = [](uint64_t x, uint64_t y) { return x > UINT64_MAX - y ? UINT64_MAX : x + y; };
    auto mul = [](uint64_t x, uint64_t y) { return y && x > UINT64_MAX / y ? UINT64_MAX : x * y; };
    struct signature {
        unsigned kind, payload;
        vector<unsigned> children;
        bool operator<(signature const& other) const {
            if (kind != other.kind) return kind < other.kind;
            if (payload != other.payload) return payload < other.payload;
            return std::lexicographical_compare(children.begin(), children.end(), other.children.begin(), other.children.end());
        }
    };
    std::map<signature, unsigned> canonical;
    u_map<unsigned> ids;
    struct visit { node_id node; bool exit; };
    vector<visit> todo;
    todo.push_back({root, false});
    cost result;
    uint64_t visits = 0, limit = uint64_t(params.get_uint("arena_lookahead_max_nodes", 256)) * 4;
    while (!todo.empty()) {
        if (!b.m.limit().inc()) throw rewriter_exception(Z3_CANCELED_MSG);
        if (++visits > limit) throw budget{};
        auto [n, exit] = todo.back(); todo.pop_back();
        if (ids.contains(n.index)) continue;
        auto kind = b.a.get_kind(n);
        if (kind == AST_QUANTIFIER) throw budget{};
        unsigned count = kind == AST_APP ? b.a.num_args(n) : 0;
        if (count > limit) throw budget{};
        if (!exit && count) {
            todo.push_back({n, true});
            for (unsigned i = count; i-- > 0;) todo.push_back({b.a.arg(n, i), false});
            continue;
        }
        signature key{static_cast<unsigned>(kind), kind == AST_APP ? b.a.get_decl(n)->get_id() :
                      b.a.get_sort(n)->get_id(), {}};
        auto& children = key.children;
        if (kind == AST_VAR) children.push_back(b.a.get_var_index(n));
        else if (kind != AST_APP) children.push_back(n.index);
        for (unsigned i = 0; i < count; ++i) children.push_back(ids.find(b.a.arg(n, i).index));
        auto [it, fresh] = canonical.emplace(key, static_cast<unsigned>(canonical.size()));
        ids.insert(n.index, it->second);
        if (frontier) frontier->insert(n.index, true);
        if (!fresh) continue;
        if (shape) {
            declarations->push_back(kind == AST_APP ? static_cast<ast*>(b.a.get_decl(n)) : b.a.get_sort(n));
            shape->push_back(key.kind);
            shape->push_back(key.payload);
            shape->push_back(static_cast<unsigned>(children.size()));
            for (unsigned child : children) shape->push_back(child);
        }
        ++result.nodes;
        result.edges = add(result.edges, count);
        if (kind != AST_APP) continue;
        uint64_t gates = 0;
        if (b.bv.is_bv_sort(b.a.get_sort(n))) {
            uint64_t width = b.bv.get_bv_size(b.a.get_sort(n));
            if (b.is_bv(n, OP_BMUL)) gates = mul(mul(width, width), count ? count - 1 : 0);
            else if (b.is_bv(n, OP_BADD) || b.is_bv(n, OP_BAND) || b.is_bv(n, OP_BOR) || b.is_bv(n, OP_BXOR))
                gates = mul(width, count ? count - 1 : 0);
            else if (b.is_bv(n, OP_BNEG) || b.is_bv(n, OP_BNOT)) gates = width;
        }
        else if (b.is_basic(n, OP_EQ) && count == 2 && b.bv.is_bv_sort(b.a.get_sort(b.a.arg(n, 0))))
            gates = b.bv.get_bv_size(b.a.get_sort(b.a.arg(n, 0)));
        result.gates = add(result.gates, gates);
    }
    return result;
}

lookahead_rewriter::value lookahead_rewriter::normalize(node_id root, node_id source,
        u_map<bool> const& frontier, reducer& reduce, proof_trace* trace) {
    struct frame {
        node_id node;
        unsigned base, depth, next = 0, prefix = proof_trace::none;
        bool revisit = false;
    };
    vector<frame> todo;
    vector<value> values;
    u_map<value> memo;
    unsigned steps = 0;
    auto push = [&](node_id n, unsigned depth) { todo.push_back({n, values.size(), depth}); };
    auto finish = [&](value v) {
        auto f = todo.back(); todo.pop_back();
        memo.insert(f.node.index, v);
        values.shrink(f.base); values.push_back(v);
    };
    push(root, 0);
    while (!todo.empty()) {
        if (!b.m.limit().inc()) throw rewriter_exception(Z3_CANCELED_MSG);
        if (++steps > params.get_uint("arena_lookahead_max_steps", 64)) throw budget{};
        auto& f = todo.back();
        value cached;
        if (memo.find(f.node.index, cached)) { finish(cached); continue; }
        if (f.revisit) {
            auto v = values[f.base];
            if (trace) v.reason = trace->transitivity(f.prefix, v.reason);
            finish(v); continue;
        }
        if (f.node != source && frontier.contains(f.node.index)) { finish({f.node}); continue; }
        if (f.depth > params.get_uint("arena_lookahead_max_depth", 16)) throw budget{};
        if (b.a.get_kind(f.node) != AST_APP) { finish({f.node}); continue; }
        auto* decl = b.a.get_decl(f.node);
        if (decl->get_family_id() != b.bv.get_family_id() && decl->get_family_id() != b.m.get_basic_family_id()) {
            finish({f.node}); continue;
        }
        if (f.next < b.a.num_args(f.node)) {
            auto child = b.a.arg(f.node, f.next++);
            unsigned depth = f.depth + 1;
            push(child, depth); continue;
        }
        sbuffer<node_id, 3> children;
        sbuffer<unsigned, 3> reasons;
        bool changed = false;
        for (unsigned i = f.base; i < values.size(); ++i) {
            changed |= values[i].node != b.a.arg(f.node, i - f.base);
            children.push_back(values[i].node); reasons.push_back(values[i].reason);
        }
        auto current = changed ? b.a.mk_app(decl, children.size(), children.data()) : f.node;
        unsigned prefix = trace && changed ? trace->add(proof_trace::kind::congruence,
            f.node, current, reasons.size(), reasons.data()) : proof_trace::none;
        node_id candidate;
        symbol rule;
        auto mark = b.a.mark();
        auto status = reduce.reduce_core(current, candidate, rule);
        if (status == BR_FAILED || b.equal(current, candidate)) {
            b.a.rollback(mark);
            finish({current, prefix}); continue;
        }
        if (trace) prefix = trace->transitivity(prefix, trace->rewrite(current, candidate, rule));
        if (status == BR_DONE) { finish({candidate, prefix}); continue; }
        f.prefix = prefix; f.revisit = true;
        values.shrink(f.base);
        unsigned depth = f.depth + 1;
        push(candidate, depth);
    }
    return values[0];
}

bool lookahead_rewriter::select(node_id source, rewriter_plugin& plugin, reducer& reduce,
        node_id& result, symbol& rule, proof_trace* trace, unsigned& reason) {
    rewriter_plugin::candidate_ids candidates;
    plugin.get_candidates(source, candidates);
    unsigned max_nodes = params.get_uint("arena_lookahead_max_nodes", 256);
    unsigned max_candidates = params.get_uint("arena_lookahead_max_candidates", 4);
    if (candidates.empty() || !max_nodes || !max_candidates ||
        !params.get_uint("arena_lookahead_max_steps", 64) || !params.get_uint("arena_lookahead_max_depth", 16)) return false;
    std::sort(candidates.begin(), candidates.end());
    candidates.shrink(static_cast<unsigned>(std::unique(candidates.begin(), candidates.end()) - candidates.begin()));
    if (candidates.size() > max_candidates) candidates.shrink(max_candidates);
    auto& a = b.a;
    size_t limit = a.num_nodes() > SIZE_MAX - max_nodes ? SIZE_MAX : a.num_nodes() + max_nodes;
    size_t previous = a.exchange_node_limit(limit);
    a.exchange_node_limit(std::min(previous, limit));
    struct quota {
        rewrite_arena& a;
        size_t previous;
        ~quota() { a.exchange_node_limit(previous); }
    } restore{a, previous};
    struct trial {
        rewrite_arena& a;
        rewrite_arena::checkpoint mark;
        proof_trace* trace;
        unsigned proof_mark;
        bool committed = false;
        trial(rewrite_arena& a, proof_trace* trace = nullptr): a(a), mark(a.mark()), trace(trace),
            proof_mark(trace ? trace->mark() : 0) {}
        ~trial() {
            if (committed) return;
            if (trace) trace->rollback(proof_mark);
            a.rollback(mark);
        }
    };
    u_map<bool> frontier;
    cost original, baseline, best;
    svector<unsigned> best_shape;
    ast_ref_vector declarations(b.m);
    unsigned winner = 0;
    symbol winner_rule;
    bool found = false;
    try {
        original = measure(source, &frontier);
        {
            trial scope(a);
            auto normalized = normalize(source, source, frontier, reduce, nullptr);
            baseline = best = measure(normalized.node);
        }
        if (original < best) best = original;
        for (unsigned id : candidates) {
            ++tried;
            try {
                trial scope(a);
                node_id candidate;
                symbol label;
                if (!plugin.apply_candidate(source, id, candidate, label)) continue;
                if (a.get_sort(candidate) != a.get_sort(source)) continue;
                auto normalized = normalize(candidate, source, frontier, reduce, nullptr);
                svector<unsigned> shape;
                auto score = measure(normalized.node, nullptr, &shape, &declarations);
                if (score < best) {
                    best = score; best_shape = std::move(shape); winner = id; winner_rule = label; found = true;
                }
            }
            catch (budget const&) { ++over_budget; }
            catch (rewrite_arena::node_limit const&) { ++over_budget; }
        }
        if (!found) return false;
        trial scope(a, trace);
        node_id candidate;
        symbol label;
        if (!plugin.apply_candidate(source, winner, candidate, label) || label != winner_rule ||
            a.get_sort(candidate) != a.get_sort(source)) {
            ++replay_mismatches; return false;
        }
        unsigned prefix = trace ? trace->rewrite(source, candidate, label) : proof_trace::none;
        auto normalized = normalize(candidate, source, frontier, reduce, trace);
        svector<unsigned> shape;
        auto score = measure(normalized.node, nullptr, &shape, &declarations);
        if (!(score == best) || !(score < baseline) || !(score < original) ||
            shape.size() != best_shape.size() || !std::equal(shape.begin(), shape.end(), best_shape.begin())) {
            ++replay_mismatches; return false;
        }
        result = normalized.node;
        rule = label;
        reason = trace ? trace->transitivity(prefix, normalized.reason) : proof_trace::none;
        scope.committed = true;
        ++accepted;
        return true;
    }
    catch (budget const&) { ++over_budget; }
    catch (rewrite_arena::node_limit const&) { ++over_budget; }
    return false;
}

void lookahead_rewriter::collect_statistics(::statistics& st) const {
    st.update("arena-lookahead.tried", tried);
    st.update("arena-lookahead.accepted", accepted);
    st.update("arena-lookahead.over-budget", over_budget);
    st.update("arena-lookahead.replay-mismatches", replay_mismatches);
}

void lookahead_rewriter::reset_statistics() { tried = accepted = over_budget = replay_mismatches = 0; }

}
