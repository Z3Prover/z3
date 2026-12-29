/*++
Copyright (c) 2026 Microsoft Corporation
--*/
#include "ast/arena/arena_query_lookahead.h"
#include <optional>
#include <algorithm>
#include <stdexcept>
#include <unordered_set>

namespace arena {
namespace {
struct trial {
    rewrite_arena& arena;
    rewrite_arena::checkpoint saved;
    bool committed = false;
    explicit trial(rewrite_arena& a): arena(a), saved(a.mark()) {}
    ~trial() { if (!committed) arena.rollback(saved); }
};
struct action {
    unsigned slot, id, uses, roots;
    unsigned_vector path;
    symbol rule;
};
}

query_lookahead::result query_lookahead::run(rewrite_builder& b, arena_params const& p,
        std::function<rewriter_plugin*(family_id)> const& plugin,
        std::function<void(std::function<void()> const&, rewrite_arena::checkpoint const*)> const& normalize,
        std::function<void()> const& step, unsigned_vector const& frozen) {
    result outcome;
    if (!p.query_lookahead()) return outcome;
    outcome.status = completion::complete;
    unsigned max_trials = p.query_lookahead_max_trials();
    unsigned max_depth = std::min(16u, p.query_lookahead_max_depth());
    unsigned max_nodes = p.lookahead_max_nodes();
    unsigned max_steps = p.lookahead_max_steps();
    unsigned max_candidates = p.lookahead_max_candidates();
    unsigned max_query = p.query_lookahead_max_query_nodes();
    if (!max_trials || !max_depth || !max_nodes || !max_steps || !max_candidates || !max_query) {
        outcome.status = completion::trial_limit;
        return outcome;
    }
    if (p.query_lookahead_local() && frozen.empty()) return run_local(b, p, plugin, normalize, step);
    auto& a = b.a;
    trial call(a);
    ast_ref_vector pins(b.m);
    bool limited = false;
    auto watches = [&](query_view const& view) {
        vector<action> choices;
        ++outcome.watch_rebuilds;
        for (auto const& site : view.sites) {
            if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
            if (!site.uses) continue;
            auto* p = plugin(a.get_decl(site.node)->get_family_id());
            if (!p) continue;
            rewriter_plugin::candidate_ids ids;
            p->get_candidates(site.node, ids);
            std::sort(ids.begin(), ids.end());
            ids.shrink(static_cast<unsigned>(std::unique(ids.begin(), ids.end()) - ids.begin()));
            if (ids.size() > max_candidates) { ids.shrink(max_candidates); limited = true; }
            for (unsigned id : ids) {
                if (choices.size() == max_trials - outcome.trials) {
                    limited = true;
                    return choices;
                }
                choices.push_back({site.slot, id, site.uses, site.roots, view.path(site), symbol::null});
            }
        }
        return choices;
    };
    // Trials renormalize only around their edit when the committed query is already a
    // fixpoint; otherwise every trial would also absorb the pending normalization. The first
    // apply runs on the committed query, before any edit, so it decides.
    std::optional<bool> incremental;
    auto decide = [&] {
        if (incremental) return;
        trial probe(a);
        bool rewrote = false;
        normalize([&] { rewrote = true; }, nullptr);
        incremental = !rewrote;
    };
    auto apply = [&](action& choice, bool replay, std::function<void()> const& charge) {
        auto source = a.root(choice.slot);
        for (unsigned index : choice.path) {
            if (source == node_id{} || index >= a.num_args(source)) return false;
            source = a.arg(source, index);
        }
        if (source == node_id{} || a.query_uses(source) != choice.uses) return false;
        unsigned roots = 0;
        for (unsigned slot = 0; slot < a.num_root_slots(); ++slot) roots += a.root(slot) == source;
        if (roots != choice.roots) return false;
        auto* p = plugin(a.get_decl(source)->get_family_id());
        if (!p) return false;
        decide();
        node_id target;
        symbol rule;
        if (!p->apply_candidate(source, choice.id, target, rule) ||
            a.get_sort(source) != a.get_sort(target) || b.equal(source, target)) return false;
        if (replay && rule != choice.rule) return false;
        choice.rule = rule;
        charge();
        auto since = a.mark();
        a.replace(source, target, rule);
        if (!*incremental) ++outcome.sweeps;
        normalize(charge, *incremental ? &since : nullptr);
        return true;
    };
    try {
        arith_weights weights(p);
        query_view initial(b, max_query, pins, frozen, weights);
        outcome.gates_before = initial.cost.gates;
        while (true) {
            query_view baseline(b, max_query, pins, frozen, weights);
            auto best_cost = baseline.cost;
            unsigned_vector best_shape;
            vector<action> path, winner;
            // Every wait/probe table belongs to this committed state or a trial.
            // A commit rebuilds all watches, including users with changed use guards.
            std::function<void(query_view const&, unsigned)> search = [&](query_view const& view, unsigned depth) {
                auto choices = watches(view);
                for (auto choice : choices) {
                    if (outcome.trials == max_trials) { limited = true; break; }
                    if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
                    ++outcome.trials;
                    trial probe(a);
                    size_t quota = a.num_nodes() > SIZE_MAX - max_nodes ? SIZE_MAX : a.num_nodes() + max_nodes;
                    size_t previous = a.exchange_node_limit(SIZE_MAX);
                    a.exchange_node_limit(std::min(previous, quota));
                    struct restore_quota {
                        rewrite_arena& a; size_t previous;
                        ~restore_quota() { a.exchange_node_limit(previous); }
                    } restore{a, previous};
                    unsigned steps = 0;
                    auto charge = [&] { if (++steps > max_steps) throw query_view::budget{}; };
                    try {
                        if (!apply(choice, false, charge)) continue;
                        query_view after(b, max_query, pins, frozen, weights);
                        struct restore_path {
                            vector<action>& path; unsigned size;
                            ~restore_path() { path.shrink(size); }
                        } path_scope{path, path.size()};
                        path.push_back(choice);
                        if (after.cost < best_cost) {
                            best_cost = after.cost; best_shape = after.shape; winner = path;
                        }
                        if (depth < max_depth) search(after, depth + 1);
                    }
                    catch (query_view::budget const&) { ++outcome.over_budget; limited = true; }
                    catch (rewrite_arena::node_limit const&) { ++outcome.over_budget; limited = true; }
                }
            };
            search(baseline, 1);
            if (winner.empty()) {
                outcome.gates_after = baseline.cost.gates;
                break;
            }
            // A replay that does not reproduce its trial is declined: the replay trial rolls
            // back and the search stops, leaving the committed query unchanged.
            trial replay(a);
            size_t previous = a.exchange_node_limit(SIZE_MAX);
            size_t quota = a.num_nodes() > SIZE_MAX - max_nodes ? SIZE_MAX : a.num_nodes() + max_nodes;
            a.exchange_node_limit(std::min(previous, quota));
            struct restore_quota {
                rewrite_arena& a; size_t previous;
                ~restore_quota() { a.exchange_node_limit(previous); }
            } restore{a, previous};
            std::optional<query_view> after;
            try {
                for (auto& choice : winner) {
                    unsigned steps = 0;
                    auto charge = [&] {
                        if (++steps > max_steps) throw query_view::budget{};
                        step();
                    };
                    if (!apply(choice, true, charge)) throw query_view::budget{};
                }
                after.emplace(b, max_query, pins, frozen);
            }
            catch (rewrite_arena::node_limit const&) {}
            catch (query_view::budget const&) {}
            if (!after || !(after->cost == best_cost) || !(after->cost < baseline.cost) || after->shape != best_shape) {
                ++outcome.fallback;
                outcome.gates_after = baseline.cost.gates;
                break;
            }
            auto delta = baseline.compare(*after);
            outcome.freed += delta.freed; outcome.created += delta.created;
            ++outcome.accepted;
            outcome.actions += winner.size();
            if (winner.size() > 1) ++outcome.joint;
            replay.committed = true;
            if (outcome.trials == max_trials) {
                limited = true; outcome.gates_after = after->cost.gates;
                break;
            }
        }
        outcome.rejected = outcome.trials - outcome.actions;
    }
    catch (query_view::budget const&) {
        ++outcome.over_budget; limited = true;
    }
    if (limited) outcome.status = completion::trial_limit;
    call.committed = true;
    return outcome;
}

// sea-style lookahead (sea-mlir's Arena.md, "Lookahead"): a trial is costed by the query
// rows it makes live or dead, read from the arena journal, instead of a canonical rebuild of
// the whole query; a chain continues only from a step that is not an improvement alone, and
// only at the rows the chain made live and their users. There is no query size cap: costing
// is linear in the trial's journal suffix.
query_lookahead::result query_lookahead::run_local(rewrite_builder& b, arena_params const& p,
        std::function<rewriter_plugin*(family_id)> const& plugin,
        std::function<void(std::function<void()> const&, rewrite_arena::checkpoint const*)> const& normalize,
        std::function<void()> const& step) {
    result outcome;
    outcome.status = completion::complete;
    unsigned max_trials = p.query_lookahead_max_trials();
    unsigned max_depth = std::min(16u, p.query_lookahead_max_depth());
    unsigned max_nodes = p.lookahead_max_nodes();
    unsigned max_steps = p.lookahead_max_steps();
    unsigned max_candidates = p.lookahead_max_candidates();
    unsigned const max_users = 64;
    bool pareto = p.query_lookahead_pareto();
    auto& a = b.a;
    trial call(a);
    bool limited = false;
    struct cost {
        int64_t gates = 0, arith = 0, nodes = 0, edges = 0;
        bool operator<(cost const& o) const {
            return std::tie(gates, arith, nodes, edges) < std::tie(o.gates, o.arith, o.nodes, o.edges);
        }
        bool operator==(cost const&) const = default;
    };
    struct choice { node_id node; unsigned id, uses; symbol rule; };
    auto weight = [&](node_id n) -> int64_t {
        // A replaced node keeps its own stored term, so its declaration and arity.
        expr* e = a.get_expr(n);
        if (!is_app(e)) return 0;
        uint64_t w = query_cost::weight(b, to_app(e)->get_decl(), to_app(e)->get_num_args());
        return w > (UINT64_MAX >> 4) ? int64_t(UINT64_MAX >> 4) : int64_t(w);
    };
    arith_weights weights(p);
    auto arith = [&](node_id n) -> int64_t {
        if (!weights.on) return 0;
        expr* e = a.get_expr(n);
        if (!is_app(e)) return 0;
        app* t = to_app(e);
        uint64_t w = query_cost::arith_weight(b, t->get_decl(), t->get_num_args(),
            [&](unsigned i, rational& v) { return b.arith.is_numeral(t->get_arg(i), v); }, weights);
        return w > (UINT64_MAX >> 4) ? int64_t(UINT64_MAX >> 4) : int64_t(w);
    };
    vector<node_id> born, died;
    auto measure = [&](rewrite_arena::checkpoint const& since) {
        a.query_transitions(since, born, died);
        cost c;
        for (auto n : born) { c.gates += weight(n); c.arith += arith(n); ++c.nodes; c.edges += num_children(a.get_expr(n)); }
        for (auto n : died) { c.gates -= weight(n); c.arith -= arith(n); --c.nodes; c.edges -= num_children(a.get_expr(n)); }
        return c;
    };
    // sea-mlir's revisits: a rejected candidate waits until a commit touches its node (or a node
    // whose use count it reads through its arguments); unchanged, it would be rejected again.
    std::unordered_set<uint64_t> rejected;
    node_set dirty, dirty_next;
    auto key = [](node_id n, unsigned id) { return (uint64_t(n.index) << 32) | id; };
    auto watch = [&](vector<node_id> const& sites, vector<choice>& choices, bool top) {
        ++outcome.watch_rebuilds;
        choices.reset();
        for (auto n : sites) {
            if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
            unsigned uses = a.query_uses(n);
            if (!uses || a.find(n) != n || a.get_kind(n) != AST_APP) continue;
            auto* pl = plugin(a.get_decl(n)->get_family_id());
            if (!pl) continue;
            rewriter_plugin::candidate_ids ids;
            pl->get_candidates(n, ids);
            std::sort(ids.begin(), ids.end());
            ids.shrink(static_cast<unsigned>(std::unique(ids.begin(), ids.end()) - ids.begin()));
            if (ids.size() > max_candidates) { ids.shrink(max_candidates); limited = true; }
            for (unsigned id : ids) {
                if (top && rejected.count(key(n, id)) && !dirty.contains(n)) { ++outcome.waiting; continue; }
                choices.push_back({n, id, uses, symbol::null});
            }
        }
    };
    // Trials renormalize only around their edit. Normalization still pending in the committed
    // query is not the trial's doing, so unlike run there is no whole-query probe to decide.
    auto apply = [&](choice& c, bool replay, std::function<void()> const& charge) {
        if (!a.contains(c.node) || a.find(c.node) != c.node || a.query_uses(c.node) != c.uses) return false;
        auto* pl = plugin(a.get_decl(c.node)->get_family_id());
        if (!pl) return false;
        node_id target;
        symbol rule;
        if (!pl->apply_candidate(c.node, c.id, target, rule) ||
            a.get_sort(c.node) != a.get_sort(target) || b.equal(c.node, target)) return false;
        if (replay && rule != c.rule) return false;
        c.rule = rule;
        charge();
        auto since = a.mark();
        a.replace(c.node, target, rule);
        normalize(charge, &since);
        return true;
    };
    struct restore_quota {
        rewrite_arena& a; size_t previous;
        ~restore_quota() { a.exchange_node_limit(previous); }
    };
    auto set_quota = [&] {
        size_t quota = a.num_nodes() > SIZE_MAX - max_nodes ? SIZE_MAX : a.num_nodes() + max_nodes;
        size_t previous = a.exchange_node_limit(SIZE_MAX);
        a.exchange_node_limit(std::min(previous, quota));
        return previous;
    };
    uint64_t gates = 0;
    for (auto n : a.query_nodes()) gates = query_cost::add(gates, uint64_t(weight(n)));
    outcome.gates_before = gates;
    try {
        // Passes over the whole query; an improving chain is committed in place when found
        // (no rollback and replay), so a pass costs one trial per candidate, and later
        // candidates are tried against the improved query.
        bool progress = true;
        while (progress && !limited) {
            progress = false;
            dirty = std::move(dirty_next);
            dirty_next = node_set();
            auto base = a.mark();
            vector<node_id> changed, users;
            // A row's users, unless it has more than max_users: listing a shared leaf's whole
            // fanout only to discard it dominated lookahead on large queries.
            auto few_users = [&](node_id n) {
                if (a.has_ge_parents(n, max_users + 1)) return false;
                users = a.parents(n);
                return true;
            };
            auto touch = [&] {
                a.query_changes(base, changed);
                for (auto n : changed) {
                    if (!a.contains(n)) continue;
                    n = a.find(n);
                    dirty_next.insert(n);
                    if (few_users(n))
                        for (auto u : users) dirty_next.insert(a.find(u));
                }
            };
            vector<choice> path;
            // The rows the trials since base made live and their live users: where
            // follow-ups may fire.
            auto follow_sites = [&](vector<node_id>& sites) {
                node_set seen;
                sites.reset();
                for (auto n : born) {
                    n = a.find(n);
                    if (!a.query_uses(n) || seen.contains(n)) continue;
                    seen.insert(n); sites.push_back(n);
                }
                unsigned count = sites.size();
                for (unsigned i = 0; i < count; ++i) {
                    // sea-mlir counts such a site (fanout) and goes on; it is not a budget
                    // overrun, so it must not end the passes.
                    if (!few_users(sites[i])) { ++outcome.fanout; continue; }
                    for (auto u : users) {
                        u = a.find(u);
                        if (!a.query_uses(u) || seen.contains(u)) continue;
                        seen.insert(u); sites.push_back(u);
                    }
                }
            };
            // Returns true when the chain through this trial was committed.
            std::function<bool(vector<node_id> const&, unsigned)> search = [&](vector<node_id> const& sites, unsigned depth) {
                vector<choice> choices;
                watch(sites, choices, depth == 1);
                for (auto c : choices) {
                    if (outcome.trials == max_trials) { limited = true; break; }
                    if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
                    ++outcome.trials;
                    trial probe(a);
                    restore_quota restore{a, set_quota()};
                    unsigned steps = 0;
                    auto charge = [&] { if (++steps > max_steps) throw query_view::budget{}; };
                    try {
                        if (!apply(c, false, charge)) continue;
                        auto delta = measure(base);
                        struct restore_path {
                            vector<choice>& path; unsigned size;
                            ~restore_path() { path.shrink(size); }
                        } path_scope{path, path.size()};
                        path.push_back(c);
                        // An arithmetic gain may add nodes (17.3: a product pushed into an ite).
                        bool commit = delta < cost{} && (!pareto || (delta.gates <= 0 && delta.arith <= 0 &&
                                                                     (delta.nodes <= 0 || delta.arith < 0)));
                        if (commit) {
                            gates = uint64_t(int64_t(gates) + delta.gates);
                            outcome.freed += died.size(); outcome.created += born.size();
                            ++outcome.accepted;
                            outcome.actions += path.size();
                            if (path.size() > 1) ++outcome.joint;
                        }
                        else if (depth < max_depth) {
                            vector<node_id> next;
                            follow_sites(next);
                            commit = search(next, depth + 1);
                        }
                        if (commit) {
                            // The committed steps count against the pipeline's step budget.
                            for (unsigned i = 0; i < steps; ++i) step();
                            probe.committed = true;
                            if (depth > 1) return true;
                            progress = true;
                            touch();
                            base = a.mark();
                        }
                        else if (depth == 1) {
                            rejected.insert(key(c.node, c.id));
                        }
                    }
                    catch (query_view::budget const&) { ++outcome.over_budget; limited = true; }
                    catch (rewrite_arena::node_limit const&) { ++outcome.over_budget; limited = true; }
                }
                return false;
            };
            // The query in preorder from the root slots: a structural order. The order of
            // query_nodes() follows the history of query updates, and node ids are recycled
            // AST ids, so neither is reproducible across a session.
            vector<node_id> roots;
            {
                node_set seen;
                struct frame { node_id id; unsigned next; };
                vector<frame> todo;
                for (unsigned slot = 0; slot < a.num_root_slots(); ++slot) {
                    auto r = a.root(slot);
                    if (r == node_id{} || seen.contains(r)) continue;
                    seen.insert(r);
                    roots.push_back(r);
                    todo.push_back({r, 0});
                    while (!todo.empty()) {
                        auto& top = todo.back();
                        if (top.next < a.num_args(top.id)) {
                            auto c = a.arg(top.id, top.next++);
                            if (!seen.contains(c)) { seen.insert(c); roots.push_back(c); todo.push_back({c, 0}); }
                        }
                        else todo.pop_back();
                    }
                }
            }
            search(roots, 1);
        }
    }    catch (query_view::budget const&) { ++outcome.over_budget; limited = true; }
    outcome.gates_after = gates;
    outcome.rejected = outcome.trials - outcome.actions;
    if (limited) outcome.status = completion::trial_limit;
    call.committed = true;
    return outcome;
}

}