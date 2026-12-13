/*++
Copyright (c) 2026 Microsoft Corporation
--*/
#include "ast/arena/query_lookahead.h"
#include <algorithm>
#include <stdexcept>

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

query_lookahead::result query_lookahead::run(rewrite_builder& b, params_ref const& params,
        std::function<rewriter_plugin*(family_id)> const& plugin,
        std::function<void(std::function<void()> const&)> const& normalize,
        std::function<void()> const& step, unsigned_vector const& frozen) {
    result outcome;
    if (!params.get_bool("arena_query_lookahead", false)) return outcome;
    outcome.status = completion::complete;
    unsigned max_trials = params.get_uint("arena_query_lookahead_max_trials", 128);
    unsigned max_depth = std::min(16u, params.get_uint("arena_query_lookahead_max_depth", 2));
    unsigned max_nodes = params.get_uint("arena_lookahead_max_nodes", 256);
    unsigned max_steps = params.get_uint("arena_lookahead_max_steps", 64);
    unsigned max_candidates = params.get_uint("arena_lookahead_max_candidates", 4);
    unsigned max_query = params.get_uint("arena_query_lookahead_max_query_nodes", 4096);
    if (!max_trials || !max_depth || !max_nodes || !max_steps || !max_candidates || !max_query) {
        outcome.status = completion::trial_limit;
        return outcome;
    }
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
        node_id target;
        symbol rule;
        if (!p->apply_candidate(source, choice.id, target, rule) ||
            a.get_sort(source) != a.get_sort(target) || b.equal(source, target)) return false;
        if (replay && rule != choice.rule) return false;
        choice.rule = rule;
        charge();
        a.replace(source, target, rule);
        normalize(charge);
        return true;
    };
    try {
        query_view initial(b, max_query, pins, frozen);
        outcome.gates_before = initial.cost.gates;
        while (true) {
            query_view baseline(b, max_query, pins, frozen);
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
                        query_view after(b, max_query, pins, frozen);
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
            trial replay(a);
            size_t previous = a.exchange_node_limit(SIZE_MAX);
            size_t quota = a.num_nodes() > SIZE_MAX - max_nodes ? SIZE_MAX : a.num_nodes() + max_nodes;
            a.exchange_node_limit(std::min(previous, quota));
            struct restore_quota {
                rewrite_arena& a; size_t previous;
                ~restore_quota() { a.exchange_node_limit(previous); }
            } restore{a, previous};
            for (auto& choice : winner) {
                unsigned steps = 0;
                auto charge = [&] {
                    if (++steps > max_steps) throw std::logic_error("arena query lookahead replay exceeded its step budget");
                    step();
                };
                bool applied;
                try { applied = apply(choice, true, charge); }
                catch (rewrite_arena::node_limit const&) {
                    throw std::logic_error("arena query lookahead replay exceeded its node budget");
                }
                catch (query_view::budget const&) {
                    throw std::logic_error("arena query lookahead replay exceeded its query budget");
                }
                if (!applied)
                    throw std::logic_error("arena query lookahead enablement changed during replay");
            }
            auto after = [&] {
                try { return query_view(b, max_query, pins, frozen); }
                catch (query_view::budget const&) {
                    throw std::logic_error("arena query lookahead replay changed its query read set");
                }
            }();
            if (!(after.cost == best_cost) || !(after.cost < baseline.cost) || after.shape != best_shape)
                throw std::logic_error("arena query lookahead delta changed during replay");
            auto delta = baseline.compare(after);
            outcome.freed += delta.freed; outcome.created += delta.created;
            ++outcome.accepted;
            outcome.actions += winner.size();
            if (winner.size() > 1) ++outcome.joint;
            replay.committed = true;
            if (outcome.trials == max_trials) {
                limited = true; outcome.gates_after = after.cost.gates;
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

}
