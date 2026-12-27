/*++
Copyright (c) 2026 Microsoft Corporation
--*/
#include "ast/arena2/arena2_context_solver.h"
#include "ast/arena2/arena2_solve_eqs_plugin.h"
#include "util/map.h"
#include <algorithm>

namespace arena2 {

struct context_solver::imp {
    struct vertex {
        node_id node, fact;
        bool truth = false;
        unsigned target = UINT_MAX;
        unsigned_vector successors, predecessors, children, operands;
    };
    struct binding { unsigned key; node_id previous; };
    rewrite_arena& a;
    assertion_bridge& assertions;
    arena_rewriter& rewriter;
    rewrite_builder b;
    statistics& stats;
    unsigned first, max_nodes, max_visits, max_steps, steps = 0, visits = 0;
    unsigned context = 0, next_context = 0;
    bool inconsistent = false;
    scoped_ptr_vector<solve_eqs_plugin> plugins;
    vector<vertex> graph;
    vector<node_id> results;
    u_map<node_id> bindings;
    vector<binding> trail;
    u64_map<node_id> memo;
    unsigned_vector frozen;
    ast_ref_vector pins;

    imp(rewrite_arena& a, assertion_bridge& assertions, arena_rewriter& rewriter,
        unsigned first, params_ref const& p, statistics& stats):
        a(a), assertions(assertions), rewriter(rewriter), b(a, p), stats(stats), first(first),
        max_nodes(p.get_uint("arena_context_max_nodes", 20000)),
        max_visits(p.get_uint("arena_context_max_visits", 200000)),
        max_steps(arena_params(p).max_steps()), pins(rewriter.m()) {
        register_solve_eqs_plugins(plugins, p);
        for (unsigned i = 0; i < first; ++i)
            frozen.push_back(assertions.at(assertions.current(i)).recipe);
    }

    void tick() {
        if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
        if (++visits > max_visits) throw rewriter_exception(Z3_MAX_STEPS_MSG);
        ++stats.visits;
    }
    void step() {
        if (steps == max_steps) throw rewriter_exception(Z3_MAX_STEPS_MSG);
        ++steps;
    }

    node_id normalize(node_id n) {
        auto mark = a.mark();
        node_id result;
        symbol rule;
        if (!rewriter.reduce_node(n, result, rule) || b.equal(n, result)) {
            a.rollback(mark);
            return n;
        }
        step();
        if (a.get_kind(result) != AST_APP) throw query_view::budget{};
        return result;
    }

    node_id substitute(node_id root) {
        unsigned_vector pending;
        pending.push_back(root.index);
        auto key = [&](unsigned id) { return (uint64_t(context) << 32) | id; };
        while (!pending.empty()) {
            unsigned id = pending.back();
            if (memo.contains(key(id))) { pending.pop_back(); continue; }
            tick();
            node_id n{id}, target;
            node_id replacement;
            if (bindings.find(id, replacement)) {
                if (!memo.find(key(replacement.index), target)) {
                    pending.push_back(replacement.index);
                    continue;
                }
                memo.insert(key(id), target);
                pending.pop_back();
                continue;
            }
            if (a.get_kind(n) != AST_APP) throw query_view::budget{};
            if (inconsistent && b.is_bool(n)) {
                memo.insert(key(id), b.boolean(false));
                pending.pop_back();
                continue;
            }
            vector<node_id> args;
            bool ready = true, changed = false;
            for (auto child : b.args_view(n)) {
                if (!memo.find(key(child.index), target)) {
                    pending.push_back(child.index);
                    ready = false;
                }
                else {
                    args.push_back(target);
                    changed |= target != child;
                }
            }
            if (!ready) continue;
            target = changed ? a.mk_shared_app(a.get_decl(n), args.size(), args.data()) : n;
            memo.insert(key(id), normalize(target));
            pending.pop_back();
        }
        return memo.find(key(root.index));
    }

    bool occurs(node_id variable, node_id term) {
        node_set seen;
        vector<node_id> pending{term};
        while (!pending.empty()) {
            tick();
            auto n = pending.back(); pending.pop_back();
            if (b.equal(n, variable)) return true;
            if (seen.contains(n)) continue;
            seen.insert(n);
            for (auto arg : b.args_view(n)) pending.push_back(arg);
        }
        return false;
    }

    void bind(node_id variable, node_id term) {
        if (b.equal(variable, term) || occurs(variable, term)) return;
        node_id previous;
        if (bindings.find(variable.index, previous) && b.equal(previous, term)) return;
        trail.push_back({variable.index, previous});
        bindings.insert(variable.index, term);
        context = ++next_context;
    }

    void assume(node_id source, bool truth) {
        vector<std::pair<node_id, bool>> pending;
        pending.push_back({source, truth});
        while (!pending.empty()) {
            tick();
            auto [original, truth] = pending.back(); pending.pop_back();
            auto n = substitute(original);
            if (b.is_true(n) || b.is_false(n)) {
                inconsistent |= truth == b.is_false(n);
                continue;
            }
            if (b.is_basic(n, OP_NOT)) {
                pending.push_back({a.arg(n, 0), !truth});
                continue;
            }
            if ((truth && b.is_basic(n, OP_AND)) || (!truth && b.is_basic(n, OP_OR))) {
                for (auto arg : b.args_view(n)) pending.push_back({arg, truth});
            }
            if (truth) {
                bool solved = false;
                for (auto* plugin : plugins) {
                    vector<solve_eqs_plugin::candidate> choices;
                    plugin->get_candidates(b, n, choices);
                    for (auto const& choice : choices) {
                        auto v = choice.variable;
                        if (a.get_kind(v) != AST_APP || a.num_args(v) ||
                            a.get_decl(v)->get_family_id() != null_family_id ||
                            a.get_decl(v)->is_polymorphic()) continue;
                        symbol rule;
                        auto term = substitute(plugin->solve(b, n, choice, rule));
                        if (occurs(v, term)) continue;
                        bind(v, term);
                        ++stats.equations;
                        solved = true;
                        break;
                    }
                    if (solved) break;
                }
            }
            auto value = b.boolean(truth);
            bind(original, value);
            if (n != original) bind(n, value);
        }
    }

    void edge(unsigned from, unsigned to) {
        graph[from].successors.push_back(to);
        graph[to].predecessors.push_back(from);
    }

    unsigned control(node_id fact, bool truth) {
        graph.push_back({});
        unsigned result = graph.size() - 1;
        graph[result].fact = fact;
        graph[result].truth = truth;
        return result;
    }

    unsigned dominators(query_view const& view) {
        graph.resize(view.sites.size() + 1);
        unsigned root = view.sites.size();
        for (unsigned i = 0; i < view.sites.size(); ++i) graph[i].node = view.sites[i].node;
        for (unsigned i = 0; i < view.sites.size(); ++i) {
            tick();
            auto n = graph[i].node;
            bool conjunction = b.is_basic(n, OP_AND), disjunction = b.is_basic(n, OP_OR);
            unsigned prefix = i;
            for (unsigned j = 0; j < a.num_args(n); ++j) {
                unsigned from = i, target = view.positions.find(a.arg(n, j).index);
                if ((conjunction || disjunction) && j) {
                    from = control(a.arg(n, j - 1), conjunction);
                    edge(prefix, from);
                    prefix = from;
                }
                else if (b.is_basic(n, OP_ITE) && j) {
                    from = control(a.arg(n, 0), j == 1);
                    edge(i, from);
                }
                else if (b.is_basic(n, OP_IMPLIES) && j == 1) {
                    from = control(a.arg(n, 0), true);
                    edge(i, from);
                }
                edge(from, target);
                graph[i].operands.push_back(from == i ? target : from);
                if (from != i) graph[from].target = target;
            }
        }
        results.resize(graph.size());
        for (unsigned i = 0; i < a.num_root_slots(); ++i)
            if (a.root(i) != node_id{})
                edge(root, view.positions.find(a.root(i).index));
        unsigned levels = 1;
        while ((uint64_t(1) << levels) < graph.size()) ++levels;
        vector<unsigned_vector> up;
        up.resize(levels);
        for (auto& level : up) level.resize(graph.size(), root);
        unsigned_vector depth(graph.size(), 0u), indegree, order(graph.size(), 0u), ready;
        for (auto const& v : graph) indegree.push_back(v.predecessors.size());
        ready.push_back(root);
        auto lca = [&](unsigned x, unsigned y) {
            if (depth[x] < depth[y]) std::swap(x, y);
            unsigned difference = depth[x] - depth[y];
            for (unsigned k = 0; k < levels; ++k)
                if ((uint64_t(difference) >> k) & 1) x = up[k][x];
            if (x != y) {
                for (unsigned k = levels; k-- > 0;)
                    if (up[k][x] != up[k][y]) { x = up[k][x]; y = up[k][y]; }
                x = up[0][x];
            }
            return x;
        };
        for (unsigned i = 0; i < ready.size(); ++i) {
            tick();
            unsigned n = ready[i];
            order[n] = i;
            if (n != root) {
                unsigned parent = graph[n].predecessors[0];
                for (unsigned pred : graph[n].predecessors) parent = lca(parent, pred);
                up[0][n] = parent;
                depth[n] = depth[parent] + 1;
                for (unsigned k = 1; k < levels; ++k) up[k][n] = up[k - 1][up[k - 1][n]];
                graph[parent].children.push_back(n);
            }
            for (unsigned child : graph[n].successors)
                if (!--indegree[child]) ready.push_back(child);
        }
        if (ready.size() != graph.size()) throw std::logic_error("cyclic arena context graph");
        for (auto& v : graph)
            // Reverse dependency order makes shared successors available at context edges.
            std::sort(v.children.begin(), v.children.end(), [&](unsigned x, unsigned y) { return order[x] > order[y]; });
        return root;
    }

    bool run() {
        query_view before(b, max_nodes, pins, frozen);
        stats.before = stats.after = before.cost;
        unsigned root = dominators(before);
        rewriter.prepare_plugins();
        struct frame {
            unsigned vertex, next, trail, context;
            bool inconsistent;
        };
        vector<frame> pending;
        pending.push_back({root, 0, 0, 0, false});
        while (!pending.empty()) {
            tick();
            auto& f = pending.back();
            auto& v = graph[f.vertex];
            if (!f.next && v.fact != node_id{}) {
                ++stats.contexts;
                assume(v.fact, v.truth);
            }
            if (f.next < v.children.size()) {
                unsigned child = v.children[f.next++];
                pending.push_back({child, 0, trail.size(), context, inconsistent});
                continue;
            }
            if (v.node != node_id{}) {
                node_id result;
                if (bindings.find(v.node.index, result)) result = substitute(result);
                else {
                    vector<node_id> args;
                    bool changed = false;
                    for (unsigned j = 0; j < a.num_args(v.node); ++j) {
                        auto arg = a.arg(v.node, j);
                        auto child = results[v.operands[j]];
                        if (child == node_id{}) throw std::logic_error("invalid arena dominator traversal order");
                        child = substitute(child);
                        args.push_back(child);
                        changed |= child != arg;
                    }
                    result = changed ? a.mk_shared_app(a.get_decl(v.node), args.size(), args.data()) : v.node;
                    result = normalize(result);
                }
                results[f.vertex] = result;
            }
            else if (v.target != UINT_MAX)
                results[f.vertex] = substitute(results[v.target]);
            while (trail.size() > f.trail) {
                auto binding = trail.back(); trail.pop_back();
                if (binding.previous == node_id{}) bindings.erase(binding.key);
                else bindings.insert(binding.key, binding.previous);
            }
            context = f.context;
            inconsistent = f.inconsistent;
            pending.pop_back();
        }
        vector<std::pair<node_id, node_id>> proposals;
        node_set proposed;
        for (unsigned i = first; i < assertions.size(); ++i) {
            auto n = a.find(assertions.at(assertions.current(i)).node);
            auto result = results[before.positions.find(n.index)];
            if (b.equal(n, result) || proposed.contains(n)) continue;
            proposed.insert(n);
            proposals.push_back({n, result});
        }
        if (proposals.empty()) return false;
        for (auto [n, result] : proposals) {
            step();
            a.replace(n, result, symbol("arena.context.dominator"));
        }
        query_view after(b, max_nodes, pins, frozen);
        if (after.cost.gates > before.cost.gates || after.cost.nodes > before.cost.nodes ||
            after.cost.edges > before.cost.edges) {
            ++stats.rejected;
            return false;
        }
        stats.after = after.cost;
        ++stats.accepted;
        rewriter.check_state();
        return true;
    }
};

void context_solver::get_param_descrs(param_descrs& r) {
    arena_rewriter::get_param_descrs(r);
    r.insert("ite_solver", CPK_BOOL, "extract complementary guarded definitions", "true");
    r.insert("arena_context_max_nodes", CPK_UINT, "maximum live nodes in an arena context cost snapshot", "20000");
    r.insert("arena_context_max_visits", CPK_UINT, "maximum arena context traversal visits", "200000");
}

void context_solver::run(rewrite_arena& a, assertion_bridge& assertions, arena_rewriter& rewriter,
                         unsigned first, params_ref const& params, statistics& stats) {
    auto mark = a.mark();
    try {
        imp driver(a, assertions, rewriter, first, params, stats);
        if (!driver.run()) a.rollback(mark);
    }
    catch (query_view::budget const&) { a.rollback(mark); ++stats.limited; }
    catch (...) { a.rollback(mark); throw; }
}

}
