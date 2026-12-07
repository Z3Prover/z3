/*++
Copyright (c) 2026 Microsoft Corporation

--*/
#include "ast/arena/arena_rewriter.h"
#include "ast/arena/basic_rewriter.h"
#include "ast/arena/arith_rewriter.h"
#include "ast/arena/bv_rewriter.h"
#include "ast/arena/certified_basic_rewriter.h"
#include "ast/arena/certified_arith_rewriter.h"
#include "ast/arena/certified_bv_rewriter.h"
#include "util/map.h"
#include "util/queue.h"
#include "util/scoped_ptr_vector.h"
#include <limits>
#include <stdexcept>

namespace arena {

struct arena_rewriter::imp {
    rewrite_builder b;
    scoped_ptr_vector<rewriter_plugin> plugins;
    scoped_ptr_vector<certified_rewriter_plugin> certified_plugins;
    scoped_ptr<params_ref> m_params;
    rewrite_arena::rewrite_context context;
    unsigned max_steps;
    unsigned steps = 0;

    imp(rewrite_arena& arena, params_ref const& params, uint64_t identity):
        b(arena), m_params(alloc(params_ref, params)),
        context{identity, 0, 7}, max_steps(params.get_uint("max_steps", std::numeric_limits<unsigned>::max())) {
        register_plugin(alloc(basic_rewriter, b, params));
        register_plugin(alloc(arith_rewriter, b, params));
        register_plugin(alloc(bv_rewriter, b, params));
        register_certified_plugin(alloc(certified_basic_rewriter, b, params));
        register_certified_plugin(alloc(certified_arith_rewriter, b, params));
        register_certified_plugin(alloc(certified_bv_rewriter, b, params));
    }

    rewriter_plugin* get_plugin(family_id family) const {
        return family < 0 ? nullptr : plugins.get(static_cast<unsigned>(family));
    }

    certified_rewriter_plugin* get_certified_plugin(family_id family) const {
        return family < 0 ? nullptr : certified_plugins.get(static_cast<unsigned>(family));
    }

    template<class Plugin>
    void register_plugin(Plugin* plugin, scoped_ptr_vector<Plugin>& registry) {
        scoped_ptr<Plugin> owned(plugin);
        if (!plugin || !b.m.get_plugin(plugin->get_family_id()))
            throw std::invalid_argument("unknown arena rewriter plugin family");
        auto family = plugin->get_family_id();
        if (registry.get(static_cast<unsigned>(family)))
            throw std::invalid_argument("duplicate arena rewriter plugin family");
        if (context.rule_epoch == std::numeric_limits<uint64_t>::max())
            throw std::overflow_error("arena rewriter rule epoch exhausted");
        plugin->updt_params(*m_params);
        if (registry.size() <= static_cast<unsigned>(family)) registry.resize(family + 1);
        registry.set(family, owned.get());
        owned.detach();
        ++context.rule_epoch;
    }

    void register_plugin(rewriter_plugin* plugin) { register_plugin(plugin, plugins); }
    void register_certified_plugin(certified_rewriter_plugin* plugin) { register_plugin(plugin, certified_plugins); }

    br_status reduce(node_id n, node_id& result, symbol& rule) {
        if (b.a.get_kind(n) != AST_APP) return BR_FAILED;
        auto* decl = b.a.get_decl(n);
        rule = decl->get_name();
        auto certified = [&](certified_rewriter_plugin* plugin, bool equality) {
            if (!plugin) return BR_FAILED;
            auto mark = b.a.mark();
            auto status = equality ? plugin->reduce_eq(b.a.arg(n, 0), b.a.arg(n, 1), result, rule)
                                   : plugin->reduce(n, result, rule);
            if (status == BR_FAILED) b.a.rollback(mark);
            return status;
        };
        if (b.is_basic(n, OP_EQ)) {
            auto* theory = get_certified_plugin(b.a.get_sort(b.a.arg(n, 0))->get_family_id());
            auto status = certified(theory, true);
            if (status != BR_FAILED) return status;
        }
        auto status = certified(get_certified_plugin(decl->get_family_id()), false);
        if (status != BR_FAILED) return status;
        auto* plugin = get_plugin(decl->get_family_id());
        rule = decl->get_name();
        if (b.is_basic(n, OP_EQ)) {
            auto lhs = b.a.arg(n, 0), rhs = b.a.arg(n, 1);
            if (auto* theory = get_plugin(b.a.get_sort(lhs)->get_family_id())) {
                auto status = theory->reduce_eq(lhs, rhs, result);
                if (status != BR_FAILED) return status;
            }
        }
        return plugin ? plugin->reduce(n, result) : BR_FAILED;
    }

    node_id rewrite(node_id root) {
        root = b.a.find(root);
        auto mark = b.a.mark();
        struct cached_depth { uint64_t revision; unsigned depth; };
        struct task { node_id node; uint64_t revision; };
        u_map<cached_depth> depths;
        vector<queue<task>> todo;
        unsigned current_depth = 0;
        steps = 0;
        try {
            if (b.a.is_complete(root, context)) return root;
            auto schedule = [&] {
                struct frame { node_id node; unsigned child = 0; unsigned depth = 0; };
                vector<frame> stack;
                stack.push_back({b.a.find(root)});
                while (!stack.empty()) {
                    if (!b.m.limit().inc()) throw rewriter_exception(Z3_CANCELED_MSG);
                    auto n = stack.back().node;
                    auto revision = b.a.revision(n);
                    cached_depth cached;
                    if (depths.find(n.index, cached) && cached.revision == revision) {
                        stack.pop_back();
                        continue;
                    }
                    if (stack.back().child < b.a.num_args(n)) {
                        auto child = b.a.arg(n, stack.back().child);
                        if (!depths.find(child.index, cached) || cached.revision != b.a.revision(child)) {
                            stack.push_back({child});
                            continue;
                        }
                        stack.back().depth = std::max(stack.back().depth, cached.depth + 1);
                        ++stack.back().child;
                        continue;
                    }
                    unsigned depth = stack.back().depth;
                    depths.insert(n.index, {revision, depth});
                    if (!b.a.is_complete(n, context)) {
                        if (todo.size() <= depth) todo.resize(depth + 1);
                        todo[depth].push({n, revision});
                        current_depth = std::min(current_depth, depth);
                    }
                    stack.pop_back();
                }
            };
            schedule();
            while (current_depth < todo.size()) {
                if (todo[current_depth].empty()) { ++current_depth; continue; }
                auto next = todo[current_depth].pop_front();
                auto n = b.a.find(next.node);
                // Replacements can move ancestors to different depths or forward queued nodes.
                if (n != next.node || b.a.revision(n) != next.revision || b.a.is_complete(n, context)) continue;
                if (!b.m.limit().inc()) throw rewriter_exception(Z3_CANCELED_MSG);
                if (steps >= max_steps) throw rewriter_exception("arena rewriting step limit exceeded");
                ++steps;
                auto rule_mark = b.a.mark();
                node_id result;
                symbol rule;
                auto status = reduce(n, result, rule);
                if (status == BR_FAILED || b.equal(n, result)) {
                    b.a.rollback(rule_mark);
                    b.a.mark_complete(n, context);
                    continue;
                }
                b.a.replace(n, result, rule);
                schedule();
            }
            return b.a.find(root);
        }
        catch (...) {
            b.a.rollback(mark);
            throw;
        }
    }
};

arena_rewriter::arena_rewriter(rewrite_arena& arena, params_ref const& params):
    m_imp(alloc(imp, arena, params, arena.new_context_identity())) {}
arena_rewriter::~arena_rewriter() = default;
void arena_rewriter::register_plugin(rewriter_plugin* plugin) { m_imp->register_plugin(plugin); }
void arena_rewriter::register_certified_plugin(certified_rewriter_plugin* plugin) { m_imp->register_certified_plugin(plugin); }
rewrite_arena::node_id arena_rewriter::rewrite(rewrite_arena::node_id root) { return m_imp->rewrite(root); }
unsigned arena_rewriter::num_steps() const { return m_imp->steps; }
void arena_rewriter::updt_params(params_ref const& params) {
    if (m_imp->context.rule_epoch == std::numeric_limits<uint64_t>::max())
        throw std::overflow_error("arena rewriter rule epoch exhausted");
    ++m_imp->context.rule_epoch;
    m_imp->m_params = alloc(params_ref, params);
    for (auto* plugin : m_imp->plugins)
        if (plugin) plugin->updt_params(params);
    for (auto* plugin : m_imp->certified_plugins)
        if (plugin) plugin->updt_params(params);
    m_imp->max_steps = params.get_uint("max_steps", std::numeric_limits<unsigned>::max());
}

}
