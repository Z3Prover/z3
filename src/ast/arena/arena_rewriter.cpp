/*++
Copyright (c) 2026 Microsoft Corporation

--*/
#include "ast/arena/arena_rewriter.h"
#include "ast/arena/basic_rewriter.h"
#include "ast/arena/cross_theory_rewriter.h"
#include "ast/arena/arith_rewriter.h"
#include "ast/arena/array_rewriter.h"
#include "ast/arena/seq_rewriter.h"
#include "ast/arena/char_rewriter.h"
#include "ast/arena/datatype_rewriter.h"
#include "ast/arena/dl_rewriter.h"
#include "ast/arena/ff_rewriter.h"
#include "ast/arena/finite_set_rewriter.h"
#include "ast/arena/fpa_rewriter.h"
#include "ast/arena/pb_rewriter.h"
#include "ast/arena/recfun_rewriter.h"
#include "ast/arena/quantifier_rewriter.h"
#include "ast/arena/arena_der_rewriter.h"
#include "ast/arena/bv_rewriter.h"
#include "ast/arena/lookahead_rewriter.h"
#include "ast/arena/certified_basic_rewriter.h"
#include "ast/arena/certified_arith_rewriter.h"
#include "ast/arena/certified_bv_rewriter.h"
#include "ast/arena/certified_seq_rewriter.h"
#include "ast/arena/certified_finite_set_rewriter.h"
#include "ast/arena/certified_array_rewriter.h"
#include "ast/arena/certified_datatype_rewriter.h"
#include "ast/arena/certified_ff_rewriter.h"
#include "ast/arena/certified_pb_rewriter.h"
#include "ast/arena/proof_trace.h"
#include "ast/arena/rewrite_arena_bridge.h"
#include "ast/expr_substitution.h"
#include "params/arith_rewriter_params.hpp"
#include "params/array_rewriter_params.hpp"
#include "params/bool_rewriter_params.hpp"
#include "params/bv_rewriter_params.hpp"
#include "params/fpa_rewriter_params.hpp"
#include "params/poly_rewriter_params.hpp"
#include "params/rewriter_params.hpp"
#include "params/seq_rewriter_params.hpp"
#include "util/map.h"
#include "util/scoped_ptr_vector.h"
#include <stdexcept>
#include <unordered_map>

namespace arena {

namespace {

class transaction {
    rewrite_arena& a;
    rewrite_arena::checkpoint mark;
public:
    explicit transaction(rewrite_arena& a): a(a), mark(a.mark()) {}
    ~transaction() { a.rollback(mark); }
};

}

struct arena_rewriter::imp : lookahead_rewriter::reducer {
    struct ast_rewriter;
    rewrite_arena& arena;
    ast_manager& manager;
    rewrite_builder b;
    cross_theory_rewriter cross_theory;
    rewrite_arena_bridge bridge;
    scoped_ptr_vector<rewriter_plugin> plugins;
    scoped_ptr_vector<certified_rewriter_plugin> certified_plugins;
    params_ref params;
    rewrite_arena::statistics counters;
    expr_ref_vector query_roots;
    std::unordered_map<expr*, unsigned> query_uses;
    lookahead_rewriter lookahead;
    expr_substitution* substitution = nullptr;
    expr_dependency_ref used_dependencies;
    bool flat_and_or = false, order_eq = false;
    scoped_ptr<ast_rewriter> ast_backend;
    app_rewriter::reducer app_reduce;
    ast_rewriter& ast();
    void reset_cache();
    ~imp();

    void check_state() const {
        if (params.get_bool("arena_check", false) && !arena.check_query_state())
            throw std::logic_error("arena query reachability or current version mismatch");
    }

    imp(rewrite_arena& arena, params_ref const& params, app_rewriter::reducer reduce = {}):
        arena(arena), manager(arena.manager()), b(arena, params), cross_theory(b), bridge(arena), params(params), query_roots(manager),
        lookahead(b, this->params), used_dependencies(manager), app_reduce(std::move(reduce)) {
        if (app_reduce) return;
        register_plugin(alloc(basic_rewriter, b, params));
        register_plugin(alloc(arith_rewriter, b, params));
        register_plugin(alloc(bv_rewriter, b, params));
        register_plugin(alloc(array_rewriter, b, params));
        if (manager.has_plugin(symbol("seq"))) register_plugin(alloc(seq_rewriter, b, params));
        if (manager.has_plugin(symbol("char"))) register_plugin(alloc(char_rewriter, b, params));
        if (manager.has_plugin(symbol("datatype"))) register_plugin(alloc(datatype_rewriter, b, params));
        if (manager.has_plugin(symbol("datalog_relation"))) register_plugin(alloc(dl_rewriter, b, params));
        if (manager.has_plugin(symbol("ff"))) register_plugin(alloc(ff_rewriter, b, params));
        if (manager.has_plugin(symbol("finite_set"))) register_plugin(alloc(finite_set_rewriter, b, params));
        if (manager.has_plugin(symbol("fpa"))) register_plugin(alloc(fpa_rewriter, b, params));
        if (manager.has_plugin(symbol("pb"))) register_plugin(alloc(pb_rewriter, b, params));
        if (manager.has_plugin(symbol("recfun"))) register_plugin(alloc(recfun_rewriter, b, params));
        register_certified_plugin(alloc(certified_basic_rewriter, b, params));
        register_certified_plugin(alloc(certified_arith_rewriter, b, params));
        register_certified_plugin(alloc(certified_bv_rewriter, b, params));
        register_certified_plugin(alloc(certified_array_rewriter, b, params));
        register_certified_plugin(alloc(certified_datatype_rewriter, b, params));
        if (manager.has_plugin(symbol("ff")))
            register_certified_plugin(alloc(certified_ff_rewriter, b, params));
        if (manager.has_plugin(symbol("pb")))
            register_certified_plugin(alloc(certified_pb_rewriter, b, params));
        if (manager.has_plugin(symbol("seq"))) register_certified_plugin(alloc(certified_seq_rewriter, b, params));
        if (manager.has_plugin(symbol("finite_set")))
            register_certified_plugin(alloc(certified_finite_set_rewriter, b, params));
        update_basic();
    }
    rewriter_plugin* get_plugin(family_id family) const {
        return family < 0 ? nullptr : plugins.get(static_cast<unsigned>(family));
    }
    certified_rewriter_plugin* get_certified_plugin(family_id family) const {
        return family < 0 ? nullptr : certified_plugins.get(static_cast<unsigned>(family));
    }
    void prepare_plugins() {
        for (auto* plugin : plugins)
            if (plugin && plugin->prepare(bridge)) reset_cache();
    }
    template<class Plugin> void register_plugin(Plugin* plugin, scoped_ptr_vector<Plugin>& registry) {
        scoped_ptr<Plugin> owned(plugin);
        if (!plugin || !manager.get_plugin(plugin->get_family_id()))
            throw std::invalid_argument("unknown arena rewriter plugin family");
        auto family = plugin->get_family_id();
        if (registry.get(static_cast<unsigned>(family)))
            throw std::invalid_argument("duplicate arena rewriter plugin family");
        plugin->updt_params(params);
        if (registry.size() <= static_cast<unsigned>(family)) registry.resize(family + 1);
        registry.set(family, owned.get());
        owned.detach();
        reset_cache();
    }
    void register_plugin(rewriter_plugin* p) { register_plugin(p, plugins); }
    void register_certified_plugin(certified_rewriter_plugin* p) { register_plugin(p, certified_plugins); }
    br_status reduce(node_id n, node_id& result, symbol& rule, proof_trace* trace = nullptr, unsigned* reason = nullptr) {
        if (app_reduce) {
            expr_ref input = bridge.export_expr(n);
            expr_ref output(manager);
            proof_ref pr(manager);
            if (!app_reduce(to_app(input.get()), output, pr)) return BR_FAILED;
            if (!output || input->get_sort() != output->get_sort())
                throw std::invalid_argument("arena application reducer must preserve sorts");
            result = bridge.import_expr(output);
            rule = symbol("arena-app-rewrite");
            if (trace && reason) *reason = pr ? trace->given(pr) : trace->rewrite(n, result, rule);
            return BR_DONE;
        }
        if (params.get_bool("arena_lookahead", false) && !params.get_bool("arena_query_lookahead", false) &&
            arena.get_kind(n) == AST_APP) {
            if (auto* plugin = get_plugin(arena.get_decl(n)->get_family_id())) {
                unsigned justification = proof_trace::none;
                if (lookahead.select(n, *plugin, *this, result, rule, trace, justification)) {
                    if (reason) *reason = justification;
                    return BR_REWRITE_FULL;
                }
            }
        }
        return reduce_core(n, result, rule);
    }
    br_status reduce_core(node_id n, node_id& result, symbol& rule) override {
        arena.count(&rewrite_arena::statistics::normalization_visits);
        if (arena.get_kind(n) == AST_QUANTIFIER && rewriter_params(params).enable_der()) {
            rule = symbol("arena.der.eliminate");
            return quantifier_rewriter(b).reduce(n, result);
        }
        if (arena.get_kind(n) != AST_APP) return BR_FAILED;
        auto cross_status = cross_theory.reduce(n, result, params);
        if (cross_status != BR_FAILED) {
            rule = symbol("arena.cross-theory");
            return cross_status;
        }
        auto* decl = arena.get_decl(n);
        rule = decl->get_name();
        auto certified = [&](certified_rewriter_plugin* plugin, bool equality) {
            if (!plugin) return BR_FAILED;
            auto mark = arena.mark();
            auto status = equality ? plugin->reduce_eq(arena.arg(n, 0), arena.arg(n, 1), result, rule)
                                   : plugin->reduce(n, result, rule);
            if (status == BR_FAILED) arena.rollback(mark);
            return status;
        };
        if (b.is_basic(n, OP_EQ)) {
            auto status = certified(get_certified_plugin(arena.get_sort(arena.arg(n, 0))->get_family_id()), true);
            if (status != BR_FAILED) return status;
        }
        auto status = certified(get_certified_plugin(decl->get_family_id()), false);
        if (status != BR_FAILED) return status;
        rule = decl->get_name();
        if (b.is_basic(n, OP_EQ)) {
            auto lhs = arena.arg(n, 0), rhs = arena.arg(n, 1);
            if (auto* theory = get_plugin(arena.get_sort(lhs)->get_family_id())) {
                auto status = theory->reduce_eq(lhs, rhs, result);
                if (status != BR_FAILED) return status;
            }
        }
        auto* plugin = get_plugin(decl->get_family_id());
        return plugin ? plugin->reduce(n, result) : BR_FAILED;
    }
    void update_basic() {
        params_ref basic(params);
        basic.set_bool("flat", flat_and_or);
        basic.set_bool("sort_eq", order_eq);
        get_plugin(manager.get_basic_family_id())->updt_params(basic);
    }
    void updt_params(params_ref const& p) {
        params.append(p);
        b.updt_params(params);
        for (auto* plugin : plugins) if (plugin) plugin->updt_params(params);
        for (auto* plugin : certified_plugins) if (plugin) plugin->updt_params(params);
        update_basic();
    }
    bool flat_assoc(func_decl* f) const {
        if (app_reduce) return false;
        if (!poly_rewriter_params(params).flat()) return false;
        auto fid = f->get_family_id();
        auto k = f->get_decl_kind();
        if (fid == manager.get_basic_family_id()) return k == OP_AND || k == OP_OR;
        if (fid == b.arith.get_family_id()) return k == OP_ADD;
        if (fid == b.bv.get_family_id()) return k == OP_BADD || k == OP_BOR || k == OP_BAND || k == OP_BXOR;
        return false;
    }
    void step(unsigned& steps) {
        if (app_reduce) { ++steps; return; }
        rewriter_params p(params);
        if (memory::get_allocation_size() > megabytes_to_bytes(p.max_memory()))
            throw rewriter_exception(Z3_MAX_MEMORY_MSG);
        if (steps == ~0u || ++steps > p.max_steps()) throw rewriter_exception(Z3_MAX_STEPS_MSG);
    }
    node_id reduce_quantifier(node_id n, proof_trace* trace, unsigned& reason) {
        arena_der_rewriter binder(b);
        bool lambda = is_lambda(arena.get_quantifier_template(n));
        auto result = lambda ? binder.reduce_lambda(n) :
            binder.eliminate_unused(n, params.get_bool("ignore_patterns_on_ground_qbody", true));
        if (trace && result != n)
            reason = trace->transitivity(reason, trace->add(lambda ? proof_trace::kind::rewrite : proof_trace::kind::eliminate, n, result));
        if (rewriter_params(params).enable_der() && arena.get_kind(result) == AST_QUANTIFIER &&
            !is_lambda(arena.get_quantifier_template(result)) && !arena.num_patterns(result)) {
            auto mark = arena.mark();
            node_id output;
            symbol rule;
            if (reduce(result, output, rule) != BR_FAILED && !b.equal(result, output)) {
                if (trace) reason = trace->transitivity(reason, trace->rewrite(result, output, rule));
                result = output;
            }
            else arena.rollback(mark);
        }
        return result;
    }
    expr_ref mk_app(func_decl* f, unsigned count, expr* const* args) {
        check_state();
        transaction scope(arena);
        prepare_plugins();
        sbuffer<node_id, 3> children;
        for (unsigned i = 0; i < count; ++i) children.push_back(bridge.import_expr(args[i]));
        if (!count && f->get_family_id() == manager.get_basic_family_id()) {
            auto k = f->get_decl_kind();
            if (k == OP_AND || k == OP_OR || k == OP_XOR || k == OP_DISTINCT)
                return bridge.export_expr(b.boolean(k == OP_AND || k == OP_DISTINCT));
        }
        auto input = b.mk_app(f, {count, children.data()});
        node_id output;
        symbol rule;
        auto status = reduce(input, output, rule);
        check_state();
        return bridge.export_expr(status == BR_FAILED ? input : output);
    }
};

struct arena_rewriter::imp::ast_rewriter {
    static constexpr unsigned unbounded = ~0u;
    struct cached {
        expr_ref source, result;
        proof_ref proof;
        expr_dependency_ref dependency;
        cached(ast_manager& m, expr* s, expr* r, ::proof* p, expr_dependency* d):
            source(s, m), result(r, m), proof(p, m), dependency(d, m) {}
    };
    struct value { node_id node; unsigned reason = proof_trace::none; expr_dependency* dependency = nullptr; };
    struct key {
        node_id node;
        unsigned scope, depth;
        bool annotation;
        bool operator==(key const&) const = default;
    };
    struct key_hash {
        size_t operator()(key const& k) const {
            size_t h = k.node.index;
            h ^= k.scope + 0x9e3779b9u + (h << 6) + (h >> 2);
            h ^= k.depth + 0x9e3779b9u + (h << 6) + (h >> 2);
            return h ^ static_cast<unsigned>(k.annotation);
        }
    };
    imp& config;
    std::unordered_map<expr*, cached> cache;
    vector<expr*> cache_trail;
    expr_ref_vector binding_context;
    std::unordered_map<expr*, cached> substitution_context;
    bool proof_mode;
    bool invalidated = true;
    unsigned steps = 0;
    explicit ast_rewriter(imp& config): config(config), binding_context(config.manager),
        proof_mode(config.manager.proofs_enabled()) {}
    unsigned get_cache_size() const { return static_cast<unsigned>(cache.size()); }
    unsigned get_num_steps() const { return steps; }
    void reset() { steps = 0; }
    void invalidate() { invalidated = true; reset(); }
    bool same_context(bool proofs, unsigned count, expr* const* args) const {
        if (invalidated || proofs != proof_mode || count != binding_context.size()) return false;
        for (unsigned i = 0; i < count; ++i)
            if (binding_context.get(i) != args[i]) return false;
        auto* substitution = config.substitution;
        if (substitution_context.size() != (substitution ? substitution->size() : 0)) return false;
        for (auto const& [source, previous] : substitution_context) {
            expr* result = nullptr;
            proof* justification = nullptr;
            expr_dependency* dependency = nullptr;
            if (!substitution->find(source, result, justification, dependency) ||
                result != previous.result || justification != previous.proof || dependency != previous.dependency)
                return false;
        }
        return true;
    }
    void synchronize(bool proofs, unsigned count, expr* const* args) {
        if (same_context(proofs, count, args)) return;
        invalidated = true;
        cache.clear();
        cache_trail.reset();
        binding_context.reset();
        binding_context.append(count, args);
        substitution_context.clear();
        if (config.substitution)
            for (auto const& entry : config.substitution->sub()) {
                expr* result = nullptr;
                proof* justification = nullptr;
                expr_dependency* dependency = nullptr;
                config.substitution->find(entry.m_key, result, justification, dependency);
                substitution_context.emplace(entry.m_key, cached(config.manager, entry.m_key, result, justification, dependency));
            }
        proof_mode = proofs;
        invalidated = false;
    }
    void rollback_cache(unsigned mark) {
        while (cache_trail.size() > mark) {
            cache.erase(cache_trail.back());
            cache_trail.pop_back();
        }
    }

    struct normalization {
        ast_rewriter& owner;
        imp& config;
        rewrite_arena& a;
        rewrite_builder& b;
        proof_trace trace;
        bool proofs;
        struct substitution { node_id source, result; proof* justification; expr_dependency* dependency; };
        struct prepared { node_id result; proof* justification; expr_dependency* dependency; };
        vector<substitution> substitutions;
        sbuffer<node_id, 3> bindings;
        u_map<prepared> ready;
        u64_map<node_id> shifted;
        expr_dependency_ref_vector dependency_pins;
        std::unordered_map<key, value, key_hash> memo;
        node_set shared;
        node_set const* previous_shared;

        normalization(ast_rewriter& owner, bool proofs): owner(owner), config(owner.config), a(config.arena),
            b(config.b), trace(config.manager, config.bridge), proofs(proofs), dependency_pins(config.manager),
            previous_shared(b.exchange_shared(&shared)) {}
        ~normalization() { b.exchange_shared(previous_shared); }
        expr_dependency* join(expr_dependency* first, expr_dependency* second) {
            if (!first) return second;
            if (!second || first == second) return first;
            auto* result = b.m.mk_join(first, second);
            dependency_pins.push_back(result);
            return result;
        }
        void prepare(unsigned count, expr* const* args, bool reuse_cache = true) {
            for (unsigned i = 0; i < config.bridge.num_imported(); ++i) {
                auto it = config.query_uses.find(config.bridge.original(i));
                if (it != config.query_uses.end() && it->second > 1)
                    shared.insert(config.bridge.imported_node(i));
            }
            for (unsigned i = 0; i < count; ++i)
                bindings.push_back(args[i] ? config.bridge.import_expr(args[i]) : node_id{});
            if (config.substitution)
                for (auto const& entry : config.substitution->sub()) {
                    auto source = config.bridge.import_expr(entry.m_key);
                    auto result = config.bridge.import_expr(entry.m_value);
                    expr* ignored = nullptr;
                    proof* proof = nullptr;
                    expr_dependency* dependency = nullptr;
                    config.substitution->find(entry.m_key, ignored, proof, dependency);
                    substitutions.push_back({source, result, proof, dependency});
                }
            if (!reuse_cache) return;
            unsigned imported = config.bridge.num_imported();
            for (unsigned i = 0; i < imported; ++i) {
                auto node = config.bridge.imported_node(i);
                auto it = owner.cache.find(config.bridge.original(i));
                if (it == owner.cache.end()) continue;
                auto result = config.bridge.import_expr(it->second.result);
                if (!b.can_flatten(node)) shared.insert(result);
                ready.insert(node.index, {result, it->second.proof, it->second.dependency});
            }
        }
        bool substitute(key const& request, value& result) {
            for (auto const& entry : substitutions)
                if (request.node == entry.source || b.equal(request.node, entry.source)) {
                    result = {entry.result};
                    if (!request.annotation) {
                        result.dependency = entry.dependency;
                        config.used_dependencies = b.m.mk_join(config.used_dependencies, entry.dependency);
                    }
                    if (proofs) {
                        result.reason = trace.given(entry.justification);
                        if (result.reason == proof_trace::none && request.node != result.node)
                            result.reason = trace.rewrite(request.node, result.node);
                    }
                    return true;
                }
            return false;
        }
        value normalize(node_id root, bool annotation = false) {
            struct frame {
                key request;
                unsigned base, next = 0, prefix = proof_trace::none;
                expr_dependency* dependency = nullptr;
                enum { enter, children, revisit } state = enter;
            };
            vector<frame> todo;
            vector<value> values;
            auto push = [&](key const& request) { todo.push_back({request, values.size()}); };
            auto finish = [&](value result) {
                auto const& f = todo.back();
                if (!b.can_flatten(f.request.node)) shared.insert(result.node);
                for (unsigned i = f.base; i < values.size(); ++i)
                    result.dependency = join(result.dependency, values[i].dependency);
                result.dependency = join(f.dependency, result.dependency);
                memo.emplace(f.request, result);
                unsigned base = f.base;
                todo.pop_back();
                values.shrink(base);
                values.push_back(result);
            };
            push({root, 0, unbounded, annotation});
            while (!todo.empty()) {
                if (!b.m.limit().inc()) throw rewriter_exception(Z3_CANCELED_MSG);
                auto& f = todo.back();
                auto request = f.request;
                auto source = request.node;
                auto kind = a.get_kind(source);
                if (f.state == frame::enter) {
                    value result;
                    if (substitute(request, result)) { finish(result); continue; }
                    auto it = memo.find(request);
                    if (it != memo.end()) { finish(it->second); continue; }
                    prepared cached;
                    if (!request.annotation && (bindings.empty() || !request.scope) &&
                        request.depth == unbounded && ready.find(source.index, cached)) {
                        config.used_dependencies = b.m.mk_join(config.used_dependencies, cached.dependency);
                        finish({cached.result, proofs ? trace.given(cached.justification) : proof_trace::none, cached.dependency});
                        continue;
                    }
                    if (!request.depth) { finish({source}); continue; }
                    if (kind == AST_VAR) {
                        auto result = source;
                        unsigned index = a.get_var_index(source);
                        if (!request.annotation && index >= request.scope && index - request.scope < bindings.size()) {
                            unsigned slot = bindings.size() - (index - request.scope) - 1;
                            auto binding = bindings[slot];
                            if (binding != node_id{}) {
                                uint64_t k = (uint64_t(slot) << 32) | request.scope;
                                if (!shifted.find(k, result)) {
                                    result = arena_der_rewriter(b).shift_vars(binding, request.scope);
                                    shifted.insert(k, result);
                                }
                            }
                        }
                        finish({result});
                        continue;
                    }
                    if (!request.annotation) config.step(owner.steps);
                    // Preserve certified signatures before arithmetic and binder normalization.
                    if (!request.annotation && !config.app_reduce && kind == AST_APP && b.is_basic(source, OP_EQ)) {
                        auto family = a.get_sort(a.arg(source, 0))->get_family_id();
                        if (auto* plugin = config.get_certified_plugin(family)) {
                            auto mark = a.mark();
                            node_id candidate;
                            symbol rule;
                            auto status = plugin->reduce_eq_pre(a.arg(source, 0), a.arg(source, 1), candidate, rule);
                            if (status == BR_FAILED || b.equal(source, candidate))
                                a.rollback(mark);
                            else {
                                unsigned reason = proofs ? trace.rewrite(source, candidate, rule) : proof_trace::none;
                                if (status == BR_DONE) { finish({candidate, reason}); continue; }
                                f.prefix = reason;
                                f.state = frame::revisit;
                                push({candidate, request.scope,
                                      status == BR_REWRITE_FULL ? unbounded : static_cast<unsigned>(status) + 1, false});
                                continue;
                            }
                        }
                    }
                    f.state = frame::children;
                }
                if (f.state == frame::revisit) {
                    auto result = values[f.base];
                    if (proofs) result.reason = trace.transitivity(f.prefix, result.reason);
                    finish(result);
                    continue;
                }
                unsigned count = a.num_args(source);
                if (f.next < count) {
                    unsigned index = f.next++;
                    bool annotation_child = request.annotation || (kind == AST_QUANTIFIER && index && !config.app_reduce &&
                        !rewriter_params(config.params).rewrite_patterns());
                    unsigned scope = request.scope;
                    if (kind == AST_QUANTIFIER) {
                        if (scope > unbounded - a.num_decls(source)) throw std::overflow_error("arena binder depth overflow");
                        scope += a.num_decls(source);
                    }
                    unsigned depth = annotation_child || request.depth == unbounded ? unbounded : request.depth - 1;
                    push({a.arg(source, index), scope, depth, annotation_child});
                    continue;
                }
                if (config.app_reduce && kind == AST_QUANTIFIER && !proofs) {
                    bool changed = false;
                    for (unsigned i = 0; i < count; ++i)
                        changed |= values[f.base + i].node != a.arg(source, i);
                    if (!changed) { finish({source}); continue; }
                }
                sbuffer<node_id, 3> args;
                sbuffer<unsigned, 3> reasons;
                unsigned patterns = kind == AST_QUANTIFIER ? a.num_patterns(source) : 0;
                unsigned kept_patterns = 0;
                bool changed = false;
                for (unsigned i = 0; i < count; ++i) {
                    auto v = values[f.base + i];
                    changed |= v.node != a.arg(source, i);
                    if (kind == AST_QUANTIFIER && i) {
                        if ((i <= patterns || config.app_reduce) &&
                            !b.is(v.node, pattern_family_id, OP_PATTERN)) { changed = true; continue; }
                        if (i <= patterns) ++kept_patterns;
                    }
                    args.push_back(v.node);
                    reasons.push_back(v.reason);
                }
                node_id current = source;
                if (changed) current = kind == AST_QUANTIFIER ?
                    a.rebuild_quantifier(source, args.size(), args.data(), kept_patterns) :
                    b.mk_app(a.get_decl(source), args);
                unsigned prefix = proof_trace::none;
                if (proofs && changed) {
                    if (kind == AST_APP)
                        prefix = trace.add(proof_trace::kind::congruence, source, current, reasons.size(), reasons.data());
                    else {
                        unsigned body = reasons[0];
                        prefix = trace.add(proof_trace::kind::quantifier, source, current, 1, &body);
                    }
                }
                if (request.annotation || (config.app_reduce && kind == AST_QUANTIFIER)) {
                    finish({current, prefix}); continue;
                }
                if (kind == AST_QUANTIFIER) {
                    auto result = config.reduce_quantifier(current, proofs ? &trace : nullptr, prefix);
                    finish({result, prefix});
                    continue;
                }
                if (config.flat_assoc(a.get_decl(current))) {
                    sbuffer<node_id, 3> flat, pending;
                    for (unsigned i = args.size(); i-- > 0;) pending.push_back(args[i]);
                    while (!pending.empty()) {
                        if (!b.m.limit().inc()) throw rewriter_exception(Z3_CANCELED_MSG);
                        auto child = pending.back(); pending.pop_back();
                        if (a.get_kind(child) == AST_APP && a.get_decl(child) == a.get_decl(current) &&
                            b.can_flatten(child))
                            for (unsigned i = a.num_args(child); i-- > 0;) pending.push_back(a.arg(child, i));
                        else flat.push_back(child);
                    }
                    bool flattened = flat.size() != args.size();
                    for (unsigned i = 0; !flattened && i < args.size(); ++i) flattened |= flat[i] != args[i];
                    if (flattened) {
                        auto result = b.mk_app(a.get_decl(current), flat);
                        if (proofs) prefix = trace.transitivity(prefix, trace.rewrite(current, result));
                        current = result;
                    }
                }
                auto mark = a.mark();
                node_id candidate;
                symbol rule;
                unsigned justification = proof_trace::none;
                auto status = config.reduce(current, candidate, rule, proofs ? &trace : nullptr, &justification);
                if (status == BR_FAILED || b.equal(current, candidate)) {
                    a.rollback(mark);
                    finish({current, prefix});
                    continue;
                }
                if (proofs) prefix = trace.transitivity(prefix, justification == proof_trace::none ?
                    trace.rewrite(current, candidate, rule) : justification);
                if (status == BR_DONE) { finish({candidate, prefix}); continue; }
                f.prefix = prefix;
                f.state = frame::revisit;
                for (unsigned i = f.base; i < values.size(); ++i)
                    f.dependency = join(f.dependency, values[i].dependency);
                unsigned base = f.base;
                values.shrink(base);
                push({candidate, request.scope,
                      status == BR_REWRITE_FULL ? unbounded : static_cast<unsigned>(status) + 1, false});
            }
            return values[0];
        }
    };

    void run(expr* term, expr_ref& result, proof_ref& pr, bool proofs, unsigned count = 0, expr* const* args = nullptr) {
        config.check_state();
        expr_ref input(term, config.manager);
        steps = 0;
        if (!config.manager.limit().inc()) throw rewriter_exception(Z3_CANCELED_MSG);
        transaction scope(config.arena);
        config.prepare_plugins();
        synchronize(proofs, count, args);
        struct cache_scope {
            ast_rewriter& owner;
            unsigned mark;
            bool committed = false;
            ~cache_scope() { if (!committed) owner.rollback_cache(mark); }
        } updates{*this, cache_trail.size()};
        auto it = cache.find(term);
        if (!config.app_reduce && it != cache.end()) {
            config.used_dependencies = config.manager.mk_join(config.used_dependencies, it->second.dependency);
            result = it->second.result;
            pr = it->second.proof;
            if (proofs && !pr) pr = config.manager.mk_reflexivity(input);
            updates.committed = true;
            return;
        }
        auto root = config.bridge.import_expr(input);
        config.arena.add_root(root);
        node_set app_cache;
        if (config.app_reduce) {
            // Discount import pins before callback/proof ASTs add references.
            for (unsigned i = 0; i < config.bridge.num_imported(); ++i) {
                auto* source = config.bridge.original(i);
                unsigned pins = 2 + static_cast<unsigned>(is_quantifier(source));
                if (source != input.get() &&
                    (is_quantifier(source) || (is_app(source) && to_app(source)->get_num_args())) &&
                    source->get_ref_count() > pins + 1)
                    app_cache.insert(config.bridge.imported_node(i));
            }
        }
        normalization work(*this, proofs);
        work.prepare(count, args);
        if (config.app_reduce) work.ready.erase(root.index);
        unsigned imported = config.bridge.num_imported();
        auto normalized = work.normalize(root);
        config.check_state();
        expr_ref output = config.bridge.export_expr(normalized.node);
        proof_ref proof = proofs ? work.trace.extract(normalized.reason) : proof_ref(config.manager);
        if (proofs && !proof) proof = config.manager.mk_reflexivity(input);
        for (unsigned i = 0; i < imported; ++i) {
            auto* source = config.bridge.original(i);
            auto found = work.memo.find({config.bridge.imported_node(i), 0, unbounded, false});
            if (found == work.memo.end() || cache.contains(source)) continue;
            unsigned pins = 1 + 2 * static_cast<unsigned>(source == input.get());
            if (config.app_reduce) {
                if (!app_cache.contains(config.bridge.imported_node(i))) continue;
            }
            else if (!rewriter_params(config.params).cache_all() && source->get_ref_count() <= pins + 1) continue;
            expr_ref cached_result = config.bridge.export_expr(found->second.node);
            proof_ref cached_proof = proofs ? work.trace.extract(found->second.reason) : proof_ref(config.manager);
            cache_trail.push_back(source);
            try {
                cache.emplace(source, cached(config.manager, source, cached_result, cached_proof, found->second.dependency));
            }
            catch (...) { cache_trail.pop_back(); throw; }
        }
        result = output;
        pr = proof;
        updates.committed = true;
    }
    void operator()(expr* term, expr_ref& result, proof_ref& pr) { run(term, result, pr, config.manager.proofs_enabled()); }
    expr_ref operator()(expr* term, unsigned count, expr* const* args) {
        expr_ref result(config.manager);
        proof_ref proof(config.manager);
        run(term, result, proof, false, count, args);
        return result;
    }
    bool reduce_quantifier(quantifier* q, expr* body, expr* const* patterns, expr* const* no_patterns,
                           expr_ref& result, proof_ref& pr) {
        config.check_state();
        transaction scope(config.arena);
        config.prepare_plugins();
        auto original = config.bridge.import_expr(q);
        sbuffer<node_id, 3> args;
        args.push_back(config.bridge.import_expr(body));
        for (unsigned i = 0; i < q->get_num_patterns(); ++i) args.push_back(config.bridge.import_expr(patterns[i]));
        for (unsigned i = 0; i < q->get_num_no_patterns(); ++i) args.push_back(config.bridge.import_expr(no_patterns[i]));
        normalization work(*this, config.manager.proofs_enabled());
        work.prepare(0, nullptr, false);
        for (unsigned i = 1; i < args.size(); ++i) args[i] = work.normalize(args[i], true).node;
        bool changed = false;
        for (unsigned i = 0; i < args.size(); ++i) changed |= args[i] != config.arena.arg(original, i);
        auto current = changed ? config.arena.rebuild_quantifier(original, args.size(), args.data(), q->get_num_patterns()) : original;
        unsigned reason = work.proofs && changed ? work.trace.rewrite(original, current) : proof_trace::none;
        auto reduced = config.reduce_quantifier(current, work.proofs ? &work.trace : nullptr, reason);
        config.check_state();
        expr_ref output = config.bridge.export_expr(reduced);
        proof_ref proof = work.proofs ? work.trace.extract(reason) : proof_ref(config.manager);
        result = output;
        pr = proof;
        return true;
    }
};

arena_rewriter::imp::~imp() = default;
arena_rewriter::imp::ast_rewriter& arena_rewriter::imp::ast() {
    if (!ast_backend) ast_backend = alloc(ast_rewriter, *this);
    return *ast_backend;
}
void arena_rewriter::imp::reset_cache() { if (ast_backend) ast_backend->invalidate(); }
arena_rewriter::arena_rewriter(ast_manager& m, params_ref const& params):
    m_owned_arena(alloc(rewrite_arena, m)), m_imp(alloc(imp, *m_owned_arena, params)) {
    m_owned_arena->set_statistics(&m_imp->counters);
}
arena_rewriter::arena_rewriter(ast_manager& m, app_policy, app_rewriter::reducer reduce):
    m_owned_arena(alloc(rewrite_arena, m)), m_imp(alloc(imp, *m_owned_arena, params_ref(), std::move(reduce))) {
    m_owned_arena->set_statistics(&m_imp->counters);
}
arena_rewriter::arena_rewriter(rewrite_arena& arena, params_ref const& params): m_imp(alloc(imp, arena, params)) {}
arena_rewriter::~arena_rewriter() = default;
bool arena_rewriter::reduce_node(node_id n, node_id& result, symbol& rule) { return m_imp->reduce(n, result, rule) != BR_FAILED; }
void arena_rewriter::prepare_plugins() { m_imp->prepare_plugins(); }
void arena_rewriter::check_state() const { m_imp->check_state(); }
query_lookahead::result arena_rewriter::lookahead_query(std::function<void()> const& step, unsigned_vector const& frozen) {
    check_state();
    auto result = query_lookahead::run(m_imp->b, m_imp->params,
        [&](family_id family) { return m_imp->get_plugin(family); },
        [&](std::function<void()> const& charge) { normalize_query(charge); }, step, frozen);
    check_state();
    return result;
}
void arena_rewriter::normalize_query(std::function<void()> const& step,
                                     std::function<bool(node_id)> const& extra) {
    check_state();
    auto& a = m_imp->arena;
    node_set known, queued, swept;
    vector<node_id> queue;
    auto enqueue = [&](node_id n) {
        n = a.find(n);
        if (!queued.contains(n)) { queued.insert(n); queue.push_back(n); }
    };
    auto cone = [&](node_id root, bool completion) {
        struct frame { node_id n; unsigned next = 0; };
        vector<frame> todo;
        if (!completion && known.contains(root)) return;
        node_set local;
        auto& seen = completion ? swept : local;
        if (seen.contains(root)) return;
        todo.push_back({root});
        while (!todo.empty()) {
            if (!m().limit().inc()) throw rewriter_exception(Z3_CANCELED_MSG);
            auto& f = todo.back();
            if (f.next < a.num_args(f.n)) {
                auto child = a.arg(f.n, f.next++);
                if (!seen.contains(child) && (completion || !known.contains(child))) todo.push_back({child});
            }
            else {
                seen.insert(f.n);
                known.insert(f.n);
                enqueue(f.n);
                todo.pop_back();
            }
        }
    };
    bool changed;
    do {
        // A whole-cone completion sweep catches context-dependent guards too.
        node_set roots;
        for (unsigned i = 0; i < a.num_root_slots(); ++i) {
            auto root = a.root(i);
            if (root != node_id{} && !roots.contains(root)) { roots.insert(root); cone(root, true); }
        }
        changed = false;
        for (unsigned next = 0; next < queue.size(); ++next) {
            auto n = queue[next];
            queued.erase(n);
            if (a.is_replaced(n) || !a.query_uses(n)) continue;
            auto parents = a.parents(n);
            auto mark = a.mark();
            node_id result;
            symbol rule;
            bool rewritten = reduce_node(n, result, rule) && !m_imp->b.equal(n, result);
            if (rewritten) {
                step();
                a.replace(n, result, rule);
            }
            else {
                a.rollback(mark);
                rewritten = extra && extra(n);
            }
            if (!rewritten) continue;
            changed = true;
            cone(a.find(n), false);
            for (auto parent : parents)
                if (!a.is_replaced(parent) && a.query_uses(parent)) enqueue(parent);
        }
        queue.reset();
        swept = node_set();
        check_state();
    } while (changed);
}
void arena_rewriter::register_plugin(rewriter_plugin* p) { m_imp->register_plugin(p); }
void arena_rewriter::register_certified_plugin(certified_rewriter_plugin* p) { m_imp->register_certified_plugin(p); }
void arena_rewriter::updt_params(params_ref const& params) { m_imp->reset_cache(); m_imp->updt_params(params); }
void arena_rewriter::set_query_roots(unsigned count, expr* const* roots) {
    m_imp->reset_cache();
    m_imp->query_roots.reset();
    m_imp->query_uses.clear();
    ptr_vector<expr> pending;
    auto visit = [&](expr* e) {
        if (++m_imp->query_uses[e] == 1) pending.push_back(e);
    };
    for (unsigned i = 0; i < count; ++i) {
        m_imp->query_roots.push_back(roots[i]);
        visit(roots[i]);
    }
    while (!pending.empty()) {
        if (!m().limit().inc()) throw rewriter_exception(Z3_CANCELED_MSG);
        auto* e = pending.back(); pending.pop_back();
        if (is_app(e)) for (auto* arg : *to_app(e)) visit(arg);
        else if (is_quantifier(e)) {
            auto* q = to_quantifier(e);
            visit(q->get_expr());
            for (unsigned i = 0; i < q->get_num_patterns(); ++i) visit(q->get_pattern(i));
            for (unsigned i = 0; i < q->get_num_no_patterns(); ++i) visit(q->get_no_pattern(i));
        }
    }
}
ast_manager& arena_rewriter::m() const { return m_imp->manager; }
void arena_rewriter::get_param_descrs(param_descrs& r) {
    bool_rewriter_params::collect_param_descrs(r);
    poly_rewriter_params::collect_param_descrs(r);
    arith_rewriter_params::collect_param_descrs(r);
    bv_rewriter_params::collect_param_descrs(r);
    fpa_rewriter_params::collect_param_descrs(r);
    array_rewriter_params::collect_param_descrs(r);
    seq_rewriter_params::collect_param_descrs(r);
    rewriter_params::collect_param_descrs(r);
    r.insert("arena_hash_consing", CPK_BOOL, "reuse exact construction signatures for arena-built applications and variables", "false");
    r.insert("arena_check", CPK_BOOL, "independently check arena query reachability and clean current versions", "false");
    r.insert("arena_dag_aware", CPK_BOOL, "preserve shared associative children; disable for legacy flattening policy", "true");
    r.insert("arena_lookahead", CPK_BOOL, "try bounded result-local arena BV alternatives", "false");
    r.insert("arena_lookahead_max_candidates", CPK_UINT, "maximum alternatives per arena node", "4");
    r.insert("arena_lookahead_max_steps", CPK_UINT, "maximum normalization visits per lookahead trial", "64");
    r.insert("arena_lookahead_max_nodes", CPK_UINT, "maximum additional live arena nodes per trial", "256");
    r.insert("arena_lookahead_max_depth", CPK_UINT, "maximum new-node nesting and rewrite depth per trial", "16");
    r.insert("arena_query_lookahead", CPK_BOOL, "enable whole-query result/user chains in arena-pipeline (suppresses local lookahead)", "false");
    r.insert("arena_query_lookahead_max_trials", CPK_UINT, "maximum whole-query candidate probes per pipeline call", "128");
    r.insert("arena_query_lookahead_max_depth", CPK_UINT, "maximum whole-query candidate chain length (capped at 16)", "2");
    r.insert("arena_query_lookahead_max_query_nodes", CPK_UINT, "maximum live/retained node entries in whole-query lookahead snapshots", "4096");
}
void arena_rewriter::set_flat_and_or(bool f) { m_imp->reset_cache(); m_imp->flat_and_or = f; m_imp->update_basic(); }
void arena_rewriter::set_order_eq(bool f) { m_imp->reset_cache(); m_imp->order_eq = f; m_imp->update_basic(); }
unsigned arena_rewriter::get_cache_size() const { return m_imp->ast_backend ? m_imp->ast_backend->get_cache_size() : 0; }
unsigned arena_rewriter::get_num_steps() const { return m_imp->ast_backend ? m_imp->ast_backend->get_num_steps() : 0; }
void arena_rewriter::collect_statistics(::statistics& st) const {
    m_imp->lookahead.collect_statistics(st);
    auto const& c = m_imp->counters;
    auto add = [&](char const* name, uint64_t value) { st.update(name, static_cast<double>(value)); };
    add("arena.allocations", c.allocations);
    add("arena.peak-nodes", c.peak_nodes);
    add("arena.peak-query-nodes", c.peak_query_nodes);
    add("arena.peak-undo-bytes", c.peak_undo_bytes);
    add("arena.peak-history-bytes", c.peak_history_bytes);
    add("arena.ancestor-visits", c.ancestor_visits);
    add("arena.child-version-entries", c.child_version_entries);
    add("arena.snapshots", c.snapshots);
    add("arena.comparison-pairs", c.comparison_pairs);
    add("arena.normalization-visits", c.normalization_visits);
}
void arena_rewriter::reset_statistics() { m_imp->lookahead.reset_statistics(); m_imp->counters = {}; }
void arena_rewriter::operator()(expr_ref& term) { expr_ref result(m()); operator()(term, result); term = result; }
void arena_rewriter::operator()(expr* term, expr_ref& result) { proof_ref proof(m()); operator()(term, result, proof); }
void arena_rewriter::operator()(expr* term, expr_ref& result, proof_ref& pr) {
    expr_ref input(term, m());
    try { m_imp->ast()(input, result, pr); check_state(); }
    catch (...) {
        check_state();
        result = input;
        pr = nullptr;
        if (!m().inc()) return;
        throw;
    }
}
expr_ref arena_rewriter::operator()(expr* n, unsigned count, expr* const* bindings) {
    auto result = m_imp->ast()(n, count, bindings);
    check_state();
    return result;
}
expr_ref arena_rewriter::mk_app(func_decl* f, unsigned count, expr* const* args) {
    auto result = m_imp->mk_app(f, count, args);
    check_state();
    return result;
}
expr_ref arena_rewriter::mk_eq(expr* a, expr* b) {
    sort* sorts[] = {a->get_sort(), b->get_sort()};
    func_decl_ref equality(m().mk_func_decl(m().get_basic_family_id(), OP_EQ, 0, nullptr, 2, sorts), m());
    expr* args[] = {a, b};
    return mk_app(equality, 2, args);
}
bool arena_rewriter::reduce_quantifier(quantifier* q, expr* body, expr* const* patterns,
        expr* const* no_patterns, expr_ref& result, proof_ref& pr) {
    bool reduced = m_imp->ast().reduce_quantifier(q, body, patterns, no_patterns, result, pr);
    check_state();
    return reduced;
}
void arena_rewriter::cleanup() {
    m_imp->ast_backend = nullptr;
    m_imp->substitution = nullptr;
    m_imp->used_dependencies = nullptr;
    m_imp->flat_and_or = false;
    m_imp->order_eq = false;
    m_imp->update_basic();
}
void arena_rewriter::reset() {
    if (m_imp->ast_backend) m_imp->ast_backend->reset();
    m_imp->substitution = nullptr;
}
void arena_rewriter::set_substitution(expr_substitution* s) { m_imp->substitution = s; }
expr_dependency* arena_rewriter::get_used_dependencies() { return m_imp->used_dependencies.get(); }
void arena_rewriter::reset_used_dependencies() {
    if (!get_used_dependencies()) return;
    m_imp->used_dependencies = nullptr;
}

app_rewriter::app_rewriter(ast_manager& m, reducer reduce): m_proofs(m.proofs_enabled()) {
    if (!reduce) throw std::invalid_argument("arena application reducer is empty");
    m_rewriter = alloc(arena_rewriter, m, arena_rewriter::app_policy{}, std::move(reduce));
}
app_rewriter::~app_rewriter() = default;
ast_manager& app_rewriter::m() const { return m_rewriter->m(); }
unsigned app_rewriter::get_num_steps() const { return m_rewriter->get_num_steps(); }
unsigned app_rewriter::get_cache_size() const { return m_rewriter->get_cache_size(); }
void app_rewriter::operator()(expr* term, expr_ref& result, proof_ref& pr) {
    pr = nullptr;
    m_rewriter->m_imp->ast().run(term, result, pr, m_proofs);
}
void app_rewriter::operator()(expr* term, expr_ref& result) {
    proof_ref pr(m());
    operator()(term, result, pr);
}
void app_rewriter::reset() { m_rewriter->m_imp->ast_backend = nullptr; }

}
