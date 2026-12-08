/*++
Copyright (c) 2026 Microsoft Corporation

--*/
#include "ast/arena/arena_rewriter.h"
#include "ast/arena/basic_rewriter.h"
#include "ast/arena/arith_rewriter.h"
#include "ast/arena/array_rewriter.h"
#include "ast/arena/quantifier_rewriter.h"
#include "ast/arena/bv_rewriter.h"
#include "ast/arena/certified_basic_rewriter.h"
#include "ast/arena/certified_arith_rewriter.h"
#include "ast/arena/certified_bv_rewriter.h"
#include "ast/arena/rewrite_arena_bridge.h"
#include "ast/expr_substitution.h"
#include "ast/rewriter/expr_safe_replace.h"
#include "ast/ast_util.h"
#include "ast/rewriter/var_subst.h"
#include "params/arith_rewriter_params.hpp"
#include "params/array_rewriter_params.hpp"
#include "params/bool_rewriter_params.hpp"
#include "params/bv_rewriter_params.hpp"
#include "params/poly_rewriter_params.hpp"
#include "params/rewriter_params.hpp"
#include "util/scoped_ptr_vector.h"
#include <limits>
#include <stdexcept>
#include <unordered_map>

namespace arena {

struct arena_rewriter::imp {
    struct ast_rewriter;
    rewrite_arena& arena;
    ast_manager& manager;
    rewrite_builder b;
    rewrite_arena_bridge bridge;
    scoped_ptr_vector<rewriter_plugin> plugins;
    scoped_ptr_vector<certified_rewriter_plugin> certified_plugins;
    params_ref params;
    array_util arrays;
    expr_substitution* substitution = nullptr;
    expr_dependency_ref used_dependencies;
    bool flat_and_or = false;
    bool order_eq = false;
    scoped_ptr<ast_rewriter> ast_backend;
    ast_rewriter& ast();
    void reset_cache();
    ~imp();

    imp(rewrite_arena& arena, params_ref const& params):
        arena(arena), manager(arena.manager()), b(arena), bridge(arena), params(params),
        arrays(manager), used_dependencies(manager) {
        register_plugin(alloc(basic_rewriter, b, params));
        register_plugin(alloc(arith_rewriter, b, params));
        register_plugin(alloc(bv_rewriter, b, params));
        register_plugin(alloc(array_rewriter, b, params));
        register_certified_plugin(alloc(certified_basic_rewriter, b, params));
        register_certified_plugin(alloc(certified_arith_rewriter, b, params));
        register_certified_plugin(alloc(certified_bv_rewriter, b, params));
        update_basic();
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
        plugin->updt_params(params);
        if (registry.size() <= static_cast<unsigned>(family)) registry.resize(family + 1);
        registry.set(family, owned.get());
        owned.detach();
        reset_cache();
    }

    void register_plugin(rewriter_plugin* plugin) { register_plugin(plugin, plugins); }
    void register_certified_plugin(certified_rewriter_plugin* plugin) { register_plugin(plugin, certified_plugins); }

    br_status reduce(node_id n, node_id& result, symbol& rule) {
        if (b.a.get_kind(n) == AST_QUANTIFIER && rewriter_params(params).enable_der()) {
            rule = symbol("arena.der.eliminate");
            return quantifier_rewriter(b).reduce(n, result);
        }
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

    void update_basic() {
        params_ref basic(params);
        basic.set_bool("flat", flat_and_or);
        basic.set_bool("sort_eq", order_eq);
        get_plugin(manager.get_basic_family_id())->updt_params(basic);
    }

    void updt_params(params_ref const& p) {
        params.append(p);
        for (auto* plugin : plugins) if (plugin) plugin->updt_params(params);
        for (auto* plugin : certified_plugins) if (plugin) plugin->updt_params(params);
        update_basic();
    }

    bool flat_assoc(func_decl* f) const {
        if (!poly_rewriter_params(params).flat()) return false;
        auto fid = f->get_family_id();
        auto k = f->get_decl_kind();
        if (fid == manager.get_basic_family_id()) return k == OP_AND || k == OP_OR;
        if (fid == b.arith.get_family_id()) return k == OP_ADD;
        if (fid == b.bv.get_family_id()) return k == OP_BADD || k == OP_BOR || k == OP_BAND || k == OP_BXOR;
        return false;
    }

    bool cache_all_results() const { return rewriter_params(params).cache_all(); }
    bool rewrite_patterns() const { return rewriter_params(params).rewrite_patterns(); }
    bool max_steps_exceeded(unsigned steps) const {
        rewriter_params p(params);
        if (memory::get_allocation_size() > megabytes_to_bytes(p.max_memory()))
            throw rewriter_exception(Z3_MAX_MEMORY_MSG);
        return steps > p.max_steps();
    }

    bool get_subst(expr* source, expr*& result, proof*& pr) {
        expr_dependency* dependency = nullptr;
        if (!substitution || !substitution->find(source, result, pr, dependency)) return false;
        used_dependencies = manager.mk_join(used_dependencies, dependency);
        return true;
    }

    br_status reduce_app(func_decl* f, unsigned count, expr* const* args, expr_ref& result, proof_ref& pr) {
        pr = nullptr;
        if (!manager.limit().inc()) throw rewriter_exception(Z3_CANCELED_MSG);
        if (count == 0 && f->get_family_id() == manager.get_basic_family_id()) {
            auto k = f->get_decl_kind();
            if (k == OP_AND || k == OP_OR || k == OP_XOR || k == OP_DISTINCT) {
                result = manager.mk_bool_val(k == OP_AND || k == OP_DISTINCT);
                if (manager.proofs_enabled()) {
                    expr_ref source(manager.mk_app(f, 0u, nullptr), manager);
                    pr = manager.mk_rewrite(source, result, f->get_name());
                }
                return BR_DONE;
            }
        }
        // The local transaction must not publish binder- or substitution-dependent forwards.
        auto mark = arena.mark();
        br_status status = BR_FAILED;
        try {
            if (get_plugin(f->get_family_id()) || get_certified_plugin(f->get_family_id())) {
                sbuffer<node_id, 3> children;
                for (unsigned i = 0; i < count; ++i) children.push_back(bridge.import_expr(args[i]));
                auto input = arena.mk_app(f, children.size(), children.data());
                node_id output;
                symbol rule;
                status = reduce(input, output, rule);
                if (status != BR_FAILED && !b.equal(input, output)) {
                    result = bridge.export_expr(output);
                    if (manager.proofs_enabled()) {
                        arena.replace(input, output, rule);
                        pr = arena.extract_proof(input);
                    }
                }
                else status = BR_FAILED;
            }
            arena.rollback(mark);
        }
        catch (...) {
            arena.rollback(mark);
            throw;
        }
        return status;
    }

    expr_ref mk_app(func_decl* f, unsigned count, expr* const* args) {
        expr_ref result(manager);
        proof_ref pr(manager);
        if (reduce_app(f, count, args, result, pr) == BR_FAILED)
            result = manager.mk_app(f, count, args);
        return result;
    }

    bool reduce_quantifier(quantifier* q, expr* body, expr* const* patterns,
                           expr* const* no_patterns, expr_ref& result, proof_ref& pr) {
        pr = nullptr;
        expr_ref_vector pats(manager, q->get_num_patterns(), patterns);
        expr_ref_vector no_pats(manager, q->get_num_no_patterns(), no_patterns);
        if (substitution && !substitution->empty() && (!pats.empty() || !no_pats.empty())) {
            expr_safe_replace replace(manager);
            for (auto const& entry : substitution->sub()) replace.insert(entry.m_key, entry.m_value);
            replace(pats);
            replace(no_pats);
        }
        quantifier_ref updated(manager.update_quantifier(q, pats.size(), pats.data(),
                                   no_pats.size(), no_pats.data(), body), manager);
        if (is_lambda(updated)) {
            result = updated;
            if (is_ground(body)) result = arrays.mk_const_array(q->get_sort(), body);
            else if (arrays.is_select(body) && to_app(body)->get_num_args() == q->get_num_decls() + 1) {
                auto* selected = to_app(body);
                bool eta = true;
                unsigned k = q->get_num_decls();
                for (unsigned i = 0; i < k; ++i)
                    eta &= is_var(selected->get_arg(i + 1)) && to_var(selected->get_arg(i + 1))->get_idx() == k - 1 - i;
                expr_free_vars free(selected->get_arg(0));
                for (unsigned i = 0; i < k; ++i) eta &= !free.contains(i);
                if (eta) {
                    inv_var_shifter shift(manager);
                    shift(selected->get_arg(0), k, result);
                }
            }
        }
        else result = elim_unused_vars(manager, updated, params);
        if (manager.proofs_enabled()) {
            proof_ref update(manager), eliminate(manager);
            if (q != updated) update = manager.mk_rewrite(q, updated);
            if (updated.get() != result.get())
                eliminate = is_lambda(updated) ? manager.mk_rewrite(updated, result)
                                               : manager.mk_elim_unused_vars(updated, result);
            pr = manager.mk_transitivity(update, eliminate);
        }
        if (rewriter_params(params).enable_der() && is_quantifier(result) && !is_lambda(result) &&
            !to_quantifier(result)->has_patterns()) {
            auto mark = arena.mark();
            try {
                auto input = bridge.import_expr(result);
                node_id output;
                symbol rule;
                if (reduce(input, output, rule) != BR_FAILED && !b.equal(input, output)) {
                    result = bridge.export_expr(output);
                    if (manager.proofs_enabled()) {
                        arena.replace(input, output, rule);
                        proof_ref resolution = arena.extract_proof(input);
                        pr = manager.mk_transitivity(pr, resolution);
                    }
                }
                arena.rollback(mark);
            }
            catch (...) { arena.rollback(mark); throw; }
        }
        return true;
    }
};

struct arena_rewriter::imp::ast_rewriter {
    static constexpr unsigned unbounded = std::numeric_limits<unsigned>::max();
    struct key {
        expr* term;
        unsigned scope, depth;
        bool operator==(key const&) const = default;
    };
    struct key_hash {
        size_t operator()(key const& k) const {
            size_t h = std::hash<expr*>()(k.term);
            h ^= k.scope + 0x9e3779b9u + (h << 6) + (h >> 2);
            return h ^ (k.depth + 0x9e3779b9u + (h << 6) + (h >> 2));
        }
    };
    struct cached {
        expr_ref source, result;
        proof_ref proof;
        cached(ast_manager& m, expr* s, expr* r, ::proof* p): source(s, m), result(r, m), proof(p, m) {}
    };
    struct frame {
        expr_ref source;
        proof_ref prefix;
        unsigned scope, depth, base, next = 0;
        enum { enter, children, revisit } state = enter;
        bool cacheable;
        frame(ast_manager& m, expr* t, unsigned s, unsigned d, unsigned b, bool cache):
            source(t, m), prefix(m), scope(s), depth(d), base(b), cacheable(cache) {}
    };
    imp& config;
    std::unordered_map<key, cached, key_hash> cache;
    expr_ref_vector bindings;
    unsigned steps = 0;

    ast_rewriter(imp& config): config(config), bindings(config.manager) {}
    unsigned get_cache_size() const { return static_cast<unsigned>(cache.size()); }
    unsigned get_num_steps() const { return steps; }
    void reset() { cache.clear(); bindings.reset(); steps = 0; }

    void run(expr* term, expr_ref& result, proof_ref& pr, bool proofs) {
        auto& m = config.manager;
        expr_ref_vector values(m);
        proof_ref_vector reasons(m);
        vector<frame> todo;
        steps = 0;
        auto push = [&](expr* t, unsigned scope, unsigned depth) {
            bool cacheable = config.cache_all_results() || t->get_ref_count() > 1;
            todo.push_back(frame(m, t, scope, depth, values.size(), cacheable));
        };
        auto finish = [&](expr* value, proof* reason) {
            expr_ref v(value, m);
            proof_ref p(reason, m);
            auto const& f = todo.back();
            if (f.cacheable && f.depth)
                cache.emplace(key{f.source, f.scope, f.depth}, cached(m, f.source, v, p));
            unsigned base = f.base;
            todo.pop_back();
            values.shrink(base);
            reasons.shrink(base);
            values.push_back(v);
            reasons.push_back(p);
        };
        push(term, 0, unbounded);
        while (!todo.empty()) {
            auto& f = todo.back();
            auto* source = f.source.get();
            if (f.state == frame::enter) {
                if (!m.limit().inc()) throw rewriter_exception(Z3_CANCELED_MSG);
                expr* replacement = nullptr;
                proof* substitution_proof = nullptr;
                if (config.get_subst(source, replacement, substitution_proof)) {
                    proof_ref p(substitution_proof, m);
                    if (proofs && !p && source != replacement) p = m.mk_rewrite(source, replacement);
                    finish(replacement, proofs ? p.get() : nullptr);
                    continue;
                }
                auto it = cache.find(key{source, f.scope, f.depth});
                if (f.depth && it != cache.end()) {
                    finish(it->second.result, it->second.proof);
                    continue;
                }
                if (!f.depth) { finish(source, nullptr); continue; }
                if (is_var(source)) {
                    unsigned index = to_var(source)->get_idx();
                    expr_ref value(source, m);
                    if (index >= f.scope && index - f.scope < bindings.size()) {
                        auto* binding = bindings.get(bindings.size() - (index - f.scope) - 1);
                        if (binding) {
                            var_shifter shift(m);
                            shift(binding, f.scope, value);
                        }
                    }
                    finish(value, nullptr);
                    continue;
                }
                if (steps == unbounded || config.max_steps_exceeded(++steps))
                    throw rewriter_exception(Z3_MAX_STEPS_MSG);
                f.state = frame::children;
            }
            if (f.state == frame::revisit) {
                expr_ref value(values.get(f.base), m);
                proof_ref p(m);
                if (proofs) p = m.mk_transitivity(f.prefix, reasons.get(f.base));
                finish(value, p);
                continue;
            }
            unsigned count = is_app(source) ? to_app(source)->get_num_args() :
                config.rewrite_patterns() ? to_quantifier(source)->get_num_children() : 1;
            if (f.next < count) {
                expr* child = is_app(source) ? to_app(source)->get_arg(f.next++) : to_quantifier(source)->get_child(f.next++);
                unsigned scope = f.scope + (is_quantifier(source) ? to_quantifier(source)->get_num_decls() : 0);
                unsigned depth = f.depth == unbounded ? unbounded : f.depth - 1;
                push(child, scope, depth);
                continue;
            }
            expr_ref current(source, m), candidate(m);
            proof_ref prefix(m), local_proof(m);
            br_status status = BR_DONE;
            if (is_app(source)) {
                auto* app = to_app(source);
                current = m.mk_app(app->get_decl(), count, count ? values.data() + f.base : nullptr);
                if (proofs && current != source) {
                    ptr_vector<proof> premises;
                    for (unsigned i = 0; i < count; ++i)
                        if (auto* p = reasons.get(f.base + i)) premises.push_back(p);
                    prefix = m.mk_congruence(app, to_app(current), premises.size(), premises.data());
                }
                if (config.flat_assoc(app->get_decl())) {
                    ptr_vector<expr> pending, flat;
                    for (unsigned i = count; i > 0; --i) pending.push_back(values.get(f.base + i - 1));
                    while (!pending.empty()) {
                        if (!m.limit().inc()) throw rewriter_exception(Z3_CANCELED_MSG);
                        auto* child = pending.back();
                        pending.pop_back();
                        if (is_app(child) && to_app(child)->get_decl() == app->get_decl()) {
                            for (unsigned i = to_app(child)->get_num_args(); i > 0; --i)
                                pending.push_back(to_app(child)->get_arg(i - 1));
                        }
                        else flat.push_back(child);
                    }
                    expr_ref flattened(m.mk_app(app->get_decl(), flat.size(), flat.data()), m);
                    if (proofs && flattened != current) {
                        proof_ref flatten(m.mk_rewrite(current, flattened), m);
                        prefix = m.mk_transitivity(prefix, flatten);
                    }
                    current = flattened;
                }
                auto* application = to_app(current);
                status = config.reduce_app(application->get_decl(), application->get_num_args(), application->get_args(), candidate, local_proof);
                if (status == BR_FAILED || candidate == current) {
                    finish(current, prefix);
                    continue;
                }
            }
            else {
                auto* q = to_quantifier(source);
                expr_ref_vector pats(m, q->get_num_patterns(), q->get_patterns());
                expr_ref_vector no_pats(m, q->get_num_no_patterns(), q->get_no_patterns());
                if (config.rewrite_patterns()) {
                    for (unsigned i = 0; i < pats.size(); ++i) pats[i] = values.get(f.base + 1 + i);
                    for (unsigned i = 0; i < no_pats.size(); ++i) no_pats[i] = values.get(f.base + 1 + pats.size() + i);
                    unsigned j = 0;
                    for (auto* p : pats) if (m.is_pattern(p)) pats[j++] = p;
                    pats.shrink(j);
                }
                current = m.update_quantifier(q, pats.size(), pats.data(), no_pats.size(), no_pats.data(), values.get(f.base));
                if (proofs && current != source) {
                    if (reasons.get(f.base)) {
                        proof_ref bound(m.mk_bind_proof(q, reasons.get(f.base)), m);
                        prefix = m.mk_quant_intro(q, to_quantifier(current), bound);
                    }
                    else prefix = m.mk_rewrite(source, current);
                }
                config.reduce_quantifier(to_quantifier(current), values.get(f.base), pats.data(), no_pats.data(), candidate, local_proof);
            }
            if (proofs) {
                if (!local_proof && candidate != current) local_proof = m.mk_rewrite(current, candidate);
                prefix = m.mk_transitivity(prefix, local_proof);
            }
            if (status == BR_DONE) { finish(candidate, prefix); continue; }
            f.prefix = prefix;
            f.state = frame::revisit;
            unsigned scope = f.scope;
            unsigned depth = status == BR_REWRITE_FULL ? unbounded : static_cast<unsigned>(status) + 1;
            values.shrink(f.base);
            reasons.shrink(f.base);
            push(candidate, scope, depth);
        }
        result = values.get(0);
        pr = proofs ? reasons.get(0) : nullptr;
        if (proofs && !pr) pr = m.mk_reflexivity(term);
    }

    void operator()(expr* term, expr_ref& result, proof_ref& pr) { run(term, result, pr, config.manager.proofs_enabled()); }
    expr_ref operator()(expr* term, unsigned count, expr* const* args) {
        reset();
        bindings.append(count, args);
        expr_ref result(config.manager);
        proof_ref pr(config.manager);
        try { run(term, result, pr, false); }
        catch (...) { reset(); throw; }
        cache.clear();
        bindings.reset();
        return result;
    }
};

arena_rewriter::imp::~imp() = default;
arena_rewriter::imp::ast_rewriter& arena_rewriter::imp::ast() {
    if (!ast_backend) ast_backend = alloc(ast_rewriter, *this);
    return *ast_backend;
}
void arena_rewriter::imp::reset_cache() {
    if (ast_backend) ast_backend->reset();
}

arena_rewriter::arena_rewriter(ast_manager& m, params_ref const& params):
    m_owned_arena(alloc(rewrite_arena, m)),
    m_imp(alloc(imp, *m_owned_arena, params)) {}
arena_rewriter::arena_rewriter(rewrite_arena& arena, params_ref const& params):
    m_imp(alloc(imp, arena, params)) {}
arena_rewriter::~arena_rewriter() = default;
bool arena_rewriter::reduce_node(node_id n, node_id& result, symbol& rule) {
    return m_imp->reduce(n, result, rule) != BR_FAILED;
}
void arena_rewriter::register_plugin(rewriter_plugin* plugin) { m_imp->register_plugin(plugin); }
void arena_rewriter::register_certified_plugin(certified_rewriter_plugin* plugin) { m_imp->register_certified_plugin(plugin); }
void arena_rewriter::updt_params(params_ref const& params) {
    m_imp->reset_cache();
    m_imp->updt_params(params);
}

ast_manager& arena_rewriter::m() const { return m_imp->b.m; }
void arena_rewriter::get_param_descrs(param_descrs& r) {
    bool_rewriter_params::collect_param_descrs(r);
    poly_rewriter_params::collect_param_descrs(r);
    arith_rewriter_params::collect_param_descrs(r);
    bv_rewriter_params::collect_param_descrs(r);
    array_rewriter_params::collect_param_descrs(r);
    rewriter_params::collect_param_descrs(r);
}
void arena_rewriter::set_flat_and_or(bool f) {
    m_imp->reset_cache();
    m_imp->flat_and_or = f;
    m_imp->update_basic();
}
void arena_rewriter::set_order_eq(bool f) {
    m_imp->reset_cache();
    m_imp->order_eq = f;
    m_imp->update_basic();
}
unsigned arena_rewriter::get_cache_size() const { return m_imp->ast_backend ? m_imp->ast_backend->get_cache_size() : 0; }
unsigned arena_rewriter::get_num_steps() const { return m_imp->ast_backend ? m_imp->ast_backend->get_num_steps() : 0; }
void arena_rewriter::operator()(expr_ref& term) {
    expr_ref result(m());
    operator()(term, result);
    term = result;
}
void arena_rewriter::operator()(expr* t, expr_ref& result) {
    proof_ref pr(m());
    operator()(t, result, pr);
}
void arena_rewriter::operator()(expr* t, expr_ref& result, proof_ref& pr) {
    try { m_imp->ast()(t, result, pr); }
    catch (...) {
        m_imp->reset_cache();
        result = t;
        pr = nullptr;
        if (!m().inc()) return;
        throw;
    }
}
expr_ref arena_rewriter::operator()(expr* n, unsigned count, expr* const* bindings) {
    return m_imp->ast()(n, count, bindings);
}
expr_ref arena_rewriter::mk_app(func_decl* f, unsigned count, expr* const* args) { return m_imp->mk_app(f, count, args); }
expr_ref arena_rewriter::mk_eq(expr* a, expr* b) {
    sort* sorts[] = {a->get_sort(), b->get_sort()};
    func_decl_ref equality(m().mk_func_decl(m().get_basic_family_id(), OP_EQ, 0, nullptr, 2, sorts), m());
    expr* args[] = {a, b};
    return mk_app(equality, 2, args);
}
bool arena_rewriter::reduce_quantifier(quantifier* q, expr* body, expr* const* patterns,
                                       expr* const* no_patterns, expr_ref& result, proof_ref& pr) {
    return m_imp->reduce_quantifier(q, body, patterns, no_patterns, result, pr);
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
    m_imp->reset_cache();
    m_imp->substitution = nullptr;
}
void arena_rewriter::set_substitution(expr_substitution* s) {
    m_imp->reset_cache();
    m_imp->substitution = s;
}
expr_dependency* arena_rewriter::get_used_dependencies() {
    return m_imp->used_dependencies.get();
}
void arena_rewriter::reset_used_dependencies() {
    if (!get_used_dependencies()) return;
    m_imp->reset_cache();
    m_imp->used_dependencies = nullptr;
}

}
