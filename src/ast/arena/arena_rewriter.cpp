/*++
Copyright (c) 2026 Microsoft Corporation

--*/
#include "ast/arena/arena_rewriter.h"
#include "ast/arena/arena_basic_rewriter.h"
#include "ast/arena/arena_cross_theory_rewriter.h"
#include "ast/arena/arena_array_rewriter.h"
#include "ast/arena/arena_quantifier_rewriter.h"
#include "ast/arena/arena_der_rewriter.h"
#include "ast/arena/arena_bv_rewriter.h"
#include "ast/arena/arena_legacy_rewriter.h"
#include "ast/arena/arena_lookahead_rewriter.h"
#include "ast/arena/arena_certified_rewriter_plugin.h"
#include "ast/arena/arena_certified_basic_rewriter.h"
#include "ast/arena/arena_certified_array_rewriter.h"
#include "ast/arena/arena_certified_datatype_rewriter.h"
#include "ast/arena/arena_certified_ff_rewriter.h"
#include "ast/arena/arena_certified_finite_set_rewriter.h"
#include "ast/arena/arena_certified_pb_rewriter.h"
#include "ast/arena/arena_certified_fpa_rewriter.h"
#include "ast/arena/arena_certified_arith_rewriter.h"
#include "ast/arena/arena_certified_bv_rewriter.h"
#include "ast/arena/arena_certified_seq_rewriter.h"
#include "ast/arena/arena_proof_trace.h"
#include "ast/arena/rewrite_arena.h"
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
#include <chrono>
#include <map>
#include <memory>
#include <optional>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include "util/uint_set.h"
#include <unordered_set>

#if defined(_MSC_VER)
#define ARENA_NOINLINE __declspec(noinline)
#else
#define ARENA_NOINLINE __attribute__((noinline))
#endif

namespace arena {

namespace {

class transaction {
    rewrite_arena& a;
    rewrite_arena::checkpoint mark;
    bool committed = false;
public:
    explicit transaction(rewrite_arena& a): a(a), mark(a.mark()) {}
    ~transaction() { if (!committed) a.rollback(mark); }
    void commit() { committed = true; }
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
    // ARENA2_PLAN.md 14: src/ast/rewriter plugins selected by arena_theory_rewriters; they
    // take precedence over the arena plugin of the same family.
    scoped_ptr_vector<rewriter_plugin> legacy_plugins;
    std::string rule_source;
    scoped_ptr_vector<certified_rewriter_plugin> certified_plugins;
    params_ref params;
    rewriter_params m_rewriter_params;
    std::optional<arena_params> m_arena_params;
    rewrite_arena::statistics counters;
    // ARENA2_PLAN.md 16.3 P1: per-family reduce attribution when arena_profile is set.
    struct family_profile { uint64_t calls = 0, failed = 0, nanoseconds = 0; };
    bool profile = false;
    // ARENA2_PLAN.md 16 (a2t6): chain links of an associative operator are flattened only by
    // the chain's top; arena_flatten_once=false restores flattening at every link.
    bool flatten_once = true;
    std::unordered_map<family_id, family_profile> family_profiles;
    // Per operator: keyed by (family, decl kind), named "<family>.<decl>"; cross-theory under "cross".
    std::map<std::pair<family_id, decl_kind>, std::pair<std::string, family_profile>> operator_profiles;
    // normalize() steps, in nanoseconds: entry/cache lookup, child scan, rebuild/flatten, reduce, finish.
    enum engine_step { step_enter, step_children, step_rebuild, step_reduce, step_finish, num_engine_steps };
    uint64_t engine_ns[num_engine_steps] = {};
    struct step_timer {
        imp& owner;
        engine_step step;
        std::chrono::steady_clock::time_point start;
        step_timer(imp& o, engine_step s): owner(o), step(s) { if (o.profile) start = std::chrono::steady_clock::now(); }
        ~step_timer() {
            if (owner.profile)
                owner.engine_ns[step] += std::chrono::duration_cast<std::chrono::nanoseconds>(
                    std::chrono::steady_clock::now() - start).count();
        }
    };
    void profile_add(family_id fid, decl_kind kind, char const* name, bool failed,
                     std::chrono::steady_clock::time_point start) {
        auto ns = static_cast<uint64_t>(std::chrono::duration_cast<std::chrono::nanoseconds>(
            std::chrono::steady_clock::now() - start).count());
        auto& [label, p] = operator_profiles[{fid, kind}];
        if (label.empty())
            label = (fid == null_family_id ? std::string("cross") : manager.get_family_name(fid).str()) + "." + name;
        ++p.calls;
        p.failed += failed;
        p.nanoseconds += ns;
    }
    expr_ref_vector query_roots;
    // Occurrences of each query subterm, indexed by AST id; query_roots pins the counted terms.
    unsigned_vector query_uses;
    unsigned query_use_count(expr* e) const { return e->get_id() < query_uses.size() ? query_uses[e->get_id()] : 0; }
    std::optional<rewrite_arena::checkpoint> batch;
    // Query roots registered for the current batch by begin_batch.
    // By expression ID: goals can have tens of thousands of roots (a2t17).
    uint_set batch_roots;
    // Marks the arena after begin_batch registered its roots. Formulas rewritten
    // without proofs keep their work (batch_kept) until end_batch; an invalidation
    // makes that work stale, and the next formula discards it first.
    std::optional<rewrite_arena::checkpoint> batch_work;
    bool batch_kept = false, batch_stale = false;
    // begin_batch(false): kept work drops the undo journal, so it cannot be rolled back.
    bool batch_undo = true, batch_forgotten = false;
    // Formulas being rewritten; an enclosing one may still roll back to its mark.
    unsigned active_runs = 0;
    // Shared results of the kept work; node_set holds rows, so it is cleared with that work.
    node_set batch_shared;
    // Results of the kept work that rewrite a different request (see normalization::produced).
    node_set batch_produced;
    void discard_batch_work() {
        batch_stale = false;
        batch_kept = false;
        batch_shared = node_set();
        batch_produced = node_set();
        // Permanent work stays: its results are still equivalent to their inputs.
        if (batch_work && !batch_forgotten) arena.rollback(*batch_work);
    }
    void discard_stale_batch_work() {
        if (batch_stale) discard_batch_work();
    }
    lookahead_rewriter lookahead;
    bool flat_and_or = false, order_eq = false;
    // Cached poly_rewriter flat(); recomputed after local or global parameter changes.
    mutable bool m_flat = true;
    mutable unsigned m_flat_global = 0;
    scoped_ptr<ast_rewriter> ast_backend;
    app_rewriter::reducer app_reduce;
    ast_rewriter& ast();
    void reset_cache();
    ~imp();

    void check_state() const {
        if (m_arena_params->check() && !arena.check_query_state())
            throw std::logic_error("arena query reachability or current version mismatch");
    }

    imp(rewrite_arena& arena, params_ref const& params, app_rewriter::reducer reduce = {}):
        arena(arena), manager(arena.manager()), b(arena, params), cross_theory(b), bridge(arena), params(params),
        m_rewriter_params(this->params), m_arena_params(std::in_place, this->params),
        query_roots(manager),
        lookahead(b, this->params), app_reduce(std::move(reduce)) {
        m_flat = poly_rewriter_params(this->params).flat();
        m_flat_global = gparams::generation();
        refresh_options();
        if (app_reduce) return;
        register_plugin(alloc(basic_rewriter, b, params));
        // Arithmetic uses the legacy src/ast/rewriter rules (ARENA2_PLAN.md 19.9 N3b.9).
        register_plugin(mk_legacy_plugin(b, b.arith.get_family_id(), params));
        register_plugin(alloc(bv_rewriter, b, params));
        register_plugin(alloc(array_rewriter, b, params));
        // These families use the legacy src/ast/rewriter rules (ARENA2_PLAN.md 19.2, N4).
        for (char const* name : {"seq", "char", "datatype", "datalog_relation", "fpa", "pb", "finite_set", "recfun", "ff"})
            register_legacy(name);
        if (m_arena_params->certified()) register_certified_plugins();
        select_rule_source();
        update_basic();
    }
    // A family whose registered plugin is already the legacy adapter: no override is built.
    bool always_legacy(family_id f) const {
        return is_legacy_only_family(manager.get_family_name(f).str());
    }
    void register_legacy(char const* name) {
        family_id f = manager.mk_family_id(name);
        if (manager.has_plugin(f)) register_plugin(mk_legacy_plugin(b, f, params));
    }
    void select_rule_source() {
        profile = params.get_bool("arena_profile", false);
        flatten_once = params.get_bool("arena_flatten_once", true);
        std::string spec = params.get_sym("arena_theory_rewriters", symbol("mixed")).str();
        if (spec == rule_source) return;
        rule_source = spec;
        legacy_plugins.reset();
        for (unsigned f = 0; !app_reduce && f < plugins.size(); ++f) {
            if (!plugins.get(f) || always_legacy(static_cast<family_id>(f)) ||
                !use_legacy_rewriter(manager, spec.c_str(), static_cast<family_id>(f))) continue;
            auto* p = mk_legacy_plugin(b, static_cast<family_id>(f), params);
            if (!p) continue;
            if (legacy_plugins.size() <= f) legacy_plugins.resize(f + 1);
            legacy_plugins.set(f, p);
        }
        reset_cache();
    }
    bool certified_loaded = false;
    // Loads the built-in certified plugins once; families already registered explicitly are kept.
    void register_certified_plugins() {
        if (certified_loaded) return;
        certified_loaded = true;
        auto add = [&](certified_rewriter_plugin* p) {
            scoped_ptr<certified_rewriter_plugin> owned(p);
            if (!get_certified_plugin(p->get_family_id())) register_certified_plugin(owned.detach());
        };
        // The adapters are ported one family at a time (ARENA2_PLAN.md 19.5): basic (N5.3), arith (N5.4),
        // bv (N5.5), seq (N5.6), finite_set (N5.7), array (N5.8), datatype (N5.9), ff (N5.10),
        // pb (N5.11), fpa (N5.12); pb and fpa use the legacy rewriter as candidate producer.
        add(alloc(certified_basic_rewriter, b, params));
        add(alloc(certified_arith_rewriter, b, params));
        add(alloc(certified_bv_rewriter, b, params));
        add(alloc(certified_seq_rewriter, b, params));
        add(alloc(certified_finite_set_rewriter, b, params));
        add(alloc(certified_array_rewriter, b, params));
        add(alloc(certified_datatype_rewriter, b, params));
        add(alloc(certified_ff_rewriter, b, params));
        add(alloc(certified_pb_rewriter, b, params));
        add(alloc(certified_fpa_rewriter, b, params));
    }
    rewriter_plugin* get_plugin(family_id family) const {
        if (family >= 0)
            if (auto* p = legacy_plugins.get(static_cast<unsigned>(family))) return p;
        return family < 0 || static_cast<unsigned>(family) >= plugins.size() ? nullptr : plugins.get(static_cast<unsigned>(family));
    }
    certified_rewriter_plugin* get_certified_plugin(family_id family) const {
        return family < 0 || static_cast<unsigned>(family) >= certified_plugins.size() ? nullptr : certified_plugins.get(static_cast<unsigned>(family));
    }
    void refresh_global_rewriter_params() {
        // Read the generation first, so a concurrent change is picked up by the next refresh.
        m_rewriter_generation = gparams::generation();
        auto defaults = gparams::get_module("rewriter");
        auto* snapshot = &m_rewriter_params.g;
        // params_ref is not assignable, and its old defaults may be shared.
        std::destroy_at(snapshot);
        std::construct_at(snapshot)->copy(defaults);
        refresh_options();
    }
    // Parameter lookups scan the local and global lists; options read per node are
    // copied here whenever either list changes.
    struct options {
        size_t max_memory = SIZE_MAX;
        // max_memory comes from arena_memory_budget rather than the rewriter's max_memory.
        bool memory_budget = false;
        unsigned max_steps = UINT_MAX;
        bool enable_der = true, pull_cheap_ite = false, push_ite_arith = false, push_ite_bv = false;
        bool rewrite_patterns = false;
        bool reduce_lookahead = false;
        bool defer_linear = false;
        bool defer_bv_chain = false;
        bool reduce_args = false;
        bool revisit_reads = true;
        bool skip_expanding_roots = true;
    } m_options;
    unsigned m_rewriter_generation = UINT_MAX;
    void refresh_options() {
        auto const& p = m_rewriter_params;
        m_options.max_memory = megabytes_to_bytes(p.max_memory());
        m_options.memory_budget = false;
        // ARENA2_PLAN.md N8.2: the arena's columns and version history need several hundred
        // bytes per node, so large goals can reach the process limit, which exits. Stop at a
        // share of it instead, while the exported outputs still fit.
        unsigned percent = m_arena_params->memory_budget();
        if (size_t limit = memory::get_max_size(); limit && percent > 0 && percent < 100) {
            size_t budget = limit / 100 * percent;
            if (budget < m_options.max_memory) {
                m_options.max_memory = budget;
                m_options.memory_budget = true;
            }
        }
        // Equation solving, sharing and imports allocate nodes outside rewrite steps.
        arena.set_memory_limit(m_options.memory_budget ? m_options.max_memory : SIZE_MAX);
        m_options.max_steps = p.max_steps();
        m_options.enable_der = p.enable_der();
        m_options.pull_cheap_ite = p.pull_cheap_ite();
        m_options.push_ite_arith = p.push_ite_arith();
        m_options.push_ite_bv = p.push_ite_bv();
        m_options.rewrite_patterns = p.rewrite_patterns();
        m_options.reduce_lookahead = m_arena_params->lookahead() && !m_arena_params->query_lookahead();
        // Only the plain arith comparison rules may see an unreduced difference: rules that run
        // before them on the comparison (factoring, certified producers, lookahead, ITE motion,
        // external reducers) or proof steps could retain it.
        m_options.defer_linear = params.get_bool("arena_defer_linear", true) && !app_reduce &&
            !m_arena_params->factor() && !m_arena_params->certified() && !m_options.reduce_lookahead &&
            !m_options.pull_cheap_ite && !m_options.push_ite_arith && !manager.proofs_enabled();
        // The legacy arith rules (ARENA2_PLAN.md 19.9) treat an unreduced difference as an
        // opaque monomial, so the adapter normalizes it before an inequality (N3b.7) and only
        // inequalities defer.
        std::string rule_source = params.get_sym("arena_theory_rewriters", symbol("mixed")).str();
        bool defer = m_options.defer_linear;
        m_options.defer_bv_chain = defer &&
            !use_legacy_rewriter(rule_source.c_str(), "bv") &&
            params.get_bool("arena_defer_bv_chain", true);
        // Argument-level reduction skips the congruence node a proof step would name, and must
        // not bypass certified producers, lookahead or an external reducer (a2t20).
        m_options.reduce_args = params.get_bool("arena_reduce_args", true) && !app_reduce &&
            !m_arena_params->certified() && !m_options.reduce_lookahead && !manager.proofs_enabled();
        m_options.revisit_reads = params.get_bool("arena_revisit_reads", true);
        m_options.skip_expanding_roots = params.get_bool("arena_skip_expanding_roots", true);
    }
    bool reduces_args(node_id n) const {
        if (!m_options.reduce_args) return false;
        return b.is_basic(n, OP_OR) || b.is_basic(n, OP_AND);
    }
    br_status reduce_args(func_decl* d, argument_view args, node_id& result) {
        auto fid = d->get_family_id();
        auto* plugin = get_plugin(fid);
        if (!plugin || get_certified_plugin(fid)) return BR_FAILED;
        std::chrono::steady_clock::time_point start;
        if (profile) start = std::chrono::steady_clock::now();
        auto mark = arena.mark();
        auto status = plugin->reduce_args(d, args, result);
        if (status == BR_FAILED) arena.rollback(mark);
        else {
            arena.count(&rewrite_arena::statistics::normalization_visits);
            arena.count(status == BR_DONE ? &rewrite_arena::statistics::reduce_done : &rewrite_arena::statistics::reduce_rewrite);
        }
        if (profile && status != BR_FAILED) profile_add(fid, d->get_decl_kind(), d->get_name().str().c_str(), false, start);
        return status;
    }
    void prepare_plugins() {
        // Global defaults change only through gparams, which bumps its generation; a module
        // lookup and option reads per formula dominated goals with many small formulas.
        if (m_rewriter_generation != gparams::generation()) refresh_global_rewriter_params();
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
        if (m_options.reduce_lookahead && arena.get_kind(n) == AST_APP) {
            if (auto* plugin = get_plugin(arena.get_decl(n)->get_family_id())) {
                unsigned justification = proof_trace::none;
                if (lookahead.select(n, *plugin, *this, result, rule, trace, justification)) {
                    if (reason) *reason = justification;
                    return BR_REWRITE_FULL;
                }
            }
        }
        auto [status, label] = reduce_core(n, result);
        rule = label;
        return status;
    }
    std::pair<br_status, symbol> reduce_core(node_id n, node_id& result) override {
        arena.count(&rewrite_arena::statistics::normalization_visits);
        if (arena.get_kind(n) == AST_QUANTIFIER && m_options.enable_der)
            return {quantifier_rewriter(b).reduce(n, result), symbol("arena.der.eliminate")};
        if (arena.get_kind(n) != AST_APP) return {BR_FAILED, symbol::null};
        std::chrono::steady_clock::time_point cross_start;
        if (profile) cross_start = std::chrono::steady_clock::now();
        auto cross_status = cross_theory.reduce(n, result, m_options.pull_cheap_ite,
                                                m_options.push_ite_arith, m_options.push_ite_bv);
        if (profile) profile_add(null_family_id, 0, "reduce", cross_status == BR_FAILED, cross_start);
        if (cross_status != BR_FAILED) {
            arena.count(&rewrite_arena::statistics::cross_theory_hits);
            return {cross_status, symbol("arena.cross-theory")};
        }
        auto decl = arena.get_decl(n);
        auto rewrite = [&](rewriter_plugin* plugin, bool equality) -> std::pair<br_status, symbol> {
            if (!plugin) return {BR_FAILED, symbol::null};
            auto mark = arena.mark();
            std::chrono::steady_clock::time_point start;
            if (profile) start = std::chrono::steady_clock::now();
            auto reduction = equality ? plugin->reduce_eq(arena.arg(n, 0), arena.arg(n, 1), result)
                                      : plugin->reduce(n, result);
            if (reduction.first == BR_FAILED) arena.rollback(mark);
            if (profile) {
                auto fid = equality ? arena.get_sort(arena.arg(n, 0))->get_family_id() : decl->get_family_id();
                auto& p = family_profiles[fid];
                ++p.calls;
                if (reduction.first == BR_FAILED) ++p.failed;
                p.nanoseconds += std::chrono::duration_cast<std::chrono::nanoseconds>(
                    std::chrono::steady_clock::now() - start).count();
                profile_add(fid, equality ? OP_EQ : decl->get_decl_kind(),
                            equality ? "=" : decl->get_name().str().c_str(), reduction.first == BR_FAILED, start);
            }
            return reduction;
        };
        std::pair<br_status, symbol> reduction = {BR_FAILED, symbol::null};

        if (b.is_basic(n, OP_EQ))
            reduction = rewrite(get_certified_plugin(arena.get_sort(arena.arg(n, 0))->get_family_id()), true);
        if (reduction.first == BR_FAILED)
            reduction = rewrite(get_certified_plugin(decl->get_family_id()), false);
        if (reduction.first == BR_FAILED && b.is_basic(n, OP_EQ))
            reduction = rewrite(get_plugin(arena.get_sort(arena.arg(n, 0))->get_family_id()), true);
        if (reduction.first == BR_FAILED)
            reduction = rewrite(get_plugin(decl->get_family_id()), false);
        if (reduction.first != BR_FAILED && reduction.second.is_null())
            reduction.second = decl->get_name();
        arena.count(reduction.first == BR_FAILED ? &rewrite_arena::statistics::reduce_failed :
                    reduction.first == BR_DONE ? &rewrite_arena::statistics::reduce_done :
                    &rewrite_arena::statistics::reduce_rewrite);
        return reduction;
    }
    void update_basic() {
        params_ref basic(params);
        basic.set_bool("flat", flat_and_or);
        basic.set_bool("sort_eq", order_eq);
        if (auto* plugin = get_plugin(manager.get_basic_family_id())) plugin->updt_params(basic);
        if (auto* plugin = get_certified_plugin(manager.get_basic_family_id())) plugin->updt_params(basic);
    }
    void updt_params(params_ref const& p) {
        params.append(p);
        m_arena_params.emplace(params);
        b.updt_params(params);
        m_flat = poly_rewriter_params(params).flat();
        m_flat_global = gparams::generation();
        refresh_options();
        if (!app_reduce && m_arena_params->certified()) register_certified_plugins();
        select_rule_source();
        for (auto* plugin : plugins) if (plugin) plugin->updt_params(params);
        for (auto* plugin : legacy_plugins) if (plugin) plugin->updt_params(params);
        for (auto* plugin : certified_plugins) if (plugin) plugin->updt_params(params);
        update_basic();
    }
    // parent_request is the frame of the parent whose children are being normalized.
    template<class Frame>
    bool defer_linear(Frame const& parent, node_id source, node_id rebuilt) const {
        // a2t26: likewise a bit-vector sum or difference under a sum or difference: bv collect
        // reads through it, so mixed (bvsub (bvsub (bvadd x y) z) w) chains are collected once.
        if (m_options.defer_bv_chain && parent.state == Frame::children &&
            (b.is_bv(source, OP_BADD) || b.is_bv(source, OP_BSUB)) && b.can_flatten(source) &&
            (b.is_bv(rebuilt, OP_BADD) || b.is_bv(rebuilt, OP_BSUB)) && b.can_flatten(rebuilt) &&
            (b.is_bv(parent.request, OP_BADD) || b.is_bv(parent.request, OP_BSUB)))
            return true;
        if (!m_options.defer_linear || parent.state != Frame::children || !b.is_arith(source, OP_SUB) ||
            !b.can_flatten(source) || !b.is_arith(rebuilt, OP_SUB) || !b.can_flatten(rebuilt))
            return false;
        auto request = parent.request;
        if (arena.get_kind(request) != AST_APP) return false;
        auto* d = arena.get_decl(request);
        if (d->get_family_id() != b.arith.get_family_id()) return false;
        auto k = d->get_decl_kind();
        return k == OP_LE || k == OP_GE || k == OP_LT || k == OP_GT;
    }
    bool flat_assoc(func_decl* f) const {
        if (app_reduce) return false;
        if (m_flat_global != gparams::generation()) {
            m_flat_global = gparams::generation();
            m_flat = poly_rewriter_params(params).flat();
        }
        if (!m_flat) return false;
        auto fid = f->get_family_id();
        auto k = f->get_decl_kind();
        if (fid == manager.get_basic_family_id()) return k == OP_AND || k == OP_OR;
        if (fid == b.arith.get_family_id()) return k == OP_ADD;
        if (fid == b.bv.get_family_id()) return k == OP_BADD || k == OP_BOR || k == OP_BAND || k == OP_BXOR;
        return false;
    }
    void step(unsigned& steps) {
        if (app_reduce) { ++steps; return; }
        // Like th_rewriter, read the (locked) allocation size only under a memory limit.
        if (m_options.max_memory != SIZE_MAX && memory::get_allocation_size() > m_options.max_memory)
            throw rewriter_exception(Z3_MAX_MEMORY_MSG);
        if (steps == ~0u || ++steps > m_options.max_steps) throw rewriter_exception(Z3_MAX_STEPS_MSG);
    }
    node_id reduce_quantifier(node_id n, proof_trace* trace, unsigned& reason) {
        arena_der_rewriter binder(b);
        bool lambda = is_lambda(arena.get_quantifier_template(n));
        auto result = lambda ? binder.reduce_lambda(n) :
            binder.eliminate_unused(n, m_rewriter_params.ignore_patterns_on_ground_qbody());
        if (trace && result != n)
            reason = trace->transitivity(reason, trace->add(lambda ? proof_trace::kind::rewrite : proof_trace::kind::eliminate, n, result));
        if (m_options.enable_der && arena.get_kind(result) == AST_QUANTIFIER &&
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
    struct cached {
        expr_ref source, result;
        proof_ref proof;
        cached(ast_manager& m, expr* s, expr* r, ::proof* p):
            source(s, m), result(r, m), proof(p, m) {}
    };
    using cache_map = std::unordered_map<expr*, cached>;
    struct value { node_id node; unsigned reason = proof_trace::none; };
    imp& config;
    // Expression results across calls. A rewriter is used in a single proof mode,
    // so the cache is not keyed by it.
    cache_map cache;
    unsigned steps = 0;
#ifdef Z3DEBUG
    int cache_proofs = -1;
#endif
    explicit ast_rewriter(imp& config): config(config) {}
    unsigned get_cache_size() const { return static_cast<unsigned>(cache.size()); }
    unsigned get_num_steps() const { return steps; }
    void reset() { steps = 0; }
    void invalidate() { cache.clear(); reset(); }

    struct normalization {
        ast_rewriter& owner;
        imp& config;
        rewrite_arena& a;
        rewrite_builder& b;
        proof_trace trace;
        bool proofs;
        cache_map* cache;
        bool cache_all;
        node_set const* app_cache;
        expr* input;
        sparse_node_set active_rewrites;
        struct pending_record { node_id request; value result; expr* source; };
        vector<pending_record> pending_records;
        vector<expr*> inserted_cache;
        bool cache_committed = false;
        node_id skip_cache;
        node_set local_shared;
        // Results of shared requests, which must not be flattened. A request's query
        // uses are read through its representative, so once it is processed only this
        // set records that its result is shared; kept batch work keeps the set too.
        node_set& shared;
        // Results that already rewrite some request. Hash-consing returns a rewritten
        // row as its result, so a parent built later reads such a result directly as a
        // normal form; that is a second use not yet counted as a query use.
        node_set local_produced;
        node_set& produced;
        node_set const* previous_shared;

        normalization(ast_rewriter& owner, bool proofs,
                      cache_map* cache, bool cache_all, node_set const* app_cache, expr* input,
                      node_set* kept_shared = nullptr, node_set* kept_produced = nullptr):
            owner(owner), config(owner.config), a(config.arena), b(config.b), trace(config.manager, config.bridge),
            proofs(proofs), cache(cache),
            cache_all(cache_all), app_cache(app_cache), input(input),
            shared(kept_shared ? *kept_shared : local_shared),
            produced(kept_produced ? *kept_produced : local_produced),
            previous_shared(b.exchange_shared(&shared)) {}
        ~normalization() {
            if (!cache_committed && cache)
                for (auto* source : inserted_cache) cache->erase(source);
            b.exchange_shared(previous_shared);
        }
        void commit_cache() { cache_committed = true; }
        bool persistent_request(node_id const& request) const {
            return cache && request.valid() &&
                request != skip_cache && config.bridge.original(request);
        }
        bool find_node_record(node_id const& request, value& result) const {
            rewrite_arena::rewrite_record record;
            if (!a.find_rewrite(request, record)) return false;
            result = {record.result, record.proof};
            return true;
        }
        // A processed node's root is its result. Edges are not redirected: a parent
        // still has the original argument and is rewritten by congruence when it is
        // processed. The enclosing run transaction undoes this together with the
        // call's proof trace.
        void store_node_record(node_id const& request, value const& result) {
            a.record_rewrite(request, {result.node, result.reason});
        }
        // Follows recorded rewrites from a node that has since been replaced, so a
        // result is always a representative.
        value resolve(value result) {
            rewrite_arena::rewrite_record record;
            while (a.is_replaced(result.node) && a.find_rewrite(result.node, record)) {
                if (proofs) result.reason = trace.transitivity(result.reason, record.proof);
                result.node = record.result;
            }
            return result;
        }
        // A completed result is itself a normal form, so a later candidate that reuses it stops at entry instead of descending again.
        void store_normal_form(node_id const& request, value const& result) {
            node_id normal = result.node;
            value existing;
            if (result.node == request || find_node_record(normal, existing))
                return;
            store_node_record(normal, {result.node});
        }
        bool should_cache(node_id const& request, expr* source) const {
            if (!source) return false;
            if (config.app_reduce) return app_cache && app_cache->contains(request);
            if (cache_all) return true;
            // The table, the definition version and the bridge each hold one reference.
            unsigned pins = 3 + 2 * static_cast<unsigned>(source == input);
            return source->get_ref_count() > pins + 1;
        }
        void store_completed(node_id const& request, value const& result) {
            if (!persistent_request(request)) return;
            auto* source = config.bridge.original(request);
            if (!should_cache(request, source) || cache->contains(source)) return;
            pending_records.push_back({request, result, source});
        }
        void publish_cache() {
            for (auto const& entry : pending_records) {
                if (cache->contains(entry.source)) continue;
                expr_ref output = config.bridge.export_expr(entry.result.node);
                proof_ref proof = proofs ? trace.extract(entry.result.reason) : proof_ref(config.manager);
                inserted_cache.push_back(entry.source);
                try {
                    cache->emplace(entry.source,
                        cached(config.manager, entry.source, output, proof));
                }
                catch (...) {
                    inserted_cache.pop_back();
                    throw;
                }
            }
        }
        value finish_quantifier(node_id source, unsigned base, unsigned count,
                                vector<value> const& values) {
            if (config.app_reduce && !proofs) {
                bool changed = false;
                for (unsigned i = 0; i < count; ++i)
                    changed |= values[base + i].node != a.arg(source, i);
                if (!changed) return {source};
            }
            sbuffer<node_id, 3> args;
            sbuffer<unsigned, 3> reasons;
            unsigned patterns = a.num_patterns(source);
            unsigned kept_patterns = 0;
            bool changed = false;
            for (unsigned i = 0; i < count; ++i) {
                auto v = values[base + i];
                changed |= v.node != a.arg(source, i);
                if (i) {
                    if ((i <= patterns || config.app_reduce) &&
                        !b.is(v.node, pattern_family_id, OP_PATTERN)) { changed = true; continue; }
                    if (i <= patterns) ++kept_patterns;
                }
                args.push_back(v.node);
                reasons.push_back(v.reason);
            }
            node_id current = changed ? a.rebuild_quantifier(source, args.size(), args.data(), kept_patterns) : source;
            unsigned prefix = proofs && changed ?
                trace.add(proof_trace::kind::quantifier, source, current, 1, &reasons[0]) : proof_trace::none;
            if (config.app_reduce) return {current, prefix};
            auto result = config.reduce_quantifier(current, proofs ? &trace : nullptr, prefix);
            return {result, prefix};
        }
        // A child processed to a different result gives a congruence step from source.
        value finish_application(node_id source, unsigned base, unsigned count, vector<value> const& values,
                                 bool flatten = true) {
            sbuffer<node_id, 3> args;
            sbuffer<unsigned, 3> reasons;
            bool changed = false;
            for (unsigned i = 0; i < count; ++i) {
                auto v = values[base + i];
                changed |= v.node != a.arg(source, i);
                args.push_back(v.node);
                reasons.push_back(v.reason);
            }
            node_id current = changed ? b.mk_app(a.get_decl(source), args) : source;
            unsigned prefix = proofs && changed ?
                trace.add(proof_trace::kind::congruence, source, current, reasons.size(), reasons.data()) :
                proof_trace::none;
            if (flatten && config.flat_assoc(a.get_decl(current))) {
                sbuffer<node_id, 3> flat, pending;
                for (unsigned i = args.size(); i-- > 0;) pending.push_back(args[i]);
                while (!pending.empty()) {
                    if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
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
            return {current, prefix};
        }
        // Out of line: the extra buffers in normalize()'s loop slowed unrelated files (a2t20).
        enum junction_outcome { junction_none, junction_final, junction_revisit };
        ARENA_NOINLINE junction_outcome reduce_junction_args(node_id source, unsigned base, unsigned count,
                                                              vector<value> const& values, node_id& candidate) {
            auto* decl = a.get_decl(source);
            sbuffer<node_id, 8> args;
            bool changed = false;
            {
                imp::step_timer timer(config, imp::step_rebuild);
                sbuffer<node_id, 8> pending;
                for (unsigned i = count; i-- > 0;) {
                    auto child = values[base + i].node;
                    changed |= child != a.arg(source, i);
                    pending.push_back(child);
                }
                bool flat = config.flat_assoc(decl);
                while (!pending.empty()) {
                    if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
                    auto child = pending.back(); pending.pop_back();
                    if (flat && a.get_kind(child) == AST_APP && a.get_decl(child) == decl && b.can_flatten(child)) {
                        changed = true;
                        for (unsigned i = a.num_args(child); i-- > 0;) pending.push_back(a.arg(child, i));
                    }
                    else args.push_back(child);
                }
            }
            if (!changed) return junction_none;
            br_status status;
            {
                imp::step_timer timer(config, imp::step_reduce);
                status = config.reduce_args(decl, argument_view(args), candidate);
            }
            if (status == BR_FAILED) return junction_none;
            bool same = a.get_kind(candidate) == AST_APP && a.get_decl(candidate) == decl &&
                a.num_args(candidate) == args.size();
            for (unsigned i = 0; same && i < args.size(); ++i) same = a.arg(candidate, i) == args[i];
            return same || status == BR_DONE ? junction_final : junction_revisit;
        }
        value normalize(node_id root) {
            struct frame {
                node_id request;
                unsigned base, next = 0, prefix = proof_trace::none;
                enum { enter, children, revisit } state = enter;
                bool active_rewrite = false;
                // A revisit candidate continues its requester's rewrite chain.
                bool candidate = false;
                // Built on a result cut by the active-rewrite guard: not a normal form, so it is
                // not memoized, and neither is any result built on it.
                bool provisional = false;
                // A revisit whose candidate is one of the requester's own child results
                // (e.g. (bvor 0 t) -> t): finishing with it moves that child's single use
                // to the requester's parent instead of adding a second use.
                bool forwarded = false;
                node_id forward;
            };
            vector<frame> todo;
            vector<value> values;
            auto push = [&](node_id const& request, bool active_rewrite = false) {
                a.count(&rewrite_arena::statistics::normalization_frames);
                frame f{};
                f.request = request;
                f.base = values.size();
                f.active_rewrite = active_rewrite;
                todo.push_back(f);
            };
            auto finish = [&](value result, bool memoize = true, bool normal = true, bool cut = false) {
                imp::step_timer timer(config, imp::step_finish);
                auto const& f = todo.back();
                bool provisional = cut || f.provisional;
                if (cut) a.count(&rewrite_arena::statistics::normalization_guard_cuts);
                if (provisional) memoize = false;
                result = resolve(result);
                if (!b.can_flatten(f.request)) shared.insert(result.node);
                // A Boolean projection of a shared bit-vector (built when a 1-bit term is
                // lowered to Boolean form) is used by every user of that term.
                else if (b.is_bv(f.request, OP_BIT2BOOL) && !b.can_flatten(b.a.arg(f.request, 0)))
                    shared.insert(result.node);
                if (!f.candidate && f.request != result.node && !(f.forwarded && result.node == f.forward)) {
                    if (produced.contains(result.node)) shared.insert(result.node);
                    else produced.insert(result.node);
                }
                if (memoize) {
                    store_node_record(f.request, result);
                    store_completed(f.request, result);
                    if (normal) store_normal_form(f.request, result);
                }
                if (f.active_rewrite)
                    active_rewrites.erase(f.request);
                unsigned base = f.base;
                todo.pop_back();
                if (provisional && !todo.empty()) todo.back().provisional = true;
                values.shrink(base);
                values.push_back(result);
            };
            // The enter path's cache hit, applied to a request without pushing its frame.
            auto completed = [&](node_id const& request, value& result, bool revisit) {
                if (!find_node_record(request, result)) return false;
                a.count(&rewrite_arena::statistics::normalization_request_entries);
                a.count(&rewrite_arena::statistics::normalization_cache_hits);
                if (persistent_request(request))
                    a.count(&rewrite_arena::statistics::normalization_fast_hits);
                result = resolve(result);
                // A completed read is another parent's use: of a rewritten request, or of a
                // normal form that already rewrites some request. A revisit candidate was built
                // over its requester's results, so rereading a produced result there is the same
                // use (as in finish()); marking it shared blocked flattening, e.g. a comparison
                // then kept (+ (* 4 x) (* -5 y)) >= 0 unsplit (a2t22).
                if (!b.can_flatten(request) || request != result.node ||
                    (produced.contains(result.node) && !(revisit && config.m_options.revisit_reads)))
                    shared.insert(result.node);
                return true;
            };
            auto schedule_revisit = [&](node_id const& request, node_id candidate, unsigned prefix) {
                if (active_rewrites.contains(candidate)) {
                    a.count(&rewrite_arena::statistics::normalization_revisit_cycles);
                    return false;
                }
                auto& f = todo.back();
                if (!f.active_rewrite) {
                    active_rewrites.insert(request);
                    f.active_rewrite = true;
                }
                active_rewrites.insert(candidate);
                f.prefix = prefix;
                f.state = frame::revisit;
                f.forwarded = false;
                for (unsigned i = f.base; i < values.size() && !f.forwarded; ++i)
                    f.forwarded = values[i].node == candidate;
                if (f.forwarded) f.forward = candidate;
                values.shrink(f.base);
                a.count(&rewrite_arena::statistics::normalization_revisits);
                push(candidate, true);
                todo.back().candidate = true;
                return true;
            };
            push(root);
            while (!todo.empty()) {
                if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
                auto& f = todo.back();
                auto request = f.request;
                auto source = request;
                // A nested request for the same node may already have processed it.
                if (f.state == frame::children) {
                    value result;
                    if (find_node_record(source, result)) { finish(result, false); continue; }
                }
                auto kind = a.get_kind(source);
                std::optional<imp::step_timer> enter_timer;
                if (f.state == frame::enter) enter_timer.emplace(config, imp::step_enter);
                if (f.state == frame::enter) {
                    a.count(&rewrite_arena::statistics::normalization_request_entries);
                    value result;
                    if (find_node_record(request, result)) {
                        a.count(&rewrite_arena::statistics::normalization_cache_hits);
                        if (persistent_request(request))
                            a.count(&rewrite_arena::statistics::normalization_fast_hits);
                        finish(result, false);
                        continue;
                    }
                    expr* original = config.bridge.original(source);
                    if (original && config.query_use_count(original) > 1)
                        shared.insert(source);
                    if (persistent_request(request) && original) {
                        auto cached = cache->find(original);
                        if (cached != cache->end()) {
                            auto cached_result = config.bridge.import_expr(cached->second.result);
                            if (!b.can_flatten(source)) shared.insert(cached_result);
                            config.arena.count(&rewrite_arena::statistics::normalization_cache_hits);
                            config.arena.count(&rewrite_arena::statistics::normalization_fast_hits);
                            config.arena.count(&rewrite_arena::statistics::ast_cache_hits);
                            finish({cached_result,
                                    proofs ? trace.given(cached->second.proof) : proof_trace::none});
                            continue;
                        }
                    }
                    if (!f.active_rewrite && active_rewrites.contains(source)) {
                        finish({source}, false, true, true);
                        continue;
                    }
                    if (kind == AST_VAR) {
                        finish({source}, true, false);
                        continue;
                    }
                    config.step(owner.steps);
                    // Preserve certified signatures before arithmetic and binder normalization.
                    if (!config.app_reduce && kind == AST_APP && b.is_basic(source, OP_EQ)) {
                        auto family = a.get_sort(a.arg(source, 0))->get_family_id();
                        if (auto* plugin = config.get_certified_plugin(family)) {
                            auto mark = a.mark();
                            node_id candidate;
                            auto [status, rule] = plugin->reduce_eq_pre(a.arg(source, 0), a.arg(source, 1), candidate);
                            if (status == BR_FAILED || b.equal(source, candidate))
                                a.rollback(mark);
                            else {
                                unsigned reason = proofs ? trace.rewrite(source, candidate, rule) : proof_trace::none;
                                if (status == BR_DONE) { finish({candidate, reason}); continue; }
                                if (!schedule_revisit(request, candidate, reason)) {
                                    a.rollback(mark);
                                    finish({source}, true, true, true);
                                }
                                continue;
                            }
                        }
                    }
                    f.state = frame::children;
                }
                enter_timer.reset();
                if (f.state == frame::revisit) {
                    auto result = values[f.base];
                    if (proofs) result.reason = trace.transitivity(f.prefix, result.reason);
                    finish(result);
                    continue;
                }
                unsigned count = a.num_args(source);
                bool descended = false;
                std::optional<imp::step_timer> children_timer(std::in_place, config, imp::step_children);
                while (f.next < count) {
                    unsigned index = f.next++;
                    a.count(&rewrite_arena::statistics::ast_child_visits);
                    auto child = a.arg(source, index);
                    // Patterns and no-patterns are kept unchanged unless rewrite_patterns is set.
                    if (kind == AST_QUANTIFIER && index && !config.app_reduce &&
                        !config.m_options.rewrite_patterns) {
                        values.push_back({child});
                        continue;
                    }
                    // Like rewriter_tpl, a completed child is read without a frame.
                    value done;
                    if (completed(child, done, f.candidate)) {
                        values.push_back(done);
                        continue;
                    }
                    push(child);
                    descended = true;
                    break;
                }
                children_timer.reset();
                if (descended) continue;
                if (kind == AST_QUANTIFIER) {
                    finish(finish_quantifier(source, f.base, count, values));
                    continue;
                }
                // Like rewriter_tpl: a flattenable child of the same associative operator is
                // not reduced; its parent flattens it and reduces the whole chain once
                // (reducing every level re-sorts and re-merges the chain: quadratic).
                // Such a chain link is not flattened either: its parent's flattening walks the
                // whole chain, so flattening every link walked each sub-chain again (a2t6).
                bool chain_link = false;
                if (todo.size() > 1 && !f.candidate && b.can_flatten(source) &&
                    config.flat_assoc(a.get_decl(source))) {
                    auto const& parent = todo[todo.size() - 2];
                    chain_link = parent.state == frame::children && a.get_kind(parent.request) == AST_APP &&
                        a.get_decl(parent.request) == a.get_decl(source);
                }
                // a2t20: reduce and/or over their new arguments before building them, like
                // rewriter_tpl; only an unchanged junction is built.
                if (!chain_link && config.reduces_args(source)) {
                    auto mark = a.mark();
                    node_id candidate;
                    auto outcome = reduce_junction_args(source, f.base, count, values, candidate);
                    if (outcome == junction_final) { finish({candidate}); continue; }
                    if (outcome == junction_revisit) {
                        if (schedule_revisit(request, candidate, proof_trace::none)) continue;
                        a.rollback(mark);
                        finish(finish_application(source, f.base, count, values), true, true, true);
                        continue;
                    }
                }
                std::optional<imp::step_timer> rebuild_timer(std::in_place, config, imp::step_rebuild);
                auto rebuilt = finish_application(source, f.base, count, values,
                                                  !(chain_link && config.flatten_once));
                rebuild_timer.reset();
                // A link whose rebuilt result is already another parent's (hash-consed) result
                // is shared once handed up, so its parent would not flatten it and it would stay
                // unreduced, e.g. (and true false); reduce it here instead.
                if (chain_link && (rebuilt.node == request ||
                                   (!produced.contains(rebuilt.node) && b.can_flatten(rebuilt.node)))) {
                    finish(rebuilt, false, false);
                    continue;
                }
                // ARENA2_PLAN.md 16 (a2t11): a linear difference under an arithmetic comparison is
                // collected by the comparison itself; reducing it first only built an intermediate
                // (+ x (* -1 y)) that the comparison splits again. Like a chain link it is handed up
                // unreduced and not memoized.
                if (todo.size() > 1 && !f.candidate && config.defer_linear(todo[todo.size() - 2], source, rebuilt.node)) {
                    finish(rebuilt, false, false);
                    continue;
                }
                node_id current = rebuilt.node;
                unsigned prefix = rebuilt.reason;
                auto mark = a.mark();
                node_id candidate;
                symbol rule;
                unsigned justification = proof_trace::none;
                br_status status;
                {
                    imp::step_timer timer(config, imp::step_reduce);
                    status = config.reduce(current, candidate, rule, proofs ? &trace : nullptr, &justification);
                    if (status == BR_FAILED || b.equal(current, candidate)) a.rollback(mark);
                }
                if (status == BR_FAILED || b.equal(current, candidate)) {
                    finish({current, prefix});
                    continue;
                }
                unsigned current_prefix = prefix;
                if (proofs) prefix = trace.transitivity(prefix, justification == proof_trace::none ?
                    trace.rewrite(current, candidate, rule) : justification);
                if (status == BR_DONE) { finish({candidate, prefix}); continue; }
                if (!schedule_revisit(request, candidate, prefix)) {
                    a.rollback(mark);
                    finish({current, current_prefix}, true, true, true);
                }
            }
            return values[0];
        }
    };

    // Normalization links processed nodes to their results without maintaining query
    // state, so that state is checked only after the run's transaction rolls back.
    void run(expr* term, expr_ref& result, proof_ref& pr) {
        config.check_state();
        run_scoped(term, result, pr);
        config.check_state();
    }
    void run_scoped(expr* term, expr_ref& result, proof_ref& pr) {
        expr_ref input(term, config.manager);
        steps = 0;
        if (!config.manager.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
        config.prepare_plugins();
        config.discard_stale_batch_work();
        node_id root;
        bool persistent = config.batch && !config.app_reduce;
        if (persistent) root = config.bridge.import_expr(input);
        vector<expr*> published;
        run_transaction(input, root, persistent, published, result, pr);
        // Cache hits import results; keep newly published results for the rest of the batch.
        for (auto* source : published) {
            auto it = cache.find(source);
            if (it != cache.end()) config.bridge.import_expr(it->second.result);
        }
    }
    void run_transaction(expr_ref const& input, node_id root, bool persistent, vector<expr*>& published,
                         expr_ref& result, proof_ref& pr) {
        bool proofs = config.manager.proofs_enabled();
        expr* term = input.get();
        transaction scope(config.arena);
        struct run_depth {
            unsigned& n;
            explicit run_depth(unsigned& n): n(n) { ++n; }
            ~run_depth() { --n; }
        } depth(config.active_runs);
#ifdef Z3DEBUG
        SASSERT(cache_proofs < 0 || cache_proofs == static_cast<int>(proofs));
        cache_proofs = proofs;
#endif
        auto it = cache.find(term);
        if (!config.app_reduce && it != cache.end()) {
            proof_ref proof(it->second.proof, config.manager);
            if (proofs && !proof) proof = config.manager.mk_reflexivity(input);
            result = it->second.result;
            pr = proof;
            return;
        }
        if (!persistent) root = config.bridge.import_expr(input);
        if (!persistent || !config.batch_roots.contains(term->get_id())) config.arena.add_root(root);
        node_set app_cache;
        if (config.app_reduce) {
            // Discount import pins before callback/proof ASTs add references: the table,
            // the definition version and the bridge each hold one.
            for (unsigned i = 0; i < config.bridge.num_imported(); ++i) {
                auto* source = config.bridge.original(i);
                unsigned pins = 3;
                if (source != input.get() &&
                    (is_quantifier(source) || (is_app(source) && to_app(source)->get_num_args())) &&
                    source->get_ref_count() > pins + 1)
                    app_cache.insert(config.bridge.imported_node(i));
            }
        }
        bool cache_all = config.m_rewriter_params.cache_all();
        // Without proofs, a batch keeps each formula's work: its rewrite records then
        // serve later formulas directly, instead of exporting shared results to the
        // expression cache, rolling back and importing them again. Proof records index
        // a per-call trace, so proof mode rolls back.
        bool keep = persistent && !proofs;
        normalization work(*this, proofs, keep ? nullptr : &cache, cache_all, &app_cache, input,
                           keep ? &config.batch_shared : nullptr, keep ? &config.batch_produced : nullptr);
        // A failed formula rolls back, possibly below rows the shared marks refer to, so
        // the next formula discards all kept work.
        struct shared_guard {
            imp& config;
            bool active;
            ~shared_guard() {
                if (!active) return;
                config.batch_shared = node_set();
                config.batch_produced = node_set();
                config.batch_stale = true;
            }
        } guard{config, keep};
        if (config.app_reduce) work.skip_cache = root;
        auto normalized = work.normalize(root);
        expr_ref output = config.bridge.export_expr(normalized.node);
        proof_ref proof = proofs ? work.trace.extract(normalized.reason) : proof_ref(config.manager);
        if (proofs && !proof) proof = config.manager.mk_reflexivity(input);
        if (!keep) work.publish_cache();
        result = output;
        pr = proof;
        work.commit_cache();
        if (persistent) published = work.inserted_cache;
        if (keep) {
            scope.commit();
            guard.active = false;
            config.batch_kept = true;
            if (!config.batch_undo && config.active_runs == 1 && config.arena.num_scopes() == 0) {
                config.arena.forget_undo();
                config.batch_forgotten = true;
            }
        }
    }
    void operator()(expr* term, expr_ref& result, proof_ref& pr) { run(term, result, pr); }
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
        normalization work(*this, config.manager.proofs_enabled(), nullptr, false, nullptr, q);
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
void arena_rewriter::imp::reset_cache() {
    if (ast_backend) ast_backend->invalidate();
    if (batch_kept) batch_stale = true;
}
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
    auto const& p = *m_imp->m_arena_params;
    // Local lookahead normalizes each trial within a bounded set of ancestors (sea-mlir's
    // lookahead follows up only at a step's result and users); one unbounded pass over all
    // committed changes restores the fixpoint afterwards.
    bool bounded = p.query_lookahead() && p.query_lookahead_local() && frozen.empty();
    unsigned max_ancestors = bounded ? p.query_lookahead_max_ancestors() : UINT_MAX;
    auto start = m_imp->arena.mark();
    auto result = query_lookahead::run(m_imp->b, p,
        [&](family_id family) { return m_imp->get_plugin(family); },
        [&](std::function<void()> const& charge, rewrite_arena::checkpoint const* since) {
            if (since) normalize_query_since(*since, charge, max_ancestors);
            else normalize_query(charge);
        }, step, frozen);
    if (bounded && result.accepted && max_ancestors != UINT_MAX) normalize_query_since(start, step);
    check_state();
    return result;
}
void arena_rewriter::normalize_query(std::function<void()> const& step,
                                     std::function<bool(node_id)> const& extra, bool permanent) {
    check_state();
    m_imp->refresh_global_rewriter_params();
    auto& a = m_imp->arena;
    if (permanent) a.forget_undo();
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
        // Outside a completion sweep every visited node also enters known, which already
        // prunes the walk: a per-call set would only repeat it, and zeroing one sized to the
        // newest (highest) row made each rewrite's walk cost the arena's size.
        auto& seen = completion ? swept : known;
        if (seen.contains(root)) return;
        todo.push_back({root});
        while (!todo.empty()) {
            if (!m().inc()) throw rewriter_exception(Z3_CANCELED_MSG);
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
            auto mark = a.mark();
            node_id result;
            symbol rule;
            vector<node_id> parents;
            // Parents are listed only for a rewrite: listing a shared node's parents costs its
            // fanout, and most queued nodes do not change. A reduction's new rows are not live
            // over n yet, and the extra hook sees the unmodified arena.
            bool rewritten = reduce_node(n, result, rule) && !m_imp->b.equal(n, result);
            if (rewritten) {
                parents = a.parents(n);
                step();
                a.replace(n, result, rule);
                if (permanent) a.forget_undo();
                // A false root makes the query unsatisfiable: the remaining rewrites cannot
                // change that, and each one preserves equivalence (sage/app7: 198k steps
                // after the first false root, against 29k for arena-simplify).
                if (m_imp->b.is_false(a.find(n)) && a.is_root(a.find(n))) {
                    check_state();
                    return;
                }
            }
            else {
                a.rollback(mark);
                if (extra) {
                    parents = a.parents(n);
                    rewritten = extra(n);
                }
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
void arena_rewriter::normalize_query_since(rewrite_arena::checkpoint since, std::function<void()> const& step,
                                           unsigned max_ancestors) {
    unsigned const max_bounded_arity = 32;
    check_state();
    m_imp->refresh_global_rewriter_params();
    auto& a = m_imp->arena;
    vector<node_id> changes, seeds, queue;
    while (true) {
        a.query_changes(since, changes);
        if (changes.empty()) break;
        since = a.mark();
        // Rules read their whole cone: structure (edges retarget on replace), use counts and
        // root status. Every live ancestor of a changed node is therefore a candidate.
        node_set seeded;
        seeds.reset();
        auto seed = [&](node_id n) {
            n = a.find(n);
            if (seeded.contains(n) || a.is_replaced(n) || !a.query_uses(n)) return;
            seeded.insert(n);
            seeds.push_back(n);
        };
        for (auto c : changes)
            if (a.contains(c)) seed(c);
        unsigned direct = seeds.size();
        // A bounded pass also leaves wide ancestors (large junctions) alone: re-reducing one costs
        // its whole width for a change in one operand.
        bool bounded = max_ancestors != UINT_MAX;
        // Bounded, only the direct users of changed rows with at most max_ancestors live uses are
        // seeded (sea-mlir follows a step up to its result's users): a shared leaf whose count
        // merely changed does not drag in its whole fanout, and deeper ancestors wait for the
        // final unbounded pass.
        for (unsigned i = 0; i < (bounded ? direct : seeds.size()); ++i) {
            if (!m().inc()) throw rewriter_exception(Z3_CANCELED_MSG);
            if (bounded && a.query_uses(seeds[i]) > max_ancestors) continue;
            for (auto use : a.uses(seeds[i]))
                if (!bounded || a.num_args(use.parent) <= max_bounded_arity) seed(use.parent);
        }
        // Children before parents, as in normalize_query's sweep.
        node_set queued;
        queue.reset();
        struct frame { node_id n; unsigned next = 0; };
        vector<frame> todo;
        for (auto s : seeds) {
            if (queued.contains(s)) continue;
            todo.push_back({s});
            queued.insert(s);
            while (!todo.empty()) {
                if (!m().inc()) throw rewriter_exception(Z3_CANCELED_MSG);
                auto& f = todo.back();
                if (f.next < a.num_args(f.n)) {
                    auto child = a.find(a.arg(f.n, f.next++));
                    if (seeded.contains(child) && !queued.contains(child)) {
                        queued.insert(child);
                        todo.push_back({child});
                    }
                }
                else {
                    queue.push_back(f.n);
                    todo.pop_back();
                }
            }
        }
        queued = node_set();
        for (auto n : queue) queued.insert(n);
        for (unsigned next = 0; next < queue.size(); ++next) {
            auto n = queue[next];
            queued.erase(n);
            if (a.is_replaced(n) || !a.query_uses(n)) continue;
            auto mark = a.mark();
            node_id result;
            symbol rule;
            if (!reduce_node(n, result, rule) || m_imp->b.equal(n, result)) {
                a.rollback(mark);
                continue;
            }
            // Only after a reduction: listing a shared node's parents costs its fanout. Rows the
            // reduction made over n are not live (the result does not contain n).
            auto parents = a.parents(n);
            step();
            a.replace(n, result, rule);
            // New nodes under the result changed use counts; the next round seeds them.
            for (auto parent : parents) {
                parent = a.find(parent);
                if (!a.is_replaced(parent) && a.query_uses(parent) && !queued.contains(parent)) {
                    queued.insert(parent);
                    queue.push_back(parent);
                }
            }
        }
        check_state();
    }
}
void arena_rewriter::register_plugin(rewriter_plugin* p) { m_imp->register_plugin(p); }
void arena_rewriter::register_certified_plugin(certified_rewriter_plugin* p) { m_imp->register_certified_plugin(p); }
void arena_rewriter::updt_params(params_ref const& params) { m_imp->reset_cache(); m_imp->updt_params(params); }
void arena_rewriter::begin_batch(bool keep_undo) {
    if (m_imp->batch) throw std::logic_error("nested arena rewriter batch");
    if (!keep_undo && !m_owned_arena) throw std::invalid_argument("arena rewriter batch without undo needs its own arena");
    m_imp->batch_undo = keep_undo;
    m_imp->batch_forgotten = false;
    m_imp->batch.emplace(m_imp->arena.mark());
    // The query is the whole goal: register every query root once for the batch rather
    // than once per formula, which re-walked shared cones for each formula.
    m_imp->batch_roots.reset();
    try {
        // A permanent import without undo: journal nothing instead of journaling each root's
        // allocations and query counts and then forgetting them (a2t17).
        if (!keep_undo && m_imp->arena.num_scopes() == 0 && m_imp->params.get_bool("arena_unjournaled_import", true)) {
            m_imp->batch_forgotten = true;
            struct resume {
                rewrite_arena& a;
                ~resume() { a.suspend_undo(false); }
            } guard{m_imp->arena};
            m_imp->arena.suspend_undo(true);
            // The query roots are the goal's formulas, held by query_roots: trusted imports.
            for (expr* e : m_imp->query_roots) {
                if (m_imp->batch_roots.contains(e->get_id())) continue;
                m_imp->batch_roots.insert(e->get_id());
                m_imp->arena.add_root(m_imp->bridge.import_expr(e, true));
            }
        }
        else for (expr* e : m_imp->query_roots) {
            if (m_imp->batch_roots.contains(e->get_id())) continue;
            m_imp->batch_roots.insert(e->get_id());
            m_imp->arena.add_root(m_imp->bridge.import_expr(e));
            // The imported query is permanent too; its journal is as large as the query.
            if (!keep_undo && m_imp->arena.num_scopes() == 0) {
                m_imp->arena.forget_undo();
                m_imp->batch_forgotten = true;
            }
        }
        m_imp->batch_work.emplace(m_imp->arena.mark());
    }
    catch (...) {
        end_batch();
        throw;
    }
}
void arena_rewriter::end_batch() {
    if (!m_imp->batch) return;
    if (m_imp->batch_forgotten) throw std::logic_error("arena rewriter batch without undo cannot be ended");
    auto mark = *m_imp->batch;
    m_imp->batch.reset();
    m_imp->batch_work.reset();
    m_imp->batch_kept = m_imp->batch_stale = false;
    m_imp->batch_undo = true;
    m_imp->batch_shared = node_set();
    m_imp->batch_produced = node_set();
    m_imp->batch_roots.reset();
    m_imp->arena.rollback(mark);
}
bool arena_rewriter::expanding_root(expr* e) const {
    auto& i = *m_imp;
    if (i.app_reduce || !i.certified_plugins.empty() || i.m_options.reduce_lookahead || i.manager.proofs_enabled() ||
        !i.m_options.skip_expanding_roots)
        return false;
    auto* basic = dynamic_cast<basic_rewriter*>(i.get_plugin(i.manager.get_basic_family_id()));
    return basic && basic->root_difference_final(e);
}
void arena_rewriter::set_query_roots(unsigned count, expr* const* roots) {
    m_imp->reset_cache();
    m_imp->query_roots.reset();
    m_imp->query_uses.reset();
    ptr_vector<expr> pending;
    auto visit = [&](expr* e) {
        m_imp->query_uses.reserve(e->get_id() + 1, 0);
        if (++m_imp->query_uses[e->get_id()] == 1) pending.push_back(e);
    };
    for (unsigned i = 0; i < count; ++i) {
        m_imp->query_roots.push_back(roots[i]);
        visit(roots[i]);
    }
    while (!pending.empty()) {
        if (!m().inc()) throw rewriter_exception(Z3_CANCELED_MSG);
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
    arena_params::collect_param_descrs(r);
    r.insert("arena_theory_rewriters", CPK_SYMBOL,
             "theory rule source for basic, array and bv (ARENA2_PLAN.md 14, 19.2): mixed or arena (arena rules), legacy (src/ast/rewriter mk_app_core/mk_eq_core) or |legacy:<family>,...|; arith, seq, char, datatype, datalog_relation, fpa and pb always use the legacy rules (19.9 N3b.9, N4)",
             "mixed");
    r.insert("arena_legacy_final", CPK_BOOL,
             "legacy arith rules: normalize a non-final result in the adapter and return it as final, instead of an engine revisit (ARENA2_PLAN.md 19.9 N3b.8)", "true");
    r.insert("arena_profile", CPK_BOOL,
             "attribute plugin reduce calls and time per theory family (ARENA2_PLAN.md 16.3 P1)", "false");
    r.insert("arena_distinct_done", CPK_BOOL,
             "binary distinct over uninterpreted applications of an uninterpreted or datatype sort is final (a2t8)", "true");
    r.insert("arena_defer_linear", CPK_BOOL,
             "leave a difference under an arithmetic comparison to the comparison instead of reducing it first (a2t11)", "true");
    r.insert("arena_unjournaled_import", CPK_BOOL,
             "batch without undo: import the query roots without journaling (a2t17)", "true");
    r.insert("arena_skip_expanding_roots", CPK_BOOL,
             "arena-simplify with arena_no_expand: leave root binary distinct atoms over uninterpreted terms unrewritten (a2t16)", "true");
    r.insert("arena_reduce_args", CPK_BOOL,
             "reduce and/or over their new arguments before building them, like rewriter_tpl (a2t20)", "true");
    r.insert("arena_junction_done", CPK_BOOL,
             "a rebuilt and/or whose operands were not flattened is final (BR_DONE) instead of reduced again (a2t18)", "true");
    r.insert("arena_distinct_single", CPK_BOOL,
             "return the single difference of a binary distinct without building a conjunction (a2t16)", "true");
    r.insert("arena_arith_distinct_done", CPK_BOOL,
             "with arena_distinct_done, also return binary distinct over uninterpreted Int/Real atoms as final (a2t15)", "true");
    r.insert("arena_sort_changed_only", CPK_BOOL,
             "with sort_disjunctions, an existing disjunction is sorted only when it otherwise changes (a2t28; default since N8.7, with arena_merge_clauses merging differently ordered duplicates)", "true");
    r.insert("arena_merge_clauses", CPK_BOOL,
             "with arena_sort_changed_only, merge a kept disjunction with an earlier one over the same operands in any order, without rebuilding it sorted (N8.4)", "true");
    r.insert("arena_aig_rules", CPK_BOOL,
             "and/or: apply the two-level AIG rules of aig.cpp (strengthen an operand by a sibling literal, absorb, binary resolution); smaller operands are rebuilt only when single-use", "true");
    r.insert("arena_bv_offset_sum", CPK_BOOL,
             "a bit-vector sum of distinct plain terms and one nonzero numeral is unchanged (a2t27)", "true");
    r.insert("arena_bv_ashr_expand", CPK_BOOL,
             "rewrite (bvashr x k) with numeral k and unknown sign bit to a concat of sign copies and an extract; legacy keeps the shift", "false");
    r.insert("arena_defer_bv_chain", CPK_BOOL,
             "with arena_defer_linear, leave a bit-vector sum or difference under a bit-vector sum or difference to the parent (a2t26)", "true");
    r.insert("arena_revisit_reads", CPK_BOOL,
             "a revisit candidate rereading a produced result is not another use of it (a2t22)", "true");
    r.insert("arena_flatten_once", CPK_BOOL,
             "flatten an associative chain only at its top, not at every link (ARENA2_PLAN.md 16, a2t6)", "true");
}
void arena_rewriter::set_flat_and_or(bool f) { m_imp->reset_cache(); m_imp->flat_and_or = f; m_imp->update_basic(); }
void arena_rewriter::set_order_eq(bool f) { m_imp->reset_cache(); m_imp->order_eq = f; m_imp->update_basic(); }
unsigned arena_rewriter::get_cache_size() const { return m_imp->ast_backend ? m_imp->ast_backend->get_cache_size() : 0; }
size_t arena_rewriter::memory_budget() const {
    return m_imp->m_options.memory_budget ? m_imp->m_options.max_memory : SIZE_MAX;
}
unsigned arena_rewriter::get_num_steps() const { return m_imp->ast_backend ? m_imp->ast_backend->get_num_steps() : 0; }
void arena_rewriter::collect_statistics(::statistics& st) const {
    m_imp->lookahead.collect_statistics(st);
    auto const& c = m_imp->counters;
    auto add = [&](char const* name, uint64_t value) { st.update(name, static_cast<double>(value)); };
    add("arena.allocations", c.allocations);
    add("arena.peak-nodes", c.peak_nodes);
    add("arena.peak-query-nodes", c.peak_query_nodes);
    add("arena.query-visits", c.query_visits);
    add("arena.signature-finds", m_imp->arena.signature_finds());
    add("arena.signature-probes", m_imp->arena.signature_probes());
    add("arena.peak-undo-bytes", c.peak_undo_bytes);
    add("arena.peak-history-bytes", c.peak_history_bytes);
    add("arena.ancestor-visits", c.ancestor_visits);
    add("arena.child-version-entries", c.child_version_entries);
    add("arena.snapshots", c.snapshots);
    add("arena.comparison-pairs", c.comparison_pairs);
    add("arena.comparison-descents", c.comparison_descents);
    add("arena.equality-pairs", c.equality_pairs);
    add("arena.comparison-walks", c.comparison_walks);
    add("arena.normalization-visits", c.normalization_visits);
    add("arena.ast-cache-hits", c.ast_cache_hits);
    add("arena.normalization-cache-hits", c.normalization_cache_hits);
    add("arena.normalization-fast-hits", c.normalization_fast_hits);
    add("arena.ast-child-visits", c.ast_child_visits);
    add("arena.normalization-request-entries", c.normalization_request_entries);
    add("arena.normalization-frames", c.normalization_frames);
    add("arena.normalization-revisits", c.normalization_revisits);
    add("arena.normalization-revisit-cycles", c.normalization_revisit_cycles);
    add("arena.normalization-guard-cuts", c.normalization_guard_cuts);
    add("arena.reduce-failed", c.reduce_failed);
    add("arena.reduce-done", c.reduce_done);
    add("arena.reduce-rewrite", c.reduce_rewrite);
    add("arena.cross-theory-hits", c.cross_theory_hits);
    // statistics keeps key pointers: intern the dynamic names in the symbol table.
    for (auto const& [fid, p] : m_imp->family_profiles) {
        std::string prefix = std::string("arena.profile.") + m().get_family_name(fid).str();
        st.update(symbol((prefix + ".calls").c_str()).bare_str(), static_cast<double>(p.calls));
        st.update(symbol((prefix + ".failed").c_str()).bare_str(), static_cast<double>(p.failed));
        st.update(symbol((prefix + ".ms").c_str()).bare_str(), static_cast<double>(p.nanoseconds) / 1e6);
    }
    static char const* const step_names[] = {"arena.engine.enter-ms", "arena.engine.children-ms", "arena.engine.rebuild-ms",
                                             "arena.engine.reduce-ms", "arena.engine.finish-ms"};
    for (unsigned i = 0; i < imp::num_engine_steps; ++i)
        st.update(step_names[i], static_cast<double>(m_imp->engine_ns[i]) / 1e6);
    for (auto const& [key, entry] : m_imp->operator_profiles) {
        auto const& [label, p] = entry;
        std::string prefix = "arena.op." + label;
        st.update(symbol((prefix + ".calls").c_str()).bare_str(), static_cast<double>(p.calls));
        st.update(symbol((prefix + ".failed").c_str()).bare_str(), static_cast<double>(p.failed));
        st.update(symbol((prefix + ".ms").c_str()).bare_str(), static_cast<double>(p.nanoseconds) / 1e6);
    }
}
void arena_rewriter::reset_statistics() {
    m_imp->lookahead.reset_statistics();
    m_imp->counters = {};
    m_imp->family_profiles.clear();
    m_imp->operator_profiles.clear();
    for (auto& ns : m_imp->engine_ns) ns = 0;
}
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
    m_imp->flat_and_or = false;
    m_imp->order_eq = false;
    m_imp->update_basic();
}
void arena_rewriter::reset() {
    if (m_imp->ast_backend) m_imp->ast_backend->reset();
}

app_rewriter::app_rewriter(ast_manager& m, reducer reduce) {
    if (!reduce) throw std::invalid_argument("arena application reducer is empty");
    m_rewriter = alloc(arena_rewriter, m, arena_rewriter::app_policy{}, std::move(reduce));
}
app_rewriter::~app_rewriter() = default;
ast_manager& app_rewriter::m() const { return m_rewriter->m(); }
unsigned app_rewriter::get_num_steps() const { return m_rewriter->get_num_steps(); }
unsigned app_rewriter::get_cache_size() const { return m_rewriter->get_cache_size(); }
void app_rewriter::operator()(expr* term, expr_ref& result, proof_ref& pr) {
    pr = nullptr;
    m_rewriter->m_imp->ast().run(term, result, pr);
}
void app_rewriter::operator()(expr* term, expr_ref& result) {
    proof_ref pr(m());
    operator()(term, result, pr);
}
void app_rewriter::reset() { m_rewriter->m_imp->ast_backend = nullptr; }

}
