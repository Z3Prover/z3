/*++
Copyright (c) 2026 Microsoft Corporation

--*/
#pragma once

#include "ast/ast.h"
#include "ast/arena2/arena2_app_rewriter.h"
#include "ast/arena2/rewrite_arena2.h"
#include "ast/arena2/arena2_query_lookahead.h"
#include "util/params.h"
#include <functional>

class statistics;

namespace arena2 {

class rewrite_arena;
class rewriter_plugin;
class certified_rewriter_plugin;

class arena_rewriter {
    friend class rewrite_session;
    friend class solve_eqs_arena;
    friend class app_rewriter;
    friend class value_propagator;
    friend class context_solver;
    struct app_policy {};
    arena_rewriter(ast_manager& m, app_policy, app_rewriter::reducer reduce);
    scoped_ptr<rewrite_arena> m_owned_arena;
    struct imp;
    scoped_ptr<imp> m_imp;
    bool reduce_node(rewrite_arena::node_id n, rewrite_arena::node_id& result, symbol& rule);
    void prepare_plugins();
    void check_state() const;
    // permanent: no caller rolls back across this call, so each replacement drops the undo
    // journal (it grows with every replacement's ancestor cone).
    void normalize_query(std::function<void()> const& step,
                         std::function<bool(rewrite_arena::node_id)> const& extra = {},
                         bool permanent = false);
    // Restores a fixpoint of normalize_query after edits since `since`, given that the query
    // was at one there: only nodes whose use counts changed, and their parents, can reduce.
    // max_ancestors bounds the live ancestors seeded per round beyond the changed rows; a bounded
    // normalization need not reach a fixpoint (lookahead trials restore it once at the end).
    void normalize_query_since(rewrite_arena::checkpoint since, std::function<void()> const& step,
                               unsigned max_ancestors = UINT_MAX);
    query_lookahead::result lookahead_query(std::function<void()> const& step, unsigned_vector const& frozen = {});
public:
    explicit arena_rewriter(ast_manager& m, params_ref const& params = params_ref());
    explicit arena_rewriter(rewrite_arena& arena, params_ref const& params = params_ref());
    ~arena_rewriter();
    arena_rewriter(arena_rewriter const&) = delete;
    arena_rewriter& operator=(arena_rewriter const&) = delete;
    // Takes ownership, including on failure; duplicate or unknown families are rejected.
    void register_plugin(rewriter_plugin* plugin);
    void register_certified_plugin(certified_rewriter_plugin* plugin);
    void updt_params(params_ref const& params);
    // Pin the original query while its assertions are normalized individually.
    void set_query_roots(unsigned count, expr* const* roots);
    // A root formula whose arena2 rewrite is known to be a single final step that adds one
    // node (binary distinct to (not (= y x))). Callers that keep originals whose rewrite grows
    // the goal may skip rewriting it (a2t16).
    bool expanding_root(expr* e) const;
    // Within a batch, imported inputs persist across operator() calls, so formulas sharing
    // subterms import them once; end_batch rolls them back. Batches do not nest.
    // Without keep_undo (owned arena only) each formula's kept work becomes permanent,
    // which drops its undo journal: the batch cannot be ended, and the caller discards
    // the rewriter instead (as arena-simplify does).
    void begin_batch(bool keep_undo = true);
    void end_batch();

    // Internalize once, normalize arena nodes, then export expressions and proofs.
    ast_manager& m() const;
    static void get_param_descrs(param_descrs& r);
    void set_flat_and_or(bool f);
    void set_order_eq(bool f);
    unsigned get_cache_size() const;
    unsigned get_num_steps() const;
    // The allocation limit derived from arena_memory_budget, or SIZE_MAX. Steps and arena
    // node allocations that find it exceeded throw rewriter_exception(Z3_MAX_MEMORY_MSG).
    size_t memory_budget() const;
    void collect_statistics(::statistics& st) const;
    void reset_statistics();
    void operator()(expr_ref& term);
    void operator()(expr* t, expr_ref& result);
    void operator()(expr* t, expr_ref& result, proof_ref& result_pr);
    expr_ref mk_app(func_decl* f, unsigned num_args, expr* const* args);
    expr_ref mk_app(func_decl* f, ptr_vector<expr> const& args) { return mk_app(f, args.size(), args.data()); }
    expr_ref mk_app(func_decl* f, expr_ref_vector const& args) { return mk_app(f, args.size(), args.data()); }
    expr_ref mk_eq(expr* a, expr* b);
    bool reduce_quantifier(quantifier* old_q, expr* new_body, expr* const* new_patterns,
                           expr* const* new_no_patterns, expr_ref& result, proof_ref& result_pr);
    void cleanup();
    // Reset the step count; cached results are retained. A rewriter must be used in
    // one proof mode: either always with proofs enabled or always without.
    void reset();
};

}
