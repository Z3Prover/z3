/*++
Copyright (c) 2026 Microsoft Corporation

--*/
#pragma once

#include "ast/ast.h"
#include "ast/arena/app_rewriter.h"
#include "ast/arena/rewrite_arena.h"
#include "ast/arena/query_lookahead.h"
#include "util/params.h"
#include <functional>

class expr_substitution;
class statistics;

namespace arena {

class rewrite_arena;
class rewriter_plugin;
class certified_rewriter_plugin;

class arena_rewriter {
    friend class rewrite_session;
    friend class solve_eqs_arena;
    friend class app_rewriter;
    friend class value_propagator;
    struct app_policy {};
    arena_rewriter(ast_manager& m, app_policy, app_rewriter::reducer reduce);
    scoped_ptr<rewrite_arena> m_owned_arena;
    struct imp;
    scoped_ptr<imp> m_imp;
    bool reduce_node(rewrite_arena::node_id n, rewrite_arena::node_id& result, symbol& rule);
    void prepare_plugins();
    void check_state() const;
    void normalize_query(std::function<void()> const& step,
                         std::function<bool(rewrite_arena::node_id)> const& extra = {});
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

    // Internalize once, normalize arena nodes, then export expressions and proofs.
    ast_manager& m() const;
    static void get_param_descrs(param_descrs& r);
    void set_flat_and_or(bool f);
    void set_order_eq(bool f);
    unsigned get_cache_size() const;
    unsigned get_num_steps() const;
    void collect_statistics(::statistics& st) const;
    void reset_statistics();
    void operator()(expr_ref& term);
    void operator()(expr* t, expr_ref& result);
    void operator()(expr* t, expr_ref& result, proof_ref& result_pr);
    expr_ref operator()(expr* n, unsigned num_bindings, expr* const* bindings);
    expr_ref mk_app(func_decl* f, unsigned num_args, expr* const* args);
    expr_ref mk_app(func_decl* f, ptr_vector<expr> const& args) { return mk_app(f, args.size(), args.data()); }
    expr_ref mk_app(func_decl* f, expr_ref_vector const& args) { return mk_app(f, args.size(), args.data()); }
    expr_ref mk_eq(expr* a, expr* b);
    bool reduce_quantifier(quantifier* old_q, expr* new_body, expr* const* new_patterns,
                           expr* const* new_no_patterns, expr_ref& result, proof_ref& result_pr);
    void cleanup();
    // Reset the installed substitution; unchanged contexts retain their cached results.
    void reset();
    void set_substitution(expr_substitution* s);
    expr_dependency* get_used_dependencies();
    void reset_used_dependencies();
};

}
