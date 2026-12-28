/*++
Copyright (c) 2018 Microsoft Corporation

Module Name:

    recfun_rewriter.cpp

Abstract:

    Rewriter recursive function applications to values

Author:

    Nikolaj Bjorner (nbjorner) 2020-04-26


--*/


#include "ast/rewriter/recfun_rewriter.h"
#include "ast/rewriter/var_subst.h"
#include "ast/datatype_decl_plugin.h"
#include "ast/for_each_expr.h"
#include "ast/ast_ll_pp.h"
#include "params/rewriter_params.hpp"

void recfun_rewriter::updt_params(params_ref const &p) {
    rewriter_params rp(p);
    m_recfun_unfold = rp.unfold_recursive_functions();
    m_max_unfolds = rp.max_recfun_unfoldings();
    m_arena_rules = rp.recfun_arena_rules();
}

bool recfun_rewriter::is_nonrecursive_body(func_decl* f) {
    if (!m_rec.has_def(f) || !m_rec.get_def(f).get_rhs())
        return false;
    expr* r = m_rec.get_def(f).get_rhs();
    if (has_quantifiers(r))
        return false;
    for (expr* t : subterms::all(expr_ref(r, m))) {
        if (m_rec.is_defined(t))
            return false;
        if (!m_recfun_unfold && is_uninterp(t))
            return false;
        if (is_var(t) && to_var(t)->get_idx() >= f->get_arity())
            return false;
    }
    return true;
}

bool recfun_rewriter::inc_unfold(func_decl* f, unsigned num_args, expr* const* args) {
    if (m_blocked.empty() && m_num_unfolds < m_max_unfolds) {
        ++m_num_unfolds;
        return true;
    }
    app_ref a(m.mk_app(f, num_args, args), m);
    if (m_blocked.contains(a))
        return false;
    if (m_num_unfolds < m_max_unfolds) {
        ++m_num_unfolds;
        return true;
    }
    IF_VERBOSE(10, verbose_stream() << "(recfun-rewriter :unfold-limit " << m_max_unfolds << " :blocked " << mk_bounded_pp(a, m, 2) << ")\n");
    m_blocked.insert(a);
    m_pinned.push_back(a);
    return false;
}
    
br_status recfun_rewriter::mk_app_core(func_decl * f, unsigned num_args, expr * const * args, expr_ref & result) {
    if (m_arena_rules && m_rec.is_defined(f) && is_nonrecursive_body(f)) {
        if (!inc_unfold(f, num_args, args))
            return BR_FAILED;
        var_subst sub(m);
        result = sub(m_rec.get_def(f).get_rhs(), num_args, args);
        return BR_REWRITE_FULL;
    }
    if (m_rec.is_defined(f) && num_args > 0) {
        if (!m_rec.has_def(f))
            return BR_FAILED;
        recfun::def const& d = m_rec.get_def(f);
        if (!d.get_rhs())
            return BR_FAILED;
        auto r = d.get_rhs();
        // Leave cycles through unconditional bodies to the resource-limited theory solver.
        if (d.is_fun_macro()) {
            ptr_vector<func_decl> todo;
            ast_mark visited;
            todo.push_back(f);
            visited.mark(f, true);
            for (unsigned i = 0; i < todo.size(); ++i) {
                for (expr* t : subterms::all(expr_ref(m_rec.get_def(todo[i]).get_rhs(), m))) {
                    if (!m_rec.is_defined(t))
                        continue;
                    func_decl* g = to_app(t)->get_decl();
                    if (g == f)
                        return BR_FAILED;
                    if (m_rec.has_def(g) && m_rec.get_def(g).is_fun_macro() && !visited.is_marked(g)) {
                        visited.mark(g, true);
                        todo.push_back(g);
                    }
                }
            }
        }
        bool safe_to_subst = true;
        for (unsigned i = 0; i < num_args; ++i) 
            if (!m.is_value(args[i]))
                safe_to_subst = false;
        if (!m_recfun_unfold) {
            for (auto t : subterms::all(expr_ref(r, m)))
                if (is_uninterp(t))
                    return BR_FAILED;
        }            

        // check if there is an argument that is a constructor
        // such that the recursive function can be partially evaluated.
        // At most one kind of accessor is allowed to prevent recursive
        // patterns that reconstruct the argument indirectly, unless the
        // argument is ground: accessors of a ground constructor term are
        // strictly smaller ground terms, so unfolding terminates.
        // Model evaluation relies on the ground case to check a quantifier over a
        // recursively defined function whose recursion argument is ground
        // (e.g. forall a. isList(a, items)) - see smt_model_finder.
        if (!safe_to_subst && !has_quantifiers(r)) {
            datatype::util u(m);
            for (unsigned i = 0; i < num_args; ++i) {
                auto arg = args[i];
                if (u.is_constructor(arg) && is_decreasing_arg(f, i, is_ground(arg))) {
                    safe_to_subst = true;
                    break;
                }
            }            
        }
        if (safe_to_subst) {
            // Unfolding need not terminate. Leave applications that exceed the
            // budget to the resource-limited theory solver.
            if (!inc_unfold(f, num_args, args))
                return BR_FAILED;
            var_subst sub(m);
            result = sub(d.get_rhs(), num_args, args);
            return BR_REWRITE_FULL;
        }
        return BR_FAILED;
        
    }
    else 
        return BR_FAILED;
}

bool recfun_rewriter::is_decreasing_arg(func_decl* f, unsigned i, bool allow_any_accessor) {
    if (!m_rec.is_defined(f) || !m_rec.has_def(f))
        return false;
    recfun::def const& d = m_rec.get_def(f);
    expr* r = d.get_rhs();
    if (!r || has_quantifiers(r))
        return false;
    datatype::util u(m);
    unsigned num_args = f->get_arity();
    unsigned idx = num_args - i - 1;
    func_decl* dec_fun = nullptr;
    for (auto t : subterms::all(expr_ref(r, m))) {
        if (is_app(t) && any_of(*to_app(t), [&](expr* e) { return is_var(e) && to_var(e)->get_idx() == idx; })) {
            if (!u.is_accessor(t) && !u.is_is(t) && !u.is_recognizer(t))
                return false;
            if (u.is_accessor(t)) {
                if (!allow_any_accessor && dec_fun && to_app(t)->get_decl() != dec_fun)
                    return false;
                dec_fun = to_app(t)->get_decl();
            }
        }
    }
    if (allow_any_accessor) {
        // Using the argument only through accessors does not make the
        // recursion decrease on it: the body may rebuild a constructor
        // term for position i from other data and recurse on a different
        // argument, e.g. (f (tail s) (mk (proj_1 t) ...)) recursing on a
        // sequence s. Unfolding such a ground constructor argument never
        // terminates. Require every recursive call to pass a strict
        // accessor chain of the argument at position i.
        if (!dec_fun)
            return false;
        for (auto t : subterms::all(expr_ref(r, m))) {
            if (!is_app(t) || to_app(t)->get_decl() != f)
                continue;
            expr* a = to_app(t)->get_arg(i);
            bool strict = false;
            while (is_app(a) && u.is_accessor(a)) {
                a = to_app(a)->get_arg(0);
                strict = true;
            }
            if (!strict || !is_var(a) || to_var(a)->get_idx() != idx)
                return false;
        }
    }
    return dec_fun != nullptr || !allow_any_accessor;
}

bool recfun_rewriter::is_recfun_with_ground_recursion_args(app* t) {
    func_decl* f = t->get_decl();
    if (!m_rec.is_defined(f) || !m_rec.has_def(f))
        return false;
    bool has_decreasing = false;
    unsigned i = 0;
    for (expr* arg : *t) {
        sort* s = arg->get_sort();
        if (!is_ground(arg)) {
            if (!m.is_uninterp(s))
                return false;
        }
        else if (m_dt.is_datatype(s) && is_decreasing_arg(f, i, true)) {
            has_decreasing = true;
        }
        ++i;
    }
    return has_decreasing;
}
