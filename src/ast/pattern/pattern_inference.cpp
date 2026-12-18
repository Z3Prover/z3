/*++
Copyright (c) 2006 Microsoft Corporation

Module Name:

    pattern_inference.cpp

Abstract:

    <abstract>

Author:

    Leonardo de Moura (leonardo) 2006-12-08.

Revision History:

Rules:

- A pattern can contain a binder (lambda).
- A pattern can occur under a binder
- A pattern cannot contain bound variables

Patterns are down-shifted by number of bound variables in scope to 
align with quantifier where pattern is associated.


--*/

#include "util/warning.h"
#include "ast/pattern/pattern_inference.h"
#include "ast/ast_ll_pp.h"
#include "ast/ast_pp.h"
#include "ast/ast_util.h"
#include "ast/arith_decl_plugin.h"
#include "ast/array_decl_plugin.h"
#include "ast/normal_forms/pull_quant.h"
#include "ast/well_sorted.h"
#include "ast/for_each_expr.h"
#include "ast/rewriter/rewriter_def.h"

void smaller_pattern::save(expr * p1, expr * p2) {
    expr_pair e(p1, p2);
    if (!m_cache.contains(e)) {
        TRACE(smaller_pattern_proc, tout << "saving: " << p1->get_id() << " " << p2->get_id() << "\n";);
        m_cache.insert(e);
        m_todo.push_back(e);
    }
}

bool smaller_pattern::process(expr * p1, expr * p2) {
    m_todo.reset();
    m_cache.reset();
    save(p1, p2);
    while (!m_todo.empty()) {
        auto [p1, p2] = m_todo.back();
        m_todo.pop_back();
        ast_kind k1 = p1->get_kind();
        if (k1 != AST_VAR && k1 != p2->get_kind())
            return false;
        switch (k1) {
        case AST_APP: {
            app * app1 = to_app(p1);
            app * app2 = to_app(p2);
            unsigned num1  = app1->get_num_args();
            if (num1 != app2->get_num_args() || app1->get_decl() != app2->get_decl())
                return false;
            for (unsigned i = 0; i < num1; ++i)
                save(app1->get_arg(i), app2->get_arg(i));
            break;
        }
        case AST_VAR: {
            unsigned idx = to_var(p1)->get_idx();
            if (idx < m_bindings.size()) {
                if (m_bindings[idx] == 0)
                    m_bindings[idx] = p2;
                else if (m_bindings[idx] != p2)
                    return false;
            }
            // it is a variable bound by an external quantifier
            else if (p1 != p2)
                return false;
            break;
        }
        default:
            if (p1 != p2)
                return false;
            break;
        }
    }
    return true;
}

bool smaller_pattern::operator()(unsigned num_bindings, expr * p1, expr * p2) {
    m_bindings.resize(num_bindings);
    for (unsigned i = 0; i < num_bindings; ++i)
        m_bindings[i] = 0;
    return process(p1, p2);
}


#ifdef _TRACE
static void dump_app_vector(std::ostream & out, ptr_vector<app> const & v, ast_manager & m) {
    for (app * e : v) 
        out << mk_pp(e, m) << "\n";
}
#endif


#include "ast/pattern/database.h"


pattern_inference_cfg::pattern_inference_cfg(ast_manager & m, pattern_inference_params const & params):
    m(m),
    m_params(params),
    m_bfid(m.get_basic_family_id()),
    m_afid(m.mk_family_id("arith")),
    m_le(),
    m_nested_arith_only(true),
    m_block_loop_patterns(params.m_pi_block_loop_patterns),
    m_decompose_patterns(params.m_pi_decompose_patterns),
    m_candidates(m),
    m_pattern_weight_lt(m_candidates_info),
    m_collect(m, *this),
    m_contains_subpattern(*this),
    m_database(m) {
    if (params.m_pi_arith == AP_NO)
        register_forbidden_family(m_afid);
}

void pattern_inference_cfg::collect::operator()(expr * n, unsigned num_bindings) {
    SASSERT(m_info.empty());
    SASSERT(m_todo.empty());
    SASSERT(m_cache.empty());
    SASSERT(is_well_sorted(m, n));
    m_num_bindings = num_bindings;
    m_todo.push_back(entry(n, 0));
    while (!m_todo.empty()) {
        auto [n, delta] = m_todo.back();
        TRACE(collect, tout << "processing: " << n->get_id() << " " << delta << " kind: " << n->get_kind() << "\n";);
        TRACE(collect_info, tout << mk_pp(n, m) << "\n";);
        if (visit_children(n, delta)) {
            m_todo.pop_back();
            save_candidate(n, delta);
        }
    }
    reset();
}

inline void pattern_inference_cfg::collect::visit(expr * n, unsigned delta, bool & visited) {
    entry e(n, delta);
    if (!m_cache.contains(e)) {
        m_todo.push_back(e);
        visited = false;
    }
}

bool pattern_inference_cfg::collect::visit_children(expr * n, unsigned delta) {
    bool visited = true;
    unsigned i;
    switch (n->get_kind()) {
    case AST_APP:
        i = to_app(n)->get_num_args();
        while (i > 0) {
            --i;
            visit(to_app(n)->get_arg(i), delta, visited);
        }
        break;
    case AST_QUANTIFIER:
        visit(to_quantifier(n)->get_expr(), delta + to_quantifier(n)->get_num_decls(), visited);
        break;
    default:
        break;
    }
    return visited;
}

inline void pattern_inference_cfg::collect::save(expr * n, unsigned delta, info * i) {
    m_cache.insert(entry(n, delta), i);
    if (i != nullptr)
        m_info.push_back(i);
}

void pattern_inference_cfg::collect::save_candidate(expr * n, unsigned delta) {
    switch (n->get_kind()) {
    case AST_VAR: {
        uint_set free_vars, bound_vars;
        unsigned idx = to_var(n)->get_idx();
        if (delta <= idx && idx < m_num_bindings + delta) 
            free_vars.insert(idx - delta);
        else if (idx < delta)
            bound_vars.insert(idx);
        info * i = alloc(info, free_vars, bound_vars, 1);
        save(n, delta, i);
        return;
    }
    case AST_APP: {
        app *       c    = to_app(n);
        if (m_owner.is_forbidden(c)) {
            save(n, delta, nullptr);
            return;
        }

        if (c->get_num_args() == 0) {
            save(n, delta, alloc(info, uint_set(), uint_set(), 1));
            return;
        }

        uint_set free_vars, bound_vars;
        unsigned size  = 1;
        for (expr *child : *c) {
            info * child_info = nullptr;
            VERIFY(m_cache.find(entry(child, delta), child_info));
            if (!child_info) {
                save(n, delta, nullptr);
                return;
            }
            free_vars  |= child_info->m_free_vars;
            bound_vars |= child_info->m_bound_vars;
            size       += child_info->m_size;
        }

        save(n, delta, alloc(info, free_vars, bound_vars, size));
        // Remark: arithmetic patterns are only used if they are nested inside other terms.
        // That is, we never consider x + 1 as pattern. On the other hand, f(x+1) can be a pattern
        // if arithmetic is not in the forbidden list.        
        family_id fid = c->get_family_id();
        decl_kind k   = c->get_decl_kind();
        if (!free_vars.empty() &&       
            bound_vars.empty() &&
            (fid != m_afid || (fid == m_afid && !m_owner.m_nested_arith_only && (k == OP_DIV || k == OP_IDIV || k == OP_MOD || k == OP_REM || k == OP_MUL)))) {
            TRACE(pattern_inference, tout << "potential candidate: \n" << mk_pp(n, m) << "\n";);
            inv_var_shifter sh(m);
            expr_ref r(m);
            sh(n, delta, r);
            m_owner.add_candidate(to_app(r), free_vars, size);
        }
        return;
    }
    case AST_QUANTIFIER: {
        quantifier * q = to_quantifier(n);
        unsigned num_decls = q->get_num_decls();
        info * body_info = nullptr;
        expr *body = q->get_expr();
        m_cache.find(entry(body, delta + num_decls), body_info);
        if (!body_info) {
            save(n, delta, nullptr);
            return;
        }
        uint_set bound_vars;
        for (auto b : body_info->m_bound_vars) 
            if (b >= num_decls)
                bound_vars.insert(b - num_decls);
        
        save(n, delta, alloc(info, body_info->m_free_vars, bound_vars, body_info->m_size + 1));
        return;
    }
    default:
        save(n, delta, nullptr);
        return;
    }
}


void pattern_inference_cfg::collect::reset() {
    m_cache.reset();
    std::for_each(m_info.begin(), m_info.end(), delete_proc<info>());
    m_info.reset();
    SASSERT(m_todo.empty());
}

void pattern_inference_cfg::add_candidate(app * n, uint_set const & free_vars, unsigned size) {
    for (unsigned i = 0; i < m_num_no_patterns; ++i) {
        if (n == m_no_patterns[i])
            return;
    }

    if (!m_candidates_info.contains(n)) {
        m_candidates_info.insert(n, info(free_vars, size));
        m_candidates.push_back(n);
    }
}


/**
   \brief Copy the non-looping patterns in m_candidates to result when m_params.m_pi_block_loop_patterns = true.
   Otherwise, copy m_candidates to result.
*/
void pattern_inference_cfg::filter_looping_patterns(ptr_vector<app> & result) {
    unsigned num = m_candidates.size();
    for (unsigned i1 = 0; i1 < num; ++i1) {
        app * n1 = m_candidates.get(i1);
        expr2info::obj_map_entry * e1 = m_candidates_info.find_core(n1);
        SASSERT(e1);
        uint_set const & s1 = e1->get_data().m_value.m_free_vars;
        if (m_block_loop_patterns) {
            bool smaller = false;
            for (unsigned i2 = 0; i2 < num; ++i2) {
                if (i1 != i2) {
                    app * n2 = m_candidates.get(i2);
                    expr2info::obj_map_entry * e2 = m_candidates_info.find_core(n2);
                    if (e2) {
                        uint_set const & s2 = e2->get_data().m_value.m_free_vars;
                        // Remark: the comparison operator only makes sense if both AST nodes
                        // contain the same number of variables.
                        // Example:
                        // (f X Y) <: (f (g X Z W) Y)
                        if (s1 == s2 && m_le(m_num_bindings, n1, n2) && !m_le(m_num_bindings, n2, n1)) {
                            smaller = true;
                            break;
                        }
                    }
                }
            }
            if (!smaller)
                result.push_back(n1);
            else
                m_candidates_info.erase(n1);
        }
        else {
            result.push_back(n1);
        }
    }
}



inline void pattern_inference_cfg::contains_subpattern::save(expr * n) {
    unsigned id = n->get_id();
    m_already_processed.assure_domain(id);
    if (!m_already_processed.contains(id)) {
        m_todo.push_back(n);
        m_already_processed.insert(id);
    }
}

bool pattern_inference_cfg::contains_subpattern::operator()(expr * n) {
    m_already_processed.reset();
    m_todo.reset();
    expr2info::obj_map_entry * _e = m_owner.m_candidates_info.find_core(n);
    SASSERT(_e);
    uint_set const & s1 = _e->get_data().m_value.m_free_vars;
    save(n);
    unsigned num;
    while (!m_todo.empty()) {
        expr * curr = m_todo.back();
        m_todo.pop_back();
        switch (curr->get_kind()) {
        case AST_APP:
            if (curr != n) {
                expr2info::obj_map_entry * e = m_owner.m_candidates_info.find_core(curr);
                if (e) {
                    uint_set const & s2 = e->get_data().m_value.m_free_vars;
                    SASSERT(s2.subset_of(s1));
                    if (s1 == s2) {
                        TRACE(pattern_inference, tout << mk_pp(n, m_owner.m) << "\nis bigger than\n" << mk_pp(to_app(curr), m_owner.m) << "\n";);
                        return true;
                    }
                }
            }
            num = to_app(curr)->get_num_args();
            for (unsigned i = 0; i < num; ++i)
                save(to_app(curr)->get_arg(i));
            break;
        case AST_VAR:
            break;
        case AST_QUANTIFIER: 
            break;
        default:
            UNREACHABLE();
        }
    }
    return false;
}

/**
   Return true if n contains a direct/indirect child that is also a
   pattern, and contains the same number of free variables.
*/
inline bool pattern_inference_cfg::contains_subpattern(expr * n) {
    return m_contains_subpattern(n);
}

/**
   \brief Copy a pattern p in patterns to result, if there is no
   direct/indirect child of p in patterns which contains the same set
   of variables.

   Remark: Every pattern p in patterns is also a member of
   m_pattern_map.
*/
void pattern_inference_cfg::filter_bigger_patterns(ptr_vector<app> const & patterns, ptr_vector<app> & result) {
    for (app * curr : patterns) {
        if (!contains_subpattern(curr))
            result.push_back(curr);
    }
}


bool pattern_inference_cfg::pattern_weight_lt::operator()(expr * n1, expr * n2) const {
    expr2info::obj_map_entry * e1 = m_candidates_info.find_core(n1);
    expr2info::obj_map_entry * e2 = m_candidates_info.find_core(n2);
    SASSERT(e1 != 0);
    SASSERT(e2 != 0);
    info const & i1 = e1->get_data().m_value;
    info const & i2 = e2->get_data().m_value;
    unsigned num_free_vars1 = i1.m_free_vars.num_elems();
    unsigned num_free_vars2 = i2.m_free_vars.num_elems();
    return num_free_vars1 > num_free_vars2 || (num_free_vars1 == num_free_vars2 && i1.m_size < i2.m_size);
}


app* pattern_inference_cfg::mk_pattern(app* candidate) {
    if (!m_decompose_patterns)
      return m.mk_pattern(candidate);

    auto has_var_arg = [&](expr* e) {
        if (!is_app(e))
            return false;
        for (expr* arg : *to_app(e))
            if (is_var(arg))
                return true;
        return false;
    };
    if (has_var_arg(candidate))
        return m.mk_pattern(candidate);
    m_args.reset();
    for (expr* arg : *candidate) {
        if (!is_app(arg))
            return m.mk_pattern(candidate);
        m_args.push_back(to_app(arg));
    }
    for (unsigned i = 0; i < m_args.size(); ++i) {
        app* arg = m_args[i];
        if (has_var_arg(arg))
            continue;
        m_args[i] = m_args.back();
        --i;
        m_args.pop_back();

        if (is_ground(arg))
            continue;

        for (expr* e : *to_app(arg)) {
            if (!is_app(e))
                return m.mk_pattern(candidate);
            m_args.push_back(to_app(e));
        }
    }
    if (m_params.m_pi_curried_patterns)
        for (app* arg : m_args)
            if (is_looping_partial_application(arg))
                return m.mk_pattern(candidate);
    return m.mk_pattern(m_args.size(), m_args.data());
}

// In curried encodings a multi-pattern may consist of partial applications
// such as select(f, X). Such a piece loops if it is strictly more general
// than a candidate with a Skolem term, such as select(f, sk(X)): the
// instances create fresh terms that match the piece again.
bool pattern_inference_cfg::is_looping_partial_application(app* p) {
    array_util au(m);
    if (!au.is_select(p) || !au.is_array(p))
        return false;
    auto has_skolem = [&](expr* e) {
        for (expr* t : subterms::all(expr_ref(e, m)))
            if (is_app(t) && to_app(t)->get_decl()->is_skolem() && !is_ground(t))
                return true;
        return false;
    };
    for (app* c : m_candidates)
        if (p != c && m_le(m_num_bindings, p, c) && !m_le(m_num_bindings, c, p) && has_skolem(c))
            return true;
    return false;
}

/**
   \brief Create unary patterns (single expressions that contain all
   bound variables).  If a candidate does not contain all bound
   variables, then it is copied to remaining_candidate_patterns.  The
   new patterns are stored in result.
*/
void pattern_inference_cfg::candidates2unary_patterns(ptr_vector<app> const & candidate_patterns,
                                                  ptr_vector<app> & remaining_candidate_patterns,
                                                  app_ref_buffer  & result) {
    for (app * candidate : candidate_patterns) {
        expr2info::obj_map_entry * e = m_candidates_info.find_core(candidate);
        info const & i = e->get_data().m_value;
        if (i.m_free_vars.num_elems() == m_num_bindings) {
            app * new_pattern = mk_pattern(candidate);
            result.push_back(new_pattern);
        }
        else {
            remaining_candidate_patterns.push_back(candidate);
        }
    }
}

// TODO: this code is too inefficient when the number of candidate
// patterns is too big.
// HACK: limit the number of case-splits:
#define MAX_SPLITS 32

void pattern_inference_cfg::candidates2multi_patterns(unsigned max_num_patterns,
                                                  ptr_vector<app> const & candidate_patterns,
                                                  app_ref_buffer & result) {
    SASSERT(!candidate_patterns.empty());
    m_pre_patterns.push_back(alloc(pre_pattern));
    unsigned sz = candidate_patterns.size();
    unsigned num_splits = 0;
    for (unsigned j = 0; j < m_pre_patterns.size(); ++j) {
        pre_pattern * curr = m_pre_patterns[j];
        if (curr->m_free_vars.num_elems() == m_num_bindings) {
            app * new_pattern = m.mk_pattern(curr->m_exprs.size(), curr->m_exprs.data());
            result.push_back(new_pattern);
            if (result.size() >= max_num_patterns)
                return;
        }
        else if (curr->m_idx < sz) {
            app * n                     = candidate_patterns[curr->m_idx];
            expr2info::obj_map_entry * e = m_candidates_info.find_core(n);
            uint_set const & s           = e->get_data().m_value.m_free_vars;
            bool looping = m_params.m_pi_curried_patterns && is_looping_partial_application(n);
            if (!looping && !s.subset_of(curr->m_free_vars)) {
                pre_pattern * new_p = alloc(pre_pattern,*curr);
                new_p->m_exprs.push_back(n);
                new_p->m_free_vars |= s;
                new_p->m_idx++;
                m_pre_patterns.push_back(new_p);

                if (num_splits < MAX_SPLITS) {
                    m_pre_patterns[j] = 0;
                    curr->m_idx++;
                    m_pre_patterns.push_back(curr);
                    num_splits++;
                }
            }
            else {
                m_pre_patterns[j] = 0;
                curr->m_idx++;
                m_pre_patterns.push_back(curr);
            }
        }
        TRACE(pattern_inference, tout << "m_pre_patterns.size(): " << m_pre_patterns.size() <<
              "\nnum_splits: " << num_splits << "\n";);
    }
}

// Only a limited number of multi-patterns is produced. In a clause such as
// not subset(A, B) or not in(X, A) or in(X, B), the multi-patterns built from
// the conclusion in(X, B) only fire once the conclusion term already exists.
// If none of the produced multi-patterns consists of terms from negated
// literals only, add one such forward-chaining trigger built from the
// hypotheses. The trigger must contain a guard: a piece whose head symbol
// (looking through curried select applications) does not occur in a positive
// literal. Without a guard, as in transitivity, every instance produces terms
// that match the trigger again.
void pattern_inference_cfg::add_hypothesis_multi_pattern(expr* body, unsigned start, app_ref_buffer& result) {
    array_util au(m);
    auto head = [&](expr* e) -> func_decl* {
        while (au.is_select(e))
            e = to_app(e)->get_arg(0);
        return is_app(e) ? to_app(e)->get_decl() : nullptr;
    };
    obj_hashtable<expr> negative;
    obj_hashtable<func_decl> conclusions;
    ptr_vector<expr> todo;
    ast_mark visited;
    todo.push_back(body);
    while (!todo.empty()) {
        expr* e = todo.back();
        todo.pop_back();
        if (!is_app(e) || visited.is_marked(e))
            continue;
        visited.mark(e, true);
        expr* a;
        if (m.is_not(e, a)) {
            for (expr* t : subterms::all(expr_ref(a, m)))
                negative.insert(t);
            continue;
        }
        if (m.is_or(e) || m.is_and(e)) {
            for (expr* arg : *to_app(e))
                todo.push_back(arg);
            continue;
        }
        if (func_decl* f = head(e))
            conclusions.insert(f);
    }
    auto is_hypothesis = [&](app* p) {
        for (expr* t : *p)
            if (!negative.contains(t))
                return false;
        return true;
    };
    for (unsigned i = start; i < result.size(); ++i)
        if (is_hypothesis(result[i]))
            return;
    ptr_vector<app> hypotheses;
    for (app* c : m_tmp1)
        if (negative.contains(c))
            hypotheses.push_back(c);
    if (hypotheses.empty())
        return;
    reset_pre_patterns();
    app_ref_buffer extra(m);
    candidates2multi_patterns(1, hypotheses, extra);
    for (app* p : extra) {
        bool guarded = false;
        for (expr* t : *p)
            if (func_decl* f = head(t); f && !conclusions.contains(f))
                guarded = true;
        if (guarded)
            result.push_back(p);
    }
}

void pattern_inference_cfg::reset_pre_patterns() {
    std::for_each(m_pre_patterns.begin(), m_pre_patterns.end(), delete_proc<pre_pattern>());
    m_pre_patterns.reset();
}


bool pattern_inference_cfg::is_skolem_witness_pattern(app * p) const {
    if (p->get_num_args() != 1 || !is_app(p->get_arg(0)))
        return false;
    app* t = to_app(p->get_arg(0));
    return t->get_decl()->is_skolem() && t->get_num_args() > 0 && all_of(*t, [](expr* a) { return is_var(a); });
}

bool pattern_inference_cfg::selects_on_outer_var(app * p, unsigned num_inner) const {
    array_util a(m);
    expr* t = p->get_arg(0);
    return a.is_select(t) && is_var(to_app(t)->get_arg(0)) && to_var(to_app(t)->get_arg(0))->get_idx() >= num_inner;
}

bool pattern_inference_cfg::is_forbidden(app * n) const {
    func_decl * decl = n->get_decl();
    if (is_ground(n))
        return false;
    // Remark: skolem constants should not be used in patterns, since they do not
    // occur outside of the quantifier. That is, Z3 will never match this kind of
    // pattern.
    if ((m_params.m_pi_avoid_skolems || m_force_avoid_skolems) && decl->is_skolem()) {
        CTRACE(pattern_inference_skolem, decl->is_skolem(), tout << "ignoring: " << mk_pp(n, m) << "\n";);
        return true;
    }
    if (is_forbidden(decl))
        return true;
    return false;
}

bool pattern_inference_cfg::has_preferred_patterns(ptr_vector<app> & candidate_patterns, app_ref_buffer & result) {
    if (m_preferred.empty())
        return false;
    bool found = false;
    for (app * candidate : candidate_patterns) {
        if (m_preferred.contains(to_app(candidate)->get_decl())) {
            expr2info::obj_map_entry * e = m_candidates_info.find_core(candidate);
            info const & i = e->get_data().m_value;
            if (i.m_free_vars.num_elems() == m_num_bindings) {
                TRACE(pattern_inference, tout << "found preferred pattern:\n" << mk_pp(candidate, m) << "\n";);
                app * p = m.mk_pattern(candidate);
                result.push_back(p);
                found = true;
            }
        }
    }
    return found;
}

void pattern_inference_cfg::mk_patterns(unsigned num_bindings,
                                    expr *   n,
                                    unsigned num_no_patterns,
                                    expr * const * no_patterns,
                                    app_ref_buffer & result) {
    m_num_bindings    = num_bindings;
    m_num_no_patterns = num_no_patterns;
    m_no_patterns     = no_patterns;

    m_collect(n, num_bindings);

    TRACE(pattern_inference,
          tout << mk_pp(n, m);
          tout << "\ncandidates:\n";
          unsigned num = m_candidates.size();
          for (unsigned i = 0; i < num; ++i) {
              tout << mk_pp(m_candidates.get(i), m) << "\n";
          });

    if (!m_candidates.empty()) {
        m_tmp1.reset();
        filter_looping_patterns(m_tmp1);
        TRACE(pattern_inference,
              tout << "candidates after removing looping-patterns:\n";
              dump_app_vector(tout, m_tmp1, m););
        SASSERT(!m_tmp1.empty());
        if (!has_preferred_patterns(m_tmp1, result)) {
            // continue if there are no preferred patterns
            m_tmp2.reset();
            filter_bigger_patterns(m_tmp1, m_tmp2);
            SASSERT(!m_tmp2.empty());
            TRACE(pattern_inference,
                  tout << "candidates after removing bigger patterns:\n";
                  dump_app_vector(tout, m_tmp2, m););
            m_tmp1.reset();
            candidates2unary_patterns(m_tmp2, m_tmp1, result);
            unsigned num_extra_multi_patterns = m_params.m_pi_max_multi_patterns;
            if (result.empty())
                num_extra_multi_patterns++;
            if (num_extra_multi_patterns > 0 && !m_tmp1.empty()) {
                bool has_unary = !result.empty();
                // m_pattern_weight_lt is not a total order
                std::stable_sort(m_tmp1.begin(), m_tmp1.end(), m_pattern_weight_lt);
                TRACE(pattern_inference,
                      tout << "candidates after sorting:\n";
                      dump_app_vector(tout, m_tmp1, m););
                unsigned start = result.size();
                candidates2multi_patterns(num_extra_multi_patterns, m_tmp1, result);
                if (m_params.m_pi_hypothesis_patterns && !has_unary)
                    add_hypothesis_multi_pattern(n, start, result);
            }
        }
    }

    reset_pre_patterns();
    m_candidates_info.reset();
    m_candidates.reset();
}


bool pattern_inference_cfg::reduce_quantifier(
    quantifier * q, 
    expr * new_body, 
    expr * const *, // new_patterns 
    expr * const * new_no_patterns,
    expr_ref & result,
    proof_ref & result_pr) {

    TRACE(pattern_inference, tout << "processing:\n" << mk_pp(q, m) << "\n";);
    if (!m_params.m_pi_enabled)
        return false;

    if (!is_forall(q)) 
        return false;

    int weight = q->get_weight();

    if (m_params.m_pi_use_database) {
        app_ref_vector new_patterns(m);
        m_database.initialize(g_pattern_database);
        unsigned new_weight;
        if (m_database.match_quantifier(q, new_patterns, new_weight)) {
            DEBUG_CODE(for (unsigned i = 0; i < new_patterns.size(); ++i) { SASSERT(is_well_sorted(m, new_patterns.get(i))); });
            if (q->get_num_patterns() > 0) {
                // just update the weight...
                TRACE(pattern_inference, tout << "updating weight to: " << new_weight << "\n" << mk_pp(q, m) << "\n";);
                result = m.update_quantifier_weight(q, new_weight);
            }
            else {
                quantifier_ref tmp(m);
                tmp    = m.update_quantifier(q, new_patterns.size(), (expr**) new_patterns.data(), q->get_expr());
                result = m.update_quantifier_weight(tmp, new_weight);
                TRACE(pattern_inference, tout << "found patterns in database, weight: " << new_weight << "\n" << mk_pp(result, m) << "\n";);
            }
            if (m.proofs_enabled())
                result_pr = m.mk_rewrite(q, result);
            return true;
        }
    }

    if (q->get_num_patterns() > 0) 
        return false;

    if (m_params.m_pi_nopat_weight >= 0)
        weight = m_params.m_pi_nopat_weight;

    SASSERT(q->get_num_patterns() == 0);

    if (m_params.m_pi_arith == AP_CONSERVATIVE)
        m_forbidden.push_back(m_afid);

    app_ref_buffer new_patterns(m);
    unsigned num_no_patterns = q->get_num_no_patterns();
    mk_patterns(q->get_num_decls(), new_body, num_no_patterns, new_no_patterns, new_patterns);

    if (new_patterns.empty() && num_no_patterns > 0) {
        if (new_patterns.empty()) {
            mk_patterns(q->get_num_decls(), new_body, 0, nullptr, new_patterns);
            if (m_params.m_pi_warnings && !new_patterns.empty()) {
                auto str = q->get_qid().str();
                warning_msg("ignoring nopats annotation because Z3 couldn't find any other pattern (quantifier id: %s)", str.c_str());
            }
        }
    }

    if (m_params.m_pi_arith == AP_CONSERVATIVE) {
        m_forbidden.pop_back();
        if (new_patterns.empty()) {
            flet<bool> l1(m_block_loop_patterns, false); // allow looping patterns
            mk_patterns(q->get_num_decls(), new_body, num_no_patterns, new_no_patterns, new_patterns);
            if (!new_patterns.empty()) {
                weight = std::max(weight, static_cast<int>(m_params.m_pi_arith_weight));
                if (m_params.m_pi_warnings) {
                    auto str = q->get_qid().str();
                    warning_msg("using arith. in pattern (quantifier id: %s), the weight was increased to %d (this value can be modified using PI_ARITH_WEIGHT=<val>).",
                                str.c_str(), weight);
                }
            }
        }
    }

    if (m_params.m_pi_arith != AP_NO && new_patterns.empty()) {
        if (new_patterns.empty()) {
            flet<bool> l1(m_nested_arith_only, false); // try to find a non-nested arith pattern
            flet<bool> l2(m_block_loop_patterns, false); // allow looping patterns
            mk_patterns(q->get_num_decls(), new_body, num_no_patterns, new_no_patterns, new_patterns);
            if (!new_patterns.empty()) {
                weight = std::max(weight, static_cast<int>(m_params.m_pi_non_nested_arith_weight));
                if (m_params.m_pi_warnings) {
                    auto str = q->get_qid().str();
                    warning_msg("using non nested arith. pattern (quantifier id: %s), the weight was increased to %d (this value can be modified using PI_NON_NESTED_ARITH_WEIGHT=<val>).",
                                str.c_str(), weight);
                }
                // verbose_stream() << mk_pp(q, m) << "\n";
            }
        }
    }

    // When Skolem functions may occur in patterns, a quantifier whose only
    // patterns are Skolem witnesses applied to bound variables (for example
    // p!0(x) for a nested existential) may starve: such terms often arise only
    // from instances of the quantifier itself. If pulling nested quantifiers
    // yields suitable Skolem-free patterns, use the pulled quantifier.
    if (!m_params.m_pi_avoid_skolems && !new_patterns.empty() && m_params.m_pi_pull_quantifiers && !m.proofs_enabled() &&
        all_of(new_patterns, [&](app* p) { return is_skolem_witness_pattern(p); }) &&
        has_quantifiers(new_body)) {
        quantifier_ref unpat(m.update_quantifier(q, 0, nullptr, new_body), m);
        pull_quant pull(m);
        expr_ref   pulled(m);
        proof_ref  pulled_pr(m);
        pull(unpat, pulled, pulled_pr);
        if (pulled != unpat && is_forall(pulled)) {
            quantifier* q2 = to_quantifier(pulled);
            app_ref_buffer skolem_free(m);
            {
                flet<bool> _avoid(m_force_avoid_skolems, true);
                mk_patterns(q2->get_num_decls(), q2->get_expr(), 0, nullptr, skolem_free);
            }
            // Keep single-term patterns: multi-patterns over the pulled
            // variables are costly, and applications of an outer predicate
            // variable to a pulled variable match every application.
            unsigned num_inner = q2->get_num_decls() - q->get_num_decls();
            app_ref_buffer all_skolem_free(m);
            all_skolem_free.append(skolem_free.size(), skolem_free.data());
            unsigned j = 0;
            for (unsigned i = 0; i < skolem_free.size(); ++i)
                if (skolem_free[i]->get_num_args() == 1 && !selects_on_outer_var(skolem_free[i], num_inner))
                    skolem_free.set(j++, skolem_free[i]);
            skolem_free.shrink(j);
            if (!skolem_free.empty()) {
                quantifier_ref pulled_q(m.update_quantifier(q2, skolem_free.size(), (expr**) skolem_free.data(), q2->get_expr()), m);
                if (weight != pulled_q->get_weight())
                    pulled_q = m.update_quantifier_weight(pulled_q, weight);
                result = pulled_q;
                IF_VERBOSE(10,
                    verbose_stream() << "(smt.inferred-patterns :qid " << q->get_qid() << " :pulled-skolem-free\n";
                    for (app* p : skolem_free)
                        verbose_stream() << "  " << mk_ismt2_pp(p, m, 2) << "\n";
                    verbose_stream() << ")\n"; );
                return true;
            }
            // A Skolem set witness of a nested existential, such as p!0(x)
            // for forall x. exists p : A -> Bool. ..., typically occurs
            // only in instances of q itself, so the pattern starves when no
            // single Skolem-free term covers x. Fall back to the patterns that
            // avoid_skolems would give the pulled quantifier: Skolem-free
            // multi-patterns, or none, which leaves it to model-based
            // instantiation.
            array_util au(m);
            if (any_of(new_patterns, [&](app* p) { return au.is_array(p->get_arg(0)) && m.is_bool(get_array_range(p->get_arg(0)->get_sort())); })) {
                quantifier_ref pulled_q(m.update_quantifier(q2, all_skolem_free.size(), (expr**) all_skolem_free.data(), q2->get_expr()), m);
                if (weight != pulled_q->get_weight())
                    pulled_q = m.update_quantifier_weight(pulled_q, weight);
                result = pulled_q;
                IF_VERBOSE(10, verbose_stream() << "(smt.inferred-patterns :qid " << q->get_qid() << " :dead-skolem-witness)\n");
                return true;
            }
        }
    }

    quantifier_ref new_q(m.update_quantifier(q, new_patterns.size(), (expr**) new_patterns.data(), new_body), m);
    if (weight != q->get_weight())
        new_q = m.update_quantifier_weight(new_q, weight);
    if (m.proofs_enabled()) {
        proof* new_body_pr = m.mk_reflexivity(new_body);
        new_body_pr = m.mk_bind_proof(new_q, new_body_pr);
        result_pr = m.mk_quant_intro(q, new_q, new_body_pr);
    }

    if (new_patterns.empty() && m_params.m_pi_pull_quantifiers) {
        pull_quant pull(m);
        expr_ref   new_expr(m);
        proof_ref  new_pr(m);
        pull(new_q, new_expr, new_pr);
        quantifier * result2 = to_quantifier(new_expr);
        if (result2 != new_q) {
            mk_patterns(result2->get_num_decls(), result2->get_expr(), 0, nullptr, new_patterns);
            if (!new_patterns.empty()) {
                if (m_params.m_pi_warnings) {
                    auto str = q->get_qid().str();
                    warning_msg("pulled nested quantifier to be able to find an usable pattern (quantifier id: %s)", str.c_str());
                }
                new_q = m.update_quantifier(result2, new_patterns.size(), (expr**) new_patterns.data(), result2->get_expr());
                if (m.proofs_enabled()) {
                    result_pr = m.mk_transitivity(new_pr, m.mk_quant_intro(result2, new_q, m.mk_bind_proof(new_q, m.mk_reflexivity(new_q->get_expr()))));
                }
                TRACE(pattern_inference, tout << "pulled quantifier:\n" << mk_pp(new_q, m) << "\n";);
            }
        }
    }

    if (new_patterns.empty()) {
        if (m_params.m_pi_warnings) {
            auto str = q->get_qid().str();
            warning_msg("failed to find a pattern for quantifier (quantifier id: %s)", str.c_str());
        }
        TRACE(pi_failed, tout << mk_pp(q, m) << "\n";);
    }

    if (new_patterns.empty() && new_body == q->get_expr()) {
        return false;
    }

    result = new_q;

    IF_VERBOSE(10,
        verbose_stream() << "(smt.inferred-patterns :qid " << q->get_qid() << "\n";
        for (unsigned i = 0; i < new_patterns.size(); ++i)
            verbose_stream() << "  " << mk_ismt2_pp(new_patterns[i], m, 2) << "\n";
        verbose_stream() << ")\n"; );

    return true;
}

pattern_inference_rw::pattern_inference_rw(ast_manager& m, pattern_inference_params const & params):
    rewriter_tpl<pattern_inference_cfg>(m, m.proofs_enabled(), m_cfg),
    m_cfg(m, params)
{}    
