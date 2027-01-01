/*++
Copyright (c) 2006 Microsoft Corporation

Module Name:

    macro_manager.cpp

Abstract:

    <abstract>

Author:

    Leonardo de Moura (leonardo) 2010-04-05.

Revision History:

    Christoph Wintersteiger (t-cwinte), 2010-04-13: Added cycle detection for macro definitions
    Leonardo de Moura (leonardo) 2010-12-15: Moved dependency management to func_decl_dependencies.h

--*/
#include "ast/macros/macro_manager.h"
#include "ast/for_each_expr.h"
#include "ast/rewriter/var_subst.h"
#include "ast/rewriter/th_rewriter.h"
#include "ast/rewriter/rewriter_def.h"
#include "ast/ast_pp.h"
#include "ast/ast_translation.h"
#include "ast/recurse_expr_def.h"
#include "ast/recfun_decl_plugin.h"
#include "ast/occurs.h"


macro_manager::macro_manager(ast_manager & m):
    m(m),
    m_util(m),
    m_decls(m),
    m_macros(m),
    m_macro_prs(m),
    m_macro_deps(m),
    m_forbidden(m),
    m_deps(m) {
    m_util.set_forbidden_set(&m_forbidden_set);
    m_array_fid = m.mk_family_id("array");
}

void macro_manager::push_scope() {
    m_scopes.push_back(scope());
    scope & s              = m_scopes.back();
    s.m_decls_lim          = m_decls.size();
    s.m_forbidden_lim      = m_forbidden.size();
    s.m_no_interp_lim      = m_no_interp.size();
}

void macro_manager::pop_scope(unsigned num_scopes) {
    unsigned new_lvl    = m_scopes.size() - num_scopes;
    scope & s           = m_scopes[new_lvl];
    restore_no_interp(s.m_no_interp_lim);
    restore_decls(s.m_decls_lim);
    restore_forbidden(s.m_forbidden_lim);
    m_scopes.shrink(new_lvl);
}

void macro_manager::restore_decls(unsigned old_sz) {
    unsigned sz         = m_decls.size();
    for (unsigned i = old_sz; i < sz; ++i) {
        m_decl2macro.erase(m_decls.get(i));
        m_deps.erase(m_decls.get(i));
        if (m.proofs_enabled())
            m_decl2macro_pr.erase(m_decls.get(i));
        m_decl2macro_dep.erase(m_decls.get(i));
    }
    m_decls.shrink(old_sz);
    m_macros.shrink(old_sz);
    if (m.proofs_enabled())
        m_macro_prs.shrink(old_sz);
    m_macro_deps.shrink(old_sz);
}

void macro_manager::restore_forbidden(unsigned old_sz) {
    unsigned sz         = m_forbidden.size();
    for (unsigned i = old_sz; i < sz; ++i)
        m_forbidden_set.erase(m_forbidden.get(i));
    m_forbidden.shrink(old_sz);
}

void macro_manager::restore_no_interp(unsigned old_sz) {
    unsigned sz         = m_no_interp.size();
    for (unsigned i = old_sz; i < sz; ++i)
        m_no_interp_set.erase(m_no_interp[i]);
    m_no_interp.shrink(old_sz);
}

void macro_manager::reset() {
    m_decl2macro.reset();
    m_decl2macro_pr.reset();
    m_decl2macro_dep.reset();
    m_decls.reset();
    m_macros.reset();
    m_macro_prs.reset();
    m_macro_deps.reset();
    m_scopes.reset();
    m_forbidden_set.reset();
    m_forbidden.reset();
    m_no_interp_set.reset();
    m_no_interp.reset();
    m_unsafe_macros.reset();
    m_deps.reset();
}

void macro_manager::copy_to(macro_manager& dst) {
    ast_manager& tm = dst.get_manager();
    ast_translation tr(m, tm);
    for (func_decl* f : m_decls) {
        func_decl_ref f2(tr(f), tm);
        quantifier_ref q2(tr(m_decl2macro[f]), tm);
        proof_ref pr2(tm);
        expr_dependency_ref dep2(tm);
        proof* pr1 = nullptr;
        if (m_decl2macro_pr.find(f, pr1)) {
            pr2 = tr(pr1);
        }
        expr_dependency* dep1 = m_decl2macro_dep[f];
        if (dep1) {
            dep2 = ::translate(dep1, m, tm);
        }
        if (dst.insert(f2, q2, pr2, dep2) && m_no_interp_set.contains(f)) {
            dst.m_no_interp_set.insert(f2);
            dst.m_no_interp.push_back(f2);
        }
    }
}

bool macro_manager::insert(func_decl * f, quantifier * q, proof * pr, expr_dependency* dep) {
    TRACE(macro_insert, tout << "trying to create macro: " << f->get_name() << "\n" << mk_pp(q, m) << "\n";);

    // if we already have a macro for f then return false;
    if (m_decls.contains(f)) {
        TRACE(macro_insert, tout << "we already have a macro for: " << f->get_name() << "\n";);
        return false;
    }

    // The macro recognizers check the forbidden functions, the quasi macro finder does not.
    if (m_forbidden_set.contains(f))
        return false;

    // Macros are expanded in the asserted formulas only. The bodies of recursive
    // function definitions (define-fun-rec) are not asserted formulas: they are
    // unfolded lazily by the recfun theory. If f occurs in such a body, eliminating
    // f from the assertions would leave those occurrences without their defining
    // axiom, so the resulting problem is weaker than the original (false 'sat').
    // f also occurs in a body that refers to f through a parameter of a declaration,
    // as (_ transitive-closure f), (_ as-array f) and (_ map f).
    if (occurs_in_recursive_definition(f)) {
        TRACE(macro_insert, tout << "cannot create macro for: " << f->get_name() << ", it occurs in a recursive function definition\n";);
        return false;
    }

    app * head;
    expr_ref definition(m);
    bool revert = false;
    get_head_def(q, f, head, definition, revert);

    func_decl_set * s = m_deps.mk_func_decl_set();
    m_deps.collect_func_decls(definition, s);
    if (!m_deps.insert(f, s)) {
        return false;
    }

    // add macro
    m_decl2macro.insert(f, q);
    m_decls.push_back(f);
    m_macros.push_back(q);
    if (m.proofs_enabled()) {
        m_macro_prs.push_back(pr);
        m_decl2macro_pr.insert(f, pr);       
        SASSERT(m.get_fact(pr) == q);
    }
    m_macro_deps.push_back(dep);
    m_decl2macro_dep.insert(f, dep);

    TRACE(macro_insert, tout << "A macro was successfully created for: " << f->get_name() << "\n";);

    // Nothing's forbidden anymore; if something's bad, we detected it earlier.
    // mark_forbidden(m->get_expr());
    return true;
}

namespace {
    struct found_decl {};
    struct decl_occurs_proc {
        func_decl * m_f;
        decl_occurs_proc(func_decl * f): m_f(f) {}
        void operator()(var *) {}
        void operator()(quantifier *) {}
        void operator()(app * t) {
            if (t->get_decl() == m_f)
                throw found_decl();
            for_each_parameter_decl(t->get_decl(), [&](func_decl *, func_decl * g) { if (g == m_f) throw found_decl(); });
        }
    };
}

/**
   \brief Return true if f is applied in n, or n refers to f through a parameter of a declaration.
*/
static bool occurs_or_is_parameter(func_decl * f, expr * n) {
    decl_occurs_proc proc(f);
    try {
        quick_for_each_expr(proc, n);
    }
    catch (const found_decl &) {
        return true;
    }
    return false;
}

bool macro_manager::occurs_in_recursive_definition(func_decl * f) const {
    if (!m.has_plugin(symbol("recfun")))
        return false;
    recfun::util u(m);
    if (!u.has_defs())
        return false;
    for (func_decl * g : u.get_rec_funs()) {
        recfun::def & d = u.get_def(g);
        if (d.is_macro())
            continue;
        expr * rhs = d.get_rhs();
        if (rhs && occurs_or_is_parameter(f, rhs))
            return true;
    }
    return false;
}

namespace macro_manager_ns {
    struct proc {
        obj_hashtable<func_decl> &  m_forbidden_set;
        func_decl_ref_vector     &  m_forbidden;
        bool                        m_applications;         // mark the functions that are applied
        bool                        m_array_parameters;     // mark the parameters of the array declarations too
        family_id                   m_array_fid;
        proc(obj_hashtable<func_decl> & s, func_decl_ref_vector & v, bool applications, bool array_parameters, family_id array_fid):
            m_forbidden_set(s), m_forbidden(v), m_applications(applications), m_array_parameters(array_parameters), m_array_fid(array_fid) {}
        void mark(func_decl * d) {
            if (d->get_family_id() == null_family_id && !m_forbidden_set.contains(d)) {
                m_forbidden_set.insert(d);
                m_forbidden.push_back(d);
            }
        }
        void operator()(var * n) {}
        void operator()(quantifier * n) {}
        void operator()(app * n) {
            func_decl * d = n->get_decl();
            if (n->get_num_args() > 0 && m_applications)
                mark(d);
            for_each_parameter_decl(d, [&](func_decl * owner, func_decl * f) {
                if (m_array_parameters || owner->get_family_id() != m_array_fid)
                    mark(f);
            });
        }
    };
}

/**
   \brief Mark all func_decls used in exprs as forbidden.
   A function is also used when it is referenced through a parameter of a declaration.
*/

void macro_manager::mark_forbidden(unsigned n, justified_expr const * exprs) {
    expr_mark visited;
    macro_manager_ns::proc p(m_forbidden_set, m_forbidden, true, true, m_array_fid);
    for (unsigned i = 0; i < n; ++i)
        for_each_expr(p, visited, exprs[i].fml());
}

/**
   \brief Mark the func_decls that are referenced through a parameter of a declaration in exprs as forbidden.
   The reference is not an application, so it is not replaced when the macro is expanded.
   The macro finders call it for the formulas where they search for macros: such a function keeps its definition.

   This is the version of the solver. The parameters of the array declarations (_ as-array f) and (_ map f)
   are not marked: the arrays are interpreted by the interpretation of f, so f can be a macro when its
   quantifier is asserted too, see revert_unsafe_macros, and the macro is the interpretation of f in the model.
   The interpretation of a special relation as (_ transitive-closure f) is built by its theory
   from the atoms of f. It is not the closure of the macro.
*/

void macro_manager::mark_forbidden_non_array_parameters(unsigned n, justified_expr const * exprs) {
    expr_mark visited;
    macro_manager_ns::proc p(m_forbidden_set, m_forbidden, false, false, m_array_fid);
    for (unsigned i = 0; i < n; ++i)
        for_each_expr(p, visited, exprs[i].fml());
}

/**
   \brief The version of the macro finder tactics. It marks the parameters of all declarations, the array
   declarations included: the tactics do not hand the macros to the solver, they have no use for a macro
   whose quantifier stays.
*/

void macro_manager::mark_forbidden_parameters(unsigned n, expr * const * exprs) {
    expr_mark visited;
    macro_manager_ns::proc p(m_forbidden_set, m_forbidden, false, true, m_array_fid);
    for (unsigned i = 0; i < n; ++i)
        for_each_expr(p, visited, exprs[i]);
}


void macro_manager::get_head_def(quantifier * q, func_decl * d, app * & head, expr_ref & def, bool& revert) const {
    expr * body = q->get_expr();
    expr * lhs = nullptr, *rhs = nullptr;
    bool is_not = m.is_not(body, body);
    VERIFY(m.is_eq(body, lhs, rhs));
    SASSERT(is_app_of(lhs, d) || is_app_of(rhs, d));
    SASSERT(!is_app_of(lhs, d) || !is_app_of(rhs, d));
    SASSERT(!is_not || m.is_bool(lhs));     
    if (is_app_of(lhs, d)) {
        revert = false;
        head = to_app(lhs);
        def  = is_not ? m.mk_not(rhs) : rhs;
    }
    else {
        revert = true;
        head = to_app(rhs);
        def  = is_not ? m.mk_not(lhs) : lhs;
    }
}

void macro_manager::display(std::ostream & out) {
    unsigned sz = m_decls.size();
    for (unsigned i = 0; i < sz; ++i) {
        func_decl * f  = m_decls.get(i);
        quantifier * q = nullptr;
        m_decl2macro.find(f, q);
        app * head;
        expr_ref def(m);
        bool r;
        get_head_def(q, f, head, def, r);
        SASSERT(q);
        out << mk_pp(head, m) << " ->\n" << mk_pp(def, m) << "\n";
    }
}

func_decl * macro_manager::get_macro_interpretation(unsigned i, expr_ref & interp) const {
    func_decl * f  = m_decls.get(i);
    if (m_no_interp_set.contains(f))
        return nullptr;
    quantifier * q = m_macros.get(i);
    app * head;
    expr_ref def(m);
    bool r;
    get_head_def(q, f, head, def, r);
    TRACE(macro_bug,
          tout << f->get_name() << "\n" << mk_pp(head, m) << "\n" << mk_pp(q, m) << "\n";);
    m_util.mk_macro_interpretation(head, q->get_num_decls(), def, interp);
    return f;
}

struct macro_manager::macro_expander_cfg : public default_rewriter_cfg {
    ast_manager& m; 
    macro_manager& mm;
    expr_dependency_ref m_used_macro_dependencies; 
    expr_ref_vector m_trail;

    macro_expander_cfg(ast_manager& m, macro_manager& mm):
        m(m),
        mm(mm),
        m_used_macro_dependencies(m),
        m_trail(m)
    {}

    bool rewrite_patterns() const { return false; }
    bool flat_assoc(func_decl * f) const { return false; }
    br_status reduce_app(func_decl * f, unsigned num, expr * const * args, expr_ref & result, proof_ref & result_pr) {
        result_pr = nullptr;
        return BR_FAILED;
    }

    bool reduce_quantifier(quantifier * old_q, 
                           expr * new_body, 
                           expr * const * new_patterns, 
                           expr * const * new_no_patterns,
                           expr_ref & result,
                           proof_ref & result_pr) {

        // If a macro was expanded in a pattern, we must erase it since it may not be a valid pattern anymore.
        // The MAM assumes valid patterns, and it crashes if invalid patterns are provided.
        // For example, it will crash if the pattern does not contain all variables.
        //
        // Alternative solution: use pattern_validation to check if the pattern is still valid.
        // I'm not sure if this is a good solution, since the pattern may be meaningless after the macro expansion.
        // So, I'm just erasing them.

        bool erase_patterns = false;
        for (unsigned i = 0; !erase_patterns && i < old_q->get_num_patterns(); ++i) {
            if (old_q->get_pattern(i) != new_patterns[i]) 
                erase_patterns = true;
        }
        for (unsigned i = 0; !erase_patterns && i < old_q->get_num_no_patterns(); ++i) {
            if (old_q->get_no_pattern(i) != new_no_patterns[i])
                erase_patterns = true;
        }
        if (erase_patterns) {
            result = m.update_quantifier(old_q, 0, nullptr, 0, nullptr, new_body);
        }
        if (erase_patterns && m.proofs_enabled()) {
            result_pr = m.mk_rewrite(old_q, result);
        }
        return erase_patterns;
    }

    bool get_subst(expr * _n, expr* & r, proof* & p) {
        if (!is_app(_n))
            return false;
        app * n = to_app(_n);
        quantifier * q = nullptr;
        func_decl * d  = n->get_decl();
        TRACE(macro_manager, tout << "trying to expand:\n" << mk_pp(n, m) << "\nd:\n" << d->get_name() << "\n";);
        if (d != mm.m_no_expand && !mm.m_no_interp_set.contains(d) && mm.m_decl2macro.find(d, q)) {
            if (!mm.m_expand) {
                mm.unsafe_macros().insert(d);
                return false;
            }
            app * head = nullptr;
            expr_ref def(m);
            bool revert = false;
            mm.get_head_def(q, d, head, def, revert);
            unsigned num = n->get_num_args();
            SASSERT(head && def);
            TRACE(macro_manager, tout << "expanding: " << mk_pp(n, m) << "\n" << mk_pp(head, m) << " " << mk_pp(def, m) << "\n";);
            ptr_buffer<expr> subst_args;
            subst_args.resize(num, 0);
            for (unsigned i = 0; i < num; ++i) {
                var * v = to_var(head->get_arg(i));
                if (v->get_idx() >= num)
                    return false;
                unsigned nidx = num - v->get_idx() - 1;
                SASSERT(subst_args[nidx] == 0);
                subst_args[nidx] = n->get_arg(i);
            }
            var_subst s(m);
            expr_ref rr = s(def, num, subst_args.data());
            m_trail.push_back(rr);
            r = rr;
            if (m.proofs_enabled()) {
                expr_ref instance = s(q->get_expr(), num, subst_args.data());
                expr* eq, * lhs, * rhs;

                expr* q_inst = m.mk_or(m.mk_not(q), instance);
                proof * qi_pr = m.mk_quant_inst(q_inst, num, subst_args.data());
                if (m.is_not(instance, eq) && m.is_eq(eq, lhs, rhs)) {
                    expr_ref instance2(m);
                    if (revert)
                        instance2 = m.mk_eq(m.mk_not(lhs), rhs);
                    else
                        instance2 = m.mk_eq(lhs, m.mk_not(rhs));
                    expr* q_inst2 = m.mk_or(m.mk_not(q), instance2);
                    proof* eq_pr = m.mk_rewrite(q_inst, q_inst2);
                    qi_pr = m.mk_modus_ponens(qi_pr, eq_pr);
                    instance = instance2;
                }
                SASSERT(m.is_eq(instance));
                proof * q_pr  = mm.m_decl2macro_pr.find(d);
                proof * prs[2] = { qi_pr, q_pr };
                p = m.mk_unit_resolution(2, prs);
                if (revert) p = m.mk_symmetry(p);
            }
            else {
                p = nullptr;
            }
            expr_dependency * ed = mm.m_decl2macro_dep.find(d); 
            m_used_macro_dependencies = m.mk_join(m_used_macro_dependencies, ed); 
            return true;
        }
        // A macro can also be referenced through a parameter of d, as f in (_ as-array f), (_ map f)
        // and (_ transitive-closure f). The reference is not an application of f and it is not expanded:
        // the quantifier that defines f has to be asserted again, see revert_unsafe_macros.
        for_each_parameter_decl(d, [&](func_decl * owner, func_decl * f) {
            if (!mm.m_decl2macro.contains(f))
                return;
            mm.unsafe_macros().insert(f);
            if (owner->get_family_id() != mm.m_array_fid && !mm.m_no_interp_set.contains(f)) {
                mm.m_no_interp_set.insert(f);
                mm.m_no_interp.push_back(f);
            }
        });
        return false;
    }
};

struct macro_manager::macro_expander_rw : public rewriter_tpl<macro_manager::macro_expander_cfg> {
    macro_expander_cfg m_cfg;

    macro_expander_rw(ast_manager& m, macro_manager& mm):
        rewriter_tpl<macro_manager::macro_expander_cfg>(m, m.proofs_enabled(), m_cfg),
        m_cfg(m, mm) 
    {}
};


void macro_manager::expand_macros(expr * n, proof * pr, expr_dependency * dep, expr_ref & r, proof_ref & new_pr, expr_dependency_ref & new_dep) {
    if (has_macros()) {
        // Expand macros with "real" proof production support (NO rewrite*)
        expr_ref old_n(m);
        proof_ref old_pr(m);
        expr_dependency_ref old_dep(m);
        old_n  = n;
        old_pr = pr;
        old_dep = dep;
        bool change = false;
        for (;;) {
            macro_expander_rw proc(m, *this);
            proof_ref n_eq_r_pr(m);
            SASSERT(!old_pr || m.get_fact(old_pr) == old_n);
            TRACE(macro_manager_bug, tout << "expand_macros:\n" << mk_pp(n, m) << "\n";);
            proc(old_n, r, n_eq_r_pr);
            new_pr = m.mk_modus_ponens(old_pr, n_eq_r_pr);
            new_dep = m.mk_join(old_dep, proc.m_cfg.m_used_macro_dependencies); 
            if (r.get() == old_n.get())
                break;
            old_n  = r;
            old_pr = new_pr;
            old_dep = new_dep;
            change = true;
            SASSERT(!new_pr || m.get_fact(new_pr) == r);
        }
        // apply th_rewrite to the result.
        if (change) {
            th_rewriter rw(m);
            proof_ref rw_pr(m);
            expr_ref r1(r, m);
            rw(r1, r, rw_pr);
            new_pr = m.mk_modus_ponens(new_pr, rw_pr);
            SASSERT(!new_pr || m.get_fact(new_pr) == r);
        }
    }
    else {
        r      = n;
        new_pr = pr;
        new_dep = dep;
    }

    SASSERT(!new_pr || m.get_fact(new_pr) == r);
    SASSERT(!dep || new_dep);
}

/**
   \brief Assert the quantifiers of the unsafe macros again.

   A macro f is unsafe when a formula refers to f through a parameter of a declaration, see get_subst.
   The reference still stands for f after the macros are expanded, so f needs its definition.
   The other macros are expanded in the quantifier of f: their quantifiers are not asserted.

   The macro finders create such a macro for the parameter of an array declaration only, see mark_forbidden_non_array_parameters.
   The other references are asserted after f became a macro. Then f is not interpreted by the macro in the model,
   see get_macro_interpretation, until the scope of the reference is popped: its quantifier is checked as any other.
*/
void macro_manager::revert_unsafe_macros(vector<justified_expr> & new_fmls) {
    obj_hashtable<func_decl> reverted;
    ptr_vector<func_decl> todo;
    while (!m_unsafe_macros.empty()) {
        todo.reset();
        for (func_decl * f : m_unsafe_macros)
            todo.push_back(f);
        m_unsafe_macros.reset();
        for (func_decl * f : todo) {
            if (reverted.contains(f))
                continue;
            reverted.insert(f);
            proof * pr = nullptr;
            m_decl2macro_pr.find(f, pr);
            expr_ref new_q(m);
            proof_ref new_pr(m);
            expr_dependency_ref new_dep(m);
            // the expansion can reach other macros through a parameter
            flet<func_decl *> _no_expand(m_no_expand, f);
            expand_macros(m_decl2macro[f], pr, nullptr, new_q, new_pr, new_dep);
            new_fmls.push_back(justified_expr(m, new_q, new_pr));
            if (!m_expand && !m_no_interp_set.contains(f)) {
                m_no_interp_set.insert(f);
                m_no_interp.push_back(f);
            }
        }
    }
}

/**
   \brief The macros are not expanded in the formulas from qhead on: assert the quantifiers of those that occur there again.
   They are ordinary functions until the scope is popped.
*/
void macro_manager::assert_macros(unsigned qhead, vector<justified_expr> & fmls) {
    m_unsafe_macros.reset(); // an interrupted call leaves its macros here, their scope can be popped by now
    flet<bool> _expand(m_expand, false);
    expr_ref r(m);
    proof_ref pr(m);
    expr_dependency_ref dep(m);
    for (unsigned i = qhead; i < fmls.size(); ++i)
        expand_macros(fmls[i].fml(), fmls[i].pr(), nullptr, r, pr, dep);
    revert_unsafe_macros(fmls);
}
