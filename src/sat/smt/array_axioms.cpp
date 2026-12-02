/*++
Copyright (c) 2020 Microsoft Corporation

Module Name:

    array_axioms.cpp

Abstract:

    Routines for instantiating array axioms

Author:

    Nikolaj Bjorner (nbjorner) 2020-09-08

--*/

#include "ast/ast_trail.h"
#include "ast/ast_ll_pp.h"
#include "sat/smt/array_solver.h"
#include "sat/smt/euf_solver.h"

namespace array {

    struct solver::reset_new : trail {
        solver& s;
        unsigned m_idx;
        reset_new(solver& s, unsigned idx) : s(s), m_idx(idx) {}
        void undo() override {
            s.m_axiom_trail[m_idx].set_new();
        }
    };

    void solver::push_axiom(axiom_record const& r) { 
        unsigned idx = m_axiom_trail.size();
        m_axiom_trail.push_back(r); 
        TRACE(array, display(tout, r) << " " << m_axioms.contains(idx) << "\n";);
        if (m_axioms.contains(idx))
            m_axiom_trail.pop_back();
        else {
            m_axioms.insert(idx);
            ctx.push(push_back_vector<svector<axiom_record>>(m_axiom_trail));
            ctx.push(insert_map<axiom_table_t, unsigned>(m_axioms, idx));
        }
    }

    bool solver::propagate_axiom(unsigned idx) {        
        if (is_applied(idx))
            return false;
        bool st = assert_axiom(idx);
        if (!is_delayed(idx)) {
            ctx.push(reset_new(*this, idx));
            set_applied(idx);
        }
        return st;
    }

    bool solver::assert_axiom(unsigned idx) {
        axiom_record& r = m_axiom_trail[idx];
        switch (r.m_kind) {
        case axiom_record::kind_t::is_store:
            return assert_store_axiom(r.n->get_app());
        case axiom_record::kind_t::is_select:
            return assert_select(idx, r);
        case axiom_record::kind_t::is_default:
            return assert_default(r);
        case axiom_record::kind_t::is_extensionality:
            return assert_extensionality(r.n->get_expr(), r.select->get_expr());
        case axiom_record::kind_t::is_congruence:
            return assert_congruent_axiom(r.n->get_expr(), r.select->get_expr());
        case axiom_record::kind_t::is_choice:
            return assert_choice_axiom(r.n->get_app());
        }
        return false;
    }

    bool solver::assert_default(axiom_record& r) {
        expr* child = r.n->get_expr();
        SASSERT(can_beta_reduce(r.n));
            
        TRACE(array, tout << "default-axiom: " << mk_bounded_pp(child, m, 2) << "\n";);
        if (a.is_const(child))
            return assert_default_const_axiom(to_app(child));
        else if (a.is_store(child))
            return assert_default_store_axiom(to_app(child));
        else if (is_map_combinator(child))
            return assert_default_map_axiom(to_app(child));
        else
            return false;                
    }

    bool solver::assert_select(unsigned idx, axiom_record& r) {
        expr* child = r.n->get_expr();
        app* select = r.select->get_app();
        SASSERT(a.is_select(select));
        SASSERT(can_beta_reduce(r.n));

        bool should_delay = 
            get_config().m_array_delay_exp_axiom && 
            r.select->get_arg(0)->get_root() != r.n->get_root() && 
            !r.is_delayed() && m_enable_delay;

        TRACE(array, display(tout << "select-axiom: " << (should_delay ? "delay " : ""), r) << "\n";);

        if (should_delay) {
            IF_VERBOSE(11, verbose_stream() << "delay: " << mk_bounded_pp(child, m) << " " << mk_bounded_pp(select, m) << "\n");
            ctx.push(reset_new(*this, idx));
            r.set_delayed();
            return false;
        }
        if (a.is_const(child))
            return assert_select_const_axiom(select, to_app(child));
        else if (a.is_as_array(child))
            return assert_select_as_array_axiom(select, to_app(child));
        else if (a.is_store(child))
            return assert_select_store_axiom(select, to_app(child));
        else if (is_map_combinator(child))
            return assert_select_map_axiom(select, to_app(child));
        else if (is_lambda(child))
            return assert_select_lambda_axiom(select, child);
        else
            UNREACHABLE();
        return false;
    }

    /**
     * Assert
     *    select(n, i) = v
     * Where
     *    n := store(a, i, v)
     */
    bool solver::assert_store_axiom(app* e) {
        TRACE(array, tout << "store-axiom: " << mk_bounded_pp(e, m) << "\n";);
        ++m_stats.m_num_store_axiom;
        SASSERT(a.is_store(e));
        unsigned num_args = e->get_num_args();
        ptr_vector<expr> sel_args(num_args - 1, e->get_args());
        sel_args[0] = e;
        expr_ref sel(a.mk_select(sel_args), m);
        euf::enode* n1 = e_internalize(sel);
        euf::enode* n2 = expr2enode(e->get_arg(num_args - 1));
        return propagate_axiom(n1, n2);
    }


    /**
     * Assert
     *   i_k = j_k or select(store(a, i, v), j) = select(a, j)
     * where i = (i_1, ..., i_n), j = (j_1, .., j_n), k in 1..n
     */
    bool solver::assert_select_store_axiom(app* select, app* store) {
        SASSERT(a.is_store(store));
        SASSERT(a.is_select(select));
        SASSERT(store->get_num_args() == 1 + select->get_num_args());
        ptr_buffer<expr> sel1_args, sel2_args;
        unsigned num_args = select->get_num_args();

        bool has_diff = false;
        for (unsigned i = 1; i < num_args; ++i) 
            has_diff |= expr2enode(select->get_arg(i))->get_root() != expr2enode(store->get_arg(i))->get_root();
        if (!has_diff)
            return false;

        sel1_args.push_back(store);
        sel2_args.push_back(store->get_arg(0));       
        
        for (unsigned i = 1; i < num_args; ++i) {
            sel1_args.push_back(select->get_arg(i));
            sel2_args.push_back(select->get_arg(i));
        }
   
        expr_ref sel1(a.mk_select(sel1_args), m);
        expr_ref sel2(a.mk_select(sel2_args), m);
        expr_ref sel_eq_e(m.mk_eq(sel1, sel2), m);

        bool new_prop = false;
        if (!ctx.get_egraph().find(sel1))
            new_prop = true;
        if (!ctx.get_egraph().find(sel2))
            new_prop = true;

        euf::enode* s1 = e_internalize(sel1);
        euf::enode* s2 = e_internalize(sel2);
        TRACE(array, 
              tout << "select-store " << ctx.bpp(s1) << " " << ctx.bpp(s1->get_root()) << "\n";
              tout << "select-store " << ctx.bpp(s2) << " " << ctx.bpp(s2->get_root()) << "\n";);

        if (s1->get_root() == s2->get_root())
            return new_prop;
        
        sat::literal sel_eq = sat::null_literal;
        auto ensure_relevant = [&](sat::literal lit) {
            if (ctx.is_relevant(lit))
                return;
            new_prop = true;
            ctx.mark_relevant(lit);            
        };
        auto init_sel_eq = [&]() {
            if (sel_eq != sat::null_literal) 
                return true;
            sel_eq = mk_literal(sel_eq_e);
            ensure_relevant(sel_eq);
            return s().value(sel_eq) != l_true;
        };

        for (unsigned i = 1; i < num_args; ++i) {
            expr* idx1 = store->get_arg(i);
            expr* idx2 = select->get_arg(i);
            euf::enode* r1 = expr2enode(idx1);
            euf::enode* r2 = expr2enode(idx2);
            if (r1 == r2)
                continue;
            if (m.are_distinct(r1->get_expr(), r2->get_expr())) {
                if (init_sel_eq() && add_clause(sel_eq))
                    new_prop = true;
                break;
            }
            sat::literal idx_eq = eq_internalize(idx1, idx2);
            ensure_relevant(idx_eq);
            if (s().value(idx_eq) == l_true)
                continue;
            if (s().value(idx_eq) == l_undef)
                new_prop = true;
            if (!init_sel_eq())
                break;
            if (add_clause(idx_eq, sel_eq))
                new_prop = true;
        }
        ++m_stats.m_num_select_store_axiom;
        TRACE(array, tout << "select-stored " << new_prop << "\n";);
        return new_prop;
    }

    /**
     * Assert
     *    select(const(v), i) = v
     */
    bool solver::assert_select_const_axiom(app* select, app* cnst) {        
        ++m_stats.m_num_select_const_axiom;
        expr* val = nullptr;
        VERIFY(a.is_const(cnst, val));
        SASSERT(a.is_select(select));
        unsigned num_args = select->get_num_args();
        ptr_vector<expr> sel_args(num_args, select->get_args());
        sel_args[0] = cnst;
        expr_ref sel(a.mk_select(sel_args), m);
        euf::enode* n1 = e_internalize(sel);
        euf::enode* n2 = expr2enode(val);
        return propagate_axiom(n1, n2);
    }


    /**
     * e1 = e2 or select(e1, diff(e1,e2)) != select(e2, diff(e1, e2))
     */
    bool solver::assert_extensionality(expr* e1, expr* e2) {
        ++m_stats.m_num_extensionality_axiom;
        func_decl_ref_vector const& funcs = sort2diff(e1->get_sort());
        expr_ref_vector args1(m), args2(m);
        args1.push_back(e1);
        args2.push_back(e2);
        for (func_decl* f : funcs) {
            expr_ref k(m.mk_app(f, e1, e2), m);
            rewrite(k);
            args1.push_back(k);
            args2.push_back(k);
        }
        expr_ref sel1(a.mk_select(args1), m);
        expr_ref sel2(a.mk_select(args2), m);
        literal lit1 = eq_internalize(e1, e2);
        literal lit2 = eq_internalize(sel1, sel2);
        TRACE(array, tout << "extensionality-axiom: " << mk_bounded_pp(e1, m) << " == " << mk_bounded_pp(e2, m) << "\n" << lit1 << " " << ~lit2 << "\n";);
        return add_clause(lit1, ~lit2);
    }

    bool solver::is_map_combinator(expr* map) const {
        return a.is_map(map) || a.is_union(map) || a.is_intersect(map) || a.is_difference(map) || a.is_complement(map);
    }

    /**
    * Assert axiom:
    * select(map[f](a, ... d), i) = f(select(a,i),...,select(d,i))
    */
    bool solver::assert_select_map_axiom(app* select, app* map) {
        ++m_stats.m_num_select_map_axiom;
        SASSERT(a.is_select(select));
        SASSERT(is_map_combinator(map));
        SASSERT(map->get_num_args() > 0);
        unsigned num_args = select->get_num_args();
        ptr_buffer<expr> args1, args2;
        vector<ptr_vector<expr> > args2l;
        args1.push_back(map);
        for (expr* ar : *map) {
            ptr_vector<expr> arg;
            arg.push_back(ar);
            args2l.push_back(arg);
        }
        for (unsigned i = 1; i < num_args; ++i) {
            expr* arg = select->get_arg(i);
            for (auto& args : args2l)
                args.push_back(arg);
            args1.push_back(arg);
        }
        for (auto const& args : args2l)
            args2.push_back(a.mk_select(args));

        expr_ref sel1(m), sel2(m);
        sel1 = a.mk_select(args1);
        sel2 = apply_map(map, args2.size(), args2.data());

        rewrite(sel2); 
        euf::enode* n1 = e_internalize(sel1);
        euf::enode* n2 = e_internalize(sel2);
        return propagate_axiom(n1, n2);
   }


    /**
     * Assert axiom:
     * select(as-array f, i_1, ..., i_n) = (f i_1 ... i_n)
     */
    bool solver::assert_select_as_array_axiom(app* select, app* arr) {
        ++m_stats.m_num_select_as_array_axiom;
        SASSERT(a.is_as_array(arr));
        SASSERT(a.is_select(select));
        unsigned num_args = select->get_num_args();
        func_decl* f = a.get_as_array_func_decl(arr);
        ptr_vector<expr> sel_args(num_args, select->get_args());
        sel_args[0] = arr;
        expr_ref sel(a.mk_select(sel_args), m);
        expr_ref val(m.mk_app(f, sel_args.size() - 1, sel_args.data() + 1), m);
        euf::enode* n1 = e_internalize(sel);
        euf::enode* n2 = e_internalize(val);
        return propagate_axiom(n1, n2);
    }

    expr_ref solver::apply_map(app* map, unsigned n, expr* const* args) {
        expr_ref result(m);
        if (a.is_map(map)) 
            result = m.mk_app(a.get_map_func_decl(map), n, args);
        else if (a.is_union(map)) 
            result = m.mk_or(n, args);
        else if (a.is_intersect(map)) 
            result = m.mk_and(std::span<expr* const>(args, n));
        else if (a.is_difference(map)) {
            SASSERT(n > 0);
            result = args[0];
            for (unsigned i = 1; i < n; ++i)
                result = m.mk_and(result, m.mk_not(args[i]));
        }
        else if (a.is_complement(map)) {
            SASSERT(n == 1);
            result = m.mk_not(args[0]);
        }
        else {            
            UNREACHABLE();
        }
        rewrite(result);
        return result;
    }


    /**
     * Assert:
     *    default(map[f](a,..,d)) = f(default(a),..,default(d))
     */
    bool solver::assert_default_map_axiom(app* map) {
        ++m_stats.m_num_default_map_axiom;
        SASSERT(is_map_combinator(map));
        expr_ref_vector args2(m);
        for (expr* arg : *map)
            args2.push_back(a.mk_default(arg));
        expr_ref def1(a.mk_default(map), m);
        expr_ref def2 = apply_map(map, args2.size(), args2.data());
        return propagate_axiom(e_internalize(def1), e_internalize(def2));
    }

    /**
     * Assert:
     *    default(const(e)) = e
     */
    bool solver::assert_default_const_axiom(app* cnst) {
        ++m_stats.m_num_default_const_axiom;
        expr* val = nullptr;
        VERIFY(a.is_const(cnst, val));
        expr_ref def(a.mk_default(cnst), m);
        return propagate_axiom(expr2enode(val), e_internalize(def));
    }

    /**
     * let n := store(a, i, v)
     * Assert:
     * - when sort(n) has exactly one element:
     *      default(n) = v
     * - for small domains:
     *     default(n) = ite(epsilon1 = i, v, default(a))
           n[diag(i)] = a[diag(i)]
     * - for large domains:
     *     default(n) = default(a)
     */
    bool solver::assert_default_store_axiom(app* store) {
        ++m_stats.m_num_default_store_axiom;
        SASSERT(a.is_store(store));
        SASSERT(store->get_num_args() >= 3);
        expr_ref def1(m), def2(m);
        bool prop = false;
        unsigned num_args = store->get_num_args();
        def1 = a.mk_default(store);
        def2 = a.mk_default(store->get_arg(0));

        prop |= !ctx.get_enode(def1) || !ctx.get_enode(def2);

        euf::enode* ndef1 = e_internalize(def1);
        euf::enode* ndef2 = e_internalize(def2);

        if (has_uninterp_domain(store->get_sort())) {
            //
            // An uninterpreted domain may be finite and covered by stores.
            // let A = store(B, i, v)
            //
            // Add:
            //   default(A) = A[epsilon]
            //   default(B) = B[epsilon]
            //
            expr_ref_vector args1(m), args2(m);
            args1.push_back(store);
            args2.push_back(store->get_arg(0));
            for (unsigned i = 1; i + 1 < num_args; ++i) {
                auto [ep, diag] = mk_epsilon(store->get_arg(i)->get_sort());
                args1.push_back(ep);
                args2.push_back(ep);
            }
            app_ref sel1(m), sel2(m);
            sel1 = a.mk_select(args1);
            sel2 = a.mk_select(args2);
            bool p1 = propagate_axiom(e_internalize(sel1), ndef1);
            bool p2 = propagate_axiom(e_internalize(sel2), ndef2);
            return p1 || p2 || prop;
        }

        if (has_unitary_domain(store)) {
            ndef2 = e_internalize(store->get_arg(num_args - 1));
        }
        else if (!has_large_domain(store)) {
            //
            // let A = store(B, i, v)
            // 
            // Add:
            //   default(A) = A[epsilon]
            //   default(B) = B[epsilon]
            //   A[diag(i)] = B[diag(i)]
            // 
            expr_ref_vector args1(m), args2(m), args3(m), args4(m);
            args1.push_back(store);
            args2.push_back(store->get_arg(0));
            args3.push_back(store);
            args4.push_back(store->get_arg(0));

            for (unsigned i = 1; i + 1 < num_args; ++i) {
                expr* arg = store->get_arg(i);
                sort* srt = arg->get_sort();
                auto [ep, diag] = mk_epsilon(srt);
                args1.push_back(ep);
                args2.push_back(ep);
                args3.push_back(m.mk_app(diag, arg));
                args4.push_back(m.mk_app(diag, arg));
            }
            app_ref sel1(m), sel2(m), sel3(m), sel4(m);
            sel1 = a.mk_select(args1);
            sel2 = a.mk_select(args2);
            bool p1 = propagate_axiom(e_internalize(sel1), ndef1);
            bool p2 = propagate_axiom(e_internalize(sel2), ndef2);
            sel3 = a.mk_select(args3);
            sel4 = a.mk_select(args4);
            bool p3 = propagate_axiom(e_internalize(sel3), e_internalize(sel4));
            return p1 || p2 || p3 || prop;
        }
        // default(A) == default(B)
        if (propagate_axiom(ndef1, ndef2))
            prop = true;
        return prop;
    }

    /**
    * Assert select(lambda xs . M, N1,.., Nk) -> M[N1/x1, ..., Nk/xk]
    */
    bool solver::assert_select_lambda_axiom(app* select, expr* lambda) {
        ++m_stats.m_num_select_lambda_axiom;
        SASSERT(is_lambda(lambda));
        SASSERT(a.is_select(select));
        SASSERT(lambda->get_sort() == select->get_arg(0)->get_sort());
        ptr_vector<expr> args(select->get_num_args(), select->get_args());
        args[0] = lambda;
        expr_ref alpha(a.mk_select(args), m);
        expr_ref beta(alpha);
        rewrite(beta);
        TRACE(array, tout << alpha << " == " << beta << "\n";);
        return propagate_axiom(e_internalize(alpha), e_internalize(beta));
    }

    bool solver::assert_choice_axiom(app* choice_term) {
        ++m_stats.m_num_choice_axiom;
        SASSERT(a.is_choice(choice_term));
        expr* pred = choice_term->get_arg(0);
        sort* pred_sort = pred->get_sort();
        SASSERT(a.is_array(pred_sort));
        SASSERT(get_array_arity(pred_sort) == 1);
        SASSERT(m.is_bool(get_array_range(pred_sort)));
        sort* x_sort = get_array_domain(pred_sort, 0);
        expr_ref x(m.mk_var(0, x_sort), m);
        expr* args1[2] = { pred, x };
        expr_ref px(a.mk_select(2, args1), m);
        expr* args2[2] = { pred, choice_term };
        expr_ref pc(a.mk_select(2, args2), m);
        expr_ref body(m.mk_implies(px, pc), m);
        symbol x_name("x");
        expr_ref q(m.mk_forall(1, &x_sort, &x_name, body), m);
        rewrite(q);
        return add_unit(mk_literal(q));
    }

    /**
       \brief assert n1 = n2 => forall vars . (n1 vars) = (n2 vars)
     */
    bool solver::assert_congruent_axiom(expr* e1, expr* e2) {
        TRACE(array, tout << "congruence-axiom: " << mk_bounded_pp(e1, m) << " " << mk_bounded_pp(e2, m) << "\n";);
        ++m_stats.m_num_congruence_axiom;
        sort* srt         = e1->get_sort();
        unsigned dimension = get_array_arity(srt);
        expr_ref_vector args1(m), args2(m);
        args1.push_back(e1);
        args2.push_back(e2);
        svector<symbol> names;
        sort_ref_vector sorts(m);
        for (unsigned i = 0; i < dimension; ++i) {
            sort * asrt = get_array_domain(srt, i);
            sorts.push_back(asrt);
            names.push_back(symbol(i));
            expr * k = m.mk_var(dimension - i - 1, asrt);
            args1.push_back(k);
            args2.push_back(k);            
        }
        expr * sel1 = a.mk_select(dimension+1, args1.data());
        expr * sel2 = a.mk_select(dimension+1, args2.data());
        expr * eq = m.mk_eq(sel1, sel2);
        expr_ref q(m.mk_forall(dimension, sorts.data(), names.data(), eq), m);
        rewrite(q);
        return add_clause(~eq_internalize(e1, e2), mk_literal(q));
    }

    bool solver::has_unitary_domain(app* array_term) {
        SASSERT(a.is_array(array_term));
        sort* s = array_term->get_sort();
        unsigned dim = get_array_arity(s);
        for (unsigned i = 0; i < dim; ++i) {
            sort* d = get_array_domain(s, i);
            if (d->is_infinite() || d->is_very_big() || 1 != d->get_num_elements().size())
                return false;
        }
        return true;
    }

    /**
     * Return true if every index sort is uninterpreted.
     * The domain may then be finite and covered by stores.
     */
    bool solver::has_uninterp_domain(sort* s) {
        SASSERT(a.is_array(s));
        unsigned dim = get_array_arity(s);
        for (unsigned i = 0; i < dim; ++i) {
            sort* d = get_array_domain(s, i);
            if (!m.is_uninterp(d))
                return false;
        }
        return dim > 0;
    }

    bool solver::has_large_domain(expr* array_term) {
        SASSERT(a.is_array(array_term));
        sort* s = array_term->get_sort();
        unsigned dim = get_array_arity(s);
        rational sz(1);
        for (unsigned i = 0; i < dim; ++i) {
            sort* d = get_array_domain(s, i);
            if (d->is_infinite() || d->is_very_big()) {
                return true;
            }
            sz *= rational(d->get_num_elements().size(), rational::ui64());
            if (sz >= rational(1 << 14)) {
                return true;
            }
        }
        return false;
    }

    std::pair<app*, func_decl*> solver::mk_epsilon(sort* s) {
        app* eps = nullptr;
        func_decl* diag = nullptr;
        if (!m_sort2epsilon.find(s, eps)) {
            eps = m.mk_fresh_const("epsilon", s);
            ctx.push(ast2ast_trail<sort, app>(m_sort2epsilon, s, eps));
        }
        if (!m_sort2diag.find(s, diag)) {
            diag = m.mk_fresh_func_decl("diag", 1, &s, s);
            ctx.push(ast2ast_trail<sort, func_decl>(m_sort2diag, s, diag));
        }
        return std::make_pair(eps, diag);
    }

    bool solver::add_delayed_axioms() {
        if (!get_config().m_array_delay_exp_axiom)
            return false;
        unsigned num_vars = get_num_vars();
        bool change = false;
        for (unsigned v = 0; v < num_vars; ++v) {
            auto& d = get_var_data(v);
            if (!d.m_prop_upward)
                continue;
            euf::enode* n = var2enode(v);
            if (!ctx.is_relevant(n))
                continue;
            for (euf::enode* lambda : d.m_parent_lambdas)
                propagate_select_axioms(d, lambda);
            if (add_as_array_eqs(n))
                change = true;
            bool has_default = false;
            for (euf::enode* p : euf::enode_parents(n))
                has_default |= a.is_default(p->get_expr());
            if (!has_default)
                propagate_parent_default(v);      
        }

        unsigned sz = m_axiom_trail.size();
        m_delay_qhead = 0;
        
        for (; m_delay_qhead < sz; ++m_delay_qhead) 
            if (m_axiom_trail[m_delay_qhead].is_delayed() && assert_axiom(m_delay_qhead)) 
                change = true;              
        flet<bool> _enable_delay(m_enable_delay, false);
        if (unit_propagate())
            change = true;
        return change;
    }

    /**
     * For every occurrence of as-array(f) and every occurrence of f(t)
     * add equality select(as-array(f), t) = f(t)
     */
    bool solver::add_as_array_eqs(euf::enode* n) {
        func_decl* f = nullptr;
        bool change = false;
        if (!a.is_as_array(n->get_expr(), f))
            return false;
        for (unsigned i = 0; i < ctx.get_egraph().enodes_of(f).size(); ++i) {
            euf::enode* p = ctx.get_egraph().enodes_of(f)[i];
            if (!ctx.is_relevant(p))
                continue;
            expr_ref_vector select(m);
            select.push_back(n->get_expr());
            for (expr* arg : *to_app(p->get_expr()))
                select.push_back(arg);
            expr_ref _e(a.mk_select(select.size(), select.data()), m);
            euf::enode* e = e_internalize(_e);
            if (e->get_root() != p->get_root()) {
                sat::literal eq = eq_internalize(_e, p->get_expr());
                add_unit(eq);
                change = true;
            }
        }
        return change;
    }

    bool solver::add_interface_equalities() {
        sbuffer<theory_var> roots;
        collect_defaults();
        collect_shared_vars(roots);
        bool prop = false;
        for (unsigned i = roots.size(); i-- > 0; ) {
            theory_var v1 = roots[i];
            expr* e1 = var2expr(v1);
            for (unsigned j = i; j-- > 0; ) {
                theory_var v2 = roots[j];
                expr* e2 = var2expr(v2);
                if (e1->get_sort() != e2->get_sort())
                    continue;
                if (must_have_different_model_values(v1, v2)) 
                    continue;                
                if (ctx.get_egraph().are_diseq(var2enode(v1), var2enode(v2))) 
                    continue;                
                sat::literal lit = eq_internalize(e1, e2);
                ctx.mark_relevant(lit);
                if (s().value(lit) == l_undef) 
                    prop = true;
            }
        }
        return prop;
    }

    void solver::collect_shared_vars(sbuffer<theory_var>& roots) {
        ptr_buffer<euf::enode> to_unmark;
        unsigned num_vars = get_num_vars();
        for (unsigned i = 0; i < num_vars; ++i) {
            euf::enode * n = var2enode(i);            
            if (!is_array(n)) 
                continue;
            CTRACE(array, !ctx.is_relevant(n), tout << "not relevant: " << ctx.bpp(n) << "\n");
            if (!ctx.is_relevant(n))
                continue;
            euf::enode * r = n->get_root();
            if (r->is_marked1()) 
                continue;            
            // arrays used as indices in other arrays have to be treated as shared issue #3532, #3529
            CTRACE(array, !ctx.is_shared(r) && !is_shared_arg(r), tout << "not shared: " << ctx.bpp(r) << "\n");
            if (ctx.is_shared(r) || is_shared_arg(r)) 
                roots.push_back(r->get_th_var(get_id()));           
            r->mark1();
            to_unmark.push_back(r);            
        }
        TRACE(array, tout << "collecting shared vars...\n"; for (auto v : roots) tout << ctx.bpp(var2enode(v)) << "\n";);
        for (auto* n : to_unmark)
            n->unmark1();
    }

    /**
    * \brief check that lambda expressions are beta redexes.
    * The array solver is not a decision procedure for lambdas that do not occur in beta 
    * redexes.
    */
    bool solver::check_lambdas() {
        unsigned num_vars = get_num_vars();
        for (unsigned i = 0; i < num_vars; ++i) {
            auto* n = var2enode(i);
            if (a.is_as_array(n->get_expr()) || is_lambda(n->get_expr()))
                for (euf::enode* p : euf::enode_parents(n))
                    if (!ctx.is_beta_redex(p, n))
                        return false;
        }
        return true;
    }

    bool solver::is_shared_arg(euf::enode* r) {
        SASSERT(r->is_root());
        for (euf::enode* n : euf::enode_parents(r)) {
            expr* e = n->get_expr();
            if (a.is_select(e))
                for (unsigned i = 1; i < n->num_args(); ++i)
                    if (r == n->get_arg(i)->get_root())
                        return true;
            if (a.is_const(e))
                return true;
            if (a.is_ext(e))
                return true;
        }
            
        return false;
    }

    /**
     * \brief check that distinct constant arrays (as const v) that are connected
     * through chains of store applications have models that agree on their
     * constant values.
     *
     * Let K1 and K2 be two distinct constant arrays with different values, reachable
     * from each other through a chain of stores (K1 ~store~> ... ~store~> M <~store~ ... <~store~ K2),
     * where M is some node in the egraph reachable from both K1 and K2 via stores.
     * Let I be the set of distinct indices written along the two paths, and DS be
     * the size of the array's domain (index sort).
     *
     * - If DS is uninterpreted, its size is determined dynamically by the number of
     *   distinct elements, so the check is inconclusive (l_undef) whenever it is the
     *   limiting factor.
     * - If DS is finite and |I| < DS, some domain element is not written along either
     *   path, so K1 and K2 must disagree there: the store chain is unsat. Propagate
     *   the conflicting equality between the two (different) constant values.
     * - If DS is finite and |I| >= DS, ensure that all indices in I are applied (selected)
     *   at both K1 and K2, to enforce that no disequality between them is masked by an
     *   unprocessed index.
     * - If DS is finite, |I| >= DS, and the selects at K1, K2 for all of I already exist,
     *   the constant arrays are consistent: conclude l_true (unless some domain was
     *   uninterpreted and not otherwise ruled out, in which case l_undef).
     *
     * This is a port of theory_array_full::check_const_arrays (the classic smt engine's
     * mechanism for using axioms to refine a candidate model that pairs different
     * constant arrays over small/boundary-size domains).
     */
    lbool solver::check_const_arrays() {
        euf::enode_vector const_arrays;
        obj_hashtable<euf::enode> seen_consts;
        unsigned num_vars = get_num_vars();
        for (unsigned v = 0; v < num_vars; ++v) {
            euf::enode* n = var2enode(v);
            if (!a.is_const(n->get_expr()) || !ctx.is_relevant(n))
                continue;
            euf::enode* r = n->get_root();
            if (seen_consts.contains(r))
                continue;
            seen_consts.insert(r);
            const_arrays.push_back(n);
        }
        if (const_arrays.size() < 2)
            return l_true;

        struct reach {
            euf::enode* m_root;
            reach*      m_parent = nullptr;
            euf::enode* m_store = nullptr;
            reach(euf::enode* r, reach* p = nullptr, euf::enode* s = nullptr) : m_root(r), m_parent(p), m_store(s) {}
        };

        scoped_ptr_vector<reach> reach_nodes;
        auto reachable = [&](euf::enode* cnst, ptr_vector<reach>& result) {
            obj_hashtable<euf::enode> visited;
            reach* initial = alloc(reach, cnst->get_root());
            reach_nodes.push_back(initial);
            result.push_back(initial);
            visited.insert(cnst->get_root());
            for (unsigned qhead = 0; qhead < result.size(); ++qhead) {
                reach* current = result[qhead];
                for (euf::enode* p : euf::enode_parents(current->m_root)) {
                    if (!a.is_store(p->get_expr()) || !ctx.is_relevant(p))
                        continue;
                    if (p->get_arg(0)->get_root() != current->m_root)
                        continue;
                    euf::enode* next_root = p->get_root();
                    if (visited.contains(next_root))
                        continue;
                    visited.insert(next_root);
                    reach* next = alloc(reach, next_root, current, p);
                    reach_nodes.push_back(next);
                    result.push_back(next);
                }
            }
        };

        auto same_index = [&](euf::enode* s1, euf::enode* s2) {
            if (s1->num_args() != s2->num_args())
                return false;
            for (unsigned i = 1; i + 1 < s1->num_args(); ++i)
                if (s1->get_arg(i)->get_root() != s2->get_arg(i)->get_root())
                    return false;
            return true;
        };

        auto add_eq = [&](euf::enode* n1, euf::enode* n2, euf::enode_pair_vector& eqs) {
            if (n1 != n2) {
                SASSERT(n1->get_root() == n2->get_root());
                eqs.push_back({ n1, n2 });
            }
        };

        auto add_indices = [&](reach const* path, euf::enode_vector& indices, euf::enode_pair_vector& eqs) {
            for (; path->m_store; path = path->m_parent) {
                euf::enode* store = path->m_store;
                bool found = false;
                for (euf::enode* old : indices)
                    if (same_index(store, old)) {
                        for (unsigned k = 1; k + 1 < store->num_args(); ++k)
                            add_eq(store->get_arg(k), old->get_arg(k), eqs);
                        found = true;
                        break;
                    }
                if (!found)
                    indices.push_back(store);
            }
        };

        auto add_path_eqs = [&](euf::enode* cnst, reach const* path, euf::enode_pair_vector& eqs) {
            reach const* initial = path;
            while (initial->m_parent)
                initial = initial->m_parent;
            add_eq(cnst, initial->m_root, eqs);
            for (; path->m_store; path = path->m_parent) {
                add_eq(path->m_store->get_arg(0), path->m_parent->m_root, eqs);
                add_eq(path->m_store, path->m_root, eqs);
            }
        };

        auto internalize_select = [&](euf::enode* cnst, unsigned num_indices, expr* const* indices) {
            ptr_buffer<expr> args;
            args.push_back(cnst->get_expr());
            args.append(num_indices, indices);
            expr_ref select(a.mk_select(args.size(), args.data()), m);
            bool is_new = !ctx.get_egraph().find(select);
            euf::enode* select_node = e_internalize(select);
            if (!ctx.is_relevant(select_node)) {
                ctx.get_relevancy().mark_relevant(select_node);
                is_new = true;
            }
            return is_new;
        };

        vector<ptr_vector<reach>> all_reachable;
        all_reachable.resize(const_arrays.size());
        for (unsigned i = 0; i < const_arrays.size(); ++i)
            reachable(const_arrays[i], all_reachable[i]);

        bool has_uninterpreted = false;
        for (unsigned i = 0; i < const_arrays.size(); ++i) {
            euf::enode* value_expr1 = const_arrays[i]->get_arg(0);
            euf::enode* value1 = value_expr1->get_root();
            for (unsigned j = i + 1; j < const_arrays.size(); ++j) {
                euf::enode* value_expr2 = const_arrays[j]->get_arg(0);
                euf::enode* value2 = value_expr2->get_root();
                if (value1 == value2)
                    continue;

                reach const* path1 = nullptr;
                reach const* path2 = nullptr;
                for (reach const* r1 : all_reachable[i]) {
                    for (reach const* r2 : all_reachable[j])
                        if (r1->m_root == r2->m_root) {
                            path1 = r1;
                            path2 = r2;
                            break;
                        }
                    if (path1)
                        break;
                }
                if (!path1)
                    continue;

                euf::enode_vector indices;
                euf::enode_pair_vector eqs;
                add_indices(path1, indices, eqs);
                add_indices(path2, indices, eqs);

                sort* array_sort = const_arrays[i]->get_expr()->get_sort();
                bool domain_exceeds_indices = false;
                uint64_t domain_size = 1;
                bool has_uninterp = false;
                for (unsigned k = 0; k < get_array_arity(array_sort); ++k) {
                    sort* index_sort = get_array_domain(array_sort, k);
                    if (m.is_uninterp(index_sort)) {
                        has_uninterp = true;
                        continue;
                    }
                    sort_size const& size = index_sort->get_num_elements();
                    if (!size.is_finite() || size.size() > indices.size() ||
                        domain_size > indices.size() / size.size()) {
                        domain_exceeds_indices = true;
                        break;
                    }
                    domain_size *= size.size();
                }
                bool has_common_uncovered_index =
                    domain_exceeds_indices || domain_size > indices.size();

                if (has_common_uncovered_index) {
                    add_path_eqs(const_arrays[i], path1, eqs);
                    add_path_eqs(const_arrays[j], path2, eqs);
                    propagate_axiom(eqs, value_expr1, value_expr2);
                    return l_false;
                }

                bool is_new = false;
                for (euf::enode* store : indices) {
                    unsigned arity = store->num_args() - 2;
                    ptr_buffer<expr> store_indices;
                    for (unsigned k = 1; k <= arity; ++k)
                        store_indices.push_back(store->get_arg(k)->get_expr());
                    is_new |= internalize_select(const_arrays[i], arity, store_indices.data());
                    is_new |= internalize_select(const_arrays[j], arity, store_indices.data());
                }
                if (is_new)
                    return l_false;

                if (!has_uninterp)
                    continue;

                // The domain of an uninterpreted sort contains at least the
                // distinct enode roots of the sort. Find a root that is not
                // covered by the store indices and add selects for it.
                unsigned arity = get_array_arity(array_sort);
                euf::enode* witness = nullptr;
                unsigned witness_k = 0;
                bool dyn_exceeds = false;
                uint64_t dyn_size = domain_size;
                for (unsigned k = 0; k < arity && !witness; ++k) {
                    sort* index_sort = get_array_domain(array_sort, k);
                    if (!m.is_uninterp(index_sort))
                        continue;
                    obj_hashtable<euf::enode> covered;
                    for (euf::enode* store : indices)
                        covered.insert(store->get_arg(k + 1)->get_root());
                    for (euf::enode* n : ctx.get_egraph().nodes()) {
                        if (n->is_root() && n->get_sort() == index_sort && !covered.contains(n)) {
                            witness = n;
                            witness_k = k;
                            break;
                        }
                    }
                    if (dyn_size > indices.size() / covered.size())
                        dyn_exceeds = true;
                    else
                        dyn_size *= covered.size();
                }
                if (witness) {
                    euf::enode* store = indices[0];
                    ptr_buffer<expr> witness_indices;
                    for (unsigned k = 0; k < arity; ++k)
                        witness_indices.push_back(k == witness_k ? witness->get_expr() : store->get_arg(k + 1)->get_expr());
                    is_new |= internalize_select(const_arrays[i], arity, witness_indices.data());
                    is_new |= internalize_select(const_arrays[j], arity, witness_indices.data());
                    is_new |= internalize_select(path1->m_root, arity, witness_indices.data());
                    if (is_new)
                        return l_false;
                }
                // The stores cover every element of the uninterpreted sorts
                // that are represented by enode roots.
                if (witness || dyn_exceeds || dyn_size > indices.size())
                    has_uninterpreted = true;
            }
        }
        return has_uninterpreted ? l_undef : l_true;
    }

    /**
     * A store over an uninterpreted domain whose default differs from the
     * default of its base covers the domain. The model can then not use
     * default values for the remaining elements of the domain, so
     * instantiate selects for every tuple of enode roots of the index sorts.
     */
    lbool solver::instantiate_uninterp_domain_selects() {
        ptr_vector<sort> sorts;
        for (unsigned v = 0; v < get_num_vars(); ++v) {
            euf::enode* n = var2enode(v);
            if (!a.is_store(n->get_expr()) || !ctx.is_relevant(n))
                continue;
            sort* s = n->get_sort();
            if (sorts.contains(s) || !has_uninterp_domain(s))
                continue;
            expr_ref d1(a.mk_default(n->get_expr()), m);
            expr_ref d2(a.mk_default(n->get_arg(0)->get_expr()), m);
            euf::enode* n1 = ctx.get_egraph().find(d1);
            euf::enode* n2 = ctx.get_egraph().find(d2);
            if (n1 && n2 && n1->get_root() != n2->get_root())
                sorts.push_back(s);
        }
        if (sorts.empty())
            return l_true;
        unsigned const max_selects = 100000;
        bool is_new = false;
        for (sort* s : sorts) {
            unsigned arity = get_array_arity(s);
            vector<euf::enode_vector> roots(arity);
            euf::enode_vector arrays;
            uint64_t num_selects = 1;
            for (euf::enode* n : ctx.get_egraph().nodes()) {
                if (!n->is_root())
                    continue;
                if (n->get_sort() == s)
                    arrays.push_back(n);
                for (unsigned k = 0; k < arity; ++k)
                    if (n->get_sort() == get_array_domain(s, k))
                        roots[k].push_back(n);
            }
            for (unsigned k = 0; k <= arity; ++k) {
                uint64_t sz = k < arity ? roots[k].size() : arrays.size();
                if (sz == 0)
                    return l_undef;
                if (num_selects > max_selects / sz)
                    return l_undef;
                num_selects *= sz;
            }
            unsigned_vector idx(arity, 0u);
            ptr_buffer<expr> args;
            while (true) {
                for (euf::enode* arr : arrays) {
                    args.reset();
                    args.push_back(arr->get_expr());
                    for (unsigned k = 0; k < arity; ++k)
                        args.push_back(roots[k][idx[k]]->get_expr());
                    expr_ref select(a.mk_select(args.size(), args.data()), m);
                    if (!ctx.get_egraph().find(select))
                        is_new = true;
                    euf::enode* select_node = e_internalize(select);
                    if (!ctx.is_relevant(select_node)) {
                        ctx.get_relevancy().mark_relevant(select_node);
                        is_new = true;
                    }
                }
                unsigned k = 0;
                for (; k < arity; ++k) {
                    if (++idx[k] < roots[k].size())
                        break;
                    idx[k] = 0;
                }
                if (k == arity)
                    break;
            }
        }
        return is_new ? l_false : l_true;
    }

}
