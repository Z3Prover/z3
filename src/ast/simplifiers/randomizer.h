
/*++
Copyright (c) 2025 Microsoft Corporation

Module Name:

    randomizer.h

Abstract:

    Simplifier that randomizes formulas by renaming uninterpreted functions and permuting arguments of associative and commutative functions.

Author:

    Nikolaj Bjorner nbjorner 20-05-2025

--*/

#pragma once

#include "ast/ast.h"
#include "ast/ast_pp.h"
#include "ast/simplifiers/dependent_expr_state.h"
#include "ast/ast_translation.h"
#include "util/obj_hashtable.h"
#include "params/tactic_params.hpp"
#include <algorithm>

class randomizer_simplifier : public dependent_expr_simplifier {
    ast_manager& m;
    obj_map<func_decl, func_decl*> m_rename;
    ast_ref_vector   m_ast_trail;    
    expr_ref_vector  m_new_exprs;
    ptr_vector<expr> m_todo, m_args;
    random_gen       m_rand;

    func_decl* get_random_func_decl(func_decl* f) {
        func_decl* r = nullptr;
        if (m_rename.find(f, r))
            return r;
        // Create a new random name
        std::string rand_name = f->get_name().str() + "_rand_" + std::to_string(m_rand());
        symbol new_sym(rand_name.c_str());
        r = m.mk_func_decl(new_sym, f->get_arity(), f->get_domain(), f->get_range());
        m_ast_trail.push_back(r);
        m_ast_trail.push_back(f);
        m_rename.insert(f, r);

        m_trail.push(push_back_vector(m_ast_trail));
        m_trail.push(push_back_vector(m_ast_trail));
        m_trail.push(insert_obj_map(m_rename, f));


        // not m_args: randomize collects the arguments of an application there
        ptr_buffer<expr> args;
        for (unsigned i = 0; i < f->get_arity(); ++i)
            args.push_back(m.mk_var(i, f->get_domain(i)));
        m_fmls.model_trail().hide(r);
	    m_fmls.model_trail().push(f, m.mk_app(r, args), nullptr, {});
        return r;        
    }

    void push_new_expr(expr* e, expr* new_e) {
        m_new_exprs.setx(e->get_id(), new_e);
        m_ast_trail.push_back(e);
        m_trail.push(push_back_vector(m_ast_trail));
        m_trail.push(set_vector_idx_trail(m_new_exprs, e->get_id()));
        m_todo.pop_back();
    }

    // The function that takes the place of f. An uninterpreted function gets a new name. A frozen function stays:
    // the formulas of the earlier rounds use it, and they are not renamed again.
    func_decl* get_new_decl(func_decl* f) {
        return is_uninterp(f) && !m_fmls.frozen(f) ? get_random_func_decl(f) : f;
    }

    expr* get_new_expr(expr* e) {
        expr* r = m_new_exprs.get(e->get_id(), nullptr);
        // an application that was renamed before its function was frozen is not reused
        if (r && is_app(e) && to_app(r)->get_decl() != get_new_decl(to_app(e)->get_decl()))
            return nullptr;
        return r;
    }

    void randomize(expr* e) {
        m_todo.push_back(e);
        while (!m_todo.empty()) {
            e = m_todo.back();
            if (get_new_expr(e)) 
                m_todo.pop_back();            
            else if (is_app(e)) {
                auto f = get_new_decl(to_app(e)->get_decl());
                m_args.reset();
                auto arity = to_app(e)->get_num_args();
                for (expr* arg : *to_app(e)) {
                    expr* new_arg = get_new_expr(arg);
                    if (new_arg)
                        m_args.push_back(new_arg);
                    else
                        m_todo.push_back(arg);
                }
                if (m_args.size() < arity)
                    continue;
                if (f->is_associative() && f->is_commutative() && arity > 1) 
                    shuffle(m_args.size(), m_args.data(), m_rand);
                 expr_ref new_e(m.mk_app(f, m_args.size(), m_args.data()), m);
                 push_new_expr(e, new_e);
            }        
            else if (is_quantifier(e)) {
                quantifier* q = to_quantifier(e);
                expr* body = q->get_expr();
                expr* new_body = get_new_expr(body);
                if (new_body) {
                    expr_ref new_e(m.update_quantifier(q, new_body), m);
                    push_new_expr(e, new_e);
                }
                else
                    m_todo.push_back(body);
            } 
            else 
                push_new_expr(e, e);                        
        }
    }

public:
    randomizer_simplifier(ast_manager& m, params_ref const & p, dependent_expr_state& fmls)
        : dependent_expr_simplifier(m, fmls), m(m), m_ast_trail(m), m_new_exprs(m) {
        tactic_params tp(p);
        m_rand.set_seed(tp.randomizer_seed()); // set random seed from parameter
        }

    char const* name() const override { return "randomizer"; }

    void translate(dependent_expr_simplifier const& src, ast_translation& tr) override {
        auto const& source = dynamic_cast<randomizer_simplifier const&>(src);
        m_rand = source.m_rand;
        for (auto const& [f, r] : source.m_rename) {
            func_decl* new_f = tr(f);
            func_decl* new_r = tr(r);
            m_rename.insert(new_f, new_r);
            m_ast_trail.push_back(new_f);
            m_ast_trail.push_back(new_r);
            m_args.reset();
            for (unsigned i = 0; i < new_f->get_arity(); ++i)
                m_args.push_back(m.mk_var(i, new_f->get_domain(i)));
        }
        for (ast* a : source.m_ast_trail) {
            if (!is_expr(a))
                continue;
            expr* e = to_expr(a);
            expr* r = source.m_new_exprs.get(e->get_id(), nullptr);
            if (!r)
                continue;
            expr* new_e = tr(e);
            expr* new_r = tr(r);
            m_new_exprs.setx(new_e->get_id(), new_r);
            m_ast_trail.push_back(new_e);
            m_ast_trail.push_back(new_r);
        }
    }

    void reduce() override {
        // freeze the functions that the formulas refer to through a parameter of a declaration
        m_fmls.freeze_suffix();
        for (unsigned idx : indices()) {
            auto d = m_fmls[idx];
            randomize(d.fml());
            m_fmls.update(idx, dependent_expr(m, get_new_expr(d.fml()), d.pr(), d.dep()));
        }
        unsigned num_fmls = qtail() - qhead();
        for (unsigned i = qhead(); i < qtail(); ++i) {
            unsigned j = qhead() + m_rand(num_fmls);
            if (i == j)
                continue;
            auto d1 = m_fmls[i];
            auto d2 = m_fmls[j];
            m_fmls.update(i, d2);
            m_fmls.update(j, d1);
        }
    }

    bool supports_proofs() const override { return false; }
};

Z3_ADD_SIMPLIFIER(randomizer, "randomizer", "shuffle assertions and rename uninterpreted functions.", alloc(randomizer_simplifier, m, p, s));