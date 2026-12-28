/*++
Copyright (c) 2006 Microsoft Corporation

Module Name:

    datatype_factory.cpp

Abstract:

    Value factory for algebraic datatypes, implemented on top of the
    generic bottom-up term_enumeration module. Constructors of the
    datatype sort (and of every datatype sort in its recursive dependency
    group) are registered as grammar productions.
    Values for other argument sorts (e.g., Int, arrays, unrelated
    datatypes) are supplied through term_enumeration's external
    enumerator hook, which defers to the underlying model.

Author:

    Leonardo de Moura (leonardo) 2008-11-06.

Revision History:

--*/
#include "model/datatype_factory.h"
#include "model/model_core.h"
#include "model/model_evaluator.h"
#include "ast/array_decl_plugin.h"
#include "ast/ast_pp.h"
#include "ast/for_each_expr.h"

datatype_factory::datatype_factory(ast_manager & m, model_core & md):
    struct_factory(m, m.mk_family_id("datatype"), md),
    m_util(m) {
}

datatype_factory::~datatype_factory() {
    for (auto & kv : m_fresh_iter)
        dealloc(kv.m_value);
    for (auto & kv : m_fresh_enum)
        dealloc(kv.m_value);
    for (auto & kv : m_normal_forms)
        dealloc(kv.m_value);
}

expr_ref datatype_factory::normal_form(expr * e) {
    model_evaluator ev(m_model);
    expr_ref r(m_manager);
    if (!ev.eval(e, r, false))
        r = e;
    return r;
}

/**
   \brief Return true if e is equal to a registered value.
*/
bool datatype_factory::is_used(expr * e) {
    sort * s = e->get_sort();
    auto& [set, values] = get_value_set(s);
    if (set.contains(e))
        return true;
    normal_forms * nf = nullptr;
    if (!m_normal_forms.find(s, nf)) {
        nf = alloc(normal_forms, m_manager);
        m_normal_forms.insert(s, nf);
    }
    for (; nf->num_seen < values.size(); ++nf->num_seen) {
        expr_ref v = normal_form(values.get(nf->num_seen));
        nf->set.insert(v);
        nf->values.push_back(v);
    }
    expr_ref n = normal_form(e);
    if (nf->set.contains(n))
        return true;
    // Equal arrays over a finite index sort can have different normal forms.
    array_util a(m_manager);
    auto has_finite_index = [&](expr * t) { return a.is_array(t) && !get_array_domain(t->get_sort(), 0)->is_infinite(); };
    if (!any_of(subterms::all(n), has_finite_index))
        return false;
    model_evaluator ev(m_model);
    auto may_be_equal = [&](expr * v) {
        app * x = to_app(n), * y = to_app(v);
        if (x->get_decl() != y->get_decl())
            return false;
        for (unsigned i = 0; i < x->get_num_args(); ++i)
            if (m_manager.are_distinct(x->get_arg(i), y->get_arg(i)))
                return false;
        return true;
    };
    return any_of(nf->values, [&](expr * v) { return may_be_equal(v) && ev.is_true(m_manager.mk_eq(n, v)); });
}

/**
   \brief Build (or retrieve from \c cache) a term_enumeration that can
   enumerate values of sort \c s. The enumerator's grammar is seeded with
   the constructors of \c s and of every datatype sort in its recursive
   dependency group. Dependencies include constructor argument sorts and
   sorts nested under parametric sort constructors such as Array, Seq
   and FiniteSet (e.g. (Array Int MyList), (Seq MyList)). Only sorts that
   can also reach \c s need productions: enumerating other recursive sorts
   can generate arbitrarily many irrelevant terms before producing a value
   of \c s. Other argument sorts are seeded by the external enumerator.
*/
term_enumeration & datatype_factory::get_enumerator(sort * s, obj_map<sort, term_enumeration *> & cache) {
    term_enumeration * te = nullptr;
    if (cache.find(s, te))
        return *te;

    te = alloc(term_enumeration, m_manager);
    cache.insert(s, te);

    ptr_vector<sort> todo, reachable;
    obj_hashtable<sort> visited;
    obj_map<sort, ptr_vector<sort>> parents;
    auto add_dependency = [&](sort* cur, sort* arg) {
        parents.insert_if_not_there(arg, ptr_vector<sort>()).push_back(cur);
        if (!visited.contains(arg)) {
            visited.insert(arg);
            todo.push_back(arg);
        }
    };
    todo.push_back(s);
    visited.insert(s);
    while (!todo.empty()) {
        sort * cur = todo.back();
        todo.pop_back();
        reachable.push_back(cur);
        if (m_util.is_datatype(cur)) {
            for (func_decl * c : *m_util.get_datatype_constructors(cur)) {
                unsigned num = c->get_arity();
                for (unsigned i = 0; i < num; ++i)
                    add_dependency(cur, c->get_domain(i));
            }
        }
        // Sorts such as Array, Seq and FiniteSet may nest a datatype sort
        // as one of their sort parameters (e.g., the range of an Array,
        // the element sort of a Seq or FiniteSet). Follow those nested
        // sorts uniformly, via sort::get_sort_parameters(), to preserve
        // recursive dependencies through these sorts.
        for (sort * nested : cur->get_sort_parameters())
            add_dependency(cur, nested);
    }

    visited.reset();
    visited.insert(s);
    todo.push_back(s);
    while (!todo.empty()) {
        sort* cur = todo.back();
        todo.pop_back();
        if (auto* entry = parents.find_core(cur)) {
            for (sort* parent : entry->get_data().m_value) {
                if (!visited.contains(parent)) {
                    visited.insert(parent);
                    todo.push_back(parent);
                }
            }
        }
    }
    for (sort* cur : reachable)
        if (visited.contains(cur) && m_util.is_datatype(cur))
            for (func_decl* c : *m_util.get_datatype_constructors(cur))
                te->add_production(c);

    te->set_external_enumerator([this](sort * s_arg) -> expr* {
        return m_model.get_some_value(s_arg);
    });

    return *te;
}

expr * datatype_factory::get_some_value(sort * s) {
    if (!m_util.is_datatype(s))
        return m_model.get_some_value(s);
    auto& [set, values] = get_value_set(s);
    if (!set.empty())
        return *(set.begin());
    // Use the non-recursive constructor selection here (instead of the
    // cheapest term_enumeration production) so that the "some value" of a
    // datatype sort is chosen consistently with how the rest of the model
    // (and, in particular, model-based quantifier instantiation) has
    // historically picked datatype values. Always preferring the
    // structurally cheapest (e.g. nullary) constructor can make the model's
    // default datatype value more likely to clash with unrelated ground
    // terms of the same sort during MBQI's candidate model construction,
    // needlessly triggering additional (and sometimes incomplete) theory
    // case splits. get_fresh_value below still relies on term_enumeration
    // to manufacture arbitrarily many pairwise-distinct values.
    func_decl * c = m_util.get_non_rec_constructor(s);
    expr_ref_vector args(m_manager);
    unsigned num = c->get_arity();
    for (unsigned i = 0; i < num; ++i) {
        sort * s_arg = c->get_domain(i);
        args.push_back(m_util.is_datatype(s_arg) ? get_some_value(s_arg) : m_model.get_some_value(s_arg));
    }
    expr * r = m_manager.mk_app(c, args);
    register_value(r);
    TRACE(datatype, tout << mk_pp(r, m_util.get_manager()) << "\n";);
    return r;
}

expr * datatype_factory::get_fresh_value(sort * s) {
    if (!m_util.is_datatype(s))
        return m_model.get_fresh_value(s);
    TRACE(datatype, tout << "generating fresh value for: " << s->get_name() << "\n";);

    auto& [set, values] = get_value_set(s);

    if (!m_util.is_recursive(s)) {
        // No structural growth is possible for a non-recursive datatype, so
        // bottom-up term enumeration alone cannot produce arbitrarily many
        // distinct values (e.g., a plain record with an Int field, or an
        // enumeration sort). Instead, try to vary one constructor argument
        // using the model's own fresh values, falling back to constructors
        // that have not been used yet (this covers enumeration sorts, whose
        // nullary constructors have no arguments to vary).
        // The factory of the argument need not know the arguments of the used values. When the
        // first value of every constructor is used, the next fresh argument is tried, and when
        // the arguments repeat, the next position. If every value is used, the first one that is
        // a new term is taken, and from then on without a search.
        expr_ref first(m_manager);
        bool exhausted = m_exhausted.contains(s);
        for (bool search : { false, true }) {
            if (search && exhausted)
                break;
            for (func_decl * c : *m_util.get_datatype_constructors(s)) {
                unsigned num = c->get_arity();
                unsigned fresh_idx = 0;
                unsigned num_tries = values.size();
                expr_ref last(m_manager);
                while (true) {
                    expr_ref_vector args(m_manager);
                    expr_ref fresh_arg(m_manager);
                    for (unsigned i = 0; i < num; ++i) {
                        sort * s_arg = c->get_domain(i);
                        if (!fresh_arg && i >= fresh_idx) {
                            fresh_arg = m_util.is_datatype(s_arg) ? get_fresh_value(s_arg) : m_model.get_fresh_value(s_arg);
                            if (fresh_arg) {
                                fresh_idx = i;
                                args.push_back(fresh_arg);
                                continue;
                            }
                        }
                        args.push_back(m_util.is_datatype(s_arg) ? get_some_value(s_arg) : m_model.get_some_value(s_arg));
                    }
                    expr_ref new_value(m_manager.mk_app(c, args), m_manager);
                    if (exhausted ? !set.contains(new_value) : !is_used(new_value)) {
                        register_value(new_value);
                        TRACE(datatype, tout << "result: " << new_value << "\n";);
                        return new_value;
                    }
                    if (!first && !set.contains(new_value))
                        first = new_value;
                    if (!fresh_arg || !search)
                        break;
                    fresh_arg = normal_form(fresh_arg);
                    if (fresh_arg.get() != last.get() && num_tries > 0) {
                        last = fresh_arg;
                        --num_tries;
                    }
                    else {
                        last = nullptr;
                        num_tries = values.size();
                        ++fresh_idx;
                    }
                }
            }
        }
        m_exhausted.insert(s);
        if (first) {
            register_value(first);
            return first;
        }
        return set.empty() ? get_some_value(s) : nullptr;
    }

    term_enumeration::iterator * it = nullptr;
    if (!m_fresh_iter.find(s, it)) {
        term_enumeration & te = get_enumerator(s, m_fresh_enum);
        it = alloc(term_enumeration::iterator, te.enum_terms(s).begin());
        m_fresh_iter.insert(s, it);
    }

    expr * e = nullptr;
    while ((e = **it) != nullptr) {
        ++(*it);
        if (!is_used(e)) {
            register_value(e);
            TRACE(datatype, tout << "result: " << mk_pp(e, m_manager) << "\n";);
            return e;
        }
    }
    return nullptr;
}

