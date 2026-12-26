/*++
Copyright (c) 2006 Microsoft Corporation

Module Name:

    datatype_factory.h

Abstract:

    <abstract>

Author:

    Leonardo de Moura (leonardo) 2008-11-06.

Revision History:

--*/
#pragma once

#include "model/struct_factory.h"
#include "ast/datatype_decl_plugin.h"
#include "ast/rewriter/term_enumeration.h"

class datatype_factory : public struct_factory {
    datatype_util         m_util;

    // One term_enumeration instance per (top-level) datatype sort. Each
    // instance is seeded with the constructors of the sort and of every
    // datatype sort in its recursive dependency group, and is given an
    // external enumerator that defers to the model for other argument
    // sorts. Used by get_fresh_value to manufacture successive,
    // structurally distinct values of a recursive datatype sort.
    obj_map<sort, term_enumeration *>          m_fresh_enum;
    obj_map<sort, term_enumeration::iterator *> m_fresh_iter;

    term_enumeration & get_enumerator(sort * s, obj_map<sort, term_enumeration *> & cache);

    // The registered values of a sort in normal form. An array that a factory created is a function
    // of the model, it is another term than an equal array of const and store.
    struct normal_forms {
        obj_hashtable<expr> set;
        expr_ref_vector     values;
        unsigned            num_seen = 0;  // the number of registered values in the set
        normal_forms(ast_manager & m) : values(m) {}
    };
    obj_map<sort, normal_forms *>              m_normal_forms;
    obj_hashtable<sort>                        m_exhausted; // no unused value was found, it is not searched again

    expr_ref normal_form(expr * e);
    bool is_used(expr * e);

public:
    datatype_factory(ast_manager & m, model_core & md);
    ~datatype_factory() override;
    expr * get_some_value(sort * s) override;
    expr * get_fresh_value(sort * s) override;
};


