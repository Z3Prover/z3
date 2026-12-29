
/*++
Copyright (c) 2015 Microsoft Corporation

--*/

#include "ast/expr_substitution.h"
#include "params/smt_params.h"
#include "ast/substitution/substitution.h"
#include "ast/substitution/unifier.h"
#include "ast/bv_decl_plugin.h"
#include "ast/ast_pp.h"
#include "ast/arith_decl_plugin.h"
#include "ast/reg_decl_plugins.h"
#include <iostream>

void tst_substitution()
{
    memory::initialize(0);
    smt_params params;
    params.m_model = true;

    enable_trace("subst_bug");

    ast_manager m;
    reg_decl_plugins(m);

    var_ref v1(m.mk_var(0, m.mk_bool_sort()), m);
    var_ref v2(m.mk_var(1, m.mk_bool_sort()), m);
    var_ref v3(m.mk_var(2, m.mk_bool_sort()), m);
    var_ref v4(m.mk_var(3, m.mk_bool_sort()), m);

    substitution subst(m);
    subst.reserve(1,4);
    unifier unif(m);

    bool ok1 = unif(v1.get(), v2.get(), subst, false);
    bool ok2 = unif(v2.get(), v1.get(), subst, false);
    (void)ok1;
    (void)ok2;

    expr_ref res(m);

    TRACE(substitution, subst.display(tout););
    TRACE(substitution, tout << ok1 << " " << ok2 << "\n";);
    subst.display(std::cout);
    subst.apply(v1.get(), res);
    TRACE(substitution, tout << mk_pp(res, m) << "\n";);

    expr_ref q(m), body(m);
    sort_ref_vector sorts(m);
    svector<symbol> names;
    sorts.push_back(m.mk_bool_sort());
    names.push_back(symbol("dude"));
    {
        expr_ref lhs(m.mk_eq(v1, v2), m);
        expr_ref rhs(m.mk_eq(v3, v4), m);
        body = m.mk_and(lhs, rhs);
    }
    q = m.mk_forall(sorts.size(), sorts.data(), names.data(), body);
    subst.apply(q, res);
    TRACE(substitution, tout << mk_pp(q, m) << "\n->\n" << mk_pp(res, m) << "\n";);

    // A failed occurs check must not leave work for a later apply, which
    // would otherwise visit the freed term f(x, ..., x).
    {
        arith_util a(m);
        sort* int_s = a.mk_int();
        ptr_vector<sort> dom;
        for (unsigned i = 0; i < 6; ++i)
            dom.push_back(int_s);
        func_decl_ref f(m.mk_func_decl(symbol("f"), dom.size(), dom.data(), int_s), m);
        var_ref x(m.mk_var(0, int_s), m);
        expr_ref c(a.mk_int(1), m);
        expr* cs[6] = { c, c, c, c, c, c };
        expr_ref fc(m.mk_app(f.get(), 6u, cs), m);
        substitution s2(m);
        s2.reserve(1, 2);
        {
            expr* xs[6] = { x, x, x, x, x, x };
            expr_ref fx(m.mk_app(f.get(), 6u, xs), m);
            ENSURE(!unif(x.get(), fx.get(), s2, false));
        }
        s2.reset();
        // Reuse the memory of f(x, ..., x) for declarations, which are not expressions.
        ast_ref_vector fill(m);
        dom.reset();
        for (unsigned k = 0; k < 12; ++k, dom.push_back(int_s))
            for (unsigned i = 0; i < 8; ++i)
                fill.push_back(m.mk_func_decl(symbol(1000 * k + i), dom.size(), dom.data(), int_s));
        ENSURE(unif(fc.get(), fc.get(), s2, false));
        s2.apply(fc.get(), res);
        ENSURE(res == fc);
    }
}
