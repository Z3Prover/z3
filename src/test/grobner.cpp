#include "math/grobner/grobner.h"
#include "ast/arith_decl_plugin.h"
#include "ast/reg_decl_plugins.h"
#include "util/debug.h"

void tst_grobner() {
    ast_manager m;
    reg_decl_plugins(m);
    v_dependency_manager dm;
    arith_util a(m);
    expr_ref x(m.mk_const("x", a.mk_int()), m);
    expr_ref y(m.mk_const("y", a.mk_int()), m);
    expr_ref z(m.mk_const("z", a.mk_int()), m);
    expr_ref one(a.mk_int(1), m);

    auto reduction_cost = [&](rational const& coeff) {
        grobner g(m, dm);
        g.set_weight(x, 1);
        rational source_coeffs[] = { rational(1), coeff };
        expr* source_monomials[] = { x, y };
        rational target_coeffs[] = { rational(1), rational(1), rational(1) };
        expr* target_monomials[] = { x, one, z };
        g.assert_eq_0(2, source_coeffs, source_monomials);
        g.assert_eq_0(3, target_coeffs, target_monomials);
        m.limit().reset_count();
        g.compute_basis(1);
        return m.limit().count();
    };

    rational large(1);
    for (unsigned i = 0; i < 1024; ++i)
        large *= rational(2);
    ENSURE(reduction_cost(large) > reduction_cost(rational(1)));

    auto check_normalization = [&](rational const& leading, rational const& middle,
                                   rational const& trailing, bool limited,
                                   rational const& expected_leading, rational const& expected_middle,
                                   rational const& expected_trailing) {
        grobner g(m, dm);
        g.set_weight(x, 3);
        g.set_weight(y, 2);
        g.set_weight(z, 1);
        rational coeffs[] = { leading, middle, trailing };
        expr* vars[] = { x, y, z };
        if (limited) {
            scoped_rlimit limit(m.limit(), 4);
            g.assert_eq_0(3, coeffs, vars);
        }
        else {
            g.assert_eq_0(3, coeffs, vars);
        }
        ptr_vector<grobner::equation> eqs;
        g.get_equations(eqs);
        ENSURE(eqs.size() == 1);
        ENSURE(eqs[0]->get_num_monomials() == 3);
        ENSURE(eqs[0]->get_monomial(0)->get_coeff() == expected_leading);
        ENSURE(eqs[0]->get_monomial(1)->get_coeff() == expected_middle);
        ENSURE(eqs[0]->get_monomial(2)->get_coeff() == expected_trailing);
    };

    check_normalization(rational(2), large, rational(4), false, rational(2), large, rational(4));
    check_normalization(rational(2), rational(4), large, false, rational(2), rational(4), large);
    check_normalization(large, rational(2), rational(4), false, large, rational(2), rational(4));
    check_normalization(rational(2), rational(4), rational(6), false, rational(1), rational(2), rational(3));
    check_normalization(rational(-1), large, rational(2), false, rational(1), -large, rational(-2));
    check_normalization(rational(2), rational(4), rational(6), true, rational(2), rational(4), rational(6));
    check_normalization(rational(-1), rational(4), rational(6), true, rational(-1), rational(4), rational(6));
}
