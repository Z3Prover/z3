/*++
Copyright (c) 2013 Microsoft Corporation

Module Name:

    theory_opt.h

Abstract:

    Interface utilities used by optimization providing 
    theory solvers.

Author:

    Nikolaj Bjorner (nbjorner) 2013-10-18

Notes:

--*/

#include "util/inf_rational.h"
#include "util/inf_eps_rational.h"
#include "ast/arith_decl_plugin.h"
#include <optional>

#pragma once

class generic_model_converter;
namespace smt {
    class theory_opt {
    public:
        typedef inf_eps_rational<inf_rational> inf_eps;
        virtual ~theory_opt() = default;
        virtual inf_eps value(theory_var) = 0;
        virtual inf_eps maximize(theory_var v, expr_ref& blocker) = 0;
        struct upper_bound {
            rational value;
            // Otherwise the certificate depends on the current Boolean branch.
            bool is_global;
        };
        virtual inf_eps maximize_with_bound(theory_var v, expr_ref& blocker, std::optional<upper_bound>& upper) {
            upper.reset();
            return maximize(v, blocker);
        }
        // Linear arithmetic with integer variables.
        virtual bool is_mixed_integer() const { return false; }
        // The optimum for the current values of the integer variables, or -oo. Other theories can rule it out.
        virtual inf_eps maximize_real_part(theory_var v) { return inf_eps(rational(-1), inf_rational()); }
        virtual theory_var add_objective(app* term) = 0;
        bool is_linear(ast_manager& m, expr* term);
        bool is_numeral(arith_util& a, expr* term);
    };
}
