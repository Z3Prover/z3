/*++
Copyright (c) 2020 Microsoft Corporation

Module Name:

    smt_tactic.cpp

Abstract:

    Tactic that selects SMT backend.

Author:

    Nikolaj Bjorner (nbjorner) 2020-09-14


--*/
#include "params/sat_params.hpp"
#include "params/theory_bv_params.h"
#include "solver/solver2tactic.h"
#include "solver/solver.h"
#include "smt/tactic/smt_tactic_core.h"
#include "sat/tactic/sat_tactic.h"
#include "tactic/tactical.h"
#include "tactic/smtlogics/qflia_tactic.h"
#include "tactic/smtlogics/smt_tactic.h"

tactic * mk_smt_tactic(ast_manager & m, params_ref const & p) {
    sat_params sp(p);
    if (sp.smt()) {
        tactic * t = mk_solver2tactic(mk_smt2_solver(m, p));
        t->set_display_name("smt");
        return t;
    }
    if (sp.euf())
        return mk_sat_tactic(m, p);
    return mk_smt_tactic_core(m, p);
}

tactic * mk_smt_tactic_using(ast_manager& m, bool auto_config, params_ref const& p) {
    sat_params sp(p);
    return sp.euf() ? mk_sat_tactic(m, p) : mk_smt_tactic_core_using(m, auto_config, p);
}

tactic * mk_intblast_tactic(ast_manager & m, params_ref const & p) {
    params_ref intblast_p;
    theory_bv_params::set_intblast_defaults(intblast_p);
    tactic * smt = mk_lazy_tactic(m, p, [](ast_manager & m, params_ref const & p) { return mk_smt_tactic(m, p); });
    tactic * st = using_params(and_then(mk_preamble_tactic(m), smt), intblast_p);
    st->updt_params(p);
    return st;
}
