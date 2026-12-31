#include "sat/sat_ddfw_wrapper.h"
#include "sat/sat_solver.h"
#include "util/debug.h"

void tst_sat_ddfw() {
    reslimit limit;
    params_ref params;
    sat::solver original(params, limit), replacement(params, limit);
    sat::literal a(original.mk_var(true), false);
    sat::literal b(original.mk_var(true), false);
    sat::literal c(original.mk_var(true), false);
    for (unsigned i = replacement.num_vars(); i < original.num_vars(); ++i)
        replacement.mk_var(true);
    original.mk_clause(a, b);
    original.mk_clause(b, c);
    replacement.mk_clause(a, c);
    replacement.mk_clause(b, c);

    sat::ddfw_wrapper search;
    bool_vector phase(original.num_vars(), false);
    search.reinit(original, phase);
    search.reinit(replacement, phase);
    search.flip(b.var());
    ENSURE(search.unsat_set().size() == 1);
    search.flip(c.var());
    ENSURE(search.unsat_set().empty());

    sat::solver sparse(params, limit);
    sat::bool_var unused = sparse.mk_var(true);
    sat::ddfw_wrapper sparse_search;
    sparse_search.add(sparse);
    ENSURE(sparse_search.check(0, nullptr, nullptr) == l_true);
    ENSURE(sparse_search.get_model().size() == sparse.num_vars());

    bool_vector sparse_phase(sparse.num_vars(), true);
    sparse_search.reinit(sparse, sparse_phase);
    ENSURE(sparse_search.get_value(unused));
}
