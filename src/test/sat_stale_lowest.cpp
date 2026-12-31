/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    sat_stale_lowest.cpp

Abstract:

    Test sat.branching.stale_lowest: on random 3-SAT, with and without
    user scopes, the default solver gives the same answers as the solver
    with the option disabled, its models satisfy every clause, and the rule fires.

--*/

#include "sat/sat_solver.h"
#include "util/statistics.h"
#include "util/util.h"
#include <cstring>
#include <iostream>

namespace {

    typedef vector<sat::literal_vector> clauses_t;

    void add_random_clauses(random_gen& r, unsigned num_vars, unsigned num_clauses, clauses_t& out) {
        for (unsigned i = 0; i < num_clauses; ++i) {
            sat::literal_vector c;
            for (unsigned j = 0; j < 3; ++j) {
                unsigned v = r(num_vars);
                bool sign = r(2) == 0;
                c.push_back(sat::literal(v, sign));
            }
            out.push_back(c);
        }
    }

    void add_to(sat::solver& s, clauses_t const& cls, unsigned from) {
        for (unsigned i = from; i < cls.size(); ++i)
            s.mk_clause(cls[i].size(), cls[i].data());
    }

    bool model_satisfies(sat::solver& s, clauses_t const& cls) {
        sat::model const& m = s.get_model();
        for (auto const& c : cls) {
            bool sat = false;
            for (sat::literal l : c)
                sat |= m[l.var()] == (l.sign() ? l_false : l_true);
            if (!sat)
                return false;
        }
        return true;
    }

    unsigned stale_decisions(sat::solver& s) {
        statistics st;
        s.collect_statistics(st);
        for (unsigned i = 0; i < st.size(); ++i)
            if (strcmp(st.get_key(i), "sat stale lowest decisions") == 0)
                return st.get_uint_value(i);
        return 0;
    }
}

void tst_sat_stale_lowest() {
    unsigned const num_vars = 120;
    unsigned fired = 0;
    for (unsigned seed = 0; seed < 20; ++seed) {
        random_gen r(seed);
        params_ref p_on, p_off;
        p_off.set_bool("branching.stale_lowest", false);
        reslimit rlim_on, rlim_off;
        sat::solver on(p_on, rlim_on), off(p_off, rlim_off);
        // The test adds clauses after a check: use the solvers incrementally,
        // over external variables, so that no variable is eliminated.
        on.set_incremental(true);
        off.set_incremental(true);
        for (unsigned v = 0; v < num_vars; ++v) {
            on.mk_var(true);
            off.mk_var(true);
        }
        clauses_t cls;
        // Near the 3-SAT threshold (ratio ~4.26), then two more scopes that
        // push it further into unsat and back out again.
        add_random_clauses(r, num_vars, 500, cls);
        add_to(on, cls, 0);
        add_to(off, cls, 0);
        for (unsigned round = 0; round < 3; ++round) {
            unsigned base = cls.size();
            if (round > 0) {
                on.user_push();
                off.user_push();
                add_random_clauses(r, num_vars, 20, cls);
                add_to(on, cls, base);
                add_to(off, cls, base);
            }
            lbool a = on.check();
            lbool b = off.check();
            ENSURE(a == b);
            if (a == l_true)
                ENSURE(model_satisfies(on, cls));
            if (round > 0 && round % 2 == 0) {
                on.user_pop(1);
                off.user_pop(1);
                cls.shrink(base);
                ENSURE(on.check() == off.check());
            }
        }
        fired += stale_decisions(on);
        ENSURE(stale_decisions(off) == 0);
    }
    std::cout << "stale lowest decisions: " << fired << "\n";
    ENSURE(fired > 0);
}
