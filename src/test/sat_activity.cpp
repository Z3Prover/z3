/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    sat_activity.cpp

Abstract:

    Test that rescaling VSIDS activities keeps the order of
    variables bumped at different times instead of truncating
    older activities to zero.

--*/

#include "sat/sat_solver.h"
#include "util/debug.h"
#include "util/rlimit.h"

void tst_sat_activity() {
    reslimit limit;
    params_ref params;
    sat::solver s(params, limit);
    sat::bool_var hot   = s.mk_var();
    sat::bool_var older = s.mk_var();
    sat::bool_var newer = s.mk_var();
    sat::bool_var never = s.mk_var();

    // one "conflict": bump the hot variable, then decay.
    // Returns true if the bump triggered a rescale, which is the only
    // way the activity of the hot variable can go down.
    auto conflict = [&]() {
        double before = s.get_activity(hot);
        s.inc_activity(hot);
        s.decay_activity();
        return s.get_activity(hot) < before;
    };
    // run conflicts until at least min_rescales rescales happened
    auto run = [&](unsigned min_rescales) {
        unsigned rescales = 0;
        for (unsigned i = 0; i < 100000 && rescales < min_rescales; ++i)
            rescales += conflict();
        ENSURE(rescales >= min_rescales);
    };

    run(1);
    s.inc_activity(older);
    s.decay_activity();
    run(1);
    s.inc_activity(newer);
    s.decay_activity();
    run(1);

    ENSURE(s.get_activity(never) == 0);
    ENSURE(s.get_activity(older) > 0);
    ENSURE(s.get_activity(newer) > s.get_activity(older));
    ENSURE(s.get_activity(hot) > s.get_activity(newer));
}
