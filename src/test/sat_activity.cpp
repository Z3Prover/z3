/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    sat_activity.cpp

Abstract:

    Test VSIDS activity rescaling in both modes of sat.activity.truncate:
    double activities (the default) keep the order of variables bumped at
    different times, while truncation (the earlier unsigned arithmetic)
    zeroes the activity of a variable bumped a few rescales ago.
    The parameter is set through params_ref, both at construction and
    through updt_params, and is switched on a running solver and between
    a solver and its copy.

--*/

#include "sat/sat_solver.h"
#include "util/debug.h"
#include "util/rlimit.h"
#include <cmath>

namespace {

    enum class mode { default_params, truncate, no_truncate };

    struct activity_scenario {
        sat::solver& s;
        sat::bool_var hot, older, newer, never;

        activity_scenario(sat::solver& s):
            s(s), hot(s.mk_var()), older(s.mk_var()), newer(s.mk_var()), never(s.mk_var()) {}

        // the same variables in a copy of the solver of other
        activity_scenario(sat::solver& s, activity_scenario const& other):
            s(s), hot(other.hot), older(other.older), newer(other.newer), never(other.never) {}

        // one "conflict": bump the hot variable, then decay. Returns true
        // if the bump triggered a rescale, the only way the activity of
        // the hot variable goes down.
        bool conflict() {
            double before = s.get_activity(hot);
            s.inc_activity(hot);
            s.decay_activity();
            return s.get_activity(hot) < before;
        }

        // run conflicts until at least min_rescales rescales happened
        void run(unsigned min_rescales) {
            unsigned rescales = 0;
            for (unsigned i = 0; i < 100000 && rescales < min_rescales; ++i)
                rescales += conflict();
            ENSURE(rescales >= min_rescales);
        }

        void bump(sat::bool_var v) {
            s.inc_activity(v);
            s.decay_activity();
        }

        void play() {
            run(1);
            bump(older);
            run(1);
            bump(newer);
            run(1);
        }

        bool is_integer(sat::bool_var v) const {
            double a = s.get_activity(v);
            return a == std::floor(a) && a < 4294967296.0;
        }
    };

    void check_mode(mode m, bool through_updt_params) {
        reslimit limit;
        params_ref p;
        if (m != mode::default_params)
            p.set_bool("activity.truncate", m == mode::truncate);
        params_ref empty;
        sat::solver s(through_updt_params ? empty : p, limit);
        if (through_updt_params)
            s.updt_params(p);
        activity_scenario sc(s);
        sc.play();
        ENSURE(s.get_activity(sc.never) == 0);
        ENSURE(s.get_activity(sc.hot) > s.get_activity(sc.newer));
        if (m != mode::truncate) {
            ENSURE(s.get_activity(sc.older) > 0);
            ENSURE(s.get_activity(sc.newer) > s.get_activity(sc.older));
        }
        else {
            // the earlier unsigned arithmetic: shifting by 14 bits at
            // every rescale zeroes the variable bumped two rescales ago
            ENSURE(s.get_activity(sc.older) == 0);
            ENSURE(sc.is_integer(sc.hot) && sc.is_integer(sc.newer));
        }
    }

    // pins the exact unsigned arithmetic: the increment starts at 128 and
    // is multiplied by 110/100 with flooring after each conflict; when an
    // activity exceeds 2^24, all activities and the increment are shifted
    // right by 14 bits
    void check_truncate_arithmetic() {
        reslimit limit;
        params_ref p;
        p.set_bool("activity.truncate", true);
        sat::solver s(p, limit);
        sat::bool_var a = s.mk_var(), b = s.mk_var();
        unsigned act_a = 0, act_b = 0, inc = 128, rescales = 0;
        auto bump = [&](unsigned& act) {
            act += inc;
            if (act > (1u << 24)) {
                act_a >>= 14;
                act_b >>= 14;
                inc >>= 14;
                ++rescales;
            }
        };
        for (unsigned k = 0; k < 1500; ++k) {
            s.inc_activity(a);
            bump(act_a);
            if (k % 7 == 0) {
                s.inc_activity(b);
                bump(act_b);
            }
            s.decay_activity();
            inc = inc * 110 / 100;
            ENSURE(s.get_activity(a) == act_a);
            ENSURE(s.get_activity(b) == act_b);
        }
        ENSURE(rescales >= 2);
    }

    // switching truncation on after a run with doubles brings the
    // activities back into the unsigned range without reordering them
    void check_switch_to_truncate() {
        reslimit limit;
        params_ref p;
        p.set_bool("activity.truncate", false);
        sat::solver s(p, limit);
        activity_scenario sc(s);
        sc.play();
        // grow the activities past the unsigned range (no rescale yet)
        for (unsigned i = 0; i < 500; ++i)
            sc.conflict();
        ENSURE(s.get_activity(sc.hot) > 4294967296.0);
        params_ref q;
        q.set_bool("activity.truncate", true);
        s.updt_params(q);
        ENSURE(sc.is_integer(sc.hot) && sc.is_integer(sc.newer) && sc.is_integer(sc.older));
        ENSURE(s.get_activity(sc.hot) <= (1 << 24));
        ENSURE(s.get_activity(sc.hot) >= s.get_activity(sc.newer));
        ENSURE(s.get_activity(sc.newer) >= s.get_activity(sc.older));
        sc.run(1);
        ENSURE(sc.is_integer(sc.hot));
        // and switching back keeps the activities
        double hot = s.get_activity(sc.hot);
        params_ref r;
        r.set_bool("activity.truncate", false);
        s.updt_params(r);
        ENSURE(s.get_activity(sc.hot) == hot);
    }

    // a copy takes the activities of the source; a copy that truncates
    // brings the activities of a source with doubles into the unsigned
    // range, and a copy with doubles takes integer activities unchanged
    void check_copy(bool src_truncate, bool dst_truncate) {
        reslimit limit;
        params_ref p;
        p.set_bool("activity.truncate", src_truncate);
        sat::solver src(p, limit);
        activity_scenario sc(src);
        sc.play();
        for (unsigned i = 0; i < 500; ++i)
            sc.conflict();
        params_ref q;
        q.set_bool("activity.truncate", dst_truncate);
        sat::solver dst(q, limit);
        dst.copy(src);
        if (src_truncate == dst_truncate || !dst_truncate) {
            for (sat::bool_var v : { sc.hot, sc.older, sc.newer, sc.never })
                ENSURE(dst.get_activity(v) == src.get_activity(v));
        }
        else {
            ENSURE(src.get_activity(sc.hot) > 4294967296.0);
            ENSURE(dst.get_activity(sc.hot) <= (1 << 24));
            ENSURE(dst.get_activity(sc.hot) >= dst.get_activity(sc.newer));
            ENSURE(dst.get_activity(sc.newer) >= dst.get_activity(sc.older));
        }
        activity_scenario dc(dst, sc);
        if (dst_truncate)
            for (sat::bool_var v : { sc.hot, sc.older, sc.newer, sc.never })
                ENSURE(dc.is_integer(v));
        dc.run(1);
        if (dst_truncate)
            ENSURE(dc.is_integer(dc.hot));
    }
}

void tst_sat_activity() {
    for (bool through_updt_params : { false, true }) {
        check_mode(mode::default_params, through_updt_params);
        check_mode(mode::truncate, through_updt_params);
        check_mode(mode::no_truncate, through_updt_params);
    }
    check_truncate_arithmetic();
    check_switch_to_truncate();
    for (bool src_truncate : { false, true })
        for (bool dst_truncate : { false, true })
            check_copy(src_truncate, dst_truncate);
}
