/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    arith_axioms_rlimit.cpp

Abstract:

    The legacy arithmetic solver (smt.arith.solver=2) creates the axioms of a div or mod
    term once, when the term becomes relevant. The term stays relevant until its scope is
    popped, so these axioms must also be created when the resource limit of the check has
    run out at that point. Otherwise a later check in the same scope answers sat.

    Each script runs under every resource limit up to its resource count without a limit;
    every check after the limited one must answer unsat.

--*/
#include "api/z3.h"
#include "util/debug.h"
#include "util/gparams.h"
#include <iostream>
#include <string>
#include <utility>
#include <vector>

namespace {

    using options = std::vector<std::pair<char const*, char const*>>;

    std::string eval(options const& opts, std::string const& script) {
        for (auto const& [k, v] : opts)
            gparams::set(k, v);
        Z3_config cfg = Z3_mk_config();
        Z3_context ctx = Z3_mk_context(cfg);
        Z3_del_config(cfg);
        Z3_set_error_handler(ctx, nullptr);
        std::string response = Z3_eval_smtlib2_string(ctx, script.c_str());
        Z3_del_context(ctx);
        gparams::reset();
        return response;
    }

    // prefix: declarations and assertions; first: the check under the limit; rest: the checks
    // that follow without a limit. Every check of the script is unsat.
    void check(options const& opts, std::string const& prefix, std::string const& first, std::string const& rest) {
        std::string stats = eval(opts, prefix + first + rest + "(get-info :all-statistics)");
        auto pos = stats.find(":rlimit-count");
        ENSURE(pos != std::string::npos);
        unsigned count = std::stoul(stats.substr(pos + 13));
        for (unsigned rlimit = 1; rlimit <= count; ++rlimit) {
            std::string script = prefix + "(set-option :rlimit " + std::to_string(rlimit) + ")" + first +
                "(set-option :rlimit 0)" + rest;
            std::string response = eval(opts, script);
            // the first answer can be unknown or unsat; the others must be unsat
            auto nl = response.find('\n');
            ENSURE(nl != std::string::npos);
            bool ok = nl + 1 < response.size();
            for (size_t b = nl + 1, e; ok && b < response.size(); b = e + 1) {
                e = response.find('\n', b);
                if (e == std::string::npos)
                    e = response.size();
                ok = response.compare(b, e - b, "unsat") == 0;
            }
            if (!ok)
                std::cerr << script << "\nproduced:\n" << response;
            ENSURE(ok);
        }
    }
}

void tst_arith_axioms_rlimit() {
    std::string fml = "(distinct 0 (div (mod x 2) 2))";
    // the limit runs out while the assertion is internalized; the first check answers unknown
    options legacy = { { "smt.arith.solver", "2" } };
    check(legacy, "(declare-const x Int)(push)(assert " + fml + ")", "(check-sat)", "(check-sat)");
    // the first check derives unsat after the limit has run out; then it retracts the
    // assumptions and asserts the unit that it learned again at the base level
    options delayed = { { "auto_config", "false" }, { "smt.arith.solver", "2" }, { "smt.delay_units", "true" },
                        { "smt.case_split", "3" } };
    std::string decls = "(declare-const i Int)(declare-const v Bool)(assert (= v (= i 1)))(push)(declare-const x Int)";
    check(delayed, "(set-option :produce-unsat-cores true)" + decls + "(assert (! " + fml + " :named n))",
          "(check-sat)", "(check-sat)");
    check(delayed, decls + "(declare-const a Bool)(assert (=> a " + fml + "))",
          "(check-sat-assuming (a))", "(check-sat-assuming (a))(assert a)(check-sat)");
}
