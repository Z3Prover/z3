/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    arena2_rewriter_diff.cpp

Abstract:

    In-process output comparison of arena::arena_rewriter and its arena2 port
    (ARENA2_PLAN.md 7.5). Each SMT-LIB file is parsed once; every assertion is
    rewritten by both engines in the same manager, so equal outputs are the same
    expression. Both engines use default parameters (no certified plugins).

    test-arena2 arena2_rewriter_diff [-proofs] [-v] [-check] [-explain:N] [-p:NAME=true|false] [-timeout:MS] [-report:FILE] <file-or-directory | @list-file>...

--*/
#include "ast/arena/arena_rewriter.h"
#include "ast/arena2/arena2_rewriter.h"
#include "ast/ast_ll_pp.h"
#include "ast/reg_decl_plugins.h"
#include "cmd_context/cmd_context.h"
#include "parsers/smt2/smt2parser.h"
#include "params/smt_params.h"
#include "smt/smt_kernel.h"
#include "util/cancel_eh.h"
#include "util/scoped_timer.h"
#include <algorithm>
#include <chrono>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>

namespace {

struct totals {
    unsigned files = 0, parse_failures = 0, assertions = 0, equal = 0, different = 0;
    unsigned failures1 = 0, failures2 = 0, both_failed = 0;
    double seconds1 = 0, seconds2 = 0;
};

enum class outcome { ok, timeout, error };

template<typename Rewriter>
outcome run(ast_manager& m, Rewriter& r, expr* e, bool proofs, unsigned timeout_ms, expr_ref& out, double& seconds) {
    cancel_eh<reslimit> eh(m.limit());
    auto start = std::chrono::steady_clock::now();
    outcome result = outcome::ok;
    {
        scoped_timer timer(timeout_ms, &eh);
        try {
            if (proofs) {
                proof_ref pr(m);
                r(e, out, pr);
            }
            else
                r(e, out);
        }
        catch (z3_exception&) {
            result = eh.canceled() ? outcome::timeout : outcome::error;
        }
        catch (std::exception&) {
            result = outcome::error;
        }
    }
    m.limit().reset_cancel();
    seconds += std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count();
    return result;
}

// Descends while both terms have the same declaration and arity, into the first
// differing argument; stops where the shapes differ.
std::pair<expr*, expr*> smallest_difference(expr* x, expr* y, expr*& px, expr*& py) {
    px = py = nullptr;
    while (x != y && is_app(x) && is_app(y) && to_app(x)->get_decl() == to_app(y)->get_decl() &&
           to_app(x)->get_num_args() == to_app(y)->get_num_args()) {
        unsigned i = 0;
        while (to_app(x)->get_arg(i) == to_app(y)->get_arg(i)) ++i;
        px = x;
        py = y;
        x = to_app(x)->get_arg(i);
        y = to_app(y)->get_arg(i);
    }
    return {x, y};
}

// l_false: o1 and o2 are equivalent; l_true: they differ in some model; l_undef: unknown.
lbool equivalent(ast_manager& m, expr* o1, expr* o2, unsigned timeout_ms) {
    smt_params fp;
    smt::kernel k(m, fp);
    k.assert_expr(m.mk_not(m.mk_eq(o1, o2)));
    cancel_eh<reslimit> eh(m.limit());
    lbool r = l_undef;
    {
        scoped_timer timer(timeout_ms, &eh);
        try { r = k.check(); } catch (z3_exception&) {}
    }
    m.limit().reset_cancel();
    return r;
}

void collect(std::filesystem::path const& p, std::vector<std::filesystem::path>& files) {
    if (std::filesystem::is_directory(p)) {
        for (auto const& entry : std::filesystem::recursive_directory_iterator(p))
            if (entry.is_regular_file() && entry.path().extension() == ".smt2") files.push_back(entry.path());
    }
    else
        files.push_back(p);
}

}

void tst_arena2_rewriter_diff(std::vector<std::string> const& args) {
    bool proofs = false, verbose = false;
    unsigned explain = 0;
    bool check = false;
    unsigned equivalent_count = 0, inequivalent_count = 0, unknown_count = 0;
    params_ref params;
    unsigned timeout_ms = 5000;
    std::string report;
    std::vector<std::filesystem::path> files;
    for (auto const& a : args) {
        if (a == "-proofs") proofs = true;
        else if (a == "-v") verbose = true;
        else if (a == "-check") check = true;
        else if (a.rfind("-explain:", 0) == 0) explain = std::stoul(a.substr(9));
        else if (a.rfind("-p:", 0) == 0 && a.find('=') != std::string::npos) {
            // Boolean rewriter parameters for both engines, e.g. -p:arena_dag_aware=false.
            auto eq = a.find('=');
            params.set_bool(a.substr(3, eq - 3).c_str(), a.substr(eq + 1) == "true");
        }
        else if (a.rfind("-timeout:", 0) == 0) timeout_ms = std::stoul(a.substr(9));
        else if (a.rfind("-report:", 0) == 0) report = a.substr(8);
        else if (a.rfind("@", 0) == 0) {
            std::ifstream list(a.substr(1));
            for (std::string line; std::getline(list, line);)
                if (!line.empty()) collect(line, files);
        }
        else collect(a, files);
    }
    std::sort(files.begin(), files.end());
    std::ofstream tsv;
    if (!report.empty()) {
        tsv.open(report);
        tsv << "file\tassertions\tequal\tdifferent\tfailures1\tfailures2\tseconds1\tseconds2\n";
    }
    totals t;
    for (auto const& file : files) {
        ++t.files;
        if (verbose) std::cerr << file.string() << std::endl;
        ast_manager m(ast_config{proofs ? PGM_ENABLED : PGM_DISABLED});
        reg_decl_plugins(m);
        cmd_context ctx(false, &m);
        ctx.set_ignore_check(true);
        std::ifstream in(file);
        bool parsed = false;
        try {
            parsed = parse_smt2_commands(ctx, in);
        }
        catch (z3_exception&) {}
        if (!parsed) {
            ++t.parse_failures;
            if (tsv) tsv << file.string() << "\tparse-failure\n";
            continue;
        }
        totals f;
        if (verbose) std::cerr << "  parsed " << ctx.assertions().size() << " assertions" << std::endl;
        arena::arena_rewriter r1(m, params);
        arena2::arena_rewriter r2(m, params);
        for (expr* e : ctx.assertions()) {
            expr_ref o1(m), o2(m);
            if (verbose) std::cerr << "  assertion " << f.assertions << " arena1" << std::endl;
            auto k1 = run(m, r1, e, proofs, timeout_ms, o1, f.seconds1);
            if (verbose) std::cerr << "  assertion " << f.assertions << " arena2" << std::endl;
            auto k2 = run(m, r2, e, proofs, timeout_ms, o2, f.seconds2);
            ++f.assertions;
            if (k1 != outcome::ok && k2 != outcome::ok) ++f.both_failed;
            else if (k1 != outcome::ok) ++f.failures1;
            else if (k2 != outcome::ok) ++f.failures2;
            else if (o1 == o2) ++f.equal;
            else {
                if (t.different + f.different < std::max(explain, 1u)) {
                    expr* p1, * p2;
                    auto [d1, d2] = smallest_difference(o1, o2, p1, p2);
                    std::cout << "difference " << t.different + f.different + 1 << " in " << file.string()
                              << " assertion " << f.assertions - 1 << "\narena1: " << mk_bounded_pp(d1, m, 4)
                              << "\narena2: " << mk_bounded_pp(d2, m, 4) << "\ninput:  " << mk_bounded_pp(e, m, 6) << "\n";
                    if (p1)
                        std::cout << "parent1: " << mk_bounded_pp(p1, m, 2) << "\nparent2: " << mk_bounded_pp(p2, m, 2) << "\n";
                }
                ++f.different;
                if (check) {
                    lbool r = equivalent(m, o1, o2, 5000);
                    (r == l_false ? equivalent_count : r == l_true ? inequivalent_count : unknown_count)++;
                    if (r == l_true)
                        std::cout << "NOT EQUIVALENT: " << file.string() << " assertion " << f.assertions - 1 << "\n";
                }
            }
        }
        if (tsv)
            tsv << file.string() << '\t' << f.assertions << '\t' << f.equal << '\t' << f.different << '\t'
                << f.failures1 << '\t' << f.failures2 << '\t' << f.seconds1 << '\t' << f.seconds2 << std::endl;
        t.assertions += f.assertions;
        t.equal += f.equal;
        t.different += f.different;
        t.failures1 += f.failures1;
        t.failures2 += f.failures2;
        t.both_failed += f.both_failed;
        t.seconds1 += f.seconds1;
        t.seconds2 += f.seconds2;
    }
    std::cout << "arena2_rewriter_diff: " << t.files << " files (" << t.parse_failures << " not parsed), "
              << t.assertions << " assertions: " << t.equal << " equal, " << t.different << " different, "
              << t.failures1 << " arena1-only failures, " << t.failures2 << " arena2-only failures, "
              << t.both_failed << " both failed; rewrite time arena1 " << t.seconds1 << " s, arena2 "
              << t.seconds2 << " s" << std::endl;
    if (check)
        std::cout << "arena2_rewriter_diff: differences equivalent " << equivalent_count << ", not equivalent "
                  << inequivalent_count << ", unknown " << unknown_count << std::endl;
}
