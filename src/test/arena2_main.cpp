/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    arena2_main.cpp

Abstract:

    Standalone driver for the arena2 suites (test-arena2), so they build without the
    whole test-z3 executable. Arguments select suites; none runs all.

--*/
#include "util/memory_manager.h"
#include "util/util.h"
#include <chrono>
#include <cstring>
#include <exception>
#include <iostream>
#include <string>
#include <vector>

void tst_arena2_table();
void tst_rewrite_arena2();
void tst_arena2_rewriter();
void tst_elim_unconstrained_arena2();
void tst_propagate_values_arena2();
void tst_solve_context_eqs_arena2();
void tst_arena2_bv_sharing();
void tst_arena2_seq_rewriter();
void tst_arena2_fpa_rewriter();
void tst_arena2_factor_rewriter();
void tst_arena2_theory_plugins();
void tst_arena2_rewrite_records();
void tst_arena2_proofs();
void tst_arena2_certified();
void tst_arena_unit_tests(char** argv, int argc, int& i);

int main(int argc, char** argv) {
    memory::initialize(0);
    // Replay extraction (arena_unit_tests/run.py extract --test-z3 test-arena2): same command
    // line as test-z3, /seq arena_unit_tests <cases.tsv> <output-directory>.
    if (argc == 5 && std::strcmp(argv[1], "/seq") == 0 && std::strcmp(argv[2], "arena_unit_tests") == 0) {
        int i = 2;
        try { tst_arena_unit_tests(argv, argc, i); }
        catch (std::exception const& e) {
            std::cout << "FAIL arena_unit_tests: " << e.what() << std::endl;
            return 1;
        }
        memory::finalize();
        return 0;
    }
    struct suite { char const* name; void (*run)(); };
    suite suites[] = {
        {"arena2_table", tst_arena2_table},
        {"rewrite_arena2", tst_rewrite_arena2},
        {"arena2_rewriter", tst_arena2_rewriter},
        {"elim_unconstrained_arena2", tst_elim_unconstrained_arena2},
        {"propagate_values_arena2", tst_propagate_values_arena2},
        {"solve_context_eqs_arena2", tst_solve_context_eqs_arena2},
        {"arena2_bv_sharing", tst_arena2_bv_sharing},
        {"arena2_seq_rewriter", tst_arena2_seq_rewriter},
        {"arena2_fpa_rewriter", tst_arena2_fpa_rewriter},
        {"arena2_factor_rewriter", tst_arena2_factor_rewriter},
        {"arena2_theory_plugins", tst_arena2_theory_plugins},
        {"arena2_rewrite_records", tst_arena2_rewrite_records},
        {"arena2_proofs", tst_arena2_proofs},
    {"arena2_certified", tst_arena2_certified},
    };
    for (auto const& s : suites) {
        bool selected = argc == 1;
        for (int i = 1; i < argc; ++i) selected |= std::strcmp(argv[i], s.name) == 0;
        if (!selected) continue;
        auto start = std::chrono::steady_clock::now();
        try {
            s.run();
        }
        catch (std::exception const& e) {
            std::cout << "FAIL " << s.name << ": uncaught exception: " << e.what() << std::endl;
            return 1;
        }
        std::chrono::duration<double> elapsed = std::chrono::steady_clock::now() - start;
        std::cout << "PASS " << s.name << " (" << elapsed.count() << " secs)" << std::endl;
    }
    memory::finalize();
    return 0;
}
