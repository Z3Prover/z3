/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    arena2_unit_tests.cpp

Abstract:

    The arena_unit_tests replay harness built against arena2 (ARENA2_PLAN.md 19.4 3b, N6):
    test-arena2 /seq arena_unit_tests <cases.tsv> <output-directory>.

--*/
#define Z3_ARENA_UNIT_ARENA2
#include "../../arena_unit_tests/native.cpp"
