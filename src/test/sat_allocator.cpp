/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    sat_allocator.cpp

Abstract:

    sat_allocator::deallocate must not allocate. It runs in destructors
    (sat::solver frees its clauses there), and when the memory limit has
    been exceeded any allocation throws out_of_memory_error, which in a
    noexcept destructor ends the process in std::terminate.

--*/

#include "util/util.h"
#include "util/memory_manager.h"
#include "util/vector.h"
#include "sat/sat_allocator.h"

void tst_sat_allocator() {
    unsigned const n = 100000;
    sat_allocator a("test");
    ptr_vector<void> blocks;
    for (unsigned i = 0; i < n; ++i)
        blocks.push_back(a.allocate(8 + 8 * (i % 8)));

    // Exceed the memory limit, as when the SAT tactic runs out of memory,
    // then free every block, as ~solver does while the exception unwinds.
    size_t old_max = memory::get_max_size();
    memory::set_max_size(1);
    bool threw = false;
    try {
        for (unsigned i = 0; i < n; ++i)
            a.deallocate(8 + 8 * (i % 8), blocks[i]);
    }
    catch (out_of_memory_error const&) {
        threw = true;
    }
    memory::set_max_size(old_max);
    ENSURE(!threw);

    // freed blocks are reused, and the sizes below sizeof(void*) work
    void* p = a.allocate(16);
    a.deallocate(16, p);
    ENSURE(a.allocate(16) == p);
    void* q = a.allocate(1);
    void* r = a.allocate(1);
    ENSURE(q != r);
    a.deallocate(1, q);
    a.deallocate(1, r);
    ENSURE(a.allocate(1) == r);
    ENSURE(a.allocate(1) == q);
}
