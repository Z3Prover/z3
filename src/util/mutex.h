/*++
Copyright (c) 2019 Microsoft Corporation

Module Name:

    mutex.h

Abstract:

    Auxiliary macros for mutual exclusion

--*/
#pragma once

#ifdef SINGLE_THREAD

template<typename T> using atomic = T;

#define ATOMIC_EXCHANGE(ret, var, val) ret = var; var = val

struct mutex {
  void lock() {}
  void unlock() {}
};

struct lock_guard {
  lock_guard(mutex &) {}
};

#define DECLARE_MUTEX(name) mutex *name = nullptr
#define DECLARE_INIT_MUTEX(name) mutex *name = nullptr
#define ALLOC_MUTEX(name) (void)0
#define DEALLOC_MUTEX(name) (void)0

#else
#include <atomic>
#include <mutex>
#include <new>

template<typename T> using atomic = std::atomic<T>;
typedef std::mutex mutex;
typedef std::lock_guard<std::mutex> lock_guard;

#define ATOMIC_EXCHANGE(ret, var, val) ret = var.exchange(val)
#define DECLARE_MUTEX(name) mutex *name = nullptr
// The mutex lives in static storage and is never destroyed, so it stays usable
// during shutdown without showing up as a heap leak.
#define DECLARE_INIT_MUTEX(name) mutex *name = [] { \
        alignas(mutex) static unsigned char storage[sizeof(mutex)]; \
        return new (storage) mutex; \
    }()
#define ALLOC_MUTEX(name) name = alloc(mutex)
#define DEALLOC_MUTEX(name) dealloc(name)

#endif
