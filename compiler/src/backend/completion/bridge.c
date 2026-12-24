#if !defined(_POSIX_C_SOURCE)
#define _POSIX_C_SOURCE 200809L
#endif
/* F_NOCACHE, the Darwin half of the WF_IO_NOCACHE target policy applied by the
 * inline helper in file_adapter.h, is a BSD extension the POSIX macro above
 * hides, so the Darwin namespace is asked for as well. */
#if defined(__APPLE__) && !defined(_DARWIN_C_SOURCE)
#define _DARWIN_C_SOURCE 1
#endif

/*
 * Compiler-owned finite file-completion bridge.
 *
 * The emitted module can submit only the typed open/read/write/status/close
 * and directory descriptors below. There is deliberately no callback,
 * function pointer, or generic thunk in this ABI: a file helper can execute
 * only file_adapter.c's closed switch.
 *
 * Every submit ends in a published record.  The record is a block of the
 * submitting frame, so there is nothing to claim and nothing to refuse: the
 * bridge either hands the record to the ring, or queues it on the bounded
 * POSIX adapter, or executes the operation here and completes the record
 * itself.  All three return 1 and the join reads the record
 * (`research/investigations/io-model/PARK-ON-MISS.md` §7).
 *
 * A weak LLVM fallback makes an emitted module independently linkable.
 *
 * One implementation for every platform.  The routing, the in-place wait, the
 * own-record run, the joins, the statistics and process configuration helpers
 * are written once; the only thing that differs is the platform's kernel
 * completion ring, which is behind the eight names of "the ring" below --
 * io_uring on Linux, the completion port on Windows, and none elsewhere.  The
 * one `#if` outside that section is the extra `descriptor_class` argument the
 * emitter emits per target on `wf__completion_file_open_at_submit`.
 */

#include "contract.h"
#include "bridge.h"
#include "file_adapter.h"

#include "../sched/entry.h"
#include "../sched/prim.h"
#include "../concurrent_map.h"
#if defined(__linux__)
#include "linux_io_uring.h"
#elif defined(_WIN32)
#include "windows_iocp.h"
#include "../windows_runtime.h"
#define PSAPI_VERSION 2
#include <psapi.h>
#endif

#if !defined(_WIN32)
#include <fcntl.h>
#include <sys/mman.h>
#include <unistd.h>
#if defined(__APPLE__)
#include <mach/mach.h>
#endif
#endif

#include <errno.h>
#include <limits.h>
#include <stdatomic.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define WF_BRIDGE_MAX_HELPERS 8u
/* The policy's ceiling and the adapter's storage are two names for one number,
 * and the adapter's is the one that decides: it carries an entry record per
 * helper (`file_adapter.h`), and a policy asking for more than it can hold
 * would be refused at init rather than granted. */
_Static_assert(
    WF_BRIDGE_MAX_HELPERS <= WF_FILE_MAX_HELPERS,
    "the helper policy may not ask for more helpers than the adapter holds"
);
/* How many completions one progress pass reaps before it returns to the
 * scheduler loop.  It was one, and one is what made the reap the serial
 * resource of the TCP echo control test: every idle thread took the
 * submission lock to kick and the completion lock to read a single entry,
 * and 64 connections ping-ponging through one ring made 720 thousand futex
 * calls a run.  At 64 the same run makes 19 thousand and the round-trip rate
 * doubles, 35 to 69 thousand a second on the development host; 1024 measures
 * the same as 64 (`research/investigations/io-model/RESULTS.md` section 6). */
#define WF_BRIDGE_REAP_BUDGET 64u
static wf_completion_runtime wf_bridge_runtime;
static wf_file_adapter wf_bridge_adapter;
static unsigned wf_bridge_once;
static unsigned wf_bridge_file_once;
static int wf_bridge_error;
static int wf_bridge_file_error;
/* The readiness flags below are atomic, and that is not decoration.
 *
 * Each is written by one of the once-initializers and read by entry points
 * that run no once at all: `wf__completion_file_pread_submit` asks whether the
 * pool is pinned and whether the adapter exists *before* it reaches the
 * routing decision, and the statistics entries read them from wherever a
 * program calls them.  A program with two threads therefore has an ordinary
 * unsynchronized read of a flag another thread is writing, which is a data
 * race whatever the values happen to be.  Declaring them `_Atomic` makes the
 * plain reads and writes below sequentially consistent accesses, which on the
 * hosts this runs on is at worst a load-acquire instruction and on x86-64 an
 * ordinary load.
 *
 * Whether WF_IO_HELPERS named the pool, which pins the route as well as the
 * count: see wf_bridge_helper_policy. */
static _Atomic int wf_bridge_helpers_pinned;
static _Atomic unsigned wf_bridge_ready;
static _Atomic unsigned wf_bridge_file_ready;
static _Atomic unsigned wf_bridge_wake_ready;
/* Records completed, and of those the ones the engine executed inside the
 * submitting call itself. */
static _Atomic uint64_t wf_bridge_publications;
static _Atomic uint64_t wf_bridge_inline_executions;
static int wf_bridge_progress(void);
static void wf_bridge_park(uint64_t observed_epoch, uint32_t timeout_ms);
static int wf_bridge_cancel(wf_completion_record *record);
static void wf_bridge_hold_for_contexts(void);
/* The deadline the next submit on this thread takes into its record. */
static _Thread_local uint64_t wf_bridge_next_deadline;

/* The bridge's ordinary fail-stop. The stuck-context report also lists
 * each wait before ending the process.
 *
 * An `abort` reports an internal defect, exhausted runtime resources or a
 * stuck execution permitted by [WAIT-2], never an operation outcome. Each
 * report is reached from a different place, so the
 * only thing that tells a reader of a crash log which one fired is the line it
 * wrote on the way out.  A bare `abort` writes nothing, and on Windows the
 * release UCRT ends such a process through the fast-fail path, which a shell
 * reports as a bare status with no message at all -- a fail-stop nobody can
 * diagnose.  This changes no control flow: it writes one line and then aborts
 * exactly where the bare call did.
 *
 * The channel is `stderr` and the write is unbuffered, because the next thing
 * this process does is die. */
static _Noreturn void wf_bridge_fail(const char *reason) {
    (void)fprintf(stderr, "whitefoot completion: %s\n", reason);
    (void)fflush(stderr);
    abort();
}

/* The platform's kernel completion ring, behind eight names; see "the ring"
 * below for what each one owes and why this is the only part of the bridge
 * that is written more than once. */
static int wf_bridge_ring_start(void);
static int wf_bridge_ring_ready(void);
static int wf_bridge_ring_offer(wf_completion_record *record);
static int wf_bridge_ring_progress(void);
static void wf_bridge_ring_flush(void);
static int wf_bridge_ring_park(uint64_t observed_epoch, uint32_t timeout_ms);
static void wf_bridge_ring_shutdown(void);
static uint64_t wf_bridge_ring_submissions(void);
static uint64_t wf_bridge_ring_submission_enters(void);


/* The helper policy, in one place.
 *
 * A written WF_IO_HELPERS pins the count: `*initial` and `*cap` are both the
 * written value, so a program asked for four helpers gets four and never a
 * fifth, and a program asked for none keeps the zero-helper path where a
 * waiting thread is itself the target engine.
 *
 * Unset selects one of two policies: a ready native ring keeps initial and
 * cap at zero; otherwise the pool starts empty and may grow on demand within
 * WF_BRIDGE_MAX_HELPERS. That ceiling is a provisional implementation limit,
 * not a CPU count or a bound on outstanding operations. */
static void wf_bridge_helper_policy(size_t *initial, size_t *cap) {
    unsigned long written = 0;
    /* One rule for every startup setting this runtime reads (`sched/entry.h`):
     * unset means the policy below chooses, an integer from 0 through this
     * bridge's own ceiling pins the pool, and anything else has already ended
     * the run at the core's entry. */
    if (wf__sched_setting("WF_IO_HELPERS", WF_BRIDGE_MAX_HELPERS, &written)) {
        *initial = (size_t)written;
        *cap = (size_t)written;
        /* A written setting is an instruction about how to run, so the
         * runtime stops choosing: it pins the pool exactly and keeps every
         * admitted operation on the queued completion path.  That is what
         * makes a pinned line of a measurement a measurement of the
         * completion path rather than of the policy that may run an
         * operation inline instead. */
        wf_bridge_helpers_pinned = 1;
        return;
    }
    /* With a ready native ring, adapter requests run on a waiting caller and
     * the default pool stays empty. The warm Linux many-file comparison in
     * research/investigations/io-model/RESULTS.md found helper handoff more
     * expensive than the adapter work it moved. This is that workload's
     * selection ground, not a guarantee that every native engine carries
     * every transfer or that adapter work never waits. WF_IO_HELPERS can
     * still pin a pool for a different target or workload. */
    if (wf_bridge_ring_ready()) {
        *initial = 0u;
        *cap = 0u;
        return;
    }
    /* The fallback starts empty to avoid a handoff when there is no wait to
     * overlap. Within the cap, growth requires queued demand beyond the held
     * helpers and a measured long wait; a peer-bound request bypasses those
     * two tests so progress need not await a completed blocking operation.
     *
     * The ceiling is the bridge's own, not the machine's core count. A blocked
     * helper does not occupy a CPU. The three-CPU macOS comparisons in
     * research/investigations/io-model/RESULTS.md found useful width at four
     * and eight helpers. They support going beyond CPU count, not eight as a
     * universal optimum. Eight remains the provisional ceiling on demand;
     * the queued operation count is not bounded by it, and once contexts run
     * the pool passes it while every helper waits on a peer. */
    *cap = WF_BRIDGE_MAX_HELPERS;
    *initial = 0u;
}

static int wf_bridge_target_progress_one(void) {
    return wf_bridge_file_ready != 0
        && wf_file_adapter_progress(&wf_bridge_adapter, 1u) != 0;
}

/* One newly queued request is announced once, under the queue lock the
 * enqueue already holds, and reaches exactly one helper.  With zero helpers a
 * sleeping thread is itself the target's engine, so the same announcement
 * has to reach the wake epoch as well. */
static void wf_bridge_notify_target(void) {
    wf_completion_notify_target(&wf_bridge_runtime);
}

static void wf_bridge_initialize_file(void) {
    size_t requested = 0;
    size_t cap = 0;
    wf_bridge_helper_policy(&requested, &cap);
    wf_bridge_file_error = wf_file_adapter_init(
        &wf_bridge_adapter,
        &wf_bridge_runtime,
        WF_BRIDGE_MAX_HELPERS,
        requested
    );
    if (wf_bridge_file_error == 0
        && wf_file_adapter_set_helper_cap(&wf_bridge_adapter, cap) == 0) {
        wf_bridge_file_ready = 1;
    }
}

static int wf_bridge_ensure_file(void) {
    wf__sched_once(&wf_bridge_file_once, wf_bridge_initialize_file);
    return wf_bridge_file_ready != 0;
}

static void wf_bridge_print_report(void);

static void wf_bridge_shutdown(void) {
    if (wf_bridge_wake_ready == 0) {
        return;
    }
    if (wf_bridge_file_ready != 0) {
        (void)wf_file_adapter_shutdown(&wf_bridge_adapter);
        wf_bridge_file_ready = 0;
    }
    wf_bridge_print_report();
    wf_bridge_ring_shutdown();
    (void)wf_completion_runtime_destroy(&wf_bridge_runtime);
    wf_bridge_ready = 0;
    wf_bridge_wake_ready = 0;
}

/* ------------------------------------------------------------- the ring */

/* The platform's kernel completion ring, behind eight names.
 *
 * This is the whole of what the bridge cannot write once.  Everything else in
 * this unit -- the routing, the helper policy, the in-place wait, the
 * own-record run, the joins, the statistics and the
 * process configuration helpers -- is one implementation, and each of the three arms
 * below is exactly its platform's ring behind these names:
 *
 *   start      builds it, or answers that this run has none;
 *   ready      whether it exists;
 *   offer      hands it one record, or answers that it has no form for it;
 *   progress   reaps what is ready, without waiting;
 *   flush      rings a deferred doorbell before this thread blocks elsewhere;
 *   park       sleeps on it until an event arrives;
 *   shutdown   takes it down at process exit;
 *   submissions / submission_enters, its two counters.
 *
 * A platform with no ring answers "no" to all of them and every operation
 * takes the bounded adapter, which is the Darwin route and the route
 * WF_IO_NO_NATIVE_RING selects on either of the other two. */

#if defined(__linux__) || defined(_WIN32)

/* `wf_bridge_fail` for a fail-stop whose site holds the code the target
 * answered.  It lives with the ring rather than beside its sibling above
 * because its every caller is one of the ring seam's calls, and a target with
 * no ring makes none of them.
 *
 * The name of the site says which of the ring's calls failed; the code says
 * what it failed with, and the two are different questions.  EPROTO from a
 * reaping pass means the port handed back something that is not one of this
 * runtime's records, which is a different defect from any Win32 or errno value
 * in the same place -- and a log that carries only the site cannot tell them
 * apart without another run. */
static _Noreturn void wf_bridge_fail_with_code(const char *reason, int code) {
    (void)fprintf(stderr, "whitefoot completion: %s: error %d\n", reason, code);
    (void)fflush(stderr);
    abort();
}

/* WF_IO_NO_NATIVE_RING: run this process on the bounded adapter route.
 *
 * Runtime policy of the same class as WF_IO_NOCACHE and WF_IO_HELPERS, and
 * test-only within that class: no Whitefoot source names it and the operation
 * contracts stay the same. The execution input Inputs.drivers reflects the
 * resulting one-driver policy. Absent -- and any value other than the exact
 * text "1" -- keeps the ordinary native-ring selection.
 *
 * It exists because the route a host takes is not a choice a test can
 * otherwise make.  A host with a kernel completion ring takes every positioned
 * read into it, so the adapter branch of `bridge_default_probe`'s route
 * assertion cannot fire there at all, and the negative control it provides was
 * carried by the Darwin CI host alone.  Skipping the ring's start reaches the
 * same state a host without a ring reaches, which is a path the runtime
 * already has rather than one this setting adds.
 *
 * It is read once, before the only call that starts the ring, through the
 * platform layer's own setting read (`../sched/prim.h`, P4) rather than
 * `getenv`, because a shared unit that names `getenv` does not compile under
 * the MSVC ucrt. */
static int wf_bridge_native_ring_refused(void) {
    char text[WF_PRIM_SETTING_BYTES];
    return wf_prim_setting_text("WF_IO_NO_NATIVE_RING", text, sizeof(text)) == 1
        && text[0] == '1' && text[1] == 0;
}

#endif

#if defined(__linux__)

static wf_linux_io_uring_adapter wf_bridge_linux_adapter;
static _Atomic unsigned wf_bridge_linux_ready;
/* The one piece of bridge readiness a thread may observe without running the
 * initializer itself.  `wf_bridge_ring_flush` must not create a ring for a
 * program that only ever makes direct calls, so it cannot go through the
 * once-control; this release/acquire pair is what orders the ring's
 * construction before another thread's flush of it. */
static _Atomic unsigned wf_bridge_doorbell_ready;

static int wf_bridge_ring_ready(void) {
    return wf_bridge_linux_ready != 0;
}

/* The ring a thread submits to, reaps and parks on: a driver thread's own
 * when it has one, and otherwise the process's, which the entry's driver and
 * every thread that is not a driver use. */
static _Thread_local wf_linux_io_uring_adapter *wf_bridge_thread_adapter;

static wf_linux_io_uring_adapter *wf_bridge_linux_current(void) {
    return wf_bridge_thread_adapter != NULL
        ? wf_bridge_thread_adapter
        : &wf_bridge_linux_adapter;
}

static int wf_bridge_ring_start(void) {
    if (wf_bridge_native_ring_refused()) {
        return 0;
    }
    if (wf_linux_io_uring_init(
            &wf_bridge_linux_adapter,
            &wf_bridge_runtime,
            WF_LINUX_IO_URING_DEPTH,
            WF_LINUX_IO_URING_COMPLETIONS
        ) != 0) {
        return 0;
    }
    if (wf_completion_set_wake_callback(
            &wf_bridge_runtime,
            wf_linux_io_uring_notify,
            &wf_bridge_linux_adapter
        ) != 0) {
        (void)wf_linux_io_uring_destroy(&wf_bridge_linux_adapter);
        return 0;
    }
    wf_bridge_linux_ready = 1;
    atomic_store_explicit(&wf_bridge_doorbell_ready, 1, memory_order_release);
    return 1;
}

static int wf_bridge_ring_offer(wf_completion_record *record) {
    if (!wf_bridge_ring_ready() || !wf_linux_io_uring_carries(record)) {
        return 0;
    }
    if (wf_linux_io_uring_submit(wf_bridge_linux_current(), record)
        != WF_LINUX_IO_URING_TARGET_OWNS) {
        /* The kind and shape were both answered before the record was
         * offered, so any other answer is a target-runtime failure. */
        wf_bridge_fail(
            "the io_uring target refused a record whose kind and shape it had already accepted"
        );
    }
    {
        int progress_error =
            wf_linux_io_uring_progress_error(wf_bridge_linux_current());
        if (progress_error != 0) {
            wf_bridge_fail_with_code(
                "the io_uring target reported a failure while submitting",
                progress_error
            );
        }
    }
    return 1;
}

static int wf_bridge_ring_progress(void) {
    size_t published = 0;
    if (!wf_bridge_ring_ready()) {
        return 0;
    }
    {
        int reap_error = wf_linux_io_uring_progress(
            wf_bridge_linux_current(),
            WF_BRIDGE_REAP_BUDGET,
            0,
            &published
        );
        if (reap_error != 0) {
            /* Target ownership has already transferred. Falling back now would
             * duplicate an operation, and ignoring the error would strand its
             * owned operation forever. A target-runtime failure is a fail-stop
             * TCB defect, not a writer-visible IoError. */
            wf_bridge_fail_with_code(
                "the io_uring target failed while reaping completions",
                reap_error
            );
        }
    }
    return published != 0;
}

static void wf_bridge_ring_flush(void) {
    if (wf_bridge_thread_adapter != NULL) {
        (void)wf_linux_io_uring_flush(wf_bridge_thread_adapter);
    } else if (atomic_load_explicit(&wf_bridge_doorbell_ready, memory_order_acquire)
        != 0) {
        (void)wf_linux_io_uring_flush(&wf_bridge_linux_adapter);
    }
}

static int wf_bridge_ring_park(uint64_t observed_epoch, uint32_t timeout_ms) {
    if (!wf_bridge_ring_ready()) {
        return 0;
    }
    {
        int park_error = wf_linux_io_uring_park(
            wf_bridge_linux_current(),
            observed_epoch,
            timeout_ms
        );
        /* A park bounded by a deadline that passed is an ordinary return. */
        if (park_error != 0 && park_error != ETIMEDOUT) {
            wf_bridge_fail_with_code(
                "the io_uring target failed while parking on the ring",
                park_error
            );
        }
    }
    return 1;
}

static void wf_bridge_ring_shutdown(void) {
    if (!wf_bridge_ring_ready()) {
        return;
    }
    atomic_store_explicit(&wf_bridge_doorbell_ready, 0, memory_order_release);
    (void)wf_linux_io_uring_destroy(&wf_bridge_linux_adapter);
    wf_bridge_linux_ready = 0;
}

static uint64_t wf_bridge_ring_submissions(void) {
    return wf_bridge_ring_ready()
        ? wf_linux_io_uring_statistics_snapshot(&wf_bridge_linux_adapter)
              .submissions
        : 0u;
}

static uint64_t wf_bridge_ring_submission_enters(void) {
    return wf_bridge_ring_ready()
        ? wf_linux_io_uring_statistics_snapshot(&wf_bridge_linux_adapter)
              .submission_enters
        : 0u;
}

/* The ring's counters as one line, for the same observer that prints the
 * core's: what the kernel was asked and how often a thread slept for it. */
int wf__bridge_report(char *buffer, size_t capacity) {
    wf_linux_io_uring_statistics ring;
    int written;
    if (buffer == NULL || capacity == 0u || !wf_bridge_ring_ready()) {
        return 0;
    }
    ring = wf_linux_io_uring_statistics_snapshot(&wf_bridge_linux_adapter);
    written = snprintf(
        buffer,
        capacity,
        "ring: submissions=%llu submission_enters=%llu completions=%llu "
        "kernel_waits=%llu kernel_wakes=%llu host_wake_writes=%llu "
        "overflow_flushes=%llu runtime_parks=%llu inline=%llu",
        (unsigned long long)ring.submissions,
        (unsigned long long)ring.submission_enters,
        (unsigned long long)ring.completions,
        (unsigned long long)ring.kernel_waits,
        (unsigned long long)ring.kernel_wakes,
        (unsigned long long)ring.host_wake_writes,
        (unsigned long long)ring.overflow_flushes,
        (unsigned long long)atomic_load_explicit(
            &wf_bridge_runtime.stat_parks,
            memory_order_relaxed
        ),
        (unsigned long long)atomic_load_explicit(
            &wf_bridge_inline_executions,
            memory_order_relaxed
        )
    );
    return written > 0 && (size_t)written < capacity;
}

#elif defined(_WIN32)

static wf_windows_iocp_adapter wf_bridge_windows_adapter;
static _Atomic unsigned wf_bridge_windows_ready;

static int wf_bridge_ring_ready(void) {
    return atomic_load_explicit(&wf_bridge_windows_ready, memory_order_acquire)
        != 0u;
}

/* WF_REQUIRE_WINDOWS_IOCP: the one environment check this bridge makes that
 * has no counterpart on the other platform.
 *
 * The POSIX side has no such facility -- its own required-ring runs are the
 * harness's WF_REQUIRE_LINUX_IO_URING, which is the harness's setting and not
 * the bridge's -- so this stays a Windows-only check rather than being given a
 * shared name that one platform would never answer.  It exists because correct
 * bytes alone would also be produced by a run that never reached the port at
 * all: the `completion-windows` job's "Compile and run a real Whitefoot program
 * through IOCP" and "Open target-native Windows components from compiler-emitted
 * buffers" steps set it, and this exit-time assertion is what makes those steps
 * evidence about the ring rather than about the adapter. */
static unsigned wf_bridge_windows_require_ring;

static void wf_bridge_verify_required_ring(void) {
    wf_windows_iocp_statistics statistics;
    if (wf_bridge_windows_require_ring == 0u) {
        return;
    }
    statistics = wf_windows_iocp_statistics_snapshot(
        &wf_bridge_windows_adapter
    );
    if (statistics.submissions == 0
        || statistics.completions != statistics.submissions) {
        wf_bridge_fail(
            "WF_REQUIRE_WINDOWS_IOCP was set but native IOCP was unavailable, unused, or incomplete"
        );
    }
}

static int wf_bridge_windows_ring_required(void) {
    char required[WF_PRIM_SETTING_BYTES];
    return wf_prim_setting_text(
               "WF_REQUIRE_WINDOWS_IOCP",
               required,
               sizeof(required)
           ) == 1
        && required[0] == '1' && required[1] == 0;
}

static int wf_bridge_ring_start(void) {
    /* Register before refusal or initialization can select the adapter. A
     * required-native run must fail even when no port was ever initialized. */
    if (wf_bridge_windows_ring_required()) {
        wf_bridge_windows_require_ring = 1u;
        if (atexit(wf_bridge_verify_required_ring) != 0) {
            wf_bridge_fail(
                "the completion port's exit-time check could not be registered"
            );
        }
    }
    if (wf_bridge_native_ring_refused()) {
        return 0;
    }
    if (wf_windows_iocp_init(
            &wf_bridge_windows_adapter,
            &wf_bridge_runtime,
            0
        ) != 0) {
        return 0;
    }
    if (wf_completion_set_wake_callback(
            &wf_bridge_runtime,
            wf_windows_iocp_notify,
            &wf_bridge_windows_adapter
        ) != 0) {
        (void)wf_windows_iocp_destroy(&wf_bridge_windows_adapter);
        return 0;
    }
    atomic_store_explicit(&wf_bridge_windows_ready, 1u, memory_order_release);
    return 1;
}

/* Binds one handle to this run's port.  The body of the association, without
 * the question of whether it has already been made: that question and this
 * answer are one critical section, and the section is the descriptor table's,
 * which is why this arrives there as a function rather than being written
 * there (`../windows_runtime.h`, `wf__windows_completion_ring_handle`). */
static int wf_bridge_windows_bind(HANDLE handle, void *context) {
    (void)context;
    return wf_windows_iocp_associate(&wf_bridge_windows_adapter, handle) == 0;
}

/* The handle the port may take for this descriptor, or none.
 *
 * A descriptor this runtime opened as a regular file for reading is the
 * ordinary case and its class says so.  A descriptor the process made some
 * other way -- a probe's own fixture -- is admitted on the one fact the port
 * needs, that it names a disk file.  Either way the association is made once
 * and remembered, because `CreateIoCompletionPort` takes a handle exactly once
 * and no host call asks whether it already has; and it is made under the
 * table's lock, because every lane of a program may offer its first record on
 * one descriptor at the same moment. */
static int wf_bridge_windows_port_handle(int descriptor, HANDLE *handle) {
    return wf__windows_completion_ring_handle(
        descriptor,
        wf_bridge_windows_bind,
        NULL,
        handle
    );
}

static int wf_bridge_ring_offer(wf_completion_record *record) {
    HANDLE handle;
    int descriptor;
    if (!wf_bridge_ring_ready() || !wf_windows_iocp_carries(record)) {
        return 0;
    }
    /* The descriptor this request will be issued on.  A connect has none until
     * the ring makes its socket, which it does here for the same reason the
     * Linux ring makes it in its own submit and for one more: the port takes a
     * handle before a request is issued on it.  A record the port then refuses
     * has that socket taken back, so the bounded adapter sees exactly what was
     * offered (`windows_iocp.h`). */
    descriptor = wf_windows_iocp_issue_descriptor(record);
    if (descriptor < 0) {
        return 0;
    }
    if (!wf_bridge_windows_port_handle(descriptor, &handle)) {
        wf_windows_iocp_withdraw(record);
        return 0;
    }
    if (wf_windows_iocp_submit(&wf_bridge_windows_adapter, record, handle)
        != WF_WINDOWS_IOCP_TARGET_OWNS) {
        wf_bridge_fail(
            "the completion port refused a record whose kind and shape it had already accepted"
        );
    }
    {
        int progress_error =
            wf_windows_iocp_progress_error(&wf_bridge_windows_adapter);
        if (progress_error != 0) {
            wf_bridge_fail_with_code(
                "the completion port reported a failure while submitting",
                progress_error
            );
        }
    }
    return 1;
}

static int wf_bridge_ring_progress(void) {
    size_t published = 0;
    if (!wf_bridge_ring_ready()) {
        return 0;
    }
    {
        int reap_error = wf_windows_iocp_progress(
            &wf_bridge_windows_adapter,
            1u,
            &published
        );
        if (reap_error != 0) {
            wf_bridge_fail_with_code(
                "the completion port failed while reaping completions",
                reap_error
            );
        }
    }
    return published != 0;
}

/* Nothing is deferred on this port: a request reaches the kernel inside the
 * call that issues it, so there is no doorbell to ring. */
static void wf_bridge_ring_flush(void) {}

static int wf_bridge_ring_park(uint64_t observed_epoch, uint32_t timeout_ms) {
    if (!wf_bridge_ring_ready()) {
        return 0;
    }
    {
        int park_error = wf_windows_iocp_park(
            &wf_bridge_windows_adapter,
            observed_epoch,
            timeout_ms
        );
        if (park_error != 0) {
            wf_bridge_fail_with_code(
                "the completion port failed while parking on the port",
                park_error
            );
        }
    }
    return 1;
}

static void wf_bridge_ring_shutdown(void) {
    if (!wf_bridge_ring_ready()) {
        return;
    }
    (void)wf_windows_iocp_destroy(&wf_bridge_windows_adapter);
    atomic_store_explicit(&wf_bridge_windows_ready, 0u, memory_order_release);
}

static uint64_t wf_bridge_ring_submissions(void) {
    return wf_bridge_ring_ready()
        ? wf_windows_iocp_statistics_snapshot(&wf_bridge_windows_adapter)
              .submissions
        : 0u;
}

/* The port takes each request inside the call that issues it, so there is no
 * deferred doorbell and no count of the calls that carried one. */
static uint64_t wf_bridge_ring_submission_enters(void) {
    return 0u;
}

/* The port's counters are the probe's to print; the observer's ring line is
 * the Linux ring's alone. */
int wf__bridge_report(char *buffer, size_t capacity) {
    (void)buffer;
    (void)capacity;
    return 0;
}

#else

/* A target with no kernel completion ring in the supported set: its qualified
 * path is the bounded typed adapter, and every one of these answers "no".
 *
 * This arm consults WF_IO_NO_NATIVE_RING nowhere, and its reader is not
 * compiled here: a run on a target with no ring is already the route that
 * setting selects, so a start that read it could only agree with itself.  The
 * reader sits above with the two arms that have something to refuse. */
static int wf_bridge_ring_ready(void) {
    return 0;
}

static int wf_bridge_ring_start(void) {
    return 0;
}

static int wf_bridge_ring_offer(wf_completion_record *record) {
    (void)record;
    return 0;
}

static int wf_bridge_ring_progress(void) {
    return 0;
}

static void wf_bridge_ring_flush(void) {}

static int wf_bridge_ring_park(uint64_t observed_epoch, uint32_t timeout_ms) {
    (void)observed_epoch;
    (void)timeout_ms;
    return 0;
}

static void wf_bridge_ring_shutdown(void) {}

static uint64_t wf_bridge_ring_submissions(void) {
    return 0u;
}

static uint64_t wf_bridge_ring_submission_enters(void) {
    return 0u;
}

int wf__bridge_report(char *buffer, size_t capacity) {
    (void)buffer;
    (void)capacity;
    return 0;
}

#endif

/* The wake epoch, and it comes up before everything else the bridge has.
 *
 * The core sleeps and wakes on one primitive (design §7, platform item 2), and
 * "one" has to mean one for the life of the process rather than one at a time.
 * The three seam functions below answer from `wf_bridge_runtime`, so a thread
 * that parked before this unit had a runtime would sleep on `prim_host.c`'s own
 * condition variable while every wake after it went to this one -- a lost wake
 * and, with no timeout anywhere in this design, a hang.  Two things make that
 * reachable rather than theoretical: a worker enters its scheduler loop at the
 * core's entry, before the program's first operation, and the first operation's
 * once-control is a window another thread can park inside.
 *
 * So the epoch has its own start, taken by whichever arrives first: a seam
 * call, driver-count selection, or the bridge's own initializer. It is a
 * mutex, a condition variable and a counter -- no ring, no helper, no
 * descriptor. Driver-count selection separately initializes the root ring
 * before entry, without starting any thread. Both sleep
 * mechanisms announce themselves against this one epoch under this one lock,
 * the ring's `epoll_wait` included, so one wake reaches a sleeper on either. */
static unsigned wf_bridge_wake_once;
static int wf_bridge_wake_error;

static void wf_bridge_initialize_wake(void) {
    wf_bridge_wake_error = wf_completion_runtime_init(&wf_bridge_runtime);
    if (wf_bridge_wake_error == 0) {
        wf_bridge_wake_ready = 1;
    }
}

static int wf_bridge_ensure_wake(void) {
    wf__sched_once(&wf_bridge_wake_once, wf_bridge_initialize_wake);
    return wf_bridge_wake_ready != 0;
}

/* Inputs needs the actual ring policy before entry, but selecting the count
 * must not start helpers, executors or the handoff monitor. Build the root
 * ring once and retain its result for the later full bridge initializer. */
static unsigned wf_bridge_ring_once;

static void wf_bridge_initialize_ring(void) {
    if (!wf_bridge_ensure_wake()) {
        wf_bridge_error = wf_bridge_wake_error != 0 ? wf_bridge_wake_error : EAGAIN;
        return;
    }
    (void)wf_bridge_ring_start();
    if (atexit(wf_bridge_shutdown) != 0) {
        /* Registration failure changes cleanup at process exit, not the
         * completion contract of any admitted operation. */
    }
}

static int wf_bridge_ensure_ring(void) {
    wf__sched_once(&wf_bridge_ring_once, wf_bridge_initialize_ring);
    return wf_bridge_wake_ready != 0;
}

static void wf_bridge_initialize(void) {
    if (!wf_bridge_ensure_ring()) return;
    /* The ring where this run has one, and the bounded typed adapter where it
     * does not: a target with no kernel completion facility for regular files
     * -- Darwin in the supported set, and either of the other two under
     * WF_IO_NO_NATIVE_RING -- must have the adapter before it is ready, because
     * that adapter is then the whole engine. */
    if (!wf_bridge_ring_ready() && !wf_bridge_ensure_file()) {
        (void)wf_completion_runtime_destroy(&wf_bridge_runtime);
        wf_bridge_wake_ready = 0;
        return;
    }
    wf_bridge_ready = 1;
}

/* The bridge, or nothing.
 *
 * A bridge that cannot initialize leaves no engine to run the operation and
 * no drain to publish it, so it is a trusted-computing-base failure and
 * terminates deterministically where the floor does.  It is not an operation
 * outcome and there is no arm left to fall to (design §7). */
static void wf_bridge_require(void) {
    wf__sched_once(&wf_bridge_once, wf_bridge_initialize);
    if (wf_bridge_ready == 0) {
        wf_bridge_fail(
            "the completion bridge could not initialize"
        );
    }
}

/* -------------------------------------------------- the one publication */

/* Publish exactly once, then notify using only permanent engine storage.
 * The waiter may reclaim its frame as soon as it observes DONE. */
static int wf_context_record_published(const wf_completion_record *record);

void wf_completion_record_complete(wf_completion_record *record) {
    if (!wf_bridge_ensure_wake()) wf_bridge_fail("completion wake initialization failed");
    atomic_fetch_add_explicit(&wf_bridge_publications, 1, memory_order_relaxed);
    wf_completion_record_publish(record);
    /* The address only: the waiter may reclaim the record from here on. A
     * record that woke a context on this very driver needs no other wake;
     * every other one may have a joiner parked on the process's wake. */
    if (!wf_context_record_published(record)) {
        wf_completion_notify_target(&wf_bridge_runtime);
    }
}

/* --------------------------------------------------------- target progress */

/* Rings the deferred io_uring doorbell before this thread does something the
 * ring cannot see through.
 *
 * Staging an SQE costs no syscall, so a submission leaves work the kernel has
 * not been told about.  That is exactly what makes deferring worth 15 % of the
 * eight-wide benchmark's wall time, and exactly what makes an unguarded
 * blocking call a hazard: an open the program has already submitted would sit
 * in the submission queue, untouched, for as long as this thread waits in a
 * direct `openat`.  Every entry point below that can block outside the ring
 * flushes first.  On a target with no ring this is nothing. */
static void wf_bridge_flush_target(void) {
    wf_bridge_ring_flush();
}

/* Flush the deferred doorbell, reap the ring, and run one queued request when
 * this thread is the queue's only engine.  Returns nonzero when it moved
 * something.
 *
 * This is primitive 7 (§7.1) and it may block: with no helper the bounded
 * pass executes a queued host `open` or `close` on the calling thread.  That
 * is now the only place a host call is made for a queued operation. */
static int wf_bridge_progress(void) {
    int progressed = wf_bridge_ring_progress();
    /* A thread executes a queued request only when no target helper exists.
     * With helpers, taking an unrelated request here could block the exact
     * frame which is waiting on a completion they have already published. */
    if (wf_file_adapter_helper_count(&wf_bridge_adapter) == 0) {
        progressed |= wf_bridge_target_progress_one();
    }
    return progressed;
}

/* Parks without a generic progress pass. Linux reaps after the driver has
 * restored SERVICE; Windows publishes the packet its wait consumes inline
 * and must retain SERVICE. Returns whether ring progress follows the wait. */
static int wf_bridge_wait(uint64_t observed_epoch, uint32_t timeout_ms) {
    if (wf_bridge_ring_park(observed_epoch, timeout_ms)) {
        return 1;
    }
    {
        enum wf_completion_park_result parked =
            wf_completion_park_if_unchanged(
                &wf_bridge_runtime,
                observed_epoch,
                timeout_ms
            );
        if (parked == WF_COMPLETION_PARK_FAILED) {
            wf_bridge_fail(
                "the completion runtime's park failed"
            );
        }
    }
    return 0;
}

/* Parks until the wake changes or timeout_ms passes, UINT32_MAX for no
 * bound. Reap what the ring has before the caller re-reads its record. */
static void wf_bridge_park(uint64_t observed_epoch, uint32_t timeout_ms) {
    if (wf_bridge_wait(observed_epoch, timeout_ms)) (void)wf_bridge_progress();
}

/* ------------------------------------------------------- waiting contexts */

/* Contexts [WAIT-2]: the root, which starts the entry on the floor's thread,
 * and every call a spawn starts [WAIT-3].
 *
 * A context is a chain of resumable frames
 * (design/compiler/waiting-contexts.md).  Every waiting function
 * is an LLVM coroutine: its frame comes from the running context's arena, a
 * call transfers into the callee and a finished callee back into its caller
 * without returning here, and a frame that has to wait registers its context
 * and suspends, which returns to the driver below.  The driver resumes the
 * next ready context, or reaps and parks the thread until one is ready.
 *
 * A context changes drivers only after its native resume has unwound at a
 * suspension. A compute task never waits [PAR-1, PAR-2], so no migration
 * happens between a compute offer and its join. Driver-private service state
 * belongs to the service token; ready queues retain their separate locks.
 *
 * A record still carries no waiter: a parked context names its record, a
 * record this thread publishes wakes its context by the record's address, and
 * a pass over the parked contexts finds the ones another thread published. */

static unsigned wf_bridge_record_state(const wf_completion_record *record);
static int wf_bridge_transfer_now(wf_completion_record *record);
static void wf_bridge_execute_here(wf_completion_record *record);

/* The coroutine entries, defined over LLVM's intrinsics in the ordinary
 * library every program links.  A build that links the bridge without it,
 * such as the completion probes, starts no context and links these weak
 * definitions. */
__attribute__((weak)) void wf__coro_resume(void *frame) {
    (void)frame;
    wf_bridge_fail("contexts need the ordinary library, which this build does not link");
}
__attribute__((weak)) void wf__coro_destroy(void *frame) {
    (void)frame;
    wf_bridge_fail("contexts need the ordinary library, which this build does not link");
}
__attribute__((weak)) int wf__coro_done(void *frame) {
    (void)frame;
    wf_bridge_fail("contexts need the ordinary library, which this build does not link");
}

/* The memory contexts and their frames come from: blocks of host regions
 * this section reserves itself, never the program's allocator, which the
 * runtime every build links does not call [STOR-8].  A frame is the resumable
 * form of a stack, and stacks were always the host's, reserved by the floor.
 *
 * A region is one 64 MiB reservation, so thousands of contexts share one
 * kernel mapping, and only the pages a frame touches become resident.  Blocks
 * are powers of two from 512 bytes to 2 MiB, carved from the current region
 * in order and kept on a free list per size once released; every block is
 * aligned to at least its smallest size.  A larger request gets a reservation
 * of its own, released with it.  Every driver thread takes and gives blocks,
 * and a context made on one driver may finish on another, so the lists are
 * taken under a spin lock; that happens when a context starts or finishes
 * and when a frame outgrows its chunk, not on every call. */
#define WF_POOL_SMALLEST_SHIFT 9u
#define WF_POOL_CLASSES 13u
#define WF_POOL_LARGEST ((size_t)1u << (WF_POOL_SMALLEST_SHIFT + WF_POOL_CLASSES - 1u))
#define WF_POOL_REGION_BYTES ((size_t)64u * 1024u * 1024u)
#define WF_POOL_LARGE_GRAIN ((size_t)64u * 1024u)

/* The host mappings do not describe the pool's block or frame lifetimes to
 * AddressSanitizer. Its interface declarations also work with packaged
 * toolchains that ship the runtime library without the sanitizer headers. */
#if defined(__SANITIZE_ADDRESS__)
#define WF_POOL_ADDRESS_CHECKS 1
#elif defined(__has_feature)
#if __has_feature(address_sanitizer)
#define WF_POOL_ADDRESS_CHECKS 1
#endif
#endif
#ifdef WF_POOL_ADDRESS_CHECKS
void __asan_poison_memory_region(void const volatile *addr, size_t size);
void __asan_unpoison_memory_region(void const volatile *addr, size_t size);
#define WF_POOL_POISON(addr, size) __asan_poison_memory_region((addr), (size))
#define WF_POOL_UNPOISON(addr, size) __asan_unpoison_memory_region((addr), (size))
#else
#define WF_POOL_POISON(addr, size) ((void)0)
#define WF_POOL_UNPOISON(addr, size) ((void)0)
#endif

typedef struct wf_pool_block wf_pool_block;
struct wf_pool_block {
    wf_pool_block *next;
};

static wf_pool_block *wf_pool_released[WF_POOL_CLASSES];
static unsigned char *wf_pool_cursor;
static size_t wf_pool_remaining;
static atomic_flag wf_pool_lock = ATOMIC_FLAG_INIT;
/* The pool's granted total apart from frame chunks, which are metered when
 * they enter and leave an arena. Only a holder of the pool lock changes it, with
 * a relaxed load and store and no read-modify-write; it is atomic, and padded
 * to a cache line of its own, so that a heap reading loads it without taking
 * the lock and a reading on every driver writes no shared line. */
typedef struct {
    _Alignas(64) _Atomic int64_t bytes;
} wf_pool_total;
static wf_pool_total wf_pool_live_bytes;

static void wf_spin_lock(atomic_flag *flag) {
    while (atomic_flag_test_and_set_explicit(flag, memory_order_acquire)) {
        wf_prim_spin_hint();
    }
}

static void wf_spin_unlock(atomic_flag *flag) {
    atomic_flag_clear_explicit(flag, memory_order_release);
}

/* A frame no memory can hold ends the program: no source outcome can refuse
 * a waiting call, exactly as none can refuse an ordinary call's stack frame
 * [SCOPE-3]. */
static _Noreturn void wf_context_exhausted(void) {
    wf_bridge_fail("no memory could be reserved for a waiting function's frame");
}

static void *wf_pool_host_reserve(size_t bytes) {
#if defined(_WIN32)
    return VirtualAlloc(NULL, bytes, MEM_RESERVE | MEM_COMMIT, PAGE_READWRITE);
#else
    int flags = MAP_PRIVATE | MAP_ANONYMOUS;
#if defined(MAP_NORESERVE)
    flags |= MAP_NORESERVE;
#endif
    void *region = mmap(NULL, bytes, PROT_READ | PROT_WRITE, flags, -1, 0);
    return region == MAP_FAILED ? NULL : region;
#endif
}

static void wf_pool_host_release(void *block, size_t bytes) {
#if defined(_WIN32)
    (void)bytes;
    (void)VirtualFree(block, 0, MEM_RELEASE);
#else
    (void)munmap(block, bytes);
#endif
}

static unsigned wf_pool_class_of(size_t size) {
    unsigned index = 0;
    while (((size_t)1u << (WF_POOL_SMALLEST_SHIFT + index)) < size) {
        index += 1u;
    }
    return index;
}

/* Hands what is left of the current region to the free lists, largest
 * blocks first, so a new region wastes none of the old one. */
static void wf_pool_retire_region(void) {
    unsigned index = WF_POOL_CLASSES;
    while (index > 0u) {
        size_t size;
        index -= 1u;
        size = (size_t)1u << (WF_POOL_SMALLEST_SHIFT + index);
        while (wf_pool_remaining >= size) {
            wf_pool_block *block = (wf_pool_block *)(void *)wf_pool_cursor;
            WF_POOL_UNPOISON(block, sizeof(*block));
            block->next = wf_pool_released[index];
            WF_POOL_POISON(block, size);
            wf_pool_released[index] = block;
            wf_pool_cursor += size;
            wf_pool_remaining -= size;
        }
    }
    wf_pool_cursor = NULL;
    wf_pool_remaining = 0;
}

/* A block of at least `bytes`; its whole size is stored in `granted`. */
static void *wf_pool_take_locked(size_t bytes, size_t *granted);

static void *wf_pool_take_block(size_t bytes, size_t *granted, int counted) {
    void *block;
    wf_spin_lock(&wf_pool_lock);
    block = wf_pool_take_locked(bytes, granted);
    if (counted) {
        atomic_store_explicit(&wf_pool_live_bytes.bytes,
            atomic_load_explicit(&wf_pool_live_bytes.bytes, memory_order_relaxed) + (int64_t)*granted,
            memory_order_relaxed);
    }
    wf_spin_unlock(&wf_pool_lock);
    return block;
}

static void *wf_pool_take(size_t bytes, size_t *granted) {
    return wf_pool_take_block(bytes, granted, 1);
}

/* The whole size of the block a request of `bytes` is granted. */
static size_t wf_pool_granted(size_t bytes) {
    if (bytes > WF_POOL_LARGEST) {
        if (bytes > SIZE_MAX - WF_POOL_LARGE_GRAIN) {
            wf_context_exhausted();
        }
        return (bytes + WF_POOL_LARGE_GRAIN - 1u) / WF_POOL_LARGE_GRAIN * WF_POOL_LARGE_GRAIN;
    }
    return (size_t)1u << (WF_POOL_SMALLEST_SHIFT + wf_pool_class_of(bytes));
}

static void *wf_pool_take_locked(size_t bytes, size_t *granted) {
    unsigned index;
    size_t size;
    void *block;
    if (bytes > WF_POOL_LARGEST) {
        size = wf_pool_granted(bytes);
        block = wf_pool_host_reserve(size);
        if (block == NULL) {
            wf_context_exhausted();
        }
        *granted = size;
        return block;
    }
    index = wf_pool_class_of(bytes);
    size = (size_t)1u << (WF_POOL_SMALLEST_SHIFT + index);
    *granted = size;
    if (wf_pool_released[index] != NULL) {
        wf_pool_block *reused = wf_pool_released[index];
        WF_POOL_UNPOISON(reused, size);
        wf_pool_released[index] = reused->next;
        return reused;
    }
    if (wf_pool_remaining < size) {
        unsigned char *region;
        wf_pool_retire_region();
        region = (unsigned char *)wf_pool_host_reserve(WF_POOL_REGION_BYTES);
        if (region == NULL) {
            wf_context_exhausted();
        }
        WF_POOL_POISON(region, WF_POOL_REGION_BYTES);
        wf_pool_cursor = region;
        wf_pool_remaining = WF_POOL_REGION_BYTES;
    }
    block = wf_pool_cursor;
    wf_pool_cursor += size;
    wf_pool_remaining -= size;
    WF_POOL_UNPOISON(block, size);
    return block;
}

static void wf_pool_give_block(void *block, size_t granted, int counted) {
    wf_pool_block *released;
    unsigned index;
    if (block == NULL) {
        return;
    }
    wf_spin_lock(&wf_pool_lock);
    if (counted) {
        atomic_store_explicit(&wf_pool_live_bytes.bytes,
            atomic_load_explicit(&wf_pool_live_bytes.bytes, memory_order_relaxed) - (int64_t)granted,
            memory_order_relaxed);
    }
    if (granted > WF_POOL_LARGEST) {
        wf_spin_unlock(&wf_pool_lock);
        /* A subsequent host mapping at this address starts with fresh shadow. */
        WF_POOL_UNPOISON(block, granted);
        wf_pool_host_release(block, granted);
        return;
    }
    index = wf_pool_class_of(granted);
    released = (wf_pool_block *)block;
    /* Free-list links are accessible only while the pool lock is held. */
    WF_POOL_UNPOISON(released, sizeof(*released));
    released->next = wf_pool_released[index];
    WF_POOL_POISON(released, granted);
    wf_pool_released[index] = released;
    wf_spin_unlock(&wf_pool_lock);
}

static void wf_pool_give(void *block, size_t granted) {
    wf_pool_give_block(block, granted, 1);
}

/* One chunk of a context's frame arena.  Frames are allocated and released
 * last in, first out, because a caller releases its callee's frame before it
 * continues and a context's outermost frame is released last. */
typedef struct wf_context_chunk wf_context_chunk;
struct wf_context_chunk {
    wf_context_chunk *previous;
    size_t used;
    size_t capacity;
    /* Keeps the frames that follow at the alignment LLVM's frames need. */
    uint64_t align[1];
};
#define WF_CONTEXT_CHUNK_HEADER ((sizeof(wf_context_chunk) + 15u) / 16u * 16u)
/* A context's first chunk holds its argument block, its outermost frame and
 * small callees.  A frame that does not fit gets a chunk of its own size plus
 * room for the small frames it calls, so a large frame, such as one holding a
 * connection's window, keeps its callees beside it instead of doubling into a
 * chunk the host allocator would map separately. */
#define WF_CONTEXT_FIRST_CHUNK 1024u
#define WF_CONTEXT_CHUNK_SLACK 4096u

typedef struct wf_context wf_context;
typedef struct wf_context_roster wf_context_roster;

/* A guard's watch (bridge.h): the context that registered it, where it
 * stands, how many links it has registered, the first of them in itself and
 * the rest in chunks from the pool, newest first.  A link sits on one
 * unit's list: the next link there, the pointer to this one, its watch, and
 * the unit's count of links.  Lists, links and a registered watch's state
 * change only under `wf_watch_lock` (the guard-watch section below). */
typedef struct wf_watch_link wf_watch_link;
typedef struct wf_watch wf_watch;
struct wf_watch_link {
    wf_watch_link *next;
    wf_watch_link **back;
    wf_watch *watch;
    uint32_t *count;
    /* Object links only, NULL on a table's list: the link's wake test, in the
     * watching frame, never NULL there; and, on its bucket's newest link,
     * that bucket's place in the object's chain of buckets. */
    const void *test;
    wf_watch_link *bucket_next;
    wf_watch_link **bucket_back;
};
#define WF_WATCH_INLINE_LINKS 4u
#define WF_WATCH_CHUNK_LINKS 8u
typedef struct wf_watch_chunk wf_watch_chunk;
struct wf_watch_chunk {
    wf_watch_chunk *next;
    size_t pool_bytes;
    uint32_t used;
    wf_watch_link links[WF_WATCH_CHUNK_LINKS];
};
struct wf_watch {
    wf_context *context;
    uint32_t state;
    uint32_t used;
    wf_watch_chunk *more;
    wf_watch_link links[WF_WATCH_INLINE_LINKS];
};
_Static_assert(sizeof(wf_watch) == WF_WATCH_SIZE, "WF_WATCH_SIZE is a watch's size");
_Static_assert(_Alignof(wf_watch) == WF_WATCH_ALIGN, "WF_WATCH_ALIGN is a watch's alignment");
_Static_assert(sizeof(wf_wake_atom) == 24u, "a wake atom is 24 bytes");
_Static_assert(sizeof(wf_wake_test) == WF_WAKE_TEST_SIZE, "WF_WAKE_TEST_SIZE is a wake test's size");
_Static_assert(offsetof(wf_wake_test, atoms) == 8u, "a wake test's atoms follow its program");
_Static_assert(sizeof(wf_wake_callback) == WF_WAKE_CALLBACK_SIZE, "a wake callback is 24 bytes");
_Static_assert(offsetof(wf_wake_callback, evaluate) == 8u, "a wake callback's function follows its tag");
_Static_assert(offsetof(wf_wake_callback, captures) == 16u, "a wake callback's captures follow its function");
_Static_assert(offsetof(wf_watch_link, next) == 0u, "a link's back pointer names its predecessor");

/* A statement that cannot park and missed its object keeps this record on
 * its own stack until it holds the object (wf__shared_take). Links, and
 * the reservation the queue's tail keeps, change only under the object's
 * lock; granting publishes the hold with release and is the giver's last
 * access to the record, which its owner may then leave. */
typedef struct wf_shared_take_claim wf_shared_take_claim;
struct wf_shared_take_claim {
    wf_shared_take_claim *next;
    /* On the tail alone: the object's reservation, which the header's slot
     * cannot hold while it names this tail. */
    wf_context *reservation;
    uint32_t write;
    _Atomic unsigned granted;
};

typedef struct wf_shared {
    _Atomic uint64_t handles;
    atomic_flag lock;
    /* Set while a statement that cannot park borrows the hold an unlock
     * handed a parked context, and once that context runs again and waits
     * for the hold back, which ends the borrowing. */
    _Atomic uint8_t borrowed;
    _Atomic uint8_t claimed;
    /* Under the lock: set when an unlock handed a parked context the object
     * while claims waited, so the next free unlock grants the oldest claim;
     * cleared by every claim's admission. In the header's padding. */
    uint8_t take_turn;
    uint32_t watched;
    _Atomic uint64_t holders;
    /* Protected by this object's lock, including watch-list selection (which
     * additionally takes wf_watch_lock), and read only through
     * wf_shared_reservation and wf_shared_claims. With its low bit clear it
     * is the reservation: the one context the object's current notification
     * went to, which refuses newcomers only while that context's
     * guard_reserved is set; that owner remains live and retains this object
     * until its saved-target retry releases the hold. With the low bit set
     * it is the tail of the circular queue of claims (tail->next is the
     * head), and the tail keeps the reservation. One slot leaves the header
     * within WF_SHARED_STATE_OFFSET. No relaxed hint reads it outside the
     * lock. */
    uintptr_t arbiter;
    /* Circular queue: tail->next is the head. One pointer leaves room for
     * the fairness slot within WF_SHARED_STATE_OFFSET, with constant-time operations. */
    wf_context *waiting_tail;
    wf_watch_link *watching;
    /* The parked context an unlock handed the object to, until it resumes
     * and takes it. */
    _Atomic(wf_context *) granted;
    size_t pool_bytes;
} wf_shared;

/* The arbiter's low bit tells a claim tail from a reservation. Both are
 * read and changed under the object's lock. */
#define WF_SHARED_CLAIMS ((uintptr_t)1u)

/* The tail of the object's claims, NULL when none waits. */
static wf_shared_take_claim *wf_shared_claims(const wf_shared *shared) {
    return (shared->arbiter & WF_SHARED_CLAIMS) != 0u
        ? (wf_shared_take_claim *)(shared->arbiter & ~WF_SHARED_CLAIMS)
        : NULL;
}

/* The context the object's notification went to, NULL when none has it. */
static wf_context *wf_shared_reservation(const wf_shared *shared) {
    wf_shared_take_claim *tail = wf_shared_claims(shared);
    return tail != NULL ? tail->reservation : (wf_context *)shared->arbiter;
}

static void wf_shared_set_reservation(wf_shared *shared, wf_context *owner) {
    wf_shared_take_claim *tail = wf_shared_claims(shared);
    if (tail != NULL) {
        tail->reservation = owner;
    } else {
        shared->arbiter = (uintptr_t)owner;
    }
}

/* Makes `tail` the claim queue's tail, or ends the queue when NULL, moving
 * the reservation to wherever the slot now keeps it. */
static void wf_shared_set_claims(wf_shared *shared, wf_shared_take_claim *tail) {
    wf_context *owner = wf_shared_reservation(shared);
    if (tail != NULL) {
        tail->reservation = owner;
        shared->arbiter = (uintptr_t)tail | WF_SHARED_CLAIMS;
    } else {
        shared->arbiter = (uintptr_t)owner;
    }
}

/* Sources, watches and SharedRead views retain one ordinary shared object.
 * Guard-visible Bool storage is protected by its unit. Host waits observe
 * the atomic mirror, published in the same held false-to-true transition. */
typedef struct wf_cancel {
    union {
        wf_shared shared;
        unsigned char header[WF_SHARED_STATE_OFFSET];
    };
    uint8_t visible_fired;
    _Atomic unsigned fired;
} wf_cancel;
_Static_assert(offsetof(wf_cancel, visible_fired) == WF_SHARED_STATE_OFFSET,
               "CancelState.fired uses the ordinary shared-state address");
/* A never watch and each of its views retain this private unfired unit.
 * Permanent storage owns one reference, so every program handle uses
 * ordinary shared release without freeing the permanent unit. */
static wf_cancel wf_never_state = {
    .shared = { .handles = 1u, .lock = ATOMIC_FLAG_INIT }
};

/* A watch without a clock deadline uses the existing timer-slot fast exit
 * for cleanup: zero still means no wait bookkeeping at all. No heap entry
 * is allocated for this sentinel. */
#define WF_CANCEL_ONLY SIZE_MAX

struct wf_context {
    /* The frame the driver resumes when the context is chosen. */
    void *resume;
    /* The context's outermost frame, done when the context has finished. */
    void *root;
    wf_context *next;
    wf_context *previous;
    /* The record a parked or polling context waits on; NULL while it runs,
     * is ready, or waits for the contexts it started. */
    wf_completion_record *record;
    /* The starting activation's group: the count of its unfinished contexts
     * and the context waiting for it to reach zero. */
    uint64_t *group;
    /* The driver that last ran the context, where it is made ready: a parked
     * context waits on that driver's ring.  A ready context moves to a
     * driver that takes it. */
    struct wf_driver *driver;
    /* With no ring: the descriptor and events a context polling for
     * readiness waits on, and zero events otherwise. */
    int poll_descriptor;
    unsigned poll_events;
    /* The chain of parked contexts whose records hash alike. */
    wf_context *record_next;
    /* The frame arena: the chunk frames are taken from, and one emptied
     * chunk kept for the next call that needs more than the current one. */
    wf_context_chunk *arena;
    wf_context_chunk *spare;
    /* The pool block this record occupies, zero for the root's. */
    size_t pool_bytes;
    /* While the context waits for a shared object: how many unlocks woke it
     * to try again without its getting the object, which keeps its place at
     * the head of the object's queue and, at WF_SHARED_HANDOFF, makes the
     * next unlock hand it the object [WAIT-2]; whether it asked to write;
     * and whether an unlock handed it the object while it was parked. */
    uint32_t shared_woken;
    uint32_t shared_write;
    /* Written before queue insertion under the object's lock and read only
     * while queued under that same lock; retain native cancellation's
     * admission exemption when its update must park behind a holder. */
    uint32_t shared_exempt;
    _Atomic uint32_t shared_granted;
    /* Actual holds, including borrowed holds, but not a reservation that
     * an unlock handed us before we resume. Owned by the running context. */
    uint64_t shared_holds;
    /* At most one: a wake removes the watch from every unit. Published by
     * the watch lock for an early wake, or the run queue for a parked one;
     * consumed under this object's lock at release. Every write that wakes
     * watches also holds wf_watch_lock: a false retry can be notified on
     * another unit before releasing the original reservation. Admission
     * reads while running or queued, when no watch can newly publish
     * ownership to that context. */
    wf_shared *shared_turn;
    /* Only accessed under the reserved object's lock. An exempt writer may
     * set this while the owner runs: carry it along the finite sweep, then
     * restart once at the end so writes cannot lose an earlier notification
     * or continually reset the cursor before younger watches get a retry. */
    unsigned guard_rescan;
    /* Protected by the reserved object's lock; copied before publication
     * through wf_watch_lock/run queue, then carried unchanged on transfer.
     * The write's monotonic sample bounds the cohort: newly waiting
     * statements cannot extend an old sweep indefinitely. */
    uint64_t guard_cutoff;
    /* Whether the notification this context owns refuses newcomers: set when
     * it was given to a watch older than WF_GUARD_TURN_AGE_NS at the sweep's
     * clock sample. Protected like guard_cutoff. */
    unsigned guard_reserved;
#if WF_GUARD_COUNTERS
    /* Set at wake under wf_watch_lock, published by that lock for an early
     * wake or by the run queue for a parked one. Only the resumed context
     * consumes it, once, when it next registers a false guard. */
    unsigned guard_retry;
    /* First false registration records ordinary-object participation under
     * wf_watch_lock; wake reads it there. Table-only guards have no success
     * callback in this bridge, so false-repark attribution excludes them. */
    unsigned guard_has_object;
    /* Owned by the running context, consumed by its next actual park. */
    unsigned guard_false_retry;
    /* Diagnostic mark/sample state is owned only by the running context.
     * Publishing that context through the existing run-queue lock carries
     * these fields across suspension and driver migration; no writer of an
     * object or watch reads them. State 1 is unsampled, 2 awaits first entry,
     * and 3 retains the sampled start through every acquisition retry. */
    unsigned guard_acquire_mark;
    unsigned guard_acquire_phase;
    uint64_t guard_acquire_started;
    /* Hand-off latency: written by the installing releaser under the
     * object's lock and wf_watch_lock, read by this context under that
     * object's lock when it next takes it. Installations 1, 65, ... of
     * each context are sampled. */
    unsigned guard_handoff_mark;
    unsigned guard_handoff_phase;
    uint64_t guard_handoff_started;
#endif
    /* First false-guard registration of the current statement, retained
     * across retries, and zero before it waits or after it completes.
     * Only statements holding an ordinary object need an age: they release
     * such a hold on completion, which clears it. Table-only waits cannot
     * receive an object's notification. Published to writers under
     * wf_watch_lock. */
    uint64_t guard_started;
    /* The watch its running statement registered after a false guard and
     * has not parked yet, while that statement's releases write nothing;
     * and the watch `wf__shared_watch` registers for a guard that read only
     * the object. */
    wf_watch *watching;
    wf_watch shared_watch;
    /* While the context waits with a deadline [PRE-2]: the reading of the
     * monotonic clock at which its driver next looks at it, and its place in
     * that driver's deadline heap plus one; zero means no timer or watch,
     * and WF_CANCEL_ONLY means a watch without a heap entry. Before park,
     * timer_at preserves a watched call's original optional clock deadline. */
    uint64_t timer_at;
    size_t timer_slot;
    /* Intrusive watched-wait record, owned only by this driver.
     * Kept here so the native completion record remains 160 bytes. */
    wf_cancel *cancel;
    wf_context *cancel_next;
    wf_context **cancel_previous;
    /* A shared/guard/join wake may precede native unwind. Only that wait's
     * registration arms this gate; ordinary host waits are adopted after
     * unwind and need no gate RMW. */
    _Atomic unsigned wake_gate;
    /* Native-return ingress has its own linkage: an external wake may still
     * own the shared/guard/join linkage until adoption opens wake_gate. */
    wf_context *ingress_next;
    unsigned disposition;
    unsigned disposition_wake;
    /* The one host operation the context has pending. */
    union {
        unsigned char bytes[WF_CONTEXT_OPERATION_BYTES];
        uint64_t align[2];
    } operation;
    /* Cold diagnostic state follows every scheduler field. Only roster is
     * initialized at allocation; a child's first actual guard/join wait
     * initializes the rest before publication. Membership lasts until finish,
     * independent of wakes and driver migration. The root is registered once
     * at startup; its site stays NULL until its first guard/join wait, and a
     * report prints a NULL site as a native runtime site. */
    wf_context_roster *roster;
    wf_context *roster_next;
    wf_context **roster_previous;
    uint64_t identity;
    _Atomic(const char *) wait_site;
};
_Static_assert(ATOMIC_POINTER_LOCK_FREE == 2, "a wait-site store must not acquire a lock");
_Static_assert(
    WF_CONTEXT_OPERATION_BYTES >= sizeof(wf_completion_record),
    "a context's operation block must hold its completion record"
);

/* The group an activation keeps in its frame: two words the emitted code
 * zeroes at entry.  Word 1 holds a context pointer. */
_Static_assert(sizeof(uintptr_t) <= sizeof(uint64_t), "a group word holds a context");

/* Parked contexts are found by the address of their record. */
#ifndef WF_CONTEXT_RECORD_BUCKETS
#define WF_CONTEXT_RECORD_BUCKETS 4096u
#endif
/* The most drivers a program runs, whatever WF_DRIVERS asks for. */
#define WF_DRIVER_LIMIT 64u
#define WF_EXECUTOR_LIMIT (2u * WF_DRIVER_LIMIT)

/* One cache line per allocation-producing thread: the entry, context
 * executors and compute workers. Each registers once; these runtime pools
 * start at most their declared ceilings of threads during an execution.
 * Slots outlive threads, since a block may be freed on another driver.
 * A slot is single-writer. Relaxed atomic loads/stores permit concurrent
 * observation without an atomic read-modify-write on the allocation path.
 * Slots and the sum are modulo 2^64: a block taken on one driver and given
 * on another moves two slots in opposite directions without bound, but the
 * sum stays exact because the live total is below 2^63. A concurrent change
 * can make an unsynchronized sum read as a negative total, which is clamped
 * to zero. This is not a snapshot. */
#define WF_HEAP_COUNTERS (1u + WF_EXECUTOR_LIMIT + WF_SCHED_MAX_THREADS)
typedef struct {
    _Alignas(64) _Atomic uint64_t bytes;
} wf_heap_counter;
static wf_heap_counter wf_heap_counters[WF_HEAP_COUNTERS];
static _Atomic unsigned wf_heap_counter_count;
static _Thread_local wf_heap_counter *wf_heap_self;
static _Thread_local uint64_t wf_heap_local_bytes;

void wf__heap_change(int64_t change) {
    if (wf_heap_self == NULL) {
        unsigned index = atomic_fetch_add_explicit(
            &wf_heap_counter_count, 1u, memory_order_relaxed);
        if (index >= WF_HEAP_COUNTERS) {
            wf_bridge_fail("allocation thread exceeds the runtime thread inventory");
        }
        wf_heap_self = &wf_heap_counters[index];
    }
    wf_heap_local_bytes += (uint64_t)change;
    atomic_store_explicit(&wf_heap_self->bytes, wf_heap_local_bytes, memory_order_relaxed);
}

uint64_t wf__heap_in_use(void) {
    uint64_t bytes = (uint64_t)atomic_load_explicit(&wf_pool_live_bytes.bytes, memory_order_relaxed);
    /* Fixed storage also covers a slot still being registered, and retains
     * deltas from drivers that have stopped. */
    unsigned count = atomic_load_explicit(&wf_heap_counter_count, memory_order_relaxed);
    for (unsigned index = 0; index < count && index < WF_HEAP_COUNTERS; ++index) {
        bytes += atomic_load_explicit(&wf_heap_counters[index].bytes, memory_order_relaxed);
    }
#if defined(_WIN32)
    bytes += (uint64_t)wf__windows_registry_bytes();
#endif
    return bytes > (uint64_t)INT64_MAX ? 0 : bytes;
}

int wf__resident_bytes(uint64_t *bytes) {
#if defined(__linux__)
    /* statm reports current resident pages; ru_maxrss is a high-water mark.
     * Use a stack buffer and descriptor I/O, not stdio's allocated buffer. */
    char buffer[128];
    int descriptor = open("/proc/self/statm", O_RDONLY | O_CLOEXEC);
    ssize_t count;
    if (descriptor < 0) {
        return 0;
    }
    do {
        count = read(descriptor, buffer, sizeof(buffer) - 1u);
    } while (count < 0 && errno == EINTR);
    (void)close(descriptor);
    if (count <= 0) {
        return 0;
    }
    buffer[count] = 0;
    char *end;
    errno = 0;
    (void)strtoull(buffer, &end, 10);
    if (end == buffer || errno == ERANGE) {
        return 0;
    }
    char *resident = end;
    while (*resident == ' ' || *resident == '\t') {
        ++resident;
    }
    if (*resident < '0' || *resident > '9') {
        return 0;
    }
    unsigned long long pages = strtoull(resident, &end, 10);
    long page_bytes = sysconf(_SC_PAGESIZE);
    if (errno == ERANGE || (*end != ' ' && *end != '\t' && *end != '\n') ||
            page_bytes <= 0 || pages > UINT64_MAX / (uint64_t)page_bytes) {
        return 0;
    }
    *bytes = (uint64_t)pages * (uint64_t)page_bytes;
    return 1;
#elif defined(__APPLE__)
    mach_task_basic_info_data_t information;
    mach_msg_type_number_t count = MACH_TASK_BASIC_INFO_COUNT;
    if (task_info(mach_task_self(), MACH_TASK_BASIC_INFO,
            (task_info_t)&information, &count) != KERN_SUCCESS) {
        return 0;
    }
    *bytes = (uint64_t)information.resident_size;
    return 1;
#elif defined(_WIN32)
    PROCESS_MEMORY_COUNTERS information;
    if (!GetProcessMemoryInfo(GetCurrentProcess(), &information, sizeof(information))) {
        return 0;
    }
    *bytes = (uint64_t)information.WorkingSetSize;
    return 1;
#else
    (void)bytes;
    return 0;
#endif
}

/* One atomic word names an epoch, physical executor and service phase.
 * Borrow/PROBE restore the exact word they took; reassignment advances the
 * epoch and changes the executor. No independent identity read grants
 * ownership. YIELD is OUTSIDE with the monitor's request that the running
 * context suspend at its next waiting boundary: everything that accepts
 * OUTSIDE accepts it, and the next departure's word drops it. */
enum {
    WF_DRIVER_SERVICE, WF_DRIVER_OUTSIDE, WF_DRIVER_BORROWED_SERVICE,
    WF_DRIVER_PROBE, WF_DRIVER_RESERVED, WF_DRIVER_PARKED, WF_DRIVER_STOPPED,
    WF_DRIVER_YIELD
};
#define WF_DRIVER_PHASE_MASK UINT64_C(7)
#define WF_DRIVER_EXECUTOR_SHIFT 3u
#define WF_DRIVER_EXECUTOR_MASK UINT64_C(1016)
#define WF_DRIVER_EPOCH_STEP UINT64_C(1024)
_Static_assert(WF_EXECUTOR_LIMIT <= 128u, "executor identity fits the service token");

typedef struct wf_driver wf_driver;
struct wf_driver {
    _Atomic uint64_t service_token;
    /* Epoch plus executor, written only with SERVICE (or acquired RESERVED). */
    uint64_t departure;
    atomic_flag ingress_lock;
    wf_context *ingress_head;
    wf_context *ingress_tail;
    _Atomic unsigned ingress_count;
    /* The contexts ready to run here, which a driver with none may take
     * about half of, and their count, read without the lock as a hint. */
    atomic_flag run_lock;
    wf_context *run_head;
    wf_context *run_tail;
    _Atomic unsigned run_count;
    /* Set when this driver parks with nothing to run, and kept through its
     * later empty polls and waits until it is activated: by wf_run_take
     * before it dequeues, by wf_drivers_wake_one when picked to search, or by
     * wf_driver_acquire_reserved. */
    _Atomic unsigned idle;
    /* Set when a driver that made work ready woke this one to look for some. */
    _Atomic unsigned searcher;
    wf_context *parked;
    /* Next parked record to inspect in a bounded borrowed pass. Updated by
     * every unpark so it never retains a released context. */
    wf_context *borrow_cursor;
    unsigned borrow_victim;
    /* Contexts waiting for a descriptor's readiness, with no ring to wait
     * in; only a program with one driver has any. */
    wf_context *polling;
    size_t polling_count;
    wf_file_readiness polls[WF_FILE_READINESS_BATCH];
    wf_context *polled[WF_FILE_READINESS_BATCH];
    /* Parked contexts by the address of their record. A record published by
     * this driver's service owner wakes its context here at once; another
     * publisher's record is found by a pass over the parked contexts. */
    wf_context *by_record[WF_CONTEXT_RECORD_BUCKETS];
    uint64_t foreign_seen;
    /* The wake this driver parks on: the process's for driver 0, its own for
     * every other, whose ring's wake it is. */
    wf_completion_runtime *runtime;
    wf_completion_runtime own_runtime;
#if defined(__linux__)
    wf_linux_io_uring_adapter own_adapter;
#endif
    /* Stable logical role, independent of the physical executor. */
    unsigned index;
    size_t pool_bytes;
    /* Contexts resumed since this driver last looked for host completions. */
    unsigned runs_since_reap;
    /* Only the service owner touches the watched list. A firing thread
     * sets the pending flag before raising this driver's wake epoch. */
    wf_context *cancel_waits;
    _Atomic unsigned cancel_pending;
    /* The contexts parked or polling here with a deadline, as a binary heap
     * on `timer_at` in storage from the context pool, and the bytes that
     * storage was granted. Only the service owner touches them. */
    wf_context **timers;
    size_t timer_count;
    size_t timer_capacity;
    size_t timer_bytes;
    /* This driver's contexts parked on a host operation's record or polling a
     * descriptor: the waits a host outcome can end. Written only by its
     * service owner, and read atomically by the stuck-program detector. */
    _Atomic unsigned host_waits;
};

static wf_context wf_context_root;
struct wf_context_roster {
    atomic_flag lock;
    wf_context *head;
    uint64_t next_identity;
};
static wf_context_roster wf_contexts = { .lock = ATOMIC_FLAG_INIT };

static void wf_context_roster_add(wf_context *context) {
    wf_context_roster *roster = &wf_contexts;
    wf_spin_lock(&roster->lock);
    if (roster->next_identity == UINT64_MAX)
        wf_bridge_fail("context diagnostic identities exhausted");
    context->roster = roster;
    context->identity = roster->next_identity++;
    context->roster_next = roster->head;
    context->roster_previous = &roster->head;
    if (roster->head != NULL) roster->head->roster_previous = &context->roster_next;
    roster->head = context;
    wf_spin_unlock(&roster->lock);
}

static void wf_context_roster_remove(wf_context *context) {
    wf_context_roster *roster = context->roster;
    wf_spin_lock(&roster->lock);
    *context->roster_previous = context->roster_next;
    if (context->roster_next != NULL)
        context->roster_next->roster_previous = context->roster_previous;
    context->roster = NULL;
    wf_spin_unlock(&roster->lock);
}

/* Called only after an actual guard/join park has been selected. No reader
 * accesses an unregistered child's site: initialize it before publishing the
 * roster links, then use atomic stores for later waits. Descriptions have
 * module lifetime, never frame lifetime. A guard calls this under watch_lock;
 * neither roster traversal nor removal acquires watch_lock. */
static void wf_context_note_wait(wf_context *context, const char *site) {
    if (context->roster == NULL) {
        atomic_init(&context->wait_site, site);
        wf_context_roster_add(context);
    } else {
        atomic_store_explicit(&context->wait_site, site, memory_order_relaxed);
    }
}
/* Stable root role. The original physical executor coordinates teardown;
 * the root context and its role may both change executors. */
static wf_driver wf_driver_root;
/* Atomic, since a driver looking for a program that can take no step reads
 * every slot while the entry publishes the next driver. */
static _Atomic(wf_driver *) wf_drivers[WF_DRIVER_LIMIT];
static _Atomic unsigned wf_driver_count;
/* Selection is immutable once Inputs is constructed. The active count above
 * still publishes only initialized, started roles to scheduler readers. */
static unsigned wf_driver_selection_once;
static unsigned wf_driver_selected_count;
/* Attribution belongs to the driver doing the borrowing or stealing. Static
 * storage survives driver teardown for WF_SCHED_REPORT=2 at process exit.
 * Exceptional assistance/transfer paths increment these observational counters. */
typedef struct wf_driver_statistics {
    _Atomic uint64_t borrow_attempts;
    _Atomic uint64_t borrows;
    _Atomic uint64_t borrowed_sleeps;
    _Atomic uint64_t borrowed_terminals;
    _Atomic uint64_t stolen_contexts;
    _Atomic uint64_t reassignments;
    _Atomic uint64_t ingress_commits;
    _Atomic uint64_t reserve_misses;
    /* Runs the monitor asked to yield at their next waiting boundary. */
    _Atomic uint64_t yield_requests;
} wf_driver_statistics;
static wf_driver_statistics wf_driver_stats[WF_DRIVER_LIMIT];
static _Atomic unsigned wf_driver_stats_count;

static int wf_driver_report(unsigned index, char *buffer, size_t capacity) {
    if (buffer == NULL || capacity == 0u
        || index >= atomic_load_explicit(&wf_driver_stats_count, memory_order_acquire))
        return 0;
    const wf_driver_statistics *stats = &wf_driver_stats[index];
    int written = snprintf(buffer, capacity,
        "driver: index=%u borrow_attempts=%llu borrows=%llu borrowed_sleeps=%llu "
        "borrowed_terminals=%llu stolen_contexts=%llu reassignments=%llu "
        "ingress_commits=%llu reserve_misses=%llu yield_requests=%llu", index,
        (unsigned long long)atomic_load_explicit(&stats->borrow_attempts, memory_order_relaxed),
        (unsigned long long)atomic_load_explicit(&stats->borrows, memory_order_relaxed),
        (unsigned long long)atomic_load_explicit(&stats->borrowed_sleeps, memory_order_relaxed),
        (unsigned long long)atomic_load_explicit(&stats->borrowed_terminals, memory_order_relaxed),
        (unsigned long long)atomic_load_explicit(&stats->stolen_contexts, memory_order_relaxed),
        (unsigned long long)atomic_load_explicit(&stats->reassignments, memory_order_relaxed),
        (unsigned long long)atomic_load_explicit(&stats->ingress_commits, memory_order_relaxed),
        (unsigned long long)atomic_load_explicit(&stats->reserve_misses, memory_order_relaxed),
        (unsigned long long)atomic_load_explicit(&stats->yield_requests, memory_order_relaxed));
    return written > 0 && (size_t)written < capacity;
}

/* Reuse the scheduler's automatic-report setting and the existing ring
 * formatter. Print before ring shutdown; driver counters outlive their roles. */
static void wf_bridge_print_report(void) {
    unsigned long wanted = 0;
    if (!wf__sched_setting("WF_SCHED_REPORT", 2ul, &wanted) || wanted != 2u) return;
    /* A program that never started a second driver and never handed a role
     * over keeps its report to the compute line alone. */
    if (atomic_load_explicit(&wf_driver_stats_count, memory_order_acquire) < 2u) {
        const wf_driver_statistics *only = &wf_driver_stats[0];
        if (atomic_load_explicit(&only->reassignments, memory_order_relaxed) == 0u
            && atomic_load_explicit(&only->ingress_commits, memory_order_relaxed) == 0u
            && atomic_load_explicit(&only->reserve_misses, memory_order_relaxed) == 0u
            && atomic_load_explicit(&only->yield_requests, memory_order_relaxed) == 0u)
            return;
    }
    char buffer[512];
    for (unsigned index = 0; wf_driver_report(index, buffer, sizeof(buffer)); ++index)
        fprintf(stderr, "%s\n", buffer);
}

/* A new executor may already have captured a one-driver, unbounded wait.
 * Publish first, then advance its wake epoch and signal its wait endpoint:
 * either it sees the new count or its obsolete park is woken/rejected. Only
 * the Linux driver start calls it; the driver-service probe calls it on
 * every host. */
__attribute__((unused)) static inline void wf_driver_publish_started(wf_driver *driver) {
    atomic_store_explicit(&wf_driver_stats_count, driver->index + 1u, memory_order_release);
    atomic_store_explicit(&wf_driver_count, driver->index + 1u, memory_order_release);
    wf_completion_notify_target(driver->runtime);
}

static _Atomic unsigned wf_drivers_stopping;
static unsigned wf_drivers_once;
/* Submission role stays bound through a native invocation, even after its
 * service is reassigned. Map identity belongs to the physical executor. */
static _Thread_local wf_driver *wf_driver_self;
static _Thread_local wf_driver *wf_driver_service;
static _Thread_local unsigned wf_executor_index;
static _Thread_local uint64_t wf_context_outside;
static _Thread_local wf_context *wf_context_current;
/* External registrations commit their gate after unwind. A fairness-only
 * suspension has no external waiter and publishes directly after unwind. */
enum { WF_SUSPEND_NONE, WF_SUSPEND_EXTERNAL, WF_SUSPEND_FAIR };
static _Thread_local int wf_context_parked_away;
static _Atomic unsigned wf_context_root_done;
/* The context `wf__context_prepare` made and `wf__context_launch` starts. */
static _Thread_local wf_context *wf_context_prepared;
/* Started and not finished, on every driver; the root is not counted. */
static _Atomic uint64_t wf_context_live;
/* Threads inside `wf_drivers_notify_others`, which a helper thread enters
 * after it publishes a record. */
static _Atomic unsigned wf_drivers_notifying;
/* Publications made on any thread but the one running the published
 * record's context, counted after each one is published; each driver keeps
 * the count its last pass over its parked contexts saw. */
static _Atomic uint64_t wf_context_foreign_publications;

/* Drivers logically idle (parked with nothing to run, and kept so through
 * later empty polls until activated; see the driver's idle flag), and whether
 * one has been woken to look for work and has not looked yet: while one has,
 * no other is woken. */
static _Atomic unsigned wf_drivers_idle;
static _Atomic unsigned wf_drivers_searching;

/* What a driver looking for a program that can take no step reads before and
 * after its pass over the drivers [WAIT-2]: every change that pass could miss
 * is counted, a driver announcing idleness before it announces and one
 * leaving idleness, or a steal ending, after, and a steal under way is counted
 * while it moves contexts between two queues. */
static _Atomic uint64_t wf_drivers_changes;
static _Atomic unsigned wf_drivers_moving;
/* Physical executors, including displaced owners, retain their slot for the
 * process lifetime. Single-writer generations never reset on role changes.
 * SC stores/loads give the double collect one common order; release/acquire
 * alone does not supply the cross-slot snapshot argument. */
typedef struct {
    _Alignas(64) _Atomic uint64_t sequence;
} wf_invocation_slot;
_Static_assert(sizeof(wf_invocation_slot) == 64u, "one invocation slot per cache line");
static wf_invocation_slot wf_invocations[WF_EXECUTOR_LIMIT];

static void wf_invocation_begin(void) {
    if (wf_executor_index >= WF_EXECUTOR_LIMIT) wf_bridge_fail("invalid physical executor");
    wf_invocation_slot *slot = &wf_invocations[wf_executor_index];
    uint64_t sequence = atomic_load_explicit(&slot->sequence, memory_order_relaxed);
    if ((sequence & 1u) || sequence >= UINT64_MAX - 1u)
        wf_bridge_fail("invocation sequence exhausted or already active");
    atomic_store_explicit(&slot->sequence, sequence + 1u, memory_order_seq_cst);
}

static void wf_invocation_end(void) {
    wf_invocation_slot *slot = &wf_invocations[wf_executor_index];
    uint64_t sequence = atomic_load_explicit(&slot->sequence, memory_order_relaxed);
    atomic_store_explicit(&slot->sequence, sequence + 1u, memory_order_seq_cst);
}

static int wf_invocations_collect(uint64_t sequence[WF_EXECUTOR_LIMIT]) {
    for (unsigned i = 0; i < WF_EXECUTOR_LIMIT; ++i) {
        sequence[i] = atomic_load_explicit(&wf_invocations[i].sequence, memory_order_seq_cst);
        if (sequence[i] & 1u) return 0;
    }
    return 1;
}

static int wf_invocations_unchanged(const uint64_t sequence[WF_EXECUTOR_LIMIT]) {
    for (unsigned i = 0; i < WF_EXECUTOR_LIMIT; ++i)
        if (atomic_load_explicit(&wf_invocations[i].sequence, memory_order_seq_cst)
                != sequence[i]) return 0;
    return 1;
}

__attribute__((unused)) static int wf_invocations_active(void) {
    uint64_t sequence[WF_EXECUTOR_LIMIT];
    return !wf_invocations_collect(sequence) || !wf_invocations_unchanged(sequence);
}

/* Cold scheduler transactions only. wf_prim_wait supplies the native mutex;
 * its condition variable is unused. Never hold it over a clock, notification,
 * host operation, coroutine resume or park. Lock order is quiescence before
 * executor/run/ingress locks. The ordinary active-driver rotation skips it. */
static wf_prim_wait wf_quiescence;
static unsigned wf_quiescence_once;
static void wf_quiescence_init(void) {
    if (wf_prim_wait_init(&wf_quiescence)) wf_bridge_fail("cannot initialize scheduler quiescence");
}
static void wf_quiescence_lock(void) {
    wf__sched_once(&wf_quiescence_once, wf_quiescence_init);
    wf_prim_wait_lock(&wf_quiescence);
}
static void wf_quiescence_unlock(void) { wf_prim_wait_unlock(&wf_quiescence); }

static void wf_driver_activate_locked(wf_driver *driver) {
    if (atomic_exchange_explicit(&driver->idle, 0u, memory_order_seq_cst)) {
        atomic_fetch_sub_explicit(&wf_drivers_idle, 1u, memory_order_seq_cst);
        atomic_fetch_add_explicit(&wf_drivers_changes, 1u, memory_order_seq_cst);
    }
}

static void wf_driver_activate(wf_driver *driver) {
    if (!atomic_load_explicit(&driver->idle, memory_order_seq_cst)) return;
    wf_quiescence_lock();
    wf_driver_activate_locked(driver);
    wf_quiescence_unlock();
}

static void wf_driver_idle_locked(wf_driver *driver) {
    if (!atomic_load_explicit(&driver->idle, memory_order_seq_cst)) {
        atomic_fetch_add_explicit(&wf_drivers_changes, 1u, memory_order_seq_cst);
        atomic_store_explicit(&driver->idle, 1u, memory_order_seq_cst);
        atomic_fetch_add_explicit(&wf_drivers_idle, 1u, memory_order_seq_cst);
    }
}

typedef struct wf_executor {
    wf_prim_thread thread;
    wf_completion_runtime wake;
    /* Both fields below are protected by wf_executor_lock. */
    wf_driver *assignment;
    unsigned available;
    unsigned index;
    _Atomic unsigned ready;
    _Atomic unsigned exited;
} wf_executor;
static wf_executor wf_executors[WF_EXECUTOR_LIMIT];
static atomic_flag wf_executor_lock = ATOMIC_FLAG_INIT;
static unsigned wf_executor_count;
static wf_prim_thread wf_monitor_thread;
static wf_completion_runtime wf_monitor_wake;
static _Atomic unsigned wf_monitor_stopping, wf_monitor_exited;
static unsigned wf_monitor_started;

static uint64_t wf_driver_next_epoch(uint64_t token, unsigned executor) {
    uint64_t epoch = token & ~(WF_DRIVER_EPOCH_STEP - 1u);
    if (epoch > UINT64_MAX - WF_DRIVER_EPOCH_STEP)
        wf_bridge_fail("driver service epoch exhausted");
    return (epoch + WF_DRIVER_EPOCH_STEP)
        | ((uint64_t)executor << WF_DRIVER_EXECUTOR_SHIFT);
}

static uint64_t wf_driver_leave_service(wf_driver *driver) {
    driver->departure = wf_driver_next_epoch(driver->departure, wf_executor_index);
    uint64_t outside = driver->departure | WF_DRIVER_OUTSIDE;
    wf_driver_service = NULL;
    atomic_store_explicit(&driver->service_token, outside, memory_order_release);
    return outside;
}

/* OUTSIDE, or OUTSIDE with a yield request: a role no one services now. */
static int wf_driver_phase_outside(uint64_t token) {
    uint64_t phase = token & WF_DRIVER_PHASE_MASK;
    return phase == WF_DRIVER_OUTSIDE || phase == WF_DRIVER_YIELD;
}

/* Returns from the departure word or from its yield request, which the
 * return answers: service resumes with no request standing. */
static int wf_driver_try_return(wf_driver *driver, uint64_t outside) {
    uint64_t base = outside & ~WF_DRIVER_PHASE_MASK;
    uint64_t expected = outside;
    if (atomic_compare_exchange_strong_explicit(&driver->service_token, &expected,
            base | WF_DRIVER_SERVICE, memory_order_acquire, memory_order_relaxed)) return 1;
    expected = base | WF_DRIVER_YIELD;
    return atomic_compare_exchange_strong_explicit(&driver->service_token, &expected,
        base | WF_DRIVER_SERVICE, memory_order_acquire, memory_order_relaxed);
}

static int wf_driver_return_service(wf_driver *driver, uint64_t outside) {
    while (!wf_driver_try_return(driver, outside)) {
        /* A borrow/probe of this epoch is temporary. A reservation or newer
         * epoch is permanent loss; never read private state on that path. */
        uint64_t token = atomic_load_explicit(&driver->service_token, memory_order_relaxed);
        uint64_t phase = token & WF_DRIVER_PHASE_MASK;
        if ((token & ~WF_DRIVER_PHASE_MASK) != (outside & ~WF_DRIVER_PHASE_MASK)
            || (phase != WF_DRIVER_BORROWED_SERVICE && phase != WF_DRIVER_PROBE
                && !wf_driver_phase_outside(token))) return 0;
        wf_prim_yield();
    }
    wf_driver_service = driver;
    return 1;
}

static int wf_driver_try_borrow(wf_driver *victim, uint64_t *outside) {
    *outside = atomic_load_explicit(&victim->service_token, memory_order_relaxed);
    if (!wf_driver_phase_outside(*outside)) return 0;
    return atomic_compare_exchange_strong_explicit(
        &victim->service_token, outside,
        (*outside & ~WF_DRIVER_PHASE_MASK) | WF_DRIVER_BORROWED_SERVICE,
        memory_order_acquire, memory_order_relaxed);
}

static void wf_driver_release_borrow(wf_driver *victim, uint64_t outside) {
    atomic_store_explicit(&victim->service_token, outside, memory_order_release);
}

enum { WF_WAKE_NONE, WF_WAKE_ARMING, WF_WAKE_EARLY };

static void wf_context_arm_wake(wf_context *context) {
    atomic_store_explicit(&context->wake_gate, WF_WAKE_ARMING, memory_order_relaxed);
}

/* Appends a ready context to a driver's run queue. */
static void wf_run_push(wf_driver *driver, wf_context *context) {
    wf_spin_lock(&driver->run_lock);
    context->next = NULL;
    if (driver->run_tail != NULL) {
        driver->run_tail->next = context;
    } else {
        driver->run_head = context;
    }
    driver->run_tail = context;
    atomic_store_explicit(
        &driver->run_count,
        atomic_load_explicit(&driver->run_count, memory_order_relaxed) + 1u,
        memory_order_relaxed
    );
    wf_spin_unlock(&driver->run_lock);
}

static wf_context *wf_run_take(wf_driver *driver) {
    wf_context *context;
    if (atomic_load_explicit(&driver->run_count, memory_order_relaxed) == 0u) {
        return NULL;
    }
    /* The queue may change between the count and lock. Activation must
     * precede removing a context, even when an enqueue races this lookup. */
    wf_driver_activate(driver);
    wf_spin_lock(&driver->run_lock);
    context = driver->run_head;
    if (context != NULL) {
        driver->run_head = context->next;
        if (driver->run_head == NULL) {
            driver->run_tail = NULL;
        }
        context->next = NULL;
        atomic_store_explicit(
            &driver->run_count,
            atomic_load_explicit(&driver->run_count, memory_order_relaxed) - 1u,
            memory_order_relaxed
        );
    }
    wf_spin_unlock(&driver->run_lock);
    return context;
}

/* Wakes one parked driver to look for work, when some driver is parked and
 * none has been woken for that already. */
static void wf_drivers_wake_one(void) {
    if (!atomic_load_explicit(&wf_drivers_idle, memory_order_seq_cst)
        || atomic_load_explicit(&wf_drivers_searching, memory_order_seq_cst)) return;
    wf_driver *target = NULL;
    wf_quiescence_lock();
    if (!atomic_load_explicit(&wf_drivers_searching, memory_order_seq_cst)) {
        unsigned count = atomic_load_explicit(&wf_driver_count, memory_order_acquire);
        for (unsigned i = 0; i < count; ++i) {
            wf_driver *driver = atomic_load_explicit(&wf_drivers[i], memory_order_acquire);
            if (!driver || driver == wf_driver_service
                || !atomic_load_explicit(&driver->idle, memory_order_seq_cst)) continue;
            atomic_store_explicit(&wf_drivers_searching, 1u, memory_order_seq_cst);
            atomic_store_explicit(&driver->searcher, 1u, memory_order_seq_cst);
            wf_driver_activate_locked(driver);
            target = driver;
            break;
        }
    }
    wf_quiescence_unlock();
    if (target) wf_completion_notify_target(target->runtime);
}

/* Makes a context ready on the driver it last ran on, waking that driver
 * when it is another; with more ready here than this driver runs next, a
 * parked driver is woken to take some. */
static void wf_context_ready(wf_context *context) {
    unsigned gate = atomic_load_explicit(&context->wake_gate, memory_order_acquire);
    if (gate != WF_WAKE_NONE) {
        if (gate == WF_WAKE_EARLY || atomic_compare_exchange_strong_explicit(
                &context->wake_gate, &gate, WF_WAKE_EARLY,
                memory_order_acq_rel, memory_order_acquire)) {
            return;
        }
        /* Native unwind committed the registration first. Its release
         * orders the frame before this enqueue, and only this waker owns it. */
    }
    wf_driver *target = context->driver;
    wf_run_push(target, context);
    if (target != wf_driver_service) {
        /* The epoch rises after the queue holds the context, so a driver
         * that sampled the epoch before this either sees the context or
         * parks on a changed epoch, which returns at once. */
        wf_completion_notify_target(target->runtime);
    } else if (atomic_load_explicit(&target->run_count, memory_order_relaxed) > 1u) {
        wf_drivers_wake_one();
    }
}

static void wf_context_commit_wake(wf_context *context) {
    unsigned gate = atomic_exchange_explicit(
        &context->wake_gate, WF_WAKE_NONE, memory_order_acq_rel);
    if (gate == WF_WAKE_EARLY) wf_context_ready(context);
    /* Otherwise a waker can now enqueue and release it. No later access. */
}

/* [WAIT-2] one more wait the host, an object or a join answered without
 * suspending the running context. Drivers do not preempt, so a context whose
 * waits keep being answered at once, such as one polling an object for
 * another context's write, would otherwise hold its driver while other work
 * of that driver waits. The monitor asks such a run to yield by moving the
 * driver's word from OUTSIDE to YIELD (wf_monitor_watch); the context then
 * goes to the back of the run queue and answers 1, its frame suspends as for
 * any wait, and the driver services its host work before it resumes anyone
 * (wf_context_run). The ordinary path is one load and one comparison with
 * the word this run departed with. */
static int wf_context_pass(wf_context *self, void *frame) {
    wf_driver *driver = wf_driver_self;
    if (driver == NULL) return 0;
    /* Only legal waiting boundaries reach here, before any shared/keyed
     * hold or compute offer. Even an immediately answered wait hands back a
     * displaced invocation; a temporary borrow or probe does not force
     * suspension. */
    uint64_t token = atomic_load_explicit(&driver->service_token, memory_order_acquire);
    if (token == wf_context_outside) return 0;
    if ((token & ~WF_DRIVER_PHASE_MASK) == (wf_context_outside & ~WF_DRIVER_PHASE_MASK)
        && (token & WF_DRIVER_PHASE_MASK) != WF_DRIVER_YIELD) return 0;
    self->resume = frame;
    wf_context_parked_away = WF_SUSPEND_FAIR;
    return 1;
}

/* Moves about half of another driver's ready contexts here. A ready context has no
 * operation in flight, so it can run on any driver; it submits its next
 * operation to the ring of the driver that runs it.  Returns nonzero when it
 * moved one. */
static int wf_driver_steal(wf_driver *driver) {
    unsigned count = atomic_load_explicit(&wf_driver_count, memory_order_acquire);
    unsigned offset;
    unsigned self_index = 0;
    for (offset = 0; offset < count; offset++) {
        if (wf_drivers[offset] == driver) {
            self_index = offset;
        }
    }
    for (offset = 1; offset < count; offset++) {
        wf_driver *victim = wf_drivers[(self_index + offset) % count];
        wf_context *taken = NULL;
        wf_context *taken_tail = NULL;
        wf_context *context;
        unsigned available;
        unsigned wanted;
        unsigned moved = 0;
        if (victim == NULL || victim == driver) {
            continue;
        }
        available = atomic_load_explicit(&victim->run_count, memory_order_relaxed);
        if (available == 0u) {
            continue;
        }
        wf_quiescence_lock();
        atomic_fetch_add_explicit(&wf_drivers_moving, 1u, memory_order_seq_cst);
        wf_spin_lock(&victim->run_lock);
        available = atomic_load_explicit(&victim->run_count, memory_order_relaxed);
        wanted = (available + 1u) / 2u;
        context = victim->run_head;
        while (context != NULL && moved < wanted) {
            wf_context *next = context->next;
            victim->run_head = next;
            if (victim->run_tail == context) {
                victim->run_tail = NULL;
            }
            context->next = NULL;
            if (taken_tail != NULL) {
                taken_tail->next = context;
            } else {
                taken = context;
            }
            taken_tail = context;
            moved += 1u;
            context = next;
        }
        atomic_store_explicit(&victim->run_count, available - moved, memory_order_relaxed);
        wf_spin_unlock(&victim->run_lock);
        if (moved == 0u) {
            atomic_fetch_sub_explicit(&wf_drivers_moving, 1u, memory_order_seq_cst);
            wf_quiescence_unlock();
            continue;
        }
        atomic_fetch_add_explicit(&wf_driver_stats[driver->index].stolen_contexts,
            moved, memory_order_relaxed);
        while (taken != NULL) {
            wf_context *next = taken->next;
            taken->driver = driver;
            wf_run_push(driver, taken);
            taken = next;
        }
        atomic_fetch_add_explicit(&wf_drivers_changes, 1u, memory_order_seq_cst);
        atomic_fetch_sub_explicit(&wf_drivers_moving, 1u, memory_order_seq_cst);
        wf_quiescence_unlock();
        return 1;
    }
    return 0;
}

/* A driver woken to look for work has looked: another may be woken now,
 * and is when this one found work, since more may be waiting. */
static void wf_driver_end_search(wf_driver *driver, int found) {
    if (!atomic_load_explicit(&driver->searcher, memory_order_seq_cst)) return;
    wf_quiescence_lock();
    unsigned claimed = atomic_exchange_explicit(&driver->searcher, 0u, memory_order_seq_cst);
    if (claimed) atomic_store_explicit(&wf_drivers_searching, 0u, memory_order_seq_cst);
    wf_quiescence_unlock();
    if (claimed && found) wf_drivers_wake_one();
}

static void wf_context_link(wf_context **list, wf_context *context) {
    context->previous = NULL;
    context->next = *list;
    if (*list != NULL) {
        (*list)->previous = context;
    }
    *list = context;
}

static void wf_context_unlink(wf_context **list, wf_context *context) {
    if (context->previous != NULL) {
        context->previous->next = context->next;
    } else {
        *list = context->next;
    }
    if (context->next != NULL) {
        context->next->previous = context->previous;
    }
    context->next = NULL;
    context->previous = NULL;
}

static size_t wf_context_record_bucket(const wf_completion_record *record) {
    uint64_t key = (uint64_t)(uintptr_t)record;
    key = (key >> 3) * UINT64_C(0x9e3779b97f4a7c15);
    return (size_t)(key >> 52) % WF_CONTEXT_RECORD_BUCKETS;
}

static void wf_timer_remove(wf_driver *driver, wf_context *context);

static void wf_cancel_unlink(wf_context *context) {
    if (context->cancel == NULL) return;
    *context->cancel_previous = context->cancel_next;
    if (context->cancel_next != NULL)
        context->cancel_next->cancel_previous = context->cancel_previous;
    context->cancel = NULL;
    context->cancel_next = NULL;
    context->cancel_previous = NULL;
}

static void wf_context_park(wf_driver *driver, wf_context *context) {
    size_t bucket = wf_context_record_bucket(context->record);
    atomic_store_explicit(
        &driver->host_waits,
        atomic_load_explicit(&driver->host_waits, memory_order_relaxed) + 1u,
        memory_order_relaxed
    );
    wf_context_link(&driver->parked, context);
    context->record_next = driver->by_record[bucket];
    driver->by_record[bucket] = context;
}

static void wf_context_unpark(wf_driver *driver, wf_context *context) {
    wf_context **link = &driver->by_record[wf_context_record_bucket(context->record)];
    wf_timer_remove(driver, context);
    while (*link != NULL && *link != context) {
        link = &(*link)->record_next;
    }
    if (*link == context) {
        *link = context->record_next;
    }
    context->record_next = NULL;
    if (driver->borrow_cursor == context) driver->borrow_cursor = context->next;
    wf_context_unlink(&driver->parked, context);
}

/* One of this driver's host waits has ended. Ordinary service has already
 * queued the context, published by this release; borrowed service keeps the
 * moving counter raised until every detached context is queued. */
static void wf_context_host_wait_ended(wf_driver *driver) {
    atomic_store_explicit(
        &driver->host_waits,
        atomic_load_explicit(&driver->host_waits, memory_order_relaxed) - 1u,
        memory_order_release
    );
}

/* ------------------------------------------------------------ deadlines */

/* Each driver keeps the contexts waiting on it with a deadline [PRE-2] in a
 * binary heap on the instant it next looks at them, so its earliest one
 * bounds every wait for the host and a reap looks at one entry. */
static int wf_timer_before(const wf_context *left, const wf_context *right) {
    return left->timer_at < right->timer_at;
}

static void wf_timer_place(wf_driver *driver, size_t index, wf_context *context) {
    driver->timers[index] = context;
    context->timer_slot = index + 1u;
}

static void wf_timer_sift(wf_driver *driver, size_t index) {
    wf_context *moving = driver->timers[index];
    while (index > 0) {
        size_t parent = (index - 1u) / 2u;
        if (!wf_timer_before(moving, driver->timers[parent])) break;
        wf_timer_place(driver, index, driver->timers[parent]);
        index = parent;
    }
    for (;;) {
        size_t child = index * 2u + 1u;
        if (child >= driver->timer_count) break;
        if (child + 1u < driver->timer_count
            && wf_timer_before(driver->timers[child + 1u], driver->timers[child])) {
            child += 1u;
        }
        if (!wf_timer_before(driver->timers[child], moving)) break;
        wf_timer_place(driver, index, driver->timers[child]);
        index = child;
    }
    wf_timer_place(driver, index, moving);
}

static void wf_timer_insert(wf_driver *driver, wf_context *context, uint64_t at) {
    if (driver->timer_count == driver->timer_capacity) {
        size_t capacity = driver->timer_capacity == 0 ? 64u : driver->timer_capacity * 2u;
        size_t granted;
        wf_context **grown = (wf_context **)wf_pool_take(capacity * sizeof(*grown), &granted);
        if (driver->timer_count != 0) {
            memcpy(grown, driver->timers, driver->timer_count * sizeof(*grown));
        }
        if (driver->timers != NULL) {
            wf_pool_give(driver->timers, driver->timer_bytes);
        }
        driver->timers = grown;
        driver->timer_bytes = granted;
        driver->timer_capacity = granted / sizeof(*grown);
    }
    context->timer_at = at;
    wf_timer_place(driver, driver->timer_count, context);
    driver->timer_count += 1u;
    wf_timer_sift(driver, driver->timer_count - 1u);
}

static void wf_timer_remove(wf_driver *driver, wf_context *context) {
    size_t index;
    if (context->timer_slot == 0) return;
    index = context->timer_slot - 1u;
    wf_cancel_unlink(context);
    context->timer_slot = 0;
    if (index == WF_CANCEL_ONLY - 1u) return;
    driver->timer_count -= 1u;
    if (index != driver->timer_count) {
        wf_timer_place(driver, index, driver->timers[driver->timer_count]);
        wf_timer_sift(driver, index);
    }
}

/* How long this driver may wait for the host before its earliest deadline,
 * in milliseconds rounded up, UINT32_MAX when it has none. */
static uint32_t wf_timer_wait_ms(const wf_driver *driver) {
    uint64_t now;
    uint64_t at;
    uint64_t milliseconds;
    if (driver->timer_count == 0) return UINT32_MAX;
    now = wf_file_monotonic_ns();
    at = driver->timers[0]->timer_at;
    if (at <= now) return 0;
    milliseconds = (at - now + 999999u) / 1000000u;
    return milliseconds >= UINT32_MAX ? UINT32_MAX - 1u : (uint32_t)milliseconds;
}

/* A context whose descriptor the host reported ready makes its operation now:
 * a transfer is retried without waiting until the host takes it, and an
 * accept is made once its listener is readable.  Returns nonzero when the
 * record is complete and the context can run. */
static int wf_context_readiness_answered(wf_context *context) {
    wf_completion_record *record = context->record;
    if (record->request.kind == WF_FILE_SOCKET_ACCEPT) {
        wf_bridge_execute_here(record);
        return 1;
    }
    return wf_bridge_transfer_now(record);
}

/* Polls the descriptors of the contexts waiting on readiness, at most one
 * batch of them, and makes every one whose operation the host then answers
 * ready to run.  timeout_ms bounds the wait; negative waits until one is
 * ready.  Returns nonzero when it moved one. */
static int wf_context_poll(wf_driver *driver, int timeout_ms) {
    size_t count = 0;
    size_t index;
    int answered;
    int moved = 0;
    wf_context *context = driver->polling;
    while (context != NULL && count < WF_FILE_READINESS_BATCH) {
        driver->polls[count].descriptor = context->poll_descriptor;
        driver->polls[count].events = context->poll_events;
        driver->polls[count].ready = 0;
        driver->polled[count] = context;
        count += 1;
        context = context->next;
    }
    if (count == 0) {
        return 0;
    }
    /* A batch that leaves contexts unpolled must not wait: those are polled
     * after the ones this batch finds ready rotate out of the list. */
    if (context != NULL) {
        timeout_ms = 0;
    }
    answered = wf_file_wait_readiness(driver->polls, count, timeout_ms);
    if (answered < 0) {
        wf_bridge_fail("a context could not wait for a descriptor's readiness");
    }
    for (index = 0; index < count; index++) {
        if (driver->polls[index].ready != 0) {
            wf_context *ready = driver->polled[index];
            if (!wf_context_readiness_answered(ready)) {
                continue;
            }
            wf_context_unlink(&driver->polling, ready);
            driver->polling_count -= 1u;
            wf_timer_remove(driver, ready);
            ready->poll_events = 0;
            ready->record = NULL;
            wf_context_ready(ready);
            wf_context_host_wait_ended(driver);
            moved = 1;
        }
    }
    return moved || answered > 0;
}

/* Every driver but this thread's is told to look over its parked contexts. */
static void wf_drivers_notify_others(void) {
    unsigned count;
    unsigned index;
    /* Counted before the driver count is read, so that `wf_drivers_end`,
     * which lowers the count and then waits for this to reach zero, never
     * releases a driver a helper thread is still notifying. */
    atomic_fetch_add_explicit(&wf_drivers_notifying, 1u, memory_order_seq_cst);
    count = atomic_load_explicit(&wf_driver_count, memory_order_seq_cst);
    for (index = 0; index < count; index++) {
        wf_driver *driver = wf_drivers[index];
        if (driver != NULL && driver != wf_driver_service) {
            wf_completion_notify_target(driver->runtime);
        }
    }
    atomic_fetch_sub_explicit(&wf_drivers_notifying, 1u, memory_order_seq_cst);
}

void *wf__cancel_new(void) {
    wf_cancel *source = wf__shared_new(sizeof(*source) - WF_SHARED_STATE_OFFSET);
    source->visible_fired = 0u;
    atomic_init(&source->fired, 0u);
    return source;
}

void *wf__cancel_never(void) {
    wf__shared_share(&wf_never_state);
    return &wf_never_state;
}

/* Keep never watches on the existing unbounded/deadline-only host path.
 * This translation affects wait registration, not ownership or release. */
void *wf__cancel_wait_state(void *state) {
    return state == &wf_never_state ? NULL : state;
}

/* The waiting call's start selects the ordinary resumable acquisition path.
 * Its finish runs while that unit is held, and releases before returning. */
void wf__cancel_fire_held(void *opaque) {
    wf_cancel *source = opaque;
    source->visible_fired = 1u;
    unsigned fired = atomic_exchange_explicit(&source->fired, 1u, memory_order_acq_rel);
    wf__shared_unlock(source, 1u);
    if (fired) return;
    atomic_fetch_add_explicit(&wf_drivers_notifying, 1u, memory_order_seq_cst);
    unsigned count = atomic_load_explicit(&wf_driver_count, memory_order_seq_cst);
    for (unsigned index = 0; index < count; ++index) {
        wf_driver *driver = atomic_load_explicit(&wf_drivers[index], memory_order_seq_cst);
        if (driver != NULL) {
            /* Chain concurrent firings: overwriting a release store with
             * another store could hide the first source's publication from
             * the scan that consumes the second. The RMW acquires it and
             * republishes both sources before this driver's wake. */
            (void)atomic_exchange_explicit(&driver->cancel_pending, 1u,
                                           memory_order_acq_rel);
            wf_completion_notify_target(driver->runtime);
        }
    }
    atomic_fetch_sub_explicit(&wf_drivers_notifying, 1u, memory_order_seq_cst);
}

/* Wakes the context parked on a record this thread just published: at once
 * when it is this driver's, and otherwise, unless it is the running
 * context's own, by counting a publication every driver's next pass over its
 * parked contexts looks for. */
static int wf_context_record_published(const wf_completion_record *record) {
    /* Only compare the address: DONE was the publisher's last record touch.
     * The running context is never in private service lists. */
    if (wf_context_current != NULL
        && (const void *)record == (const void *)wf_context_current->operation.bytes) {
        return 1;
    }
    wf_driver *driver = wf_driver_service;
    wf_context *context = NULL;
    if (driver != NULL) {
        context = driver->by_record[wf_context_record_bucket(record)];
        while (context != NULL && context->record != record) {
            context = context->record_next;
        }
    }
    if (context != NULL) {
        wf_context_unpark(driver, context);
        context->record = NULL;
        wf_context_ready(context);
        wf_context_host_wait_ended(driver);
        return 1;
    }
    atomic_fetch_add_explicit(&wf_context_foreign_publications, 1, memory_order_release);
    wf_drivers_notify_others();
    return 0;
}

/* Moves every parked context of this driver whose record is done to the
 * ready queue, once another thread has published since the last pass;
 * records this thread publishes wake their contexts as they are published.
 * Returns nonzero when it moved one. */
static int wf_context_harvest(wf_driver *driver) {
    int moved = 0;
    wf_context *context = driver->parked;
    uint64_t foreign = atomic_load_explicit(
        &wf_context_foreign_publications,
        memory_order_acquire
    );
    if (foreign == driver->foreign_seen) {
        return 0;
    }
    driver->foreign_seen = foreign;
    while (context != NULL) {
        wf_context *next = context->next;
        if (wf_bridge_record_state(context->record) == WF_COMPLETION_DONE) {
            wf_context_unpark(driver, context);
            context->record = NULL;
            wf_context_ready(context);
            wf_context_host_wait_ended(driver);
            moved = 1;
        }
        context = next;
    }
    return moved;
}

static size_t wf_context_chunk_granted(const wf_context_chunk *chunk) {
    return WF_CONTEXT_CHUNK_HEADER + chunk->capacity;
}

static void *wf_context_allocate(wf_context *context, uint64_t bytes) {
    wf_context_chunk *chunk = context->arena;
    size_t rounded;
    void *frame;
    if (bytes > SIZE_MAX / 4u) {
        wf_context_exhausted();
    }
    rounded = ((size_t)bytes + 15u) / 16u * 16u;
    if (chunk == NULL || chunk->capacity - chunk->used < rounded) {
        size_t wanted = rounded + WF_CONTEXT_CHUNK_SLACK;
        wf_context_chunk *fresh = context->spare;
        if (chunk == NULL && rounded <= WF_CONTEXT_FIRST_CHUNK - WF_CONTEXT_CHUNK_HEADER) {
            wanted = WF_CONTEXT_FIRST_CHUNK - WF_CONTEXT_CHUNK_HEADER;
        }
        context->spare = NULL;
        if (fresh == NULL || fresh->capacity < rounded) {
            size_t granted;
            if (fresh != NULL) {
                wf_pool_give_block(fresh, wf_context_chunk_granted(fresh), 0);
            }
            fresh = (wf_context_chunk *)wf_pool_take_block(WF_CONTEXT_CHUNK_HEADER + wanted, &granted, 0);
            fresh->capacity = granted - WF_CONTEXT_CHUNK_HEADER;
            WF_POOL_POISON((unsigned char *)fresh + WF_CONTEXT_CHUNK_HEADER, fresh->capacity);
        }
        fresh->used = 0;
        fresh->previous = chunk;
        context->arena = fresh;
        /* Count a frame chunk only while it belongs to the active arena. */
        wf__heap_change((int64_t)wf_context_chunk_granted(fresh));
        chunk = fresh;
    }
    frame = (unsigned char *)chunk + WF_CONTEXT_CHUNK_HEADER + chunk->used;
    chunk->used += rounded;
    WF_POOL_UNPOISON(frame, (size_t)bytes);
    return frame;
}

static void wf_context_release(wf_context *context, void *frame) {
    wf_context_chunk *chunk = context->arena;
    unsigned char *base;
    if (chunk == NULL) {
        wf_bridge_fail("a frame was released from a context with no frames");
    }
    base = (unsigned char *)chunk + WF_CONTEXT_CHUNK_HEADER;
    if ((unsigned char *)frame < base || (unsigned char *)frame >= base + chunk->used) {
        wf_bridge_fail("a frame was released out of order");
    }
    WF_POOL_POISON(frame, (size_t)(base + chunk->used - (unsigned char *)frame));
    chunk->used = (size_t)((unsigned char *)frame - base);
    if (chunk->used == 0 && chunk->previous != NULL) {
        context->arena = chunk->previous;
        if (context->spare != NULL) {
            wf_pool_give_block(context->spare, wf_context_chunk_granted(context->spare), 0);
        }
        context->spare = chunk;
        wf__heap_change(-(int64_t)wf_context_chunk_granted(chunk));
    }
}

static void wf_context_release_arena(wf_context *context) {
    while (context->arena != NULL) {
        wf_context_chunk *chunk = context->arena;
        size_t granted = wf_context_chunk_granted(chunk);
        context->arena = chunk->previous;
        wf__heap_change(-(int64_t)granted);
        wf_pool_give_block(chunk, granted, 0);
    }
    if (context->spare != NULL) {
        wf_pool_give_block(context->spare, wf_context_chunk_granted(context->spare), 0);
    }
    context->spare = NULL;
}

void *wf__context_frame_allocate(uint64_t bytes) {
    if (wf_context_current == NULL) {
        wf_bridge_fail("a waiting function was entered outside every context");
    }
    return wf_context_allocate(wf_context_current, bytes);
}

void wf__context_frame_release(void *frame) {
    if (wf_context_current == NULL) {
        wf_bridge_fail("a waiting function's frame was released outside every context");
    }
    wf_context_release(wf_context_current, frame);
}

void *wf__context_operation(void) {
    if (wf_context_current == NULL) {
        wf_bridge_fail("a host operation waited outside every context");
    }
    return wf_context_current->operation.bytes;
}

/* The frame's operation did not complete in its start.  One that completes
 * without suspending the context is counted as such a wait [WAIT-2].  A
 * readiness-routed
 * socket operation is made here when the host answers it without waiting,
 * and otherwise waits for its descriptor; an operation with no ring and no
 * readiness form is made here; every other one parks the context on its
 * record, on the driver running it. */
/* A context that has just parked or begun polling on a record with a
 * deadline enters its driver's heap, which ends the wait at that instant. */
static void wf_context_arm_deadline(wf_driver *driver, wf_context *self,
                                    wf_completion_record *record) {
    uint64_t deadline = atomic_load_explicit(&record->deadline, memory_order_relaxed);
    if (deadline != 0 && deadline != WF_COMPLETION_DEADLINE_FIRED) {
        /* A watched helper has a nonzero internal bound so it cannot run
         * on the waiting driver and Windows accept stays interruptible.
         * Its original clock bound, possibly zero, is saved before submit. */
        if (self->cancel != NULL) deadline = self->timer_at;
        if (deadline != 0) wf_timer_insert(driver, self, deadline);
    }
}

/* Adopt only after wf__coro_resume returned and SERVICE was reacquired.
 * Until then the running context owns just its wait intent: no borrower can
 * see it through the heap, cancellation list, readiness list or record hash. */
static void wf_context_adopt_wait(wf_driver *driver, wf_context *self) {
    wf_completion_record *record = self->record;
    if (wf_bridge_record_state(record) == WF_COMPLETION_DONE) {
        self->record = NULL;
        self->cancel = NULL;
        self->poll_events = 0;
        wf_context_ready(self);
        return;
    }
    if (self->cancel != NULL) {
        self->cancel_next = driver->cancel_waits;
        self->cancel_previous = &driver->cancel_waits;
        if (self->cancel_next != NULL) self->cancel_next->cancel_previous = &self->cancel_next;
        driver->cancel_waits = self;
        self->timer_slot = WF_CANCEL_ONLY;
        /* A fire before registration may already have had its pending bit
         * consumed. A later fire sets it itself; neither window loses it. */
        if (atomic_load_explicit(&self->cancel->fired, memory_order_acquire)) {
            (void)atomic_exchange_explicit(&driver->cancel_pending, 1u, memory_order_acq_rel);
        }
    }
    if (self->poll_events != 0) {
        atomic_fetch_add_explicit(&driver->host_waits, 1u, memory_order_relaxed);
        wf_context_link(&driver->polling, self);
        driver->polling_count += 1u;
    } else {
        wf_context_park(driver, self);
    }
    wf_context_arm_deadline(driver, self, record);
    /* Host completion can precede registration too. No publication counter
     * snapshot is sufficient to replace this recheck. Readiness has no
     * external publisher; its record is owned by service. */
    if (self->poll_events == 0
        && wf_bridge_record_state(record) == WF_COMPLETION_DONE) {
        wf_context_unpark(driver, self);
        self->record = NULL;
        wf_context_ready(self);
        wf_context_host_wait_ended(driver);
    }
}

/* A native waiting body may acquire one ordinary shared unit. Start returns
 * 3 so its emitted continuation retries after each wake, just like an atomic
 * acquisition; finish receives the hold and must release it without waiting.
 * This record is never submitted to a host adapter or linked as a host wait. */
int wf__shared_start(void *object, void *operation) {
    wf_completion_record *record = operation;
    record->route = WF_COMPLETION_ROUTE_SHARED;
    record->request.operation.shared = object;
    return 3;
}

static int wf_shared_acquire_as(void *object, uint32_t write, void *frame, int exempt);

int wf__context_wait(void *operation, void *frame) {
    wf_context *self = wf_context_current;
    wf_driver *driver = wf_driver_self;
    wf_completion_record *record = (wf_completion_record *)operation;
    if (self == NULL || frame == NULL || driver == NULL) {
        wf_bridge_fail("a host operation waited outside every context");
    }
    if (record->route == WF_COMPLETION_ROUTE_SHARED) {
        return wf_shared_acquire_as(record->request.operation.shared, 1u, frame, 1);
    }
    if (record->route == WF_COMPLETION_ROUTE_READINESS) {
        const wf_file_request *request = &record->request;
        switch (request->kind) {
            case WF_FILE_SOCKET_RECEIVE:
                if (wf_bridge_transfer_now(record)) return wf_context_pass(self, frame);
                self->poll_descriptor = request->operation.receive.descriptor;
                self->poll_events = WF_FILE_READABLE;
                break;
            case WF_FILE_SOCKET_SEND:
                if (wf_bridge_transfer_now(record)) return wf_context_pass(self, frame);
                self->poll_descriptor = request->operation.send.descriptor;
                self->poll_events = WF_FILE_WRITABLE;
                break;
            case WF_FILE_SOCKET_ACCEPT:
                self->poll_descriptor = request->operation.accept.descriptor;
                self->poll_events = WF_FILE_READABLE;
                break;
            default:
                wf_bridge_execute_here(record);
                return wf_context_pass(self, frame);
        }
        self->record = record;
        self->resume = frame;
        return 1;
    }
    if (wf_bridge_record_state(record) == WF_COMPLETION_DONE) {
        self->cancel = NULL;
        return wf_context_pass(self, frame);
    }
    self->record = record;
    self->resume = frame;
    return 1;
}

/* A host operation its start answered, with its result written or its
 * record complete: one more wait that did not suspend, which may make the
 * running context yield. It reads no record, so a target whose submissions
 * complete in their start needs nothing of it. */
int wf__context_pass(void *frame) {
    wf_context *self = wf_context_current;
    if (self == NULL || frame == NULL) {
        return 0;
    }
    return wf_context_pass(self, frame);
}

/* [WAIT-3] reserves a new context and returns the block its call's arguments
 * are stored in; `wf__context_launch` starts it.  No source outcome can
 * refuse a start, so memory the host will not reserve ends the program. */
void *wf__context_prepare(uint64_t bytes) {
    wf_context *context;
    if (wf_context_prepared != NULL) {
        wf_bridge_fail("a context was prepared while another waited to start");
    }
    {
        size_t granted;
        context = (wf_context *)wf_pool_take(sizeof(*context), &granted);
        /* Leave cold diagnostic fields untouched until the first real wait. */
        memset(context, 0, offsetof(wf_context, roster_next));
        context->pool_bytes = granted;
    }
    wf_context_prepared = context;
    return wf_context_allocate(context, bytes);
}

static void wf_drivers_begin(void);

/* The first context other than the root makes every operation the ring does
 * not carry a helper's: a scheduler thread inside a pipe's read or write or a
 * connect would stop every context it runs, the peer the operation waits on
 * among them [WAIT-2].  The pool may
 * then grow to the bridge's ceiling even beside a ready ring, whose default
 * pool is empty, and past it while every helper is inside a wait on a peer
 * (`wf_file_adapter_hold_for_contexts`); a written WF_IO_HELPERS keeps its
 * pinned count, and a pinned zero keeps the waiting thread as the queue's
 * engine, as it asks. */
static unsigned wf_bridge_contexts_once;
static void wf_bridge_hold_for_contexts(void) {
    int pinned;
    if (!wf_bridge_ensure_file()) {
        return;
    }
    pinned = atomic_load_explicit(&wf_bridge_helpers_pinned, memory_order_relaxed) != 0;
    if (!pinned) {
        (void)wf_file_adapter_set_helper_cap(&wf_bridge_adapter, WF_BRIDGE_MAX_HELPERS);
    }
    (void)wf_file_adapter_hold_for_contexts(&wf_bridge_adapter, !pinned);
}

/* A group's count while the last context to finish takes its waiter. The
 * finisher touches the group only until it stores zero, because once the
 * count reads zero the starting activation may leave and release the frame
 * the group lives in. */
#define WF_GROUP_CLOSING UINT64_MAX

/* Counts one more context in the group, after the last of the ones before
 * it has finished closing, whose store of zero would otherwise erase it. */
static void wf_group_add(uint64_t *group) {
    uint64_t count = __atomic_load_n(&group[0], __ATOMIC_ACQUIRE);
    for (;;) {
        if (count == WF_GROUP_CLOSING) {
            wf_prim_spin_hint();
            count = __atomic_load_n(&group[0], __ATOMIC_ACQUIRE);
            continue;
        }
        if (__atomic_compare_exchange_n(
                &group[0], &count, count + 1u, 0, __ATOMIC_SEQ_CST, __ATOMIC_ACQUIRE)) {
            return;
        }
    }
}

/* Starts the prepared context: its outermost frame is made here, in the new
 * context, so its arena holds it; the context joins the starting
 * activation's group and is made ready on the starter's driver, where it
 * waits its turn behind the ready contexts unless a parked driver takes it
 * first, while the starter continues with its next statement.  The first
 * start begins the other drivers. */
void wf__context_launch(uint64_t *group, void *arguments, void *(*start)(void *arguments)) {
    wf_context *context = wf_context_prepared;
    wf_context *starter = wf_context_current;
    void *frame;
    if (group == NULL || arguments == NULL || start == NULL || context == NULL
        || starter == NULL || wf_driver_self == NULL) {
        wf_bridge_fail("a context was started without its group, arguments or call");
    }
    wf_context_prepared = NULL;
    wf_context_current = context;
    frame = start(arguments);
    wf_context_current = starter;
    if (frame == NULL) {
        wf_bridge_fail("a started context has no frame");
    }
    context->root = frame;
    context->resume = frame;
    context->group = group;
    context->driver = wf_driver_self;
    wf__sched_once(&wf_drivers_once, wf_drivers_begin);
    wf__sched_once(&wf_bridge_contexts_once, wf_bridge_hold_for_contexts);
    wf_group_add(group);
    atomic_fetch_add_explicit(&wf_context_live, 1u, memory_order_relaxed);
    wf_context_ready(context);
}


/* Returns zero when every context the group counts has finished, and
 * otherwise records the running context as the group's waiter and returns
 * nonzero, after which its frame suspends until the last one finishes. */
int wf__context_join_wait(uint64_t *group, void *frame, const char *site) {
    wf_context *self = wf_context_current;
    uint64_t count;
    for (;;) {
        count = __atomic_load_n(&group[0], __ATOMIC_ACQUIRE);
        if (count == 0u) {
            return self != NULL && frame != NULL ? wf_context_pass(self, frame) : 0;
        }
        if (count != WF_GROUP_CLOSING) {
            break;
        }
        wf_prim_spin_hint();
    }
    if (self == NULL || frame == NULL) {
        wf_bridge_fail("a join waited outside every context");
    }
    self->resume = frame;
    wf_context_parked_away = WF_SUSPEND_EXTERNAL;
    wf_context_arm_wake(self);
    __atomic_store_n(&group[1], (uint64_t)(uintptr_t)self, __ATOMIC_SEQ_CST);
    for (;;) {
        count = __atomic_load_n(&group[0], __ATOMIC_SEQ_CST);
        if (count != WF_GROUP_CLOSING) {
            break;
        }
        wf_prim_spin_hint();
    }
    if (count == 0u) {
        uint64_t expected = (uint64_t)(uintptr_t)self;
        if (__atomic_compare_exchange_n(
                &group[1], &expected, 0u, 0, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST)) {
            self->resume = NULL;
            wf_context_parked_away = WF_SUSPEND_NONE;
            atomic_store_explicit(&self->wake_gate, WF_WAKE_NONE, memory_order_relaxed);
            return 0;
        }
        /* The last context took this waiter and wakes it. */
    }
    wf_context_note_wait(self, site);
    return 1;
}

/* One started context of `group` has finished; the last one wakes the
 * group's waiter, wherever it runs. */
static void wf_group_finish(uint64_t *group) {
    uint64_t count = __atomic_load_n(&group[0], __ATOMIC_ACQUIRE);
    uint64_t waiter;
    for (;;) {
        if (count == 0u || count == WF_GROUP_CLOSING) {
            wf_bridge_fail("a context finished in a group that counted none");
        }
        if (count > 1u) {
            if (__atomic_compare_exchange_n(
                    &group[0], &count, count - 1u, 0, __ATOMIC_SEQ_CST, __ATOMIC_ACQUIRE)) {
                return;
            }
            continue;
        }
        if (__atomic_compare_exchange_n(
                &group[0], &count, WF_GROUP_CLOSING, 0, __ATOMIC_SEQ_CST, __ATOMIC_ACQUIRE)) {
            break;
        }
    }
    waiter = __atomic_exchange_n(&group[1], 0u, __ATOMIC_SEQ_CST);
    __atomic_store_n(&group[0], 0u, __ATOMIC_SEQ_CST);
    if (waiter != 0u) {
        wf_context_ready((wf_context *)(uintptr_t)waiter);
    }
}

/* A started context's outermost frame has finished: release it and the
 * context, and wake the starting activation when it was the group's last. */
static void wf_context_finish(wf_context *context) {
    uint64_t *group = context->group;
    wf_context *previous = wf_context_current;
    if (context->watching != NULL) {
        wf_bridge_fail("a context finished between registering a guard's watch and parking it");
    }
    if (context->roster != NULL) wf_context_roster_remove(context);
    wf_context_current = context;
    wf__coro_destroy(context->root);
    wf_context_current = previous;
    wf_context_release_arena(context);
    /* Return all context storage before publishing the join: a starter
     * reading memory after that join must not count a finished context.
     * The group is in the starter's frame, not in the released context. */
    wf_pool_give(context, context->pool_bytes);
    atomic_fetch_sub_explicit(&wf_context_live, 1u, memory_order_release);
    wf_group_finish(group);
}

#if WF_GUARD_COUNTERS
enum { WF_GUARD_COUNT_WOKEN, WF_GUARD_COUNT_SPURIOUS,
       WF_GUARD_COUNT_REFUSED, WF_GUARD_COUNT_CLOCK,
       WF_GUARD_COUNT_AGE_SELECTION,
       WF_GUARD_COUNT_FALSE_HANDOFF, WF_GUARD_COUNT_RESCAN,
       WF_GUARD_COUNT_RETURN_MARKED, WF_GUARD_COUNT_RETURN_SAMPLES,
       WF_GUARD_COUNT_RETURN_NS, WF_GUARD_COUNT_RETURN_MAX,
       WF_GUARD_COUNT_RETURN_CLOCK_FAILURE,
       WF_GUARD_COUNT_TEST_EVALUATED, WF_GUARD_COUNT_WAKE_AVOIDED,
       WF_GUARD_COUNT_HANDOFF_INSTALLED, WF_GUARD_COUNT_HANDOFF_SAMPLES,
       WF_GUARD_COUNT_HANDOFF_NS, WF_GUARD_COUNT_HANDOFF_MAX,
       WF_GUARD_COUNT_HANDOFF_CLOCK_FAILURE, WF_GUARD_COUNT_VALUES };
/* Instrumented builds only. Each thread owns a cache-line-aligned slot;
 * registration uses one relaxed RMW, then increments and local maxima need
 * no shared RMW. Atomic relaxed slots permit diagnostic observations without
 * a data race; the final report follows driver termination. Contexts can
 * migrate, so a completed sample contributes to its finishing thread's slot,
 * while its start timestamp travels with the context. Counters are modulo
 * 2^64, like the existing totals; no counter affects runtime admission. */
typedef struct {
    _Alignas(64) _Atomic uint64_t value[WF_GUARD_COUNT_VALUES];
} wf_guard_counter_slot;
static wf_guard_counter_slot wf_guard_counters[WF_HEAP_COUNTERS];
static _Atomic unsigned wf_guard_counter_count;
static _Thread_local wf_guard_counter_slot *wf_guard_counter_self;
static _Atomic uint64_t *wf_guard_counter_value(unsigned which) {
    if (wf_guard_counter_self == NULL) {
        unsigned slot = atomic_fetch_add_explicit(
            &wf_guard_counter_count, 1u, memory_order_relaxed);
        if (slot >= WF_HEAP_COUNTERS) wf_bridge_fail("too many guard counter threads");
        wf_guard_counter_self = &wf_guard_counters[slot];
    }
    return &wf_guard_counter_self->value[which];
}
static void wf_guard_add(unsigned which, uint64_t amount) {
    _Atomic uint64_t *value = wf_guard_counter_value(which);
    atomic_store_explicit(value, atomic_load_explicit(value, memory_order_relaxed) + amount,
                          memory_order_relaxed);
}
static void wf_guard_max(unsigned which, uint64_t sample) {
    _Atomic uint64_t *value = wf_guard_counter_value(which);
    if (sample > atomic_load_explicit(value, memory_order_relaxed))
        atomic_store_explicit(value, sample, memory_order_relaxed);
}
#define WF_GUARD_COUNT(which) wf_guard_add(which, 1u)

/* Mark a caller-chosen ordinary acquire, never inspect the state it protects.
 * The diagnostic caller marks once before its retry label. Marks 1, 65, ...
 * in each context are sampled; every mark is counted to check placement. */
void wf__guard_measure_next_acquire(void) {
    wf_context *self = wf_context_current;
    if (self == NULL || self->guard_acquire_mark != 0u)
        wf_bridge_fail("an acquisition diagnostic was marked outside a context or twice");
    self->guard_acquire_mark = self->guard_acquire_phase == 0u ? 2u : 1u;
    self->guard_acquire_phase = (self->guard_acquire_phase + 1u) & 63u;
    WF_GUARD_COUNT(WF_GUARD_COUNT_RETURN_MARKED);
}
static void wf_guard_acquire_begin(wf_context *self) {
    if (self != NULL && self->guard_acquire_mark == 2u) {
        self->guard_acquire_started = wf_file_monotonic_ns();
        self->guard_acquire_mark = 3u;
    }
}
static void wf_guard_acquire_end(wf_context *self) {
    if (self->guard_acquire_mark == 3u) {
        /* These two diagnostic clock reads are intentionally separate from
         * the fairness-policy clock counter. Zero/backward samples are
         * reported as failures and excluded from the sample sum and maximum. */
        uint64_t ended = wf_file_monotonic_ns();
        uint64_t started = self->guard_acquire_started;
        if (started != 0u && ended >= started) {
            uint64_t elapsed = ended - started;
            WF_GUARD_COUNT(WF_GUARD_COUNT_RETURN_SAMPLES);
            wf_guard_add(WF_GUARD_COUNT_RETURN_NS, elapsed);
            wf_guard_max(WF_GUARD_COUNT_RETURN_MAX, elapsed);
        } else {
            WF_GUARD_COUNT(WF_GUARD_COUNT_RETURN_CLOCK_FAILURE);
        }
    }
    self->guard_acquire_mark = 0u;
}
static void wf_guard_report(void) {
    uint64_t totals[WF_GUARD_COUNT_VALUES] = {0u};
    for (unsigned slot = 0; slot < WF_HEAP_COUNTERS; ++slot) {
        for (unsigned field = 0; field < WF_GUARD_COUNT_VALUES; ++field) {
            uint64_t value = atomic_load_explicit(
                &wf_guard_counters[slot].value[field], memory_order_relaxed);
            if (field == WF_GUARD_COUNT_RETURN_MAX || field == WF_GUARD_COUNT_HANDOFF_MAX) {
                if (value > totals[field]) totals[field] = value;
            } else {
                totals[field] += value;
            }
        }
    }
    fprintf(stderr, "guard_counters,%llu,%llu,%llu,%llu\n",
            (unsigned long long)totals[WF_GUARD_COUNT_WOKEN],
            (unsigned long long)totals[WF_GUARD_COUNT_SPURIOUS],
            (unsigned long long)totals[WF_GUARD_COUNT_REFUSED],
            (unsigned long long)totals[WF_GUARD_COUNT_CLOCK]);
    /* Age-qualified selections, false hand-offs and rescans. The
     * guard-fairness experiment's summary read seven fields here, four of
     * them for runtime variants this runtime no longer has; it runs only at
     * that experiment's revision, so this line prints the live counters. */
    fprintf(stderr, "guard_events,%llu,%llu,%llu\n",
            (unsigned long long)totals[WF_GUARD_COUNT_AGE_SELECTION],
            (unsigned long long)totals[WF_GUARD_COUNT_FALSE_HANDOFF],
            (unsigned long long)totals[WF_GUARD_COUNT_RESCAN]);
    fprintf(stderr, "guard_return_wait,%llu,%llu,%llu,%llu,%llu\n",
            (unsigned long long)totals[WF_GUARD_COUNT_RETURN_MARKED],
            (unsigned long long)totals[WF_GUARD_COUNT_RETURN_SAMPLES],
            (unsigned long long)totals[WF_GUARD_COUNT_RETURN_NS],
            (unsigned long long)totals[WF_GUARD_COUNT_RETURN_MAX],
            (unsigned long long)totals[WF_GUARD_COUNT_RETURN_CLOCK_FAILURE]);
    /* Bucket tests a releaser evaluated, and watches a write left
     * registered that waking every watch would have woken. */
    fprintf(stderr, "guard_wake_tests,%llu,%llu\n",
            (unsigned long long)totals[WF_GUARD_COUNT_TEST_EVALUATED],
            (unsigned long long)totals[WF_GUARD_COUNT_WAKE_AVOIDED]);
    fprintf(stderr, "guard_handoff,%llu,%llu,%llu,%llu,%llu\n",
            (unsigned long long)totals[WF_GUARD_COUNT_HANDOFF_INSTALLED],
            (unsigned long long)totals[WF_GUARD_COUNT_HANDOFF_SAMPLES],
            (unsigned long long)totals[WF_GUARD_COUNT_HANDOFF_NS],
            (unsigned long long)totals[WF_GUARD_COUNT_HANDOFF_MAX],
            (unsigned long long)totals[WF_GUARD_COUNT_HANDOFF_CLOCK_FAILURE]);
}
/* A notification was given to `owner`, under the object's lock and
 * wf_watch_lock: count it and start a sampled latency. */
static void wf_guard_installed(wf_context *owner) {
    WF_GUARD_COUNT(WF_GUARD_COUNT_HANDOFF_INSTALLED);
    owner->guard_handoff_mark = owner->guard_handoff_phase == 0u;
    if (owner->guard_handoff_mark) owner->guard_handoff_started = wf_file_monotonic_ns();
    owner->guard_handoff_phase = (owner->guard_handoff_phase + 1u) & 63u;
}
/* The owner took the notified object, under its lock. */
static void wf_guard_handoff_taken(wf_context *self) {
    if (!self->guard_handoff_mark) return;
    self->guard_handoff_mark = 0u;
    uint64_t ended = wf_file_monotonic_ns();
    uint64_t started = self->guard_handoff_started;
    if (started != 0u && ended >= started) {
        WF_GUARD_COUNT(WF_GUARD_COUNT_HANDOFF_SAMPLES);
        wf_guard_add(WF_GUARD_COUNT_HANDOFF_NS, ended - started);
        wf_guard_max(WF_GUARD_COUNT_HANDOFF_MAX, ended - started);
    } else {
        WF_GUARD_COUNT(WF_GUARD_COUNT_HANDOFF_CLOCK_FAILURE);
    }
}
#else
#define WF_GUARD_COUNT(which) ((void)0)
#endif

/* ------------------------------------------------------ guard watches */

/* How many unlocks wake a parked statement to try again before the next one
 * hands it the object: one retry lets the common case keep the object with a
 * running context, and the bound keeps a statement from being overtaken
 * without end. */
#define WF_SHARED_HANDOFF 2u
/* Provisional: let short guard waits race normally, but give a long wait a
 * turn. The 1 ms threshold is a hypothesis, to be rejected or revisited by
 * the probe and firn engine criteria in guard-fairness/DESIGN.md; it is not
 * a measured optimum or a language progress bound. */
#ifndef WF_GUARD_TURN_AGE_NS
#define WF_GUARD_TURN_AGE_NS UINT64_C(1000000)
#endif

/* A statement whose guard reads false registers a watch, while it still
 * holds every unit its guard read, on each such unit's list: the object's
 * other fields, or a keyed table's entries (keyed_table.c).  It then
 * releases every unit and parks.  A statement that wrote a unit wakes the
 * watches on the unit's list as it ends: every watch of a table, and an
 * object's oldest watch whose wake test holds, whose retry passes the
 * notification on.  A parked watch's context is made ready, and a watch not
 * yet parked is marked woken, so its park answers at once and no wake is
 * lost.  Waking a watch takes every link of it off every list, so a watch is
 * registered nowhere once its park has answered or its context resumed.  One
 * lock guards every list, because guards wait rarely, while a statement that
 * finds no link on its unit reads one word and takes no lock.  A release
 * that follows its own statement's false guard writes nothing [SHARE-2]; it
 * may pass an earlier write's notification to the next watch whose test
 * holds, but cannot start a new sweep. */
enum { WF_GUARD_IDLE, WF_GUARD_REGISTERED, WF_GUARD_WOKEN, WF_GUARD_PARKED };

static atomic_flag wf_watch_lock = ATOMIC_FLAG_INIT;

/* What the runtime's tests observe (bridge.h); a program links this, which
 * does nothing. */
__attribute__((weak)) void wf__watch_seen(unsigned moment) {
    (void)moment;
}

/* Clock seam for deterministic runtime tests, like the observation hooks
 * above. Production uses the same platform monotonic clock as host waits.
 * Called at watch registration and when an object notification sweep starts. */
__attribute__((weak)) uint64_t wf__guard_clock_ns(void) {
    return wf_file_monotonic_ns();
}

/* The handoff monitor's clock, a seam of the same kind: a test that holds it
 * still is never asked to yield, however long the host keeps a run. Only the
 * monitor thread calls it, once a scan. */
__attribute__((weak)) uint64_t wf__monitor_clock_ns(void) {
    return wf_file_monotonic_ns();
}

static uint64_t wf_guard_now(void) {
    WF_GUARD_COUNT(WF_GUARD_COUNT_CLOCK);
    return wf__guard_clock_ns();
}

static void wf_ready_all(wf_context *list) {
    while (list != NULL) {
        wf_context *next = list->next;
        wf_context_ready(list);
        list = next;
    }
}

void wf__watch_begin(void *watch_frame) {
    wf_watch *watch = (wf_watch *)watch_frame;
    watch->context = wf_context_current;
    watch->state = WF_GUARD_IDLE;
    watch->used = 0u;
    watch->more = NULL;
}

/* How many of a watch's links are its own. */
static uint32_t wf_watch_inline_used(const wf_watch *watch) {
    return watch->used < WF_WATCH_INLINE_LINKS ? watch->used : WF_WATCH_INLINE_LINKS;
}

/* A watch's key: its statement's first registration, then the context's
 * identity for equal samples. */
static int wf_guard_before(const wf_context *left, const wf_context *right) {
    return left->guard_started < right->guard_started
        || (left->guard_started == right->guard_started
            && (uintptr_t)left < (uintptr_t)right);
}

/* Wake tests (bridge.h).  An object's watch links sit in buckets, one per
 * distinct test: a bucket is a ring of links in key order (the oldest
 * statement first) through `next`, each link's `back` naming its
 * predecessor's `next`, and its newest link, whose `next` is its oldest,
 * carries the bucket's place in the object's chain of buckets, which
 * `watching` heads. Atom tests in a bucket are byte-identical; callback
 * tests share only the identical descriptor pointer and its captures, so
 * a releaser evaluates each bucket's test once, on its newest link's copy,
 * and the oldest watch whose test holds is the oldest head among the
 * buckets whose test holds.  Every access is under wf_watch_lock; the test
 * bytes stay in the watching frame, unchanged while the link is linked. */
static const wf_wake_test wf_wake_always = {0u, {0u}, {{0u, 0u, 0u, 0u, 0u, 0u, {0u}}}};

static int wf_wake_is_callback(const void *test) {
    return *(const uint8_t *)test == WF_WAKE_CALLBACK;
}

/* Validate the fixed callback descriptor without treating its tag as an atom
 * program length. Compiler eligibility guarantees the callback's purity. */
static void wf_wake_validate_callback(const wf_wake_callback *test) {
    for (unsigned index = 0u; index < sizeof(test->reserved); ++index)
        if (test->reserved[index] != 0u) wf_bridge_fail("a wake callback's reserved byte is nonzero");
    if (test->evaluate == NULL) wf_bridge_fail("a wake callback has no function");
}

/* How many atoms a valid program reads; fails on a malformed test, which
 * only a defective compiler emits. */
static unsigned wf_wake_used(const wf_wake_test *test, uint64_t state_bytes) {
    unsigned depth = 0u, used = 0u;
    if (test->length > WF_WAKE_PROGRAM) wf_bridge_fail("a wake test's program is too long");
    for (unsigned index = 0u; index < test->length; ++index) {
        unsigned code = test->program[index];
        if (code == WF_WAKE_AND || code == WF_WAKE_OR) {
            if (depth < 2u) wf_bridge_fail("a wake test combines missing values");
            depth -= 1u;
            continue;
        }
        if (code == 0u || code > WF_WAKE_ATOMS) wf_bridge_fail("a wake test names no atom");
        const wf_wake_atom *atom = &test->atoms[code - 1u];
        unsigned width = atom->width;
        if ((width != 1u && width != 2u && width != 4u && width != 8u)
            || atom->comparison > WF_WAKE_GREATER_EQUAL
            || (atom->flags & ~(unsigned)(WF_WAKE_SIGNED | WF_WAKE_BIT | WF_WAKE_FIELD)) != 0u
            || (uint64_t)atom->offset + width > state_bytes
            || ((atom->flags & WF_WAKE_FIELD) != 0u && (uint64_t)atom->other + width > state_bytes))
            wf_bridge_fail("a wake test's atom lies outside its object's state");
        if (code > used) used = code;
        depth += 1u;
    }
    if (test->length != 0u && depth != 1u) wf_bridge_fail("a wake test leaves no single value");
    return used;
}

/* The bytes two tests of one condition share. */
static size_t wf_wake_bytes(const wf_wake_test *test) {
    unsigned used = 0u;
    for (unsigned index = 0u; index < test->length; ++index) {
        unsigned code = test->program[index];
        if (code != WF_WAKE_AND && code != WF_WAKE_OR && code > used) used = code;
    }
    return offsetof(wf_wake_test, atoms) + (size_t)used * sizeof(wf_wake_atom);
}

static int wf_wake_same(const void *left, const void *right) {
    if (wf_wake_is_callback(left) || wf_wake_is_callback(right)) return left == right;
    const wf_wake_test *left_atoms = (const wf_wake_test *)left;
    const wf_wake_test *right_atoms = (const wf_wake_test *)right;
    size_t bytes = wf_wake_bytes(left_atoms);
    return bytes == wf_wake_bytes(right_atoms) && memcmp(left, right, bytes) == 0;
}

static uint64_t wf_wake_load(const unsigned char *state, uint32_t offset, unsigned width,
                             unsigned flags) {
    uint64_t value;
    if (width == 1u) {
        uint8_t raw;
        memcpy(&raw, state + offset, sizeof(raw));
        value = (flags & WF_WAKE_SIGNED) != 0u ? (uint64_t)(int64_t)(int8_t)raw : raw;
    } else if (width == 2u) {
        uint16_t raw;
        memcpy(&raw, state + offset, sizeof(raw));
        value = (flags & WF_WAKE_SIGNED) != 0u ? (uint64_t)(int64_t)(int16_t)raw : raw;
    } else if (width == 4u) {
        uint32_t raw;
        memcpy(&raw, state + offset, sizeof(raw));
        value = (flags & WF_WAKE_SIGNED) != 0u ? (uint64_t)(int64_t)(int32_t)raw : raw;
    } else {
        memcpy(&value, state + offset, sizeof(value));
    }
    return (flags & WF_WAKE_BIT) != 0u ? value & 1u : value;
}

static int wf_wake_atom_holds(const wf_wake_atom *atom, const unsigned char *state) {
    unsigned flags = atom->flags;
    uint64_t left = wf_wake_load(state, atom->offset, atom->width, flags);
    uint64_t right = (flags & WF_WAKE_FIELD) != 0u
        ? wf_wake_load(state, atom->other, atom->width, flags) : atom->value;
    int equal = left == right;
    int less = (flags & WF_WAKE_SIGNED) != 0u ? (int64_t)left < (int64_t)right : left < right;
    switch (atom->comparison) {
    case WF_WAKE_EQUAL: return equal;
    case WF_WAKE_NOT_EQUAL: return !equal;
    case WF_WAKE_LESS: return less;
    case WF_WAKE_LESS_EQUAL: return less || equal;
    case WF_WAKE_GREATER: return !less && !equal;
    default: return !less;
    }
}

/* Whether the test holds in the object's state, which the caller's hold or
 * the object's lock keeps still. */
static int wf_wake_holds(const void *descriptor, const wf_shared *shared) {
    const unsigned char *state = (const unsigned char *)shared + WF_SHARED_STATE_OFFSET;
    uint32_t values = 0u;
    WF_GUARD_COUNT(WF_GUARD_COUNT_TEST_EVALUATED);
#if WF_GUARD_TEST_HOOKS
    wf__watch_seen(WF_WATCH_TESTED);
#endif
    if (wf_wake_is_callback(descriptor)) {
        const wf_wake_callback *callback = (const wf_wake_callback *)descriptor;
        return callback->evaluate(state, callback->captures) != 0;
    }
    const wf_wake_test *test = (const wf_wake_test *)descriptor;
    if (test->length == 0u) return 1;
    for (unsigned index = 0u; index < test->length; ++index) {
        unsigned code = test->program[index];
        if (code == WF_WAKE_AND || code == WF_WAKE_OR) {
            uint32_t right = values & 1u;
            values >>= 1u;
            uint32_t left = values & 1u;
            values = (values & ~1u) | (code == WF_WAKE_AND ? (left & right) : (left | right));
        } else {
            values = (values << 1u) | (uint32_t)wf_wake_atom_holds(&test->atoms[code - 1u], state);
        }
    }
    return (int)(values & 1u);
}

static wf_watch_link *wf_bucket_previous(wf_watch_link *link) {
    return (wf_watch_link *)(void *)link->back;
}

/* Moves a bucket's place in the chain from its newest link to another. */
static void wf_bucket_newest(wf_watch_link *from, wf_watch_link *to) {
    to->bucket_next = from->bucket_next;
    to->bucket_back = from->bucket_back;
    *to->bucket_back = to;
    if (to->bucket_next != NULL) to->bucket_next->bucket_back = &to->bucket_next;
    from->bucket_next = NULL;
    from->bucket_back = NULL;
}

/* Links `link` before `place` in place's ring. */
static void wf_bucket_link_before(wf_watch_link *link, wf_watch_link *place) {
    link->next = place;
    link->back = place->back;
    *place->back = link;
    place->back = &link->next;
}

/* Registers `link` of `self`'s watch in the bucket of its test, at its key's
 * place: a new statement is the newest, so it costs one comparison; a false
 * retry keeps its age and is placed by a walk from the bucket's oldest. */
static void wf_bucket_insert(wf_shared *shared, wf_watch_link *link, const void *test,
                             const wf_context *self) {
    wf_watch_link *newest = shared->watching;
    while (newest != NULL && !wf_wake_same(newest->test, test)) newest = newest->bucket_next;
    link->test = test;
    if (newest == NULL) {
        link->next = link;
        link->back = &link->next;
        link->bucket_next = shared->watching;
        link->bucket_back = &shared->watching;
        if (shared->watching != NULL) shared->watching->bucket_back = &link->bucket_next;
        shared->watching = link;
        return;
    }
    if (!wf_guard_before(self, newest->watch->context)) {
        wf_bucket_link_before(link, newest->next);
        wf_bucket_newest(newest, link);
        return;
    }
    wf_watch_link *place = newest->next;
    while (!wf_guard_before(self, place->watch->context)) place = place->next;
    wf_bucket_link_before(link, place);
}

static void wf_bucket_remove(wf_watch_link *link) {
    if (link->next == link) {
        *link->bucket_back = link->bucket_next;
        if (link->bucket_next != NULL) link->bucket_next->bucket_back = link->bucket_back;
    } else {
        wf_watch_link *previous = wf_bucket_previous(link);
        if (link->bucket_back != NULL) wf_bucket_newest(link, previous);
        previous->next = link->next;
        link->next->back = link->back;
    }
    link->next = NULL;
    link->back = NULL;
    link->bucket_next = NULL;
    link->bucket_back = NULL;
    link->test = NULL;
}

/* Whether the watch has a link on the list a unit counts in `count`. */
static int wf_watch_on_unit(const wf_watch *watch, const uint32_t *count) {
    uint32_t index;
    const wf_watch_chunk *chunk;
    for (index = 0u; index < wf_watch_inline_used(watch); index++) {
        if (watch->links[index].count == count) {
            return 1;
        }
    }
    for (chunk = watch->more; chunk != NULL; chunk = chunk->next) {
        for (index = 0u; index < chunk->used; index++) {
            if (chunk->links[index].count == count) {
                return 1;
            }
        }
    }
    return 0;
}

/* Registers the running statement's watch on a unit's list, which the unit
 * counts in `count`: `object`'s, with the wake test `test` (NULL for none),
 * or a table's when `object` is NULL.  A watch already woken is registered
 * no further, since its park answers at once. */
static void wf_watch_on(wf_watch *watch, uint32_t *count, wf_watch_link **head,
                        wf_shared *object, const void *test) {
    wf_context *self = wf_context_current;
    wf_watch_chunk *fresh = NULL;
    if (self == NULL || watch == NULL || watch->context != self) {
        wf_bridge_fail("a guard registered a watch outside its context");
    }
    if (object != NULL) {
        if (test == NULL) test = &wf_wake_always;
        /* The permanent never state has no pool block; nothing bounds it. */
        if (wf_wake_is_callback(test)) {
            wf_wake_validate_callback((const wf_wake_callback *)test);
        } else {
            (void)wf_wake_used((const wf_wake_test *)test, object->pool_bytes > WF_SHARED_STATE_OFFSET
                                         ? (uint64_t)(object->pool_bytes - WF_SHARED_STATE_OFFSET)
                                         : UINT64_MAX);
        }
    }
    for (;;) {
        wf_watch_link *link;
        wf_spin_lock(&wf_watch_lock);
        if (watch->state == WF_GUARD_WOKEN || wf_watch_on_unit(watch, count)) {
            wf_spin_unlock(&wf_watch_lock);
            break;
        }
#if WF_GUARD_COUNTERS
        if (watch->state == WF_GUARD_IDLE) {
            self->guard_has_object = self->shared_holds != 0u;
            self->guard_false_retry = self->guard_has_object && self->guard_retry;
            self->guard_retry = 0u;
        }
#endif
        /* The key is sampled only before a round's first link, so it never
         * changes while its links sit in ordered buckets. */
        if (self->guard_started == 0u && self->shared_holds != 0u && watch->used == 0u) {
            self->guard_started = wf_guard_now();
        }
        if (watch->used < WF_WATCH_INLINE_LINKS) {
            link = &watch->links[watch->used];
        } else if (watch->more != NULL && watch->more->used < WF_WATCH_CHUNK_LINKS) {
            link = &watch->more->links[watch->more->used];
            watch->more->used += 1u;
        } else if (fresh != NULL) {
            fresh->next = watch->more;
            fresh->used = 1u;
            watch->more = fresh;
            link = &fresh->links[0];
            fresh = NULL;
        } else {
            size_t granted;
            wf_spin_unlock(&wf_watch_lock);
            fresh = (wf_watch_chunk *)wf_pool_take(sizeof(*fresh), &granted);
            fresh->pool_bytes = granted;
            continue;
        }
        link->watch = watch;
        link->count = count;
        link->test = NULL;
        link->bucket_next = NULL;
        link->bucket_back = NULL;
        if (object != NULL) {
            wf_bucket_insert(object, link, test, self);
        } else {
            link->next = *head;
            link->back = head;
            if (*head != NULL) {
                (*head)->back = &link->next;
            }
            *head = link;
        }
        __atomic_store_n(count, __atomic_load_n(count, __ATOMIC_RELAXED) + 1u, __ATOMIC_RELAXED);
        watch->used += 1u;
        watch->state = WF_GUARD_REGISTERED;
        self->watching = watch;
        wf_spin_unlock(&wf_watch_lock);
        break;
    }
    if (fresh != NULL) {
        wf_pool_give(fresh, fresh->pool_bytes);
    }
}

static void wf_watch_link_off(wf_watch_link *link) {
    if (link->test != NULL) {
        wf_bucket_remove(link);
    } else {
        *link->back = link->next;
        if (link->next != NULL) {
            link->next->back = link->back;
        }
    }
    __atomic_store_n(link->count, __atomic_load_n(link->count, __ATOMIC_RELAXED) - 1u, __ATOMIC_RELAXED);
}

/* Detach exactly one notification under wf_watch_lock. Its context's age
 * stays live across retries; every link is removed, including other units. */
static wf_context *wf_watch_wake_one_locked(wf_watch *watch, wf_watch_chunk **dead) {
    wf_watch_chunk *chunk;
    for (uint32_t index = 0u; index < wf_watch_inline_used(watch); ++index)
        wf_watch_link_off(&watch->links[index]);
    while ((chunk = watch->more) != NULL) {
        for (uint32_t index = 0u; index < chunk->used; ++index)
            wf_watch_link_off(&chunk->links[index]);
        watch->more = chunk->next;
        chunk->next = *dead;
        *dead = chunk;
    }
    watch->used = 0u;
    WF_GUARD_COUNT(WF_GUARD_COUNT_WOKEN);
#if WF_GUARD_COUNTERS
    watch->context->guard_retry = watch->context->guard_has_object;
#endif
#if WF_GUARD_TEST_HOOKS
    wf__watch_seen(WF_WATCH_READY);
#endif
    if (watch->state == WF_GUARD_PARKED) {
        watch->state = WF_GUARD_IDLE;
        watch->context->next = NULL;
        return watch->context;
    }
    watch->state = WF_GUARD_WOKEN;
    return NULL;
}

/* The oldest watch on `shared` whose test holds in its state, whose key
 * follows `after` (any when NULL) and whose statement began waiting no
 * later than `cutoff`; each bucket's test is evaluated once. */
static wf_watch_link *wf_wake_select(wf_shared *shared, const wf_context *after, uint64_t cutoff) {
    wf_watch_link *oldest = NULL;
    for (wf_watch_link *newest = shared->watching; newest != NULL; newest = newest->bucket_next) {
        wf_watch_link *link = newest->next;
        /* A bucket whose oldest candidate is no older than the best one so
         * far cannot supply the answer, so its test need not run. */
        for (;;) {
            const wf_context *context = link->watch->context;
            if (context->guard_started > cutoff) {
                link = NULL;
                break;
            }
            if (after == NULL || wf_guard_before(after, context)) break;
            if (link == newest) {
                link = NULL;
                break;
            }
            link = link->next;
        }
        if (link == NULL
            || (oldest != NULL && !wf_guard_before(link->watch->context, oldest->watch->context)))
            continue;
        if (wf_wake_holds(newest->test, shared)) oldest = link;
    }
    return oldest;
}

/* Whether a watch older than the threshold at `now` refuses newcomers. */
static unsigned wf_wake_reserves(const wf_shared *shared, const wf_context *owner, uint64_t now) {
    uint64_t started = owner->guard_started;
    return started != 0u && now >= started && now - started > WF_GUARD_TURN_AGE_NS
        && atomic_load_explicit(&shared->granted, memory_order_relaxed) == NULL;
}

/* Gives the object's notification to `link`'s watch: its context owns it
 * until its retry releases the object. A context that already owns another
 * object's notification is woken without it, and the next watch after it
 * is given this one, so a multi-object retry keeps its first release
 * obligation and no watch whose test holds loses this write. Both locks
 * are held; answers the contexts to make ready. */
static wf_context *wf_wake_notify_locked(wf_shared *shared, wf_watch_link *link, uint64_t cutoff,
                                         unsigned rescan, wf_watch_chunk **dead, uint32_t *woken) {
    wf_context *ready = NULL;
    while (link != NULL) {
        wf_watch *watch = link->watch;
        wf_context *owner = watch->context;
        int install = owner->shared_turn == NULL;
        if (install) {
            wf_shared_set_reservation(shared, owner);
            owner->shared_turn = shared;
            owner->guard_rescan = rescan;
            owner->guard_cutoff = cutoff;
            owner->guard_reserved = wf_wake_reserves(shared, owner, cutoff);
#if WF_GUARD_COUNTERS
            wf_guard_installed(owner);
#endif
        }
        wf_context *parked = wf_watch_wake_one_locked(watch, dead);
        if (woken != NULL) *woken += 1u;
        if (parked != NULL) {
            parked->next = ready;
            ready = parked;
        }
        if (install) break;
        link = wf_wake_select(shared, owner, cutoff);
    }
    return ready;
}

/* A sweep of `shared` after a write: the oldest watch whose test holds gets
 * the notification, with the write's clock sample as the sweep's cutoff. */
static wf_context *wf_wake_sweep_locked(wf_shared *shared, wf_watch_chunk **dead) {
    uint32_t watched = __atomic_load_n(&shared->watched, __ATOMIC_RELAXED);
    uint32_t woken = 0u;
    wf_context *ready = NULL;
    /* Every registered key was sampled before this lock was taken, so no
     * cutoff is needed to select; the sample then bounds the sweep. */
    wf_watch_link *oldest = watched != 0u ? wf_wake_select(shared, NULL, UINT64_MAX) : NULL;
    if (oldest != NULL) {
        uint64_t now = wf_guard_now();
#if WF_GUARD_COUNTERS
        if (wf_wake_reserves(shared, oldest->watch->context, now))
            WF_GUARD_COUNT(WF_GUARD_COUNT_AGE_SELECTION);
#endif
        ready = wf_wake_notify_locked(shared, oldest, now, 0u, dead, &woken);
    }
#if WF_GUARD_COUNTERS
    if (watched > woken) wf_guard_add(WF_GUARD_COUNT_WAKE_AVOIDED, watched - woken);
#endif
    return ready;
}

/* A write to `shared`: a sweep, or, while another context owns the object's
 * notification, a rescan once its sweep ends when a watch whose test holds
 * lies behind that sweep's cursor or past its cutoff; the untried watches
 * between them will see this write when the notification reaches them. */
static wf_context *wf_wake_written_locked(wf_shared *shared, wf_watch_chunk **dead) {
    wf_context *owner = wf_shared_reservation(shared);
    if (owner == NULL) return wf_wake_sweep_locked(shared, dead);
    if (owner->guard_rescan) return NULL;
    for (wf_watch_link *newest = shared->watching; newest != NULL; newest = newest->bucket_next) {
        if ((wf_guard_before(owner, newest->next->watch->context)
             && newest->watch->context->guard_started <= owner->guard_cutoff)
            || !wf_wake_holds(newest->test, shared))
            continue;
        owner->guard_rescan = 1u;
        break;
    }
    return NULL;
}

/* A table write's notifications, under the watch lock: wakes every watch
 * on the table's list, which has no wake test, and answers the contexts of
 * parked watches, chained through `next`, to make ready. */
static wf_context *wf_watch_wake_locked(wf_watch_link **head, wf_watch_chunk **dead) {
    wf_context *ready = NULL;
    while (*head != NULL) {
        wf_watch *watch = (*head)->watch;
        wf_context *woken = wf_watch_wake_one_locked(watch, dead);
        if (woken != NULL) {
            woken->next = ready;
            ready = woken;
        }
    }
    return ready;
}

static void wf_watch_give_back(wf_watch_chunk *dead) {
    while (dead != NULL) {
        wf_watch_chunk *next = dead->next;
        wf_pool_give(dead, dead->pool_bytes);
        dead = next;
    }
}

/* Whether the running context's statement has registered its watch and not
 * parked it: its releases follow its false guard and write nothing. */
static int wf_watch_quiet(void) {
    wf_context *self = wf_context_current;
    return self != NULL && self->watching != NULL;
}

void wf__watch_written(wf_watch_list *list) {
    wf_watch_chunk *dead = NULL;
    wf_context *ready;
    wf__watch_seen(WF_WATCH_WRITTEN);
    if (wf_watch_quiet()) {
        return;
    }
    wf_spin_lock(&wf_watch_lock);
    ready = wf_watch_wake_locked(&list->links, &dead);
    wf_spin_unlock(&wf_watch_lock);
    wf_watch_give_back(dead);
    wf_ready_all(ready);
}

void wf__watch_unit(void *watch, wf_watch_list *list) {
    wf_watch_on((wf_watch *)watch, &list->count, &list->links, NULL, NULL);
}

int wf__watch_park(void *watch_frame, void *frame, const char *site) {
    wf_watch *watch = (wf_watch *)watch_frame;
    wf_context *self = wf_context_current;
    if (self == NULL || frame == NULL || watch == NULL || watch->context != self) {
        wf_bridge_fail("a guard parked outside its context");
    }
    wf_spin_lock(&wf_watch_lock);
    self->watching = NULL;
    if (watch->state == WF_GUARD_WOKEN) {
#if WF_GUARD_COUNTERS
        self->guard_false_retry = 0u;
#endif
        watch->state = WF_GUARD_IDLE;
        wf_spin_unlock(&wf_watch_lock);
        wf__watch_seen(WF_WATCH_EARLY);
        return wf_context_pass(self, frame);
    }
    /* A watch registered on no unit waits for a write no statement makes,
     * and its statement does not complete, as one whose guard is false at
     * every point does not [SHARE-3]. */
#if WF_GUARD_COUNTERS
    if (self->guard_false_retry) WF_GUARD_COUNT(WF_GUARD_COUNT_SPURIOUS);
    self->guard_false_retry = 0u;
#endif
    wf_context_note_wait(self, site);
    watch->state = WF_GUARD_PARKED;
    self->resume = frame;
    wf_context_parked_away = WF_SUSPEND_EXTERNAL;
    wf_context_arm_wake(self);
    wf_spin_unlock(&wf_watch_lock);
    return 1;
}

/* ------------------------------------------------------ shared objects */

/* A shared object [SHARE-1]: this header, then its state at
 * WF_SHARED_STATE_OFFSET.  `holders` counts the atomic statements holding
 * it: zero when it is free, the number of readers, or WF_SHARED_WRITER.
 * The entries take a read or a write request, but lowering makes only write
 * requests today, so the read path runs in no program (status board item
 * coord-wfbl-03-17).
 * A statement that finds the object held spins for a bounded time, since a
 * holder's block cannot wait and so its holder is running; one that still
 * finds it held parks in `waiting`.  An unlock wakes the first parked
 * statement to try again rather than handing it the object, so the object is
 * rarely held by a context no driver is running, which would make every
 * later statement park behind it; a woken statement that misses again goes
 * back to the head of the queue, and once WF_SHARED_HANDOFF unlocks have
 * woken it in vain the next one hands it the object, so a parked statement
 * is overtaken a bounded number of times [WAIT-2].  A statement that holds a
 * keyed table's entries, or an earlier object, when it takes the object
 * cannot park, and may run on the driver whose queue holds the context an
 * unlock handed the object to, so it borrows that hold and gives it back
 * when it ends (wf__shared_take); the context keeps the object, and once it
 * runs again it waits only for the borrower under way.  Such a statement
 * that misses the object queues a claim, which refuses every newcomer, and
 * unlocks grant claims in turn with parked contexts' hand-offs, so it too
 * is overtaken a bounded number of times.  The watches of guards that read
 * the object sit on `watching`, `watched` of them (the guard-watch
 * section), until a statement that writes the object ends.
 *
 * model/shared.c checks every execution of this protocol in small clients of
 * one object under the C11 memory model (model/run.sh); statements over
 * several objects and guards on several units are outside them. */

_Static_assert(
    sizeof(wf_shared) <= WF_SHARED_STATE_OFFSET,
    "a shared object's header must end before its state"
);
_Static_assert(
    _Alignof(wf_context) > 1u && _Alignof(wf_shared_take_claim) > 1u,
    "a reservation's and a claim's addresses leave the arbiter's low bit clear"
);
#define WF_SHARED_WRITER UINT64_MAX
/* How many times a statement that finds its object held looks again before
 * it parks: long enough for a block's compute, short against a park and a
 * wake. */
#ifndef WF_SHARED_SPINS
#define WF_SHARED_SPINS 256u
#endif

/* What the object's test observes (bridge.h); a program links this, which
 * does nothing. */
__attribute__((weak)) void wf__shared_seen(unsigned moment) {
    (void)moment;
}

/* Map users are exclusive to physical executors, including while a displaced
 * invocation keeps its keyed holds. Resumption migrates only after release. */
_Static_assert(
    WF_EXECUTOR_LIMIT <= WF_CMAP_MAX_USERS,
    "every physical executor must number a user of a concurrent map"
);

unsigned wf__driver_index(void) {
    return wf_executor_index;
}

void *wf__runtime_take(uint64_t bytes) {
    size_t granted;
    if (bytes > SIZE_MAX) {
        wf_context_exhausted();
    }
    return wf_pool_take((size_t)bytes, &granted);
}

void wf__runtime_give(void *block, uint64_t bytes) {
    wf_pool_give(block, wf_pool_granted((size_t)bytes));
}

uint64_t wf__runtime_granted(uint64_t bytes) {
    if (bytes > SIZE_MAX) {
        wf_context_exhausted();
    }
    return (uint64_t)wf_pool_granted((size_t)bytes);
}

void wf__runtime_yield(void) {
    wf_prim_yield();
}

_Noreturn void wf__runtime_exhausted(void) {
    wf_context_exhausted();
}

/* Frozen storage uses the shared runtime's pool and handle-count protocol,
 * without holders, guards or a lock. Publication to contexts/workers uses
 * their ordinary release/acquire handoff; retaining an already live handle
 * therefore needs only a relaxed increment. Every reader completes before
 * its acq_rel decrement, and the last decrement acquires those completions. */
typedef struct {
    _Atomic uint64_t handles;
    size_t pool_bytes;
    _Alignas(max_align_t) unsigned char value[];
} wf_frozen;
_Static_assert(sizeof(wf_frozen) == 16, "Frozen allocation header ABI");
_Static_assert(offsetof(wf_frozen, value) == 16, "Frozen payload offset ABI");

static wf_frozen *wf_frozen_header(void *value) {
    return (wf_frozen *)((unsigned char *)value - offsetof(wf_frozen, value));
}

void *wf__frozen_new(uint64_t value_bytes) {
    size_t granted;
    if (value_bytes > SIZE_MAX - sizeof(wf_frozen)) {
        wf_context_exhausted();
    }
    wf_frozen *frozen = wf_pool_take(sizeof(wf_frozen) + (size_t)value_bytes, &granted);
    atomic_init(&frozen->handles, 1u);
    frozen->pool_bytes = granted;
    return frozen->value;
}

void wf__frozen_share(void *value) {
    atomic_fetch_add_explicit(&wf_frozen_header(value)->handles, 1u, memory_order_relaxed);
}

int wf__frozen_release(void *value) {
    return atomic_fetch_sub_explicit(&wf_frozen_header(value)->handles, 1u, memory_order_acq_rel) == 1u;
}

void wf__frozen_free(void *value) {
    wf_frozen *frozen = wf_frozen_header(value);
    wf_pool_give(frozen, frozen->pool_bytes);
}

void *wf__shared_new(uint64_t state_bytes) {
    size_t granted;
    wf_shared *shared;
    if (state_bytes > SIZE_MAX - WF_SHARED_STATE_OFFSET) {
        wf_context_exhausted();
    }
    shared = (wf_shared *)wf_pool_take(
        WF_SHARED_STATE_OFFSET + (size_t)state_bytes,
        &granted
    );
    memset(shared, 0, sizeof(*shared));
    atomic_store_explicit(&shared->handles, 1u, memory_order_relaxed);
    atomic_store_explicit(&shared->holders, 0u, memory_order_relaxed);
    atomic_flag_clear(&shared->lock);
    shared->pool_bytes = granted;
    return shared;
}

void wf__shared_share(void *object) {
    wf_shared *shared = (wf_shared *)object;
    atomic_fetch_add_explicit(&shared->handles, 1u, memory_order_relaxed);
}

int wf__shared_release(void *object) {
    wf_shared *shared = (wf_shared *)object;
    return atomic_fetch_sub_explicit(&shared->handles, 1u, memory_order_acq_rel) == 1u;
}

void wf__shared_free(void *object) {
    wf_shared *shared = (wf_shared *)object;
    wf_pool_give(shared, shared->pool_bytes);
}

/* A separately decided control verdict, not exposed mutable shared state.
 * Allocation and aliases use the existing shared lifetime protocol, while
 * read and claim never touch that header's lock or holders. */
typedef struct {
    union {
        wf_shared shared;
        unsigned char header[WF_SHARED_STATE_OFFSET];
    };
    _Atomic unsigned int state;
} wf_decision_cell;
_Static_assert(offsetof(wf_decision_cell, state) == WF_SHARED_STATE_OFFSET,
               "decision cells retain the ordinary shared header");
_Static_assert(UINT_MAX == UINT32_MAX && sizeof(unsigned int) == sizeof(uint32_t),
               "decision cells require a 32-bit unsigned int word");
_Static_assert(ATOMIC_INT_LOCK_FREE == 2,
               "decision cells require a lock-free 32-bit atomic word");

void *wf__decision_cell_new(void) {
    wf_decision_cell *cell = wf__shared_new(sizeof(*cell) - WF_SHARED_STATE_OFFSET);
    atomic_init(&cell->state, WF_DECISION_OPEN);
    return cell;
}

uint32_t wf__decision_cell_read(void *object) {
    wf_decision_cell *cell = object;
    return atomic_load_explicit(&cell->state, memory_order_seq_cst);
}

static uint32_t wf_decision_claim(void *object, uint32_t winner) {
    wf_decision_cell *cell = object;
    unsigned int expected = WF_DECISION_OPEN;
    /* Exactly one strong CAS operation: failure returns the absorbing
     * winner, so there is no runtime retry loop. On an LL/SC target the
     * compiler may retry exclusive stores inside this lock-free operation;
     * this is not a bound on machine instructions or a wait-free promise.
     * The assertion above refuses a target needing a locking fallback. */
    if (atomic_compare_exchange_strong_explicit(&cell->state, &expected, winner,
                                               memory_order_seq_cst,
                                               memory_order_seq_cst)) {
        return winner;
    }
    return expected;
}

uint32_t wf__claim_written(void *cell) {
    return wf_decision_claim(cell, WF_DECISION_WRITTEN);
}

uint32_t wf__claim_killed(void *cell) {
    return wf_decision_claim(cell, WF_DECISION_KILLED);
}

/* Whether a statement asking to write, or to read, may hold the object now.
 * Called under the object's lock or, as a hint, without it. */
static int wf_shared_admits(wf_shared *shared, uint32_t write) {
    uint64_t holders = atomic_load_explicit(&shared->holders, memory_order_relaxed);
    return write != 0u ? holders == 0u : holders != WF_SHARED_WRITER;
}

/* A new statement waits for the aged guards this object woke to attempt it.
 * Statements already holding objects are exempt, as is shared_take for
 * table entries: a retry may need their earlier locks first. The common
 * case adds only the protected fairness-slot read to ordinary admission. */
static int wf_shared_has_turn(wf_shared *shared) {
    wf_context *owner = wf_shared_reservation(shared);
    return owner != NULL && owner->guard_reserved;
}
static int wf_shared_turn_refuses(wf_shared *shared, wf_context *self, int exempt) {
    return !exempt && wf_shared_has_turn(shared)
        && self->shared_turn != shared && self->shared_holds == 0u;
}
/* A waiting claim refuses every statement that parks, readers, the
 * reservation's owner and the cancellation update included: each holds
 * nothing a claim's owner needs, which already holds every earlier target,
 * and parking leaves its driver unblocked (wf__shared_take). The claim check
 * reads the same slot as the turn's. */
static int wf_shared_admits_context(wf_shared *shared, uint32_t write, wf_context *self, int exempt) {
    if (wf_shared_claims(shared) != NULL) {
        return 0;
    }
    int refused = wf_shared_turn_refuses(shared, self, exempt);
    if (refused) WF_GUARD_COUNT(WF_GUARD_COUNT_REFUSED);
    return !refused && wf_shared_admits(shared, write);
}

/* Actual acquisition, including handed/borrowed holds. A reservation
 * survives until false repark or block exit.
 * Saved guard targets are always reacquired before evaluation. Host timeout
 * or cancellation returns a host-call outcome, never abandons an atomic
 * retry. A cancellation guard that succeeds releases its reservation on all
 * block-exit edges. There is no asynchronous guard-abort API; adding one
 * would require unlinking/handing on the reservation before frame disposal. */
static void wf_shared_took_locked(wf_shared *shared, wf_context *self) {
#if !WF_GUARD_COUNTERS
    (void)shared;
#endif
    if (self != NULL) {
        self->shared_holds += 1u;
#if WF_GUARD_COUNTERS
        if (self->shared_turn == shared) wf_guard_handoff_taken(self);
#endif
    }
}

/* Takes a hold for a statement asking to write, or to read, under the
 * object's lock once wf_shared_admits has admitted it. */
static void wf_shared_hold_locked(wf_shared *shared, uint32_t write) {
    uint64_t holders = atomic_load_explicit(&shared->holders, memory_order_relaxed);
    atomic_store_explicit(
        &shared->holders,
        write != 0u ? WF_SHARED_WRITER : holders + 1u,
        memory_order_relaxed
    );
}

/* Parks the running context in the object's queue: at its head when an
 * unlock woke it and it missed again, at its tail otherwise.  Called under
 * the object's lock. */
static void wf_shared_park_locked(wf_shared *shared, wf_context *self, uint32_t write, int exempt) {
    self->shared_write = write;
    self->shared_exempt = (uint32_t)exempt;
    if (shared->waiting_tail != NULL) {
        self->next = shared->waiting_tail->next;
        shared->waiting_tail->next = self;
        if (self->shared_woken == 0u) {
            shared->waiting_tail = self;
        }
    } else {
        self->next = self;
        shared->waiting_tail = self;
    }
}

/* Wakes the first parked statement once the object is free: to try again,
 * or, once WF_SHARED_HANDOFF unlocks have woken it in vain, holding the
 * object.  Called under the object's lock; returns the context to make ready
 * once the lock is released. An ordinary newcomer advances between finite
 * guard sweeps. A handed hold retains the existing claimed/borrowed protocol. */
static wf_context *wf_shared_wake_locked(wf_shared *shared) {
    wf_context *first;
    wf_context *before;
    if (shared->waiting_tail == NULL) {
        return NULL;
    }
    /* While a reservation refuses newcomers, a newcomer at the head would
     * only park again with the object free, and the owner parked behind it
     * would wait for an unlock no one makes: wake the first parked context
     * the reservation admits. */
    before = shared->waiting_tail;
    if (wf_shared_has_turn(shared)) {
        wf_context *candidate = before->next;
        for (;;) {
            if (candidate->shared_turn == shared || candidate->shared_holds != 0u
                || candidate->shared_exempt != 0u) {
                break;
            }
            if (candidate == shared->waiting_tail) {
                /* A live reservation cannot be borrowed by a newcomer.
                 * The ordinary queue advances between notification sweeps. */
                return NULL;
            }
            before = candidate;
            candidate = candidate->next;
        }
    }
    first = before->next;
    if (first == before) {
        shared->waiting_tail = NULL;
    } else {
        before->next = first->next;
        if (first == shared->waiting_tail) {
            shared->waiting_tail = before;
        }
    }
    first->next = NULL;
    if (first->shared_woken >= WF_SHARED_HANDOFF) {
        wf__shared_seen(WF_SHARED_HANDED);
        wf_shared_hold_locked(shared, first->shared_write);
        atomic_store_explicit(&first->shared_granted, 1u, memory_order_relaxed);
        atomic_store_explicit(&shared->granted, first, memory_order_relaxed);
    } else {
        wf__shared_seen(WF_SHARED_WOKEN);
        first->shared_woken += 1u;
    }
    return first;
}

/* Waits a bounded time and then gives up the processor, for a hold that a
 * running statement ends. */
static void wf_shared_spin(unsigned *spins) {
    *spins += 1u;
    if (*spins >= WF_SHARED_SPINS) {
        *spins = 0u;
        wf_prim_yield();
    } else {
        wf_prim_spin_hint();
    }
}

/* Answers 0 when the running context now holds the object, and 1 when it
 * has parked the frame, which then suspends; the emitted code calls this
 * again when the frame resumes, and that call answers 0 once the context
 * holds the object when an unlock handed it the object. */
/* `exempt`: the waiting cancellation-state update [PRE-2], which is no
 * guarded statement and whose firing must not wait for guards it woke. */
static int wf_shared_acquire_as(void *object, uint32_t write, void *frame, int exempt) {
    wf_shared *shared = (wf_shared *)object;
    wf_context *self = wf_context_current;
    unsigned spins = 0u;
    if (self == NULL || frame == NULL) {
        wf_bridge_fail("an atomic statement ran outside every context");
    }
    /* A handed hold stays the context's.  A statement holding a table's
     * entries may be borrowing it; the context then claims it, which ends
     * the borrowing, and waits for that running statement to give it back. */
    if (atomic_load_explicit(&self->shared_granted, memory_order_relaxed) != 0u) {
        wf_spin_lock(&shared->lock);
        wf__shared_seen(WF_SHARED_RESUMED);
        while (atomic_load_explicit(&shared->borrowed, memory_order_relaxed) != 0u) {
            atomic_store_explicit(&shared->claimed, 1u, memory_order_relaxed);
            wf_spin_unlock(&shared->lock);
            do {
                wf_shared_spin(&spins);
            } while (atomic_load_explicit(&shared->borrowed, memory_order_relaxed) != 0u);
            wf_spin_lock(&shared->lock);
        }
        atomic_store_explicit(&shared->claimed, 0u, memory_order_relaxed);
        atomic_store_explicit(&self->shared_granted, 0u, memory_order_relaxed);
        atomic_store_explicit(&shared->granted, NULL, memory_order_relaxed);
        wf_shared_took_locked(shared, self);
        wf_spin_unlock(&shared->lock);
        self->shared_woken = 0u;
        return 0;
    }
    /* Before trying the object, never while holding it: a statement's block
     * does not wait, and a yield is a wait. */
    if (wf_context_pass(self, frame)) {
        return 1;
    }
    for (;;) {
        /* The optimistic hint reads holders only: checking the reservation
         * here too would add two relaxed loads to an uncontended
         * acquisition. The one authoritative admission check is under the
         * object's lock. */
        if (wf_shared_admits(shared, write)) {
            wf_spin_lock(&shared->lock);
            if (wf_shared_admits_context(shared, write, self, exempt)) {
                wf_shared_hold_locked(shared, write);
                wf_shared_took_locked(shared, self);
                self->shared_woken = 0u;
                wf_spin_unlock(&shared->lock);
                return 0;
            }
            if (wf_shared_turn_refuses(shared, self, exempt)) {
                self->resume = frame;
                wf_context_parked_away = WF_SUSPEND_EXTERNAL;
                wf_context_arm_wake(self);
                wf_shared_park_locked(shared, self, write, exempt);
                wf_spin_unlock(&shared->lock);
                return 1;
            }
            wf_spin_unlock(&shared->lock);
        }
        if (spins >= WF_SHARED_SPINS) {
            break;
        }
        spins += 1u;
        wf_prim_spin_hint();
    }
    wf_spin_lock(&shared->lock);
    if (wf_shared_admits_context(shared, write, self, exempt)) {
        wf_shared_hold_locked(shared, write);
        wf_shared_took_locked(shared, self);
        self->shared_woken = 0u;
        wf_spin_unlock(&shared->lock);
        return 0;
    }
    self->resume = frame;
    wf_context_parked_away = WF_SUSPEND_EXTERNAL;
    wf_context_arm_wake(self);
    wf_shared_park_locked(shared, self, write, exempt);
    wf_spin_unlock(&shared->lock);
    return 1;
}

int wf__shared_acquire(void *object, uint32_t write, void *frame) {
#if WF_GUARD_COUNTERS
    wf_context *self = wf_context_current;
    wf_guard_acquire_begin(self);
    int parked = wf_shared_acquire_as(object, write, frame, 0);
    if (!parked) wf_guard_acquire_end(self);
    return parked;
#else
    return wf_shared_acquire_as(object, write, frame, 0);
#endif
}

/* Whether a statement that cannot park may borrow the hold an unlock handed
 * a parked context: no one borrows it, the context has not claimed it, and
 * it is the only hold.  Called under the object's lock or, without the
 * hold's count, as a hint without it. */
static int wf_shared_lendable(wf_shared *shared, int exact) {
    wf_context *granted = atomic_load_explicit(&shared->granted, memory_order_relaxed);
    if (granted == NULL || atomic_load_explicit(&shared->borrowed, memory_order_relaxed) != 0u
        || atomic_load_explicit(&shared->claimed, memory_order_relaxed) != 0u) {
        return 0;
    }
    return !exact
        || atomic_load_explicit(&shared->holders, memory_order_relaxed)
            == (granted->shared_write != 0u ? WF_SHARED_WRITER : 1u);
}

/* Lends the hold an unlock handed a parked context to the running
 * statement, alone, until its unlock gives it back.  Under the object's
 * lock, once wf_shared_lendable has answered exactly. */
static void wf_shared_lend_locked(wf_shared *shared) {
    wf__shared_seen(WF_SHARED_LENT);
    atomic_store_explicit(&shared->borrowed, 1u, memory_order_relaxed);
    atomic_store_explicit(&shared->holders, WF_SHARED_WRITER, memory_order_relaxed);
}

/* Queues a missed take's claim at the tail of the object's claims, behind
 * every claim already waiting.  Under the object's lock. */
#ifndef WF_SHARED_TAKE_TEST_NO_ESCALATION
static void wf_shared_claim_locked(wf_shared *shared, wf_shared_take_claim *claim) {
    wf_shared_take_claim *tail = wf_shared_claims(shared);
    claim->next = tail != NULL ? tail->next : claim;
    if (tail != NULL) {
        tail->next = claim;
    }
    wf_shared_set_claims(shared, claim);
}
#endif

/* Gives the oldest claim the free object, or, when `borrow`, the hold an
 * unlock handed a parked context, which wf_shared_lendable has admitted
 * exactly, and ends the parked contexts' turn.  Under the object's lock. */
static void wf_shared_grant_locked(wf_shared *shared, int borrow) {
    wf_shared_take_claim *tail = wf_shared_claims(shared);
    wf_shared_take_claim *claim = tail->next;
    if (borrow) {
        wf_shared_lend_locked(shared);
    } else {
        wf_shared_hold_locked(shared, claim->write);
    }
    if (claim == tail) {
        wf_shared_set_claims(shared, NULL);
    } else {
        tail->next = claim->next;
    }
    shared->take_turn = 0u;
    /* The claim's owner may return and leave its record as soon as it sees
     * this store; neither the giver nor the queue touches it again. */
    atomic_store_explicit(&claim->granted, 1u, memory_order_release);
}

/* The last hold has ended, under the object's lock: the first parked context
 * is woken to try again, or handed the object, as wf_shared_wake_locked
 * decides, and the oldest claim is granted the object when that leaves it
 * free.  Once an unlock has handed a parked context the object while claims
 * waited, the next one grants the oldest claim without waking anyone, so
 * neither parked contexts nor claims wait behind the other without bound.
 * Returns the context to make ready once the lock is released. */
static wf_context *wf_shared_free_locked(wf_shared *shared) {
    if (wf_shared_claims(shared) != NULL && shared->take_turn != 0u) {
        wf_shared_grant_locked(shared, 0);
        return NULL;
    }
    wf_context *woken = wf_shared_wake_locked(shared);
    if (wf_shared_claims(shared) != NULL) {
        if (atomic_load_explicit(&shared->holders, memory_order_relaxed) == 0u) {
            wf_shared_grant_locked(shared, 0);
        } else {
            shared->take_turn = 1u;
        }
    }
    return woken;
}

#ifdef WF_SHARED_TAKE_WITNESS
/* Private to the witness, which includes this source and defines it: each
 * failed look of a take, outside the object's lock, with its live claim.
 * Other builds have neither the hook nor its call. */
static void wf_shared_take_witness_missed(void *object, wf_shared_take_claim *claim);
#endif

/* How many misses, each confirmed under the object's lock, a take makes
 * before it queues its claim.  Provisionally one: a later claim would leave
 * a take that the host preempts after a miss with no claim on the object,
 * while any number of statements overtake it; no workload has compared a
 * larger count. */
#define WF_SHARED_TAKE_ESCALATE 1u

/* [SHARE-2] The object of a statement that already holds a keyed table's
 * entries or an earlier object, which keeps its driver until it ends, so
 * the statement spins rather than parks.  Every holder of an object is a
 * running context whose block waits for nothing, but for a parked context
 * an unlock handed the object to, which may wait in this very driver's
 * queue: this statement borrows such a hold, alone, and its unlock gives it
 * back.
 *
 * A take that misses the object under its lock queues a claim, which keeps
 * the statement's place: while claims wait no statement takes the object
 * but through them, a newcomer that reads included, and the take waits for
 * an unlock to grant its claim (wf_shared_free_locked) or, as the oldest
 * claim, borrows a hold handed to a parked context no one borrows or has
 * claimed.  A later claim never borrows ahead of the oldest, and the
 * borrow takes the oldest claim's turn, never the parked context's, which
 * keeps its hold.  Claims ignore a guard's reservation, as the take always
 * has: the reserved retry may need an entry or object this statement holds.
 *
 * With q claims ahead of a take's and h statements holding, or handed, the
 * object when it queues (a borrower and the context whose hold it borrows
 * both count), at most h + 2q + 1 statements hold the object before it:
 * the h, the q, and one hand-off to a parked context before each of the
 * q + 1 claims.  This assumes, as every hold does, that holders and handed
 * contexts get to run; no count bounds how long the host takes to run this
 * statement up to its first look under the lock.  A claim's owner already
 * holds every target before the object in the lock order, so claims form no
 * cycle with the holds a later target waits for. */
void wf__shared_take(void *object, uint32_t write) {
    wf_shared *shared = (wf_shared *)object;
    wf_shared_take_claim claim = { .next = NULL, .reservation = NULL, .write = write, .granted = 0u };
    int queued = 0;
#ifndef WF_SHARED_TAKE_TEST_NO_ESCALATION
    unsigned misses = 0u;
#endif
    unsigned spins = 0u;
    for (;;) {
        /* Every look takes the lock until the claim is queued, so the first
         * miss is a confirmed one; a queued claim then needs the lock only
         * to borrow, which the hint says may be possible. */
        if (!queued || wf_shared_lendable(shared, 0)) {
            int held = 0;
            wf_spin_lock(&shared->lock);
            if (queued) {
                if (atomic_load_explicit(&claim.granted, memory_order_relaxed) == 0u
                    && wf_shared_claims(shared)->next == &claim && wf_shared_lendable(shared, 1)) {
                    wf_shared_grant_locked(shared, 1);
                    held = 1;
                }
            } else if (wf_shared_claims(shared) == NULL && wf_shared_lendable(shared, 1)) {
                wf_shared_lend_locked(shared);
                held = 1;
            } else if (wf_shared_claims(shared) == NULL && wf_shared_admits(shared, write)) {
                wf_shared_hold_locked(shared, write);
                held = 1;
            }
#ifndef WF_SHARED_TAKE_TEST_NO_ESCALATION
            else if (++misses >= WF_SHARED_TAKE_ESCALATE) {
                wf_shared_claim_locked(shared, &claim);
                queued = 1;
            }
#endif
            if (held) {
                wf_shared_took_locked(shared, wf_context_current);
            }
            wf_spin_unlock(&shared->lock);
            if (held) {
                return;
            }
        }
        if (atomic_load_explicit(&claim.granted, memory_order_acquire) != 0u) {
            /* An unlock granted the hold; this statement counts it, which
             * the giver cannot do for a running context. */
            wf_spin_lock(&shared->lock);
            wf_shared_took_locked(shared, wf_context_current);
            wf_spin_unlock(&shared->lock);
            return;
        }
#ifdef WF_SHARED_TAKE_WITNESS
        wf_shared_take_witness_missed(object, &claim);
#endif
        /* A holder runs its block to the end, but a host may preempt its
         * thread, so after a while this one gives up its processor. */
        wf_shared_spin(&spins);
    }
}

/* After a statement wrote the object, under the object's lock: notifies its
 * watchers by their wake tests, unless the statement's own guard was false,
 * answering the contexts to make ready and adding chunks to `dead`. */
static wf_context *wf_shared_written_locked(wf_shared *shared, wf_watch_chunk **dead) {
    wf_context *ready = NULL;
    if (__atomic_load_n(&shared->watched, __ATOMIC_RELAXED) == 0u) {
        return NULL;
    }
    wf__watch_seen(WF_WATCH_WRITTEN);
    if (!wf_watch_quiet()) {
        wf_spin_lock(&wf_watch_lock);
        ready = wf_wake_written_locked(shared, dead);
        wf_spin_unlock(&wf_watch_lock);
    }
    return ready;
}

/* Ends a reservation on a false/read-only retry by passing the original
 * write's notification to the next watch whose test holds, by age and
 * identity. A successful write starts a fresh sweep instead. Return
 * whether writes accumulated during the old sweep require another one; every
 * old-sweep watch goes first, even young watches, so repeated exempt writes
 * cannot continually reset its cursor.
 * Both shared->lock and wf_watch_lock protect selection and publication. */
static unsigned wf_guard_release_locked(wf_shared *shared, int wrote,
                                        wf_watch_chunk **dead, wf_context **ready) {
    wf_context *self = wf_context_current;
    wf_context *owner = wf_shared_reservation(shared);
    if (owner == NULL || owner != self) return 0u;
    wf_spin_lock(&wf_watch_lock);
    unsigned rescan = self->guard_rescan;
    wf_shared_set_reservation(shared, NULL);
    self->shared_turn = NULL;
    self->guard_rescan = 0u;
    self->guard_reserved = 0u;
    /* A successful write starts a fresh sweep once this returns. A false
     * retry or a success that wrote nothing passes the notification to the
     * next watch whose test holds inside the sweep's cutoff. */
    if (!(wrote && !wf_watch_quiet())) {
        wf_watch_link *next = wf_wake_select(shared, self, self->guard_cutoff);
        if (next != NULL) {
            *ready = wf_wake_notify_locked(shared, next, self->guard_cutoff, rescan, dead, NULL);
            if (wf_shared_reservation(shared) != NULL) {
#if WF_GUARD_COUNTERS
                if (wf_watch_quiet()) WF_GUARD_COUNT(WF_GUARD_COUNT_FALSE_HANDOFF);
#endif
                rescan = 0u;
            }
        }
    } else {
        rescan = 0u;
    }
    wf_spin_unlock(&wf_watch_lock);
    return rescan;
}

/* Once a sweep finishes, advance the ordinary acquisition queue before
 * starting another one. Its existing failed-wake count eventually grants
 * the hold; a grant suppresses new reservations until that context takes
 * it. A live reservation admits only its owner and the lock-order/cancel
 * exemptions, never a newcomer. Thus renewal cannot defeat [WAIT-2]. A
 * free unlock also grants waiting claims, in turn with the queue's hand-offs
 * and whatever the reservation, after the releaser's own notification has
 * passed on and before its write's sweep: a grant is a hold like any other,
 * consumes no notification, and its holder's unlock sweeps or marks a
 * rescan as every writer's does. */
static wf_context *wf_shared_end_hold_locked(wf_shared *shared, uint32_t write,
                                            int wrote, wf_watch_chunk **dead) {
    wf_context *ready = NULL;
    wf_context *woken = NULL;
    if (write != 0u) {
        atomic_store_explicit(&shared->holders, 0u, memory_order_relaxed);
    } else {
        atomic_fetch_sub_explicit(&shared->holders, 1u, memory_order_relaxed);
    }
    unsigned rescan = wf_guard_release_locked(shared, wrote, dead, &ready);
    if (atomic_load_explicit(&shared->holders, memory_order_relaxed) == 0u)
        woken = wf_shared_free_locked(shared);
    /* Cross-unit early notifications may also be in ready. A write by an
     * exempt holder merely marks the live reservation's notification. */
    wf_context *written = wrote ? wf_shared_written_locked(shared, dead) : NULL;
    if (rescan) {
        wf_spin_lock(&wf_watch_lock);
#if WF_GUARD_COUNTERS
        /* An executed deferred notification pass with work still registered,
         * not each writer's request or each re-evaluation of the flag. */
        if (shared->watching != NULL) WF_GUARD_COUNT(WF_GUARD_COUNT_RESCAN);
#endif
        written = wf_wake_written_locked(shared, dead);
        wf_spin_unlock(&wf_watch_lock);
    }
    if (written != NULL) {
        wf_context *tail = written;
        while (tail->next != NULL) tail = tail->next;
        tail->next = ready;
        ready = written;
    }
    if (woken != NULL) {
        woken->next = ready;
        ready = woken;
    }
    return ready;
}

/* Gives a borrowed hold back to the parked context it was handed to, and
 * returns, after a write, every context watching for one.  Called under the
 * object's lock. */
static wf_context *wf_shared_give_back_locked(wf_shared *shared, int wrote, wf_watch_chunk **dead) {
    wf_context *granted = atomic_load_explicit(&shared->granted, memory_order_relaxed);
    wf_context *ready = NULL;
    atomic_store_explicit(
        &shared->holders,
        granted->shared_write != 0u ? WF_SHARED_WRITER : 1u,
        memory_order_relaxed
    );
    atomic_store_explicit(&shared->borrowed, 0u, memory_order_relaxed);
    unsigned rescan = wf_guard_release_locked(shared, wrote, dead, &ready);
    wf_context *written = wrote ? wf_shared_written_locked(shared, dead) : NULL;
    if (rescan) {
        wf_spin_lock(&wf_watch_lock);
#if WF_GUARD_COUNTERS
        /* An executed deferred notification pass with work still registered,
         * not each writer's request or each re-evaluation of the flag. */
        if (shared->watching != NULL) WF_GUARD_COUNT(WF_GUARD_COUNT_RESCAN);
#endif
        written = wf_wake_written_locked(shared, dead);
        wf_spin_unlock(&wf_watch_lock);
    }
    if (written != NULL) {
        wf_context *tail = written;
        while (tail->next != NULL) tail = tail->next;
        tail->next = ready;
        ready = written;
    }
    return ready;
}

/* While a hold is borrowed it is the only one, so the unlock that comes
 * then is the borrower's. `wrote` says whether the statement's block may
 * have written the object; `write` is the hold's kind. */
static void wf_shared_unlock_as(void *object, uint32_t write, int wrote) {
    wf_shared *shared = (wf_shared *)object;
    wf_context *ready;
    wf_watch_chunk *dead = NULL;
    if (wf_context_current != NULL) wf_context_current->shared_holds -= 1u;
    wf_spin_lock(&shared->lock);
    if (atomic_load_explicit(&shared->borrowed, memory_order_relaxed) != 0u) {
        ready = wf_shared_give_back_locked(shared, wrote, &dead);
    } else {
        ready = wf_shared_end_hold_locked(shared, write, wrote, &dead);
    }
    wf_spin_unlock(&shared->lock);
    /* Keep the age until reservation transfer has used its sweep cursor.
     * False releases preserve it; successful exit clears it after the last
     * ordinary hold, including read-only holds and every block-exit edge. */
    if (wf_context_current != NULL && wf_context_current->shared_holds == 0u
        && !wf_watch_quiet()) {
        wf_context_current->guard_started = 0u;
#if WF_GUARD_COUNTERS
        wf_context_current->guard_retry = 0u;
#endif
    }
    wf_watch_give_back(dead);
    wf_ready_all(ready);
}

void wf__shared_unlock(void *object, uint32_t write) {
    wf_shared_unlock_as(object, write, write != 0u);
}

void wf__shared_unlock_unwritten(void *object, uint32_t write) {
    wf_shared_unlock_as(object, write, 0);
}

/* A guard that read the object: registered while the statement holds the
 * object, which no writer can change before the hold ends. */
void wf__watch_object(void *watch, void *object, const void *test) {
    wf_shared *shared = (wf_shared *)object;
    wf_watch_on((wf_watch *)watch, &shared->watched, &shared->watching, shared,
                test);
}

/* A guard that read only the object registers the context's own watch; one
 * that also read a table has begun and registered a watch of its own, which
 * this one joins. */
int wf__shared_watch(void *object, uint32_t write, void *frame, const void *test,
                     const char *site) {
    wf_shared *shared = (wf_shared *)object;
    wf_context *self = wf_context_current;
    wf_context *ready;
    wf_watch *watch;
    wf_watch_chunk *dead = NULL;
    if (self == NULL || frame == NULL) {
        wf_bridge_fail("an atomic statement ran outside every context");
    }
    watch = self->watching;
    if (watch == NULL) {
        watch = &self->shared_watch;
        wf__watch_begin(watch);
    }
    wf_watch_on(watch, &shared->watched, &shared->watching, shared, test);
    self->shared_woken = 0u;
    self->shared_holds -= 1u;
    wf_spin_lock(&shared->lock);
    /* The guard wrote nothing, so no watcher has a change to see. */
    ready = wf_shared_end_hold_locked(shared, write, 0, &dead);
    wf_spin_unlock(&shared->lock);
    wf_watch_give_back(dead);
    wf_ready_all(ready);
    return wf__watch_park(watch, frame, site);
}

/* [WAIT-2] Called by a driver that has just announced its own idleness. A
 * stuck snapshot requires all logical roles idle and every queue, host wait
 * and ingress empty. A true result supplies a consistent observation of no
 * active invocation, ready work, ingress, host wait or transfer, and acquires
 * the completed parks' writes, including their diagnostic sites. The caller
 * checks root completion separately; unfinished contexts then wait for guards
 * or joins. This is the report's publication boundary, not a hint for idle
 * polling or permission to tear down a completed invocation's remaining
 * ingress. The cold mutex stabilizes idle admission and failed transfer
 * probes. Persistent empty polls keep idle set, so a genuine deadlock
 * eventually gives the detector a stable interval.
 *
 * Both collections cover all physical slots, including unused spares and
 * displaced owners. Equal even SC generations exclude native invocation
 * activity throughout the intervening driver scan and acquire its preceding
 * disposition publication. Ingress stays counted through adoption. Read a
 * role's host waits before its ready count: service enqueues a completed wait
 * before dropping host_waits. Borrowed detached work and RESERVED ownership
 * stay covered by moving until requeued/acquired. The remaining cold change
 * counter detects ingress adoption and role/queue transfers. No hot invocation
 * updates that global counter. All table slots are read, including a role
 * published before wf_driver_count is raised. Caller holds the cold mutex. */
static int wf_contexts_stuck_since(const uint64_t sequence[WF_EXECUTOR_LIMIT], uint64_t before) {
    unsigned index;
    for (index = 0; index < WF_DRIVER_LIMIT; index++) {
        wf_driver *other = atomic_load_explicit(&wf_drivers[index], memory_order_seq_cst);
        if (other == NULL) {
            continue;
        }
        if (atomic_load_explicit(&other->idle, memory_order_seq_cst) == 0u) {
            return 0;
        }
        if (atomic_load_explicit(&other->ingress_count, memory_order_seq_cst) != 0u
            || atomic_load_explicit(&other->host_waits, memory_order_seq_cst) != 0u
            || atomic_load_explicit(&other->run_count, memory_order_seq_cst) != 0u) {
            return 0;
        }
    }
    if (atomic_load_explicit(&wf_drivers_moving, memory_order_seq_cst) != 0u) {
        return 0;
    }
    return wf_invocations_unchanged(sequence)
        && atomic_load_explicit(&wf_drivers_changes, memory_order_seq_cst) == before;
}

static int wf_contexts_stuck_locked(void) {
    uint64_t before = atomic_load_explicit(&wf_drivers_changes, memory_order_seq_cst);
    uint64_t sequence[WF_EXECUTOR_LIMIT];
    return wf_invocations_collect(sequence) && wf_contexts_stuck_since(sequence, before);
}

/* The stuck snapshot under the cold mutex, for a caller that does not hold it:
 * the report's recheck, and tests at controlled scope boundaries. */
static int wf_all_contexts_inactive(const wf_driver *self) {
    (void)self;
    wf_quiescence_lock();
    int stuck = wf_contexts_stuck_locked();
    wf_quiescence_unlock();
    return stuck;
}

static void wf_contexts_report_stuck(const wf_driver *self) {
    wf_spin_lock(&wf_contexts.lock);
    /* Recheck after taking the lifetime lock. At all-stuck every live context
     * waits for a guard or a join and has registered, even a guard on no unit.
     * Ready work, invocations, ingress and host waits exclude all other states;
     * an object acquisition has a running or runnable holder, hand-off owner,
     * reserved guard retry or claimant under the lock-order/admission rules.
     * The lock protects membership and reclamation and publishes each child's
     * first site initialization; wf_all_contexts_inactive acquires later site
     * stores. Slot loads remain atomic; no waking path clears the site. The
     * recheck takes the cold mutex under this lock: no section under the cold
     * mutex enters the roster, so the order is one way. */
    if (!wf_all_contexts_inactive(self)
        || atomic_load_explicit(&wf_context_root_done, memory_order_acquire)) {
        wf_spin_unlock(&wf_contexts.lock);
        return;
    }
    (void)fprintf(stderr, "whitefoot completion: every context waits for a guard or for another context, and no host operation is outstanding\n");
    for (wf_context *context = wf_contexts.head; context != NULL;
         context = context->roster_next) {
        const char *site = atomic_load_explicit(&context->wait_site, memory_order_acquire);
        (void)fprintf(stderr, "  context %llu %s\n",
            (unsigned long long)context->identity,
            site != NULL ? site : "waits at a native runtime site without a source position");
    }
    (void)fflush(stderr);
    abort();
}

/* How long after asking a helper to give up an operation a driver asks again:
 * a helper interrupted just before it entered its host call is not in it yet
 * [PRE-2]. */
#define WF_DEADLINE_RETRY_NS 1000000u

/* Timer ownership covers sleeps and already-expired watched operations. A
 * sleep reaching its clock is successful; a transfer that never dispatched
 * must retain the zero-transfer deadline outcome through every service path. */
static void wf_bridge_timer_result(wf_completion_record *record, int cancelled) {
    int stopped = cancelled || record->request.kind != WF_FILE_SLEEP;
    record->result.kind = record->request.kind;
    record->result.value = stopped ? -1 : 0;
    record->result.error_code = stopped ? wf_file_cancelled_error() : 0;
    if (stopped)
        atomic_store_explicit(&record->deadline, WF_COMPLETION_DEADLINE_FIRED,
                              memory_order_release);
}

/* Ends the waits of every context on this driver whose deadline the monotonic
 * clock has reached [PRE-2]: a sleep completes; an operation polled for
 * readiness here completes with nothing transferred, since its transfer is
 * made only once the descriptor is ready; and any other operation is asked to
 * give up through the route that holds it, and completes there with its own
 * outcome or with a cancellation.  Returns nonzero when it made a context
 * ready. */
static int wf_driver_expire_wait(wf_driver *driver, wf_context *context, uint64_t now,
                                  int cancelled) {
    wf_completion_record *record = context->record;
    wf_timer_remove(driver, context); /* also unlinks its cancellation watch */
    if (record == NULL || wf_bridge_record_state(record) == WF_COMPLETION_DONE) return 0;
    if (cancelled) record->wait_cancelled = 1;
    if (record->route == WF_COMPLETION_ROUTE_TIMER) {
        wf_bridge_timer_result(record, cancelled);
        wf_completion_record_complete(record);
        return 1;
    }
    atomic_store_explicit(&record->deadline, WF_COMPLETION_DEADLINE_FIRED,
                          memory_order_release);
    if (context->poll_events != 0) {
        wf_context_unlink(&driver->polling, context);
        driver->polling_count -= 1u;
        context->poll_events = 0;
        record->route = WF_COMPLETION_ROUTE_INLINE;
        record->result.kind = record->request.kind;
        record->result.value = -1;
        record->result.error_code = wf_file_cancelled_error();
        atomic_fetch_add_explicit(&wf_bridge_publications, 1, memory_order_relaxed);
        wf_completion_record_publish(record);
        context->record = NULL;
        wf_context_ready(context);
        wf_context_host_wait_ended(driver);
        return 1;
    }
    if (wf_bridge_cancel(record)) {
        wf_timer_insert(driver, context, now + WF_DEADLINE_RETRY_NS);
    }
    return 0;
}

static int wf_driver_find_cancelled(wf_driver *driver) {
    if (!atomic_load_explicit(&driver->cancel_pending, memory_order_acquire)) return 0;
    if (!atomic_exchange_explicit(&driver->cancel_pending, 0u, memory_order_acquire))
        return 0;
    wf_context *context = driver->cancel_waits;
    while (context != NULL) {
        wf_context *next = context->cancel_next;
        if (atomic_load_explicit(&context->cancel->fired, memory_order_acquire))
            (void)wf_driver_expire_wait(driver, context, wf_file_monotonic_ns(), 1);
        context = next;
    }
    return 1;
}

static int wf_driver_expire(wf_driver *driver) {
    int moved = wf_driver_find_cancelled(driver);
    if (driver->timer_count == 0) return moved;
    uint64_t now = wf_file_monotonic_ns();
    while (driver->timer_count != 0 && driver->timers[0]->timer_at <= now)
        moved |= wf_driver_expire_wait(driver, driver->timers[0], now, 0);
    return moved;
}

/* D's service-only subset: no host execution, ring entry, cancellation
 * syscall, engine lock, ready-queue lock or coroutine resume. A borrow must
 * remain bounded, so it services sleeps and already-published records only.
 * Full ring progress (including open classification and retry submission)
 * belongs to SERVICE, including a replacement acquired from RESERVED.
 *
 * Scan at most one reap budget, retaining a cursor so pending records cannot
 * hide terminal records forever. The heap and hash are touched only with
 * the token. Removing a record costs its hash-chain walk and heap repair;
 * the budget bounds records inspected, not wall time or list sizes. */
static wf_context *wf_driver_service_only(wf_driver *driver, wf_driver *victim, uint64_t now) {
    wf_context *ready = NULL;
    wf_context **tail = &ready;
    wf_context *context = victim->borrow_cursor != NULL
        ? victim->borrow_cursor : victim->parked;
    for (unsigned inspected = 0; context != NULL && inspected < WF_BRIDGE_REAP_BUDGET;
         ++inspected) {
        wf_context *next = context->next;
        wf_completion_record *record = context->record;
        int terminal = wf_bridge_record_state(record) == WF_COMPLETION_DONE;
        int cancelled = 0;
        int due = 0;
        if (!terminal && record->route == WF_COMPLETION_ROUTE_TIMER) {
            cancelled = context->cancel != NULL
                && atomic_load_explicit(&context->cancel->fired, memory_order_acquire);
            due = context->timer_slot != 0 && context->timer_slot != WF_CANCEL_ONLY
                && context->timer_at <= now;
        }
        if (terminal || due || cancelled) {
            if (terminal) atomic_fetch_add_explicit(
                &wf_driver_stats[driver->index].borrowed_terminals, 1u, memory_order_relaxed);
            else if (due && !cancelled && record->request.kind == WF_FILE_SLEEP)
                atomic_fetch_add_explicit(
                    &wf_driver_stats[driver->index].borrowed_sleeps, 1u, memory_order_relaxed);
            wf_context_unpark(victim, context);
            context->record = NULL;
            if (!terminal) {
                record->wait_cancelled = (unsigned)cancelled;
                wf_bridge_timer_result(record, cancelled);
                atomic_fetch_add_explicit(&wf_bridge_publications, 1u, memory_order_relaxed);
                /* This suspended context is the only waiter. Notification
                 * is its detached ready publication after releasing the token. */
                wf_completion_record_publish(record);
            }
            *tail = context;
            tail = &context->next;
            wf_context_host_wait_ended(victim);
        }
        context = next;
    }
    victim->borrow_cursor = context != NULL ? context : victim->parked;
    return ready;
}

/* Try each role at most once and service at most one. No waiting to borrow,
 * and no coroutine or ready publication until the original token is back.
 * The moving count covers detached contexts absent from both run queues. */
static int wf_driver_assist(wf_driver *driver) {
    unsigned count = atomic_load_explicit(&wf_driver_count, memory_order_acquire);
    for (unsigned tried = 0; tried < count; ++tried) {
        unsigned index = driver->borrow_victim++ % count;
        wf_driver *victim = atomic_load_explicit(&wf_drivers[index], memory_order_acquire);
        uint64_t outside;
        if (victim == NULL || victim == driver) continue;
        wf_quiescence_lock();
        atomic_fetch_add_explicit(&wf_drivers_moving, 1u, memory_order_seq_cst);
        atomic_fetch_add_explicit(&wf_driver_stats[driver->index].borrow_attempts,
            1u, memory_order_relaxed);
        if (!wf_driver_try_borrow(victim, &outside)) {
            atomic_fetch_sub_explicit(&wf_drivers_moving, 1u, memory_order_seq_cst);
            wf_quiescence_unlock();
            continue;
        }
        wf_quiescence_unlock();
        atomic_fetch_add_explicit(&wf_driver_stats[driver->index].borrows,
            1u, memory_order_relaxed);
        wf_context *ready = wf_driver_service_only(driver, victim, wf_file_monotonic_ns());
        wf_driver_release_borrow(victim, outside);
        int moved = ready != NULL;
        while (ready != NULL) {
            wf_context *next = ready->next;
            ready->driver = driver;
            wf_run_push(driver, ready);
            ready = next;
        }
        wf_quiescence_lock();
        atomic_fetch_add_explicit(&wf_drivers_changes, 1u, memory_order_seq_cst);
        atomic_fetch_sub_explicit(&wf_drivers_moving, 1u, memory_order_seq_cst);
        wf_quiescence_unlock();
        return moved;
    }
    return 0;
}

/* A finite idle poll closes departure-after-scan: an owner can publish
 * OUTSIDE after every peer has looked and gone to sleep, without paying a
 * wake or a clock read on each resume. Even a scan finding no OUTSIDE role
 * must keep this bound. It also notices newly published completions. A run
 * that outlasts the monitor's threshold beside other contexts is asked to
 * yield and then handed to a spare (wf_monitor_watch) whether or not a peer
 * borrows meanwhile. One driver retains its ordinary deadline-bounded service
 * park. The interval is a service policy, not a latency guarantee, and its
 * idle CPU cost needs CI measurement. */
#define WF_DRIVER_ASSIST_WAIT_MS 1u
static uint32_t wf_driver_wait_ms(const wf_driver *driver) {
    uint32_t bound = wf_timer_wait_ms(driver);
    if (atomic_load_explicit(&wf_driver_count, memory_order_acquire) > 1u
        && bound > WF_DRIVER_ASSIST_WAIT_MS) return WF_DRIVER_ASSIST_WAIT_MS;
    return bound;
}

/* Descriptor polling has no runtime-wake endpoint. A displaced invocation
 * can commit even when this role has only descriptor waits, so cap that
 * poll. Collect before ingress and validate afterward: observing the last
 * invocation's even sequence must expose its prior commit, and an intervening
 * complete invocation must not produce an unbounded zero-work gap. */
static int wf_driver_poll_wait_ms(const wf_driver *driver) {
    uint64_t sequence[WF_EXECUTOR_LIMIT];
    int inactive = wf_invocations_collect(sequence);
    if (atomic_load_explicit(&driver->ingress_count, memory_order_seq_cst)) return 0;
    int active = !inactive || !wf_invocations_unchanged(sequence);
    uint32_t bound = wf_driver_wait_ms(driver);
    int timeout = driver->parked != NULL || active ? 1 : -1;
    if (bound != UINT32_MAX && (timeout < 0 || bound < (uint32_t)timeout))
        timeout = (int)(bound > (uint32_t)INT_MAX ? INT_MAX : bound);
    return timeout;
}

/* How many contexts a driver resumes before it looks for host completions
 * although contexts are still ready. */
#define WF_DRIVER_REAP_RUNS 64u

/* [WAIT-2] a context whose host outcome has arrived proceeds even while the
 * contexts ready here keep making one another ready, as two that hand a guard
 * back and forth do: the driver otherwise reaps its ring, publishes helper
 * completions and polls readiness only when it has nothing ready. */
static void wf_driver_reap(wf_driver *driver) {
    driver->runs_since_reap = 0u;
    (void)wf_driver_expire(driver);
    (void)wf_bridge_progress();
    (void)wf_context_harvest(driver);
    if (driver->polling != NULL) {
        (void)wf_context_poll(driver, 0);
    }
}

enum { WF_HAND_BACK_WAIT, WF_HAND_BACK_READY, WF_HAND_BACK_COMPLETE, WF_HAND_BACK_FAIR };

static void wf_context_adopt(wf_driver *driver, wf_context *context) {
    if (context->disposition == WF_HAND_BACK_FAIR) {
        wf_context_ready(context);
    } else if (context->disposition_wake) {
        wf_context_commit_wake(context);
    } else if (context->disposition == WF_HAND_BACK_COMPLETE) {
        if (context == &wf_context_root) {
            wf_context_roster_remove(context);
            atomic_store_explicit(&wf_context_root_done, 1u, memory_order_release);
            wf_completion_notify_target(wf_driver_root.runtime);
            if (atomic_load_explicit(&wf_executors[0].ready, memory_order_acquire))
                wf_completion_notify_target(&wf_executors[0].wake);
        } else wf_context_finish(context);
    } else if (context->disposition == WF_HAND_BACK_WAIT) {
        wf_context_adopt_wait(driver, context);
    } else {
        wf_context_ready(context);
    }
    /* Adoption can release the context or let a waker release it. */
}

static void wf_context_ingress(wf_driver *driver, wf_context *context) {
    wf_spin_lock(&driver->ingress_lock);
    context->ingress_next = NULL;
    if (driver->ingress_tail) driver->ingress_tail->ingress_next = context;
    else driver->ingress_head = context;
    driver->ingress_tail = context;
    atomic_fetch_add_explicit(&driver->ingress_count, 1u, memory_order_seq_cst);
    wf_spin_unlock(&driver->ingress_lock);
    /* Never access context after publication, even for attribution. */
    atomic_fetch_add_explicit(&wf_driver_stats[driver->index].ingress_commits,
        1u, memory_order_relaxed);
    wf_completion_notify_target(driver->runtime);
}

static int wf_driver_adopt_ingress(wf_driver *driver) {
    if (!atomic_load_explicit(&driver->ingress_count, memory_order_acquire)) return 0;
    wf_spin_lock(&driver->ingress_lock);
    wf_context *context = driver->ingress_head;
    driver->ingress_head = driver->ingress_tail = NULL;
    wf_spin_unlock(&driver->ingress_lock);
    int adopted = context != NULL;
    while (context) {
        wf_context *next = context->ingress_next;
        wf_context_adopt(driver, context);
        atomic_fetch_add_explicit(&wf_drivers_changes, 1u, memory_order_seq_cst);
        atomic_fetch_sub_explicit(&driver->ingress_count, 1u, memory_order_seq_cst);
        context = next;
    }
    return adopted;
}

/* A displaced publisher can lose the race with ingress adoption: the role
 * may consume its first wake, see this slot still odd, and park with no host
 * deadline. Wake again after the even publication so persistent quiescence
 * gets another scan. Executor joins keep wake endpoints alive until this
 * thread has completed the notification; executor zero cleans up only after
 * its own invocation returns. No context access follows either publication. */
static void wf_context_retire(wf_driver *driver, int retained) {
    wf_invocation_end();
    if (!retained) wf_completion_notify_target(driver->runtime);
}

/* Returns zero only when this physical executor lost its role. */
static int wf_context_run(wf_driver *driver, wf_context *next) {
    void *frame = next->resume;
    driver->runs_since_reap += 1u;
    if (driver->runs_since_reap >= WF_DRIVER_REAP_RUNS) wf_driver_reap(driver);
    wf_driver_end_search(driver, 1);
    if (atomic_load_explicit(&driver->run_count, memory_order_relaxed) != 0u) {
        wf_drivers_wake_one();
    }
    next->resume = NULL;
    next->driver = driver;
    wf_context_current = next;
    wf_context_parked_away = WF_SUSPEND_NONE;
    wf_invocation_begin();
    uint64_t outside = wf_driver_leave_service(driver);
    wf_context_outside = outside;
    wf__coro_resume(frame);
    wf_context_current = NULL;
    if (!wf_context_parked_away && wf__coro_done(next->root)
        && (next->shared_turn != NULL || next->shared_holds != 0u)) {
        wf_bridge_fail("a context finished with a shared hold or a guard turn");
    }
    next->disposition_wake = wf_context_parked_away == WF_SUSPEND_EXTERNAL;
    next->disposition = wf_context_parked_away == WF_SUSPEND_FAIR ? WF_HAND_BACK_FAIR
        : wf_context_parked_away ? WF_HAND_BACK_WAIT
        : wf__coro_done(next->root) ? WF_HAND_BACK_COMPLETE
        : next->record != NULL ? WF_HAND_BACK_WAIT : WF_HAND_BACK_READY;
    int retained = wf_driver_return_service(driver, outside);
    if (retained) {
        /* A context yields only at the monitor's request, which means this
         * driver had other work through the run: service its timers, ring,
         * helper completions and readiness first, so what they make ready
         * runs ahead of the context that yielded, instead of after
         * WF_DRIVER_REAP_RUNS more yields. */
        if (next->disposition == WF_HAND_BACK_FAIR) wf_driver_reap(driver);
        wf_context_adopt(driver, next);
    } else wf_context_ingress(driver, next);
    wf_context_retire(driver, retained);
    return retained;
}

/* Runs this driver's contexts: resumes the next ready context, and with none
 * ready, or after WF_DRIVER_REAP_RUNS resumptions, reaps completions and
 * polls for readiness; with none ready it then parks the thread until a
 * context is ready. Returns zero on role loss, one on root completion or
 * shutdown. Physical executor zero alone performs launcher cleanup. */
static int wf_context_drive(wf_driver *driver) {
    for (;;) {
        (void)wf_driver_adopt_ingress(driver);
        wf_context *next = wf_run_take(driver);
        if (next != NULL) {
            if (!wf_context_run(driver, next)) return 0;
            continue;
        }
        if (atomic_load_explicit(&wf_context_root_done, memory_order_acquire)) return 1;
        if (driver != &wf_driver_root
            && atomic_load_explicit(&wf_drivers_stopping, memory_order_acquire) != 0u) {
            return 1;
        }
        driver->runs_since_reap = 0u;
        if (wf_driver_expire(driver) || wf_context_harvest(driver) || wf_bridge_progress()) {
            continue;
        }
        {
            int stole = wf_driver_steal(driver) || wf_driver_assist(driver);
            wf_driver_end_search(driver, stole);
            if (stole) {
                continue;
            }
        }
        {
            uint64_t epoch = wf_completion_wake_epoch(driver->runtime);
            /* Recheck cancellation after capturing the wake epoch: a fire
             * before the capture must be consumed before this thread sleeps. */
            if (wf_driver_adopt_ingress(driver) || wf_driver_find_cancelled(driver) || wf_context_harvest(driver)
                || atomic_load_explicit(&driver->run_count, memory_order_relaxed) != 0u) {
                continue;
            }
            if (driver != &wf_driver_root
                && atomic_load_explicit(&wf_drivers_stopping, memory_order_acquire) != 0u) {
                return 1;
            }
            if (atomic_load_explicit(&wf_context_root_done, memory_order_acquire)) return 1;
            if (driver->polling != NULL) {
                /* A record another thread completes is seen within a
                 * millisecond; with none pending the poll waits for a peer,
                 * and never past this driver's earliest deadline. */
                (void)wf_context_poll(driver, wf_driver_poll_wait_ms(driver));
                continue;
            }
            /* Announced before the last look, so a driver that makes a
             * context ready after that look sees this one parked and wakes
             * it. */
            wf_driver_end_search(driver, 0);
            wf_quiescence_lock();
            wf_driver_idle_locked(driver);
            int stuck = wf_contexts_stuck_locked();
            wf_quiescence_unlock();
            if (stuck
                && !atomic_load_explicit(&wf_context_root_done, memory_order_acquire)) {
                wf_contexts_report_stuck(driver);
            }
            if (atomic_load_explicit(&driver->ingress_count, memory_order_seq_cst) == 0u
                && atomic_load_explicit(&driver->run_count, memory_order_seq_cst) == 0u
                && !wf_driver_steal(driver) && !wf_driver_assist(driver)) {
                uint32_t bound = wf_driver_wait_ms(driver);
#if !defined(_WIN32)
                atomic_store_explicit(&driver->service_token,
                    driver->departure | WF_DRIVER_PARKED, memory_order_release);
                wf_driver_service = NULL;
#endif
                int ring_waited = wf_bridge_wait(epoch, bound);
#if !defined(_WIN32)
                /* PARKED cannot be borrowed; only this executor leaves it. */
                atomic_store_explicit(&driver->service_token,
                    driver->departure | WF_DRIVER_SERVICE, memory_order_relaxed);
                wf_driver_service = driver;
#endif
                if (ring_waited) (void)wf_bridge_progress();
            }
            /* Empty timed polls retain logical idleness. Work activation
             * happens before dequeuing on the next iteration. */
        }
    }
}

/* The floor's stack reservation, which a driver thread takes like the
 * entry's thread; a probe that links the bridge without the floor starts no
 * driver and links this default of the host's own size. COFF allows one
 * weak default per symbol, and the scheduler's entry.c already supplies it
 * on Windows, so only the ELF and Mach-O builds define it here. */
#if defined(_WIN32)
size_t wf__floor_stack_bytes(void);
#else
__attribute__((weak)) size_t wf__floor_stack_bytes(void) {
    return 0u;
}
#endif

/* The monitor: a thread that runs no context and enters no host engine. A
 * role whose one context run has lasted WF_HANDOFF_TAU_NS while the role has
 * any other context (a host wait, a ready context or an ingress commit) is
 * asked to yield at the run's next waiting boundary; a run still in progress
 * one WF_MONITOR_PERIOD_NS later loses the whole role to a spare executor and
 * keeps computing on its own thread. It reads only atomic counts and the
 * service word, never which kind of work waits: every host route parks its
 * waits in host_waits, so ring completions, helper publications, readiness,
 * due deadlines and fired watches all count. */
#define WF_HANDOFF_TAU_NS UINT64_C(1000000)
#define WF_MONITOR_PERIOD_NS UINT64_C(1000000)
#define WF_MONITOR_PERIOD_MS 1u

/* No other context lives on the role, so a long run delays no one. */
static int wf_driver_alone(wf_driver *driver) {
    return atomic_load_explicit(&driver->host_waits, memory_order_seq_cst) == 0u
        && atomic_load_explicit(&driver->run_count, memory_order_seq_cst) == 0u
        && atomic_load_explicit(&driver->ingress_count, memory_order_seq_cst) == 0u;
}

/* Hands the role whose word is exactly `token` (OUTSIDE or YIELD of one
 * run) to a spare executor. PROBE excludes borrowers while it rechecks that
 * the role is not alone; a miss restores the exact word. */
static int wf_driver_reassign(wf_driver *driver, uint64_t token) {
    if (!wf_driver_phase_outside(token)) return 0;
    /* Reserve only an already floor-attached, parked executor. There is no
     * thread creation, allocation or blocking engine lock in this path. */
    wf_quiescence_lock();
    if (atomic_flag_test_and_set_explicit(&wf_executor_lock, memory_order_acquire)) {
        wf_quiescence_unlock();
        return 0;
    }
    wf_executor *spare = NULL;
    for (unsigned i = 0; i < wf_executor_count; ++i) {
        if (wf_executors[i].available) { spare = &wf_executors[i]; break; }
    }
    if (!spare) {
        atomic_fetch_add_explicit(&wf_driver_stats[driver->index].reserve_misses,
            1u, memory_order_relaxed);
        wf_spin_unlock(&wf_executor_lock);
        wf_quiescence_unlock();
        return 0;
    }
    atomic_fetch_add_explicit(&wf_drivers_moving, 1u, memory_order_seq_cst);
    uint64_t outside = token;
    uint64_t probe = (outside & ~WF_DRIVER_PHASE_MASK) | WF_DRIVER_PROBE;
    int claimed = atomic_compare_exchange_strong_explicit(&driver->service_token,
        &outside, probe, memory_order_acquire, memory_order_relaxed);
    if (claimed && !wf_driver_alone(driver)) {
        uint64_t reserved = wf_driver_next_epoch(outside, spare->index) | WF_DRIVER_RESERVED;
        spare->available = 0u;
        spare->assignment = driver;
        atomic_store_explicit(&driver->service_token, reserved, memory_order_release);
        atomic_fetch_add_explicit(&wf_driver_stats[driver->index].reassignments,
            1u, memory_order_relaxed);
        wf_spin_unlock(&wf_executor_lock);
        wf_quiescence_unlock();
        wf_completion_notify_target(&spare->wake);
        /* The replacement drops moving only after acquiring SERVICE. */
        return 1;
    }
    if (claimed) atomic_store_explicit(&driver->service_token, outside, memory_order_release);
    atomic_fetch_add_explicit(&wf_drivers_changes, 1u, memory_order_seq_cst);
    atomic_fetch_sub_explicit(&wf_drivers_moving, 1u, memory_order_seq_cst);
    wf_spin_unlock(&wf_executor_lock);
    wf_quiescence_unlock();
    return 0;
}

/* What the monitor last saw of each role, written only by the monitor: the
 * epoch and executor of the run it is watching, when it first saw that run,
 * and when it asked the run to yield (zero before it asks). Every run
 * departs with a new epoch and a borrow or probe restores the exact word, so
 * an unchanged epoch is one uninterrupted context run. */
typedef struct wf_monitor_sighting {
    uint64_t run;
    uint64_t since;
    uint64_t requested;
} wf_monitor_sighting;
static wf_monitor_sighting wf_monitor_sightings[WF_DRIVER_LIMIT];

enum { WF_WATCH_NONE, WF_WATCH_REQUESTED, WF_WATCH_REASSIGNED };

static int wf_monitor_watch(wf_driver *driver, uint64_t now) {
    wf_monitor_sighting *sighting = &wf_monitor_sightings[driver->index];
    uint64_t token = atomic_load_explicit(&driver->service_token, memory_order_acquire);
    uint64_t phase = token & WF_DRIVER_PHASE_MASK;
    uint64_t run = token & ~WF_DRIVER_PHASE_MASK;
    /* A borrow keeps the run; any phase but OUTSIDE or YIELD ends it. */
    if (phase == WF_DRIVER_BORROWED_SERVICE && run == sighting->run) return WF_WATCH_NONE;
    if (!wf_driver_phase_outside(token)) {
        sighting->run = 0u;
        return WF_WATCH_NONE;
    }
    if (run != sighting->run) {
        sighting->run = run;
        sighting->since = now;
        sighting->requested = phase == WF_DRIVER_YIELD ? now : 0u;
        return WF_WATCH_NONE;
    }
    if (now - sighting->since < WF_HANDOFF_TAU_NS || wf_driver_alone(driver))
        return WF_WATCH_NONE;
    if (phase == WF_DRIVER_OUTSIDE) {
        uint64_t expected = token;
        if (!atomic_compare_exchange_strong_explicit(&driver->service_token, &expected,
                run | WF_DRIVER_YIELD, memory_order_release, memory_order_relaxed))
            return WF_WATCH_NONE;
        sighting->requested = now;
        atomic_fetch_add_explicit(&wf_driver_stats[driver->index].yield_requests,
            1u, memory_order_relaxed);
        return WF_WATCH_REQUESTED;
    }
    if (now - sighting->requested < WF_MONITOR_PERIOD_NS) return WF_WATCH_NONE;
    return wf_driver_reassign(driver, token) ? WF_WATCH_REASSIGNED : WF_WATCH_NONE;
}

static uint32_t wf_monitor_scan(uint64_t now) {
    unsigned count = atomic_load_explicit(&wf_driver_count, memory_order_acquire);
    for (unsigned i = 0; i < count; ++i) {
        wf_driver *driver = atomic_load_explicit(&wf_drivers[i], memory_order_acquire);
        if (driver) (void)wf_monitor_watch(driver, now);
    }
    return WF_MONITOR_PERIOD_MS;
}

static void wf_monitor_main(void *unused) {
    (void)unused;
    while (!atomic_load_explicit(&wf_monitor_stopping, memory_order_acquire)) {
        uint64_t epoch = wf_completion_wake_epoch(&wf_monitor_wake);
        uint32_t wait = wf_monitor_scan(wf__monitor_clock_ns());
        if (!atomic_load_explicit(&wf_monitor_stopping, memory_order_acquire))
            (void)wf_completion_park_if_unchanged(&wf_monitor_wake, epoch, wait);
    }
    atomic_store_explicit(&wf_monitor_exited, 1u, memory_order_release);
}

static void wf_executor_bind(wf_driver *driver) {
    wf_driver_self = wf_driver_service = driver;
#if defined(__linux__)
    wf_bridge_thread_adapter = driver && driver != &wf_driver_root
        ? &driver->own_adapter : NULL;
#endif
}

static void wf_driver_acquire_reserved(wf_driver *driver) {
    wf_quiescence_lock();
    uint64_t reserved = atomic_load_explicit(&driver->service_token, memory_order_acquire);
    if ((reserved & WF_DRIVER_PHASE_MASK) != WF_DRIVER_RESERVED
        || ((reserved & WF_DRIVER_EXECUTOR_MASK) >> WF_DRIVER_EXECUTOR_SHIFT) != wf_executor_index
        || !atomic_compare_exchange_strong_explicit(&driver->service_token, &reserved,
            (reserved & ~WF_DRIVER_PHASE_MASK) | WF_DRIVER_SERVICE,
            memory_order_acquire, memory_order_relaxed))
        wf_bridge_fail("executor acquired another executor's reservation");
    driver->departure = reserved & ~WF_DRIVER_PHASE_MASK;
    wf_executor_bind(driver);
    wf_driver_activate_locked(driver);
    atomic_fetch_add_explicit(&wf_drivers_changes, 1u, memory_order_seq_cst);
    atomic_fetch_sub_explicit(&wf_drivers_moving, 1u, memory_order_seq_cst);
    wf_quiescence_unlock();
}

/* A displaced launcher is also reusable, but only that physical thread may
 * leave this loop for root destruction and global teardown. */
static void wf_executor_loop(wf_executor *executor, wf_driver *initial) {
    wf_executor_index = executor->index;
    wf_driver *driver = initial;
    if (driver) wf_executor_bind(driver);
    for (;;) {
        if (driver) {
            if (wf_context_drive(driver)) {
                atomic_store_explicit(&driver->service_token,
                    driver->departure | WF_DRIVER_STOPPED, memory_order_release);
            }
            wf_executor_bind(NULL);
            driver = NULL;
        }
        uint64_t epoch = wf_completion_wake_epoch(&executor->wake);
        wf_spin_lock(&wf_executor_lock);
        if (executor->assignment) {
            driver = executor->assignment;
            executor->assignment = NULL;
            wf_spin_unlock(&wf_executor_lock);
            wf_driver_acquire_reserved(driver);
            continue;
        }
        if (atomic_load_explicit(&wf_drivers_stopping, memory_order_acquire)
            || (executor->index == 0u
                && atomic_load_explicit(&wf_context_root_done, memory_order_acquire))) {
            executor->available = 0u;
            wf_spin_unlock(&wf_executor_lock);
            return;
        }
        executor->available = 1u;
        /* Startup waits for this publication, after floor attachment and
         * spare-pool admission. It does not assume thread creation is warm. */
        atomic_store_explicit(&executor->ready, 1u, memory_order_release);
        wf_spin_unlock(&wf_executor_lock);
        (void)wf_completion_park_if_unchanged(&executor->wake, epoch, UINT32_MAX);
    }
}

static void wf_executor_main(void *argument) {
    wf_executor *executor = argument;
    wf_prim_floor_attach();
    /* Initial roles are installed before thread creation; later assignments
     * use RESERVED and the pool lock. */
    wf_driver *initial = executor->assignment;
    executor->assignment = NULL;
    wf_executor_loop(executor, initial);
    atomic_store_explicit(&executor->exited, 1u, memory_order_release);
}

static void wf_executor_init(unsigned index, wf_driver *initial) {
    wf_executor *executor = &wf_executors[index];
    executor->index = index;
    executor->assignment = initial;
    if (wf_completion_runtime_init(&executor->wake) != 0)
        wf_bridge_fail("cannot initialize a context executor wake");
}

static void wf_handoff_begin(void) {
    unsigned count = atomic_load_explicit(&wf_driver_count, memory_order_acquire);
    wf_executor_count = count * 2u;
    for (unsigned i = 0; i < count; ++i) {
        unsigned index = 2u * i + 1u;
        wf_executor_init(index, NULL);
        if (wf_prim_thread_start(&wf_executors[index].thread, wf_executor_main,
                &wf_executors[index], wf__floor_stack_bytes()) != 0)
            wf_bridge_fail("cannot start a warm context executor");
        while (!atomic_load_explicit(&wf_executors[index].ready, memory_order_acquire))
            wf_prim_yield();
    }
    if (wf_completion_runtime_init(&wf_monitor_wake) != 0
        || wf_prim_thread_start(&wf_monitor_thread, wf_monitor_main, NULL, 0u) != 0)
        wf_bridge_fail("cannot start the driver handoff monitor");
    wf_monitor_started = 1u;
}

#if defined(__linux__)

static void wf_driver_select_count(void) {
    unsigned long written = 0;
    unsigned wanted = wf_prim_online_cpus();
    if (wf__sched_setting("WF_DRIVERS", WF_DRIVER_LIMIT, &written) && written != 0u) {
        wanted = (unsigned)written;
    }
    if (!wf_bridge_ensure_ring())
        wf_bridge_fail("the completion bridge could not initialize");
    if (!wf_bridge_ring_ready()) {
        wanted = 1u;
    } else if (wanted == 0u) {
        wf_bridge_fail("cannot determine the available CPU count");
    }
    if (wanted > WF_DRIVER_LIMIT) {
        wanted = WF_DRIVER_LIMIT;
    }
    wf_driver_selected_count = wanted;
}

/* The drivers after the entry's start only when the first context starts.
 * The count was fixed before entry: resources that cannot supply that count
 * stop the execution with a report instead of changing its Inputs value. */
static void wf_drivers_begin(void) {
    unsigned wanted = (unsigned)wf__context_driver_count();
    unsigned index;
    for (index = 1u; index < wanted; index++) {
        size_t granted;
        wf_driver *driver = (wf_driver *)wf_pool_take(sizeof(*driver), &granted);
        memset(driver, 0, sizeof(*driver));
        driver->pool_bytes = granted;
        driver->index = index;
        atomic_flag_clear(&driver->run_lock);
        atomic_flag_clear(&driver->ingress_lock);
        driver->departure = (uint64_t)(2u * index) << WF_DRIVER_EXECUTOR_SHIFT;
        atomic_store_explicit(&driver->service_token, driver->departure, memory_order_relaxed);
        if (wf_completion_runtime_init(&driver->own_runtime) != 0) {
            wf_pool_give(driver, granted);
            wf_bridge_fail("cannot initialize a selected driver wake");
        }
        driver->runtime = &driver->own_runtime;
        if (wf_linux_io_uring_init(
                &driver->own_adapter,
                &driver->own_runtime,
                WF_LINUX_IO_URING_DEPTH,
                WF_LINUX_IO_URING_COMPLETIONS
            ) != 0) {
            (void)wf_completion_runtime_destroy(&driver->own_runtime);
            wf_pool_give(driver, granted);
            wf_bridge_fail("cannot initialize a selected driver ring");
        }
        if (wf_completion_set_wake_callback(
                &driver->own_runtime,
                wf_linux_io_uring_notify,
                &driver->own_adapter
            ) != 0) {
            (void)wf_linux_io_uring_destroy(&driver->own_adapter);
            (void)wf_completion_runtime_destroy(&driver->own_runtime);
            wf_pool_give(driver, granted);
            wf_bridge_fail("cannot initialize a selected driver ring wake");
        }
        wf_quiescence_lock();
        atomic_store_explicit(&wf_drivers[index], driver, memory_order_seq_cst);
        atomic_fetch_add_explicit(&wf_drivers_changes, 1u, memory_order_seq_cst);
        wf_quiescence_unlock();
        wf_executor_init(2u * index, driver);
        if (wf_prim_thread_start(&wf_executors[2u * index].thread, wf_executor_main,
                &wf_executors[2u * index], wf__floor_stack_bytes()) != 0)
            wf_bridge_fail("cannot start a context executor");
        wf_driver_publish_started(driver);
    }
    wf_handoff_begin();
}

#else

static void wf_driver_select_count(void) { wf_driver_selected_count = 1u; }

/* A host with no ring has one logical role, but still needs a warm spare. */
static void wf_drivers_begin(void) { wf_handoff_begin(); }

#endif

uint64_t wf__context_driver_count(void) {
    wf__sched_once(&wf_driver_selection_once, wf_driver_select_count);
    return wf_driver_selected_count;
}

/* After monitor shutdown and root completion, admission has ended. A root
 * COMPLETE adoption publishes root_done before retiring its ingress count;
 * keep service and all wake endpoints alive through that interval too. */
static int wf_drivers_quiescent(void) {
    uint64_t sequence[WF_EXECUTOR_LIMIT];
    wf_quiescence_lock();
    int quiet = wf_invocations_collect(sequence)
        && !atomic_load_explicit(&wf_drivers_moving, memory_order_seq_cst);
    for (unsigned i = 0; quiet && i < WF_DRIVER_LIMIT; ++i) {
        wf_driver *driver = atomic_load_explicit(&wf_drivers[i], memory_order_seq_cst);
        if (driver && atomic_load_explicit(&driver->ingress_count, memory_order_seq_cst)) quiet = 0;
    }
    if (quiet) quiet = wf_invocations_unchanged(sequence);
    wf_quiescence_unlock();
    return quiet;
}

static void wf_drivers_end(void) {
    /* Root completion follows structured joins, but a publisher can still
     * be publishing its even sequence. No role/wake/storage dies before it. */
    if (wf_monitor_started) {
        atomic_store_explicit(&wf_monitor_stopping, 1u, memory_order_release);
        wf_completion_notify_target(&wf_monitor_wake);
        while (!atomic_load_explicit(&wf_monitor_exited, memory_order_acquire)) wf_prim_yield();
    }
    while (!wf_drivers_quiescent()) wf_prim_yield();
    if (atomic_load_explicit(&wf_context_live, memory_order_acquire) != 0u)
        wf_bridge_fail("the entry finished while contexts it started were running");
    unsigned count = atomic_load_explicit(&wf_driver_count, memory_order_acquire);
    atomic_store_explicit(&wf_drivers_stopping, 1u, memory_order_release);
    for (unsigned i = 0; i < count; ++i) {
        wf_driver *driver = atomic_load_explicit(&wf_drivers[i], memory_order_acquire);
        wf_completion_notify_target(driver->runtime);
    }
    for (unsigned i = 1u; i < wf_executor_count; ++i) {
        wf_completion_notify_target(&wf_executors[i].wake);
        while (!atomic_load_explicit(&wf_executors[i].exited, memory_order_acquire)) wf_prim_yield();
    }
    atomic_store_explicit(&wf_driver_count, 1u, memory_order_seq_cst);
    while (atomic_load_explicit(&wf_drivers_notifying, memory_order_seq_cst)) wf_prim_yield();
#if defined(__linux__)
    for (unsigned i = 1u; i < count; ++i) {
        wf_driver *driver = wf_drivers[i];
        (void)wf_linux_io_uring_destroy(&driver->own_adapter);
        (void)wf_completion_runtime_destroy(&driver->own_runtime);
        wf_drivers[i] = NULL;
        wf_pool_give(driver->timers, driver->timer_bytes);
        wf_pool_give(driver, driver->pool_bytes);
    }
#endif
    for (unsigned i = 0; i < wf_executor_count; ++i)
        (void)wf_completion_runtime_destroy(&wf_executors[i].wake);
    if (wf_monitor_started) (void)wf_completion_runtime_destroy(&wf_monitor_wake);
}

void wf__context_root_begin(void) {
    if (wf_driver_self != NULL || atomic_load_explicit(&wf_driver_count, memory_order_acquire)) {
        wf_bridge_fail("the root context was begun twice");
    }
    (void)wf__context_driver_count();
    wf_bridge_require();
    atomic_flag_clear(&wf_driver_root.run_lock);
    atomic_flag_clear(&wf_driver_root.ingress_lock);
    wf_executor_init(0u, NULL);
    wf_executor_count = 1u;
    atomic_store_explicit(&wf_executors[0].ready, 1u, memory_order_release);
    wf_driver_root.runtime = &wf_bridge_runtime;
    wf_drivers[0] = &wf_driver_root;
    atomic_store_explicit(&wf_driver_stats_count, 1u, memory_order_release);
    atomic_store_explicit(&wf_driver_count, 1u, memory_order_release);
    wf_driver_self = &wf_driver_root;
    wf_driver_service = &wf_driver_root;
    wf_context_root.driver = &wf_driver_root;
    wf_context_roster_add(&wf_context_root);
    wf_context_current = &wf_context_root;
}

void wf__context_root_run(void *frame) {
    if (wf_driver_self != &wf_driver_root || wf_context_current != &wf_context_root
        || frame == NULL) {
        wf_bridge_fail("the root context was run without being begun");
    }
    wf_context_root.root = frame;
    wf_context_root.resume = frame;
    wf_context_ready(&wf_context_root);
    wf_context_current = NULL;
    wf_executor_loop(&wf_executors[0], &wf_driver_root);
    wf_drivers_end();
#if WF_GUARD_COUNTERS
    wf_guard_report();
#endif
    wf_context_current = &wf_context_root;
    wf__coro_destroy(frame);
    wf_context_release_arena(&wf_context_root);
    wf_context_current = NULL;
}

/* ------------------------------------------------------------- the join */

/* How long a joining thread looks at its own record before announcing sleep.
 *
 * The clock is `wf_file_monotonic_ns`, the adapter's platform leaf, because a
 * monotonic clock is a host call: zero from it means the clock could not be
 * read, which is the same answer as a broken one for every use here, and both
 * have to end a bounded wait rather than extend it.
 *
 * Announcing sleep and being woken is two system calls, paid by the waiter and
 * by whichever thread publishes.  A helper pool only exists when the adapter
 * measured operations that wait, and those waits end while this thread has
 * nothing else to do, so a bounded look before sleeping trades a little idle
 * CPU for both of those calls.  It is a bound on wasted CPU: a wait longer
 * than this window still ends in a sleep, and one shorter than it never
 * becomes a pair of system calls.
 *
 * It watches the one record this thread is waiting on, where it used to watch
 * a process-wide count of ready events that no longer exists (design §7: a
 * completion is published straight into its record). */
#define WF_BRIDGE_JOIN_SPIN_NS 10000u

static unsigned wf_bridge_record_state(const wf_completion_record *record) {
    return atomic_load_explicit(&record->state, memory_order_acquire);
}

/* Waits a bounded time for this record to be completed by someone else.
 * Returns 1 when it was, so the caller re-reads it instead of parking. */
static int wf_bridge_spin_for_completion(const wf_completion_record *record) {
    uint64_t started = wf_file_monotonic_ns();
    uint64_t deadline;
    unsigned turn = 0;
    /* A clock this thread cannot read is bounded by the `now == 0` term of
     * the periodic sample below, not by this early return.  That sample
     * treats a zero reading exactly as it treats a passed deadline, so a
     * failed clock ends the spin within 64 turns whatever happens here. */
    if (started == 0) {
        return wf_bridge_record_state(record) != WF_COMPLETION_PENDING;
    }
    deadline = started + WF_BRIDGE_JOIN_SPIN_NS;
    for (;;) {
        if (wf_bridge_record_state(record) != WF_COMPLETION_PENDING) {
            return 1;
        }
        turn += 1;
        if ((turn & 0x3fu) == 0) {
            uint64_t now = wf_file_monotonic_ns();
            if (now == 0 || now >= deadline) {
                return 0;
            }
        }
    }
}

/* Join may execute its own queued request, but never another frame's
 * potentially blocking request while helpers exist. Flush deferred native
 * submissions before entering a blocking host call. */
static int wf_bridge_run_own(wf_completion_record *record) {
    if (wf_bridge_file_ready == 0
        || !wf_file_adapter_claim_own(&wf_bridge_adapter, record)) {
        return 0;
    }
    /* The host call below is outside every path the ring can see through. */
    wf_bridge_flush_target();
    wf_file_adapter_run_claimed(&wf_bridge_adapter, record);
    return 1;
}

/* Waits, blocking this thread, until descriptor is ready for events. */
static void wf_bridge_wait_ready(int descriptor, unsigned events) {
    wf_file_readiness readiness;
    readiness.descriptor = descriptor;
    readiness.events = events;
    readiness.ready = 0;
    if (wf_file_wait_readiness(&readiness, 1, -1) < 0) {
        wf_bridge_fail("a join could not wait for a descriptor's readiness");
    }
}

/* Makes a readiness-routed operation: a transfer is retried without
 * waiting until the host takes it, an accept is made once its listener is
 * readable.  A frame's wait does this without blocking the thread
 * (`wf__context_wait`); a blocking join, which no context makes, waits here. */
static void wf_bridge_join_readiness(wf_completion_record *record) {
    const wf_file_request *request = &record->request;
    for (;;) {
        switch (request->kind) {
            case WF_FILE_SOCKET_RECEIVE:
                if (wf_bridge_transfer_now(record)) return;
                wf_bridge_wait_ready(request->operation.receive.descriptor, WF_FILE_READABLE);
                break;
            case WF_FILE_SOCKET_SEND:
                if (wf_bridge_transfer_now(record)) return;
                wf_bridge_wait_ready(request->operation.send.descriptor, WF_FILE_WRITABLE);
                break;
            case WF_FILE_SOCKET_ACCEPT:
                wf_bridge_wait_ready(request->operation.accept.descriptor, WF_FILE_READABLE);
                wf_bridge_execute_here(record);
                return;
            default:
                wf_bridge_execute_here(record);
                return;
        }
    }
}

/* Waits in place for a record: the join the completion probes and the
 * harness make.  A waiting function never calls it; its frame suspends
 * instead (`wf__context_wait`). */
static void wf_bridge_join(wf_completion_record *record) {
    /* A finish reads a record its frame's wait already saw complete, which
     * for a readiness-routed transfer must not be made a second time. */
    if (wf_bridge_record_state(record) == WF_COMPLETION_DONE) return;
    if (record->route == WF_COMPLETION_ROUTE_READINESS) {
        wf_bridge_join_readiness(record);
    }
    if (record->route == WF_COMPLETION_ROUTE_TIMER) {
        /* A sleep joined outside every context has no driver to end it, so
         * the joining thread waits out the clock itself. */
        uint64_t deadline = atomic_load_explicit(&record->deadline, memory_order_relaxed);
        for (;;) {
            uint64_t now = wf_file_monotonic_ns();
            uint64_t epoch;
            if (now >= deadline) break;
            epoch = wf_completion_wake_epoch(&wf_bridge_runtime);
            {
                /* A deadline instant_after saturated lies centuries away, so
                 * the park is bounded to what its milliseconds hold and the
                 * loop parks again. */
                uint64_t left = (deadline - now) / 1000000u + 1u;
                if (left >= UINT32_MAX) left = UINT32_MAX - 1u;
                wf_bridge_park(epoch, (uint32_t)left);
            }
        }
        wf_bridge_timer_result(record, 0);
        wf_completion_record_complete(record);
        return;
    }
    for (;;) {
        if (wf_bridge_record_state(record) == WF_COMPLETION_DONE) return;
        if (wf_bridge_run_own(record) || wf_bridge_progress()) continue;
        /* Capture before checking DONE: publication either precedes this
         * epoch (and its acquire orders the result), or advances the epoch
         * and prevents sleep. The wait implementation registers/rechecks
         * under its native lock, closing the notification-before-park race. */
        uint64_t epoch = wf_completion_wake_epoch(&wf_bridge_runtime);
        if (wf_bridge_record_state(record) != WF_COMPLETION_DONE
            && !wf_bridge_spin_for_completion(record)) {
            uint32_t timeout = UINT32_MAX;
            if (record->route == WF_COMPLETION_ROUTE_STOP) {
                uint64_t deadline = atomic_load_explicit(&record->deadline, memory_order_acquire);
                if (deadline != 0) {
                    uint64_t now = wf_file_monotonic_ns();
                    if (deadline == WF_COMPLETION_DEADLINE_FIRED || now >= deadline) {
                        atomic_store_explicit(&record->deadline, WF_COMPLETION_DEADLINE_FIRED,
                                              memory_order_release);
                        wf__stop_cancel(record);
                        continue;
                    }
                    uint64_t left = (deadline - now) / 1000000u + 1u;
                    timeout = left < UINT32_MAX ? (uint32_t)left : UINT32_MAX - 1u;
                }
            }
            wf_bridge_park(epoch, timeout);
        }
    }
}

int wf__completion_pending(const void *record) {
    if (record == NULL) {
        wf_bridge_fail("a pending test was given no record");
    }
    return wf_bridge_record_state((const wf_completion_record *)record)
        != WF_COMPLETION_DONE;
}

static wf_completion_record *wf_bridge_record_of(const void *record) {
    if (record == NULL) {
        wf_bridge_fail(
            "a join was given no record"
        );
    }
    return (wf_completion_record *)(uintptr_t)record;
}

void wf__completion_file_join(
    const void *record,
    int64_t *value,
    int *error_code
) {
    wf_completion_record *held = wf_bridge_record_of(record);
    if (value == NULL || error_code == NULL) {
        wf_bridge_fail(
            "a join was given no place to publish its result"
        );
    }
    wf_bridge_join(held);
    *value = held->result.value;
    *error_code = held->result.error_code;
}

void wf__completion_file_open_join(
    const void *record,
    int64_t *value,
    int *error_code,
    unsigned *open_outcome
) {
    wf_completion_record *held = wf_bridge_record_of(record);
    if (value == NULL || error_code == NULL || open_outcome == NULL) {
        wf_bridge_fail(
            "an open join was given no place to publish its result"
        );
    }
    wf_bridge_join(held);
    if (held->result.kind != WF_FILE_OPEN_AT
        && held->result.kind != WF_FILE_OPEN_DIRECTORY_WRITE) {
        wf_bridge_fail(
            "an open join was given a record that is not an open"
        );
    }
    *value = held->result.value;
    *error_code = held->result.error_code;
    *open_outcome = (unsigned)held->result.open_outcome;
}

/* The accept's join returns the peer address as three scalars. The ordinary
 * linked implementation builds its SocketAddress value from them, so neither
 * side holds a pointer into the other's layout.
 *
 * A refused accept publishes the all-zero address, which the linked caller
 * ignores: a failed accept carries an error and no peer address. */
void wf__completion_socket_accept_join(
    const void *record,
    int64_t *value,
    int *error_code,
    uint64_t *peer_low,
    uint64_t *peer_high,
    uint32_t *peer_tag
) {
    wf_completion_record *held = wf_bridge_record_of(record);
    if (value == NULL || error_code == NULL || peer_low == NULL
        || peer_high == NULL || peer_tag == NULL) {
        wf_bridge_fail(
            "an accept join was given no place to publish its result"
        );
    }
    wf_bridge_join(held);
    if (held->result.kind != WF_FILE_SOCKET_ACCEPT) {
        wf_bridge_fail(
            "an accept join was given a record that is not an accept"
        );
    }
    *value = held->result.value;
    *error_code = held->result.error_code;
    *peer_low = held->request.operation.accept.peer.portable.words[0];
    *peer_high = held->request.operation.accept.peer.portable.words[1];
    *peer_tag = held->request.operation.accept.peer.portable.port_and_family;
}

/* ----------------------------------------------------------- the submits */

/* Whether the operation has no external action at all, because its transfer
 * range is empty.
 *
 * The emitted code no longer holds this back: with one lowering per operation
 * an empty range is submitted like any other and the runtime completes it, so
 * every kind that carries a byte count answers here -- directory enumeration
 * included, whose host facility refuses a zero-sized batch rather than
 * reporting an empty one (design section 8, "One lowering for every I/O
 * operation"). */
static int wf_bridge_file_request_is_empty(const wf_file_request *request) {
    switch (request->kind) {
        case WF_FILE_READ:
            return request->operation.read.count == 0;
        case WF_FILE_WRITE:
        case WF_FILE_APPEND:
            return request->operation.write.count == 0;
        case WF_FILE_PREAD:
            return request->operation.pread.count == 0;
        case WF_FILE_SOCKET_RECEIVE:
            return request->operation.receive.count == 0;
        case WF_FILE_SOCKET_SEND:
            return request->operation.send.count == 0;
#if defined(WF_FILE_HAS_DIRECTORY_NEXT)
        case WF_FILE_DIRECTORY_NEXT:
            return request->operation.directory_next.count == 0;
#endif
        default:
            return 0;
    }
}

/* Executes the record's operation here and publishes it.
 *
 * This is where an operation with no kernel completion form ends up, and it
 * is the runtime's engine running the operation rather than a path an emitted
 * program can take (design §7.1, primitive 7).  The blocking host call is the
 * one the deleted direct family used to make on the caller's behalf; what
 * changed is that the record is published at the end, so every submit path
 * ends in a published record (design §7).  A refusal the host gives it,
 * including an open that found no descriptor, is the outcome the program
 * sees. Factory quota is ordinary library state outside this private engine;
 * native descriptor refusal is reported unchanged to that library. */
static void wf_bridge_execute_here(wf_completion_record *record) {
    wf_file_result result;
    record->route = WF_COMPLETION_ROUTE_INLINE;
    atomic_fetch_add_explicit(
        &wf_bridge_inline_executions,
        1,
        memory_order_relaxed
    );
    /* The host call below is outside every path the ring can see through. */
    wf_bridge_flush_target();
    result = wf_file_execute_timed(&wf_bridge_adapter, &record->request);
    wf_file_complete_record(record, &result);
}

/* An empty transfer has no external action at all, so there is nothing to
 * execute and nothing to overlap: the record is completed here. */
static void wf_bridge_complete_empty(wf_completion_record *record) {
    wf_file_result result;
    memset(&result, 0, sizeof(result));
    result.head.kind = record->request.kind;
    result.head.value = 0;
    record->route = WF_COMPLETION_ROUTE_INLINE;
    atomic_fetch_add_explicit(
        &wf_bridge_inline_executions,
        1,
        memory_order_relaxed
    );
    wf_file_complete_record(record, &result);
}

/* Queues the record on the bounded POSIX adapter, or executes it here when
 * that adapter cannot be built.  Either way the record is the runtime's. */
static void wf_bridge_submit_file(wf_completion_record *record) {
    if (!wf_bridge_ensure_file()) {
        wf_bridge_execute_here(record);
        return;
    }
    if (wf_file_adapter_submit(&wf_bridge_adapter, record)
        != WF_FILE_TARGET_OWNS) {
        /* The shape was checked before the record was filled, so the only
         * answer left is an adapter that has stopped admitting -- the process
         * is exiting -- and the operation is executed here instead of being
         * left unpublished. */
        wf_bridge_execute_here(record);
        return;
    }
    wf_bridge_notify_target();
}

/* Whether a positioned transfer is better made where it was stated than
 * queued.
 *
 * The completion path exists so that a program is not stalled by a wait it
 * could have overlapped.  When the bounded adapter holds no helper, has
 * nothing queued, and has measured its own operations as not waiting, there is
 * no wait to overlap and no other thread to overlap it on: the queued
 * operation would be executed by this very thread, at its join, after a queue
 * crossing.  Executing it here is the same host call without any of that, and
 * the record is published at the end either way, so this is a throughput
 * choice and never an outcome.
 *
 * Only a *positioned* transfer takes it, and that is the whole liveness
 * argument.  An offset is meaningful only on a seekable object, and the typed
 * opens that produce one admit nothing but a regular file, so a positioned
 * read waits on storage.  A non-positioned read or write may be waiting on
 * something another part of the same program has to do — a pipe the program
 * itself must drain — and running one where it was stated could stall the very
 * thread that would unblock it.  Those keep the queue.
 *
 * A written WF_IO_HELPERS takes nothing inline: it pins the route with the
 * count.
 *
 * The measurement keeps running while this is true, because every inline
 * execution is timed by the same adapter, so a program whose reads start
 * waiting is queueing again within a few operations. */
static int wf_bridge_positioned_read_runs_on_caller(uint64_t count) {
    return count != 0
        && wf_bridge_helpers_pinned == 0
        && wf_bridge_file_ready != 0
        && wf_file_adapter_transfer_runs_on_caller(&wf_bridge_adapter);
}

/* Fills the record's scheduler words and clears the engine state every route
 * reads.  Called once, by submit, before any engine can see the record. */
static wf_completion_record *wf_bridge_begin(void *record) {
    wf_completion_record *held;
    if (record == NULL) {
        wf_bridge_fail(
            "a submit was given no record"
        );
    }
    wf_bridge_require();
    held = (wf_completion_record *)record;
    memset(held, 0, sizeof(*held));
    wf_completion_record_init(held);
    /* The deadline its body handed over, which no later submit inherits. */
    atomic_store_explicit(&held->deadline, wf_bridge_next_deadline, memory_order_relaxed);
    wf_bridge_next_deadline = 0;
    held->route = WF_COMPLETION_ROUTE_NONE;
    held->opened_descriptor = -1;
    held->open_outcome = WF_FILE_OPEN_SUCCEEDED;
    return held;
}

/* Completes a socket transfer here when the host answers it without waiting:
 * the operation's outcome is the host's own, and nothing parks, wakes, or
 * crosses a ring for an answer that was already there. */
static int wf_bridge_transfer_now(wf_completion_record *record) {
    wf_file_result result;
    if (!wf_file_transfer_now(&record->request, &result)) {
        return 0;
    }
    record->route = WF_COMPLETION_ROUTE_INLINE;
    atomic_fetch_add_explicit(
        &wf_bridge_inline_executions,
        1,
        memory_order_relaxed
    );
    wf_file_complete_record(record, &result);
    return 1;
}

/* Whether a kind is one the readiness route makes: a socket transfer or an
 * accept, which a descriptor's readiness answers. */
static int wf_bridge_readiness_kind(const wf_completion_record *record) {
    switch (record->request.kind) {
        case WF_FILE_SOCKET_RECEIVE:
        case WF_FILE_SOCKET_SEND:
        case WF_FILE_SOCKET_ACCEPT:
            return 1;
        default:
            return 0;
    }
}

/* Whether a socket operation this thread would otherwise block in has to
 * wait for its descriptor's readiness instead: other contexts share the
 * thread [WAIT-2], and no ring took the operation.  Its join waits for the
 * descriptor and then makes the operation, which cannot wait by then. */
static int wf_bridge_waits_for_readiness(const wf_completion_record *record) {
    if (atomic_load_explicit(&wf_context_live, memory_order_relaxed) == 0u
        || !wf_file_readiness_supported()) {
        return 0;
    }
    return wf_bridge_readiness_kind(record);
}

/* Hands the record to whichever engine can take it, in the one order every
 * submit uses: the ring where it has a form for this kind, then the readiness
 * route for a socket operation that must not block this thread, then the
 * bounded adapter, and the engine here when none applies.  Every path ends in
 * a record the runtime owns, so there is nothing to answer. */
static void wf_bridge_dispatch_bound(wf_completion_record *record, int bounded,
                                     int readiness) {
    if (wf_bridge_file_request_is_empty(&record->request)) {
        wf_bridge_complete_empty(record);
        return;
    }
    /* A deadline reached before dispatch has already ended the wait. No
     * engine has produced an outcome yet, so submitting now could transfer
     * bytes after the required zero-transfer DeadlinePassed outcome. Later
     * deadline races still preserve an engine's completed transfer. */
    uint64_t deadline = atomic_load_explicit(&record->deadline, memory_order_relaxed);
    if (deadline != 0 && wf_file_monotonic_ns() >= deadline) {
        /* Real watches publish their registration only after native unwind.
         * Leave that wait intent pending for timer service rather than
         * bypassing adoption with an inline terminal record. */
        wf_context *self = wf_context_current;
        if (self != NULL && self->cancel != NULL
            && (void *)record == self->operation.bytes) {
            record->route = WF_COMPLETION_ROUTE_TIMER;
            return;
        }
        atomic_store_explicit(&record->deadline, WF_COMPLETION_DEADLINE_FIRED,
                              memory_order_release);
        record->route = WF_COMPLETION_ROUTE_INLINE;
        record->result.kind = record->request.kind;
        record->result.value = -1;
        record->result.error_code = wf_file_cancelled_error();
        wf_completion_record_complete(record);
        return;
    }
    if (wf_bridge_ring_offer(record)) {
        return;
    }
    if (readiness && (wf_bridge_waits_for_readiness(record)
        || (bounded && wf_bridge_readiness_kind(record) && wf_file_readiness_supported()))) {
        record->route = WF_COMPLETION_ROUTE_READINESS;
        return;
    }
    if (bounded) {
        if (!readiness && !wf_bridge_ensure_file()) wf__runtime_exhausted();
        /* An operation with a deadline [PRE-2] is never made on the driver
         * thread, which is the thread that has to end it: the helpers take
         * it, and the program keeps every later operation on them, as once
         * a context other than the root starts, since a program that bounds
         * a wait waits on another party.  A pinned pool keeps its count
         * except for one more helper when none is free to take this
         * operation. */
        wf_bridge_hold_for_contexts();
        if (atomic_load_explicit(&wf_bridge_helpers_pinned, memory_order_relaxed) != 0) {
            (void)wf_file_adapter_grow_for_deadline(&wf_bridge_adapter);
        }
    }
    wf_bridge_submit_file(record);
}

static void wf_bridge_dispatch(wf_completion_record *record) {
    wf_bridge_dispatch_bound(record,
        atomic_load_explicit(&record->deadline, memory_order_relaxed) != 0, 1);
}

/* Only a real watch reaches here. Save context-private intent, then read
 * fired before dispatch. Driver-list registration waits for native unwind.
 * Always return pending (2) after dispatch so context_wait clears an intent
 * even when an immediate completion permits a fairness yield. */
static int wf_bridge_dispatch_watched(wf_completion_record *record, void *opaque) {
    wf_context *self = wf_context_current;
    wf_driver *driver = wf_driver_self;
    wf_cancel *source = opaque;
    if (self == NULL || driver == NULL || (void *)record != self->operation.bytes)
        wf_bridge_fail("a watched host operation was submitted outside its context");
    self->cancel = source;
    self->timer_at = atomic_load_explicit(&record->deadline, memory_order_relaxed);
    if (atomic_load_explicit(&source->fired, memory_order_acquire)) {
        self->cancel = NULL;
        record->wait_cancelled = 1;
        atomic_store_explicit(&record->deadline, WF_COMPLETION_DEADLINE_FIRED,
                              memory_order_release);
        if (record->request.kind == WF_FILE_STOP_NEXT) {
            record->route = WF_COMPLETION_ROUTE_STOP;
            wf__stop_next(record);
        } else {
            record->route = WF_COMPLETION_ROUTE_INLINE;
            record->result.kind = record->request.kind;
            record->result.value = -1;
            record->result.error_code = wf_file_cancelled_error();
            wf_completion_record_complete(record);
        }
        return 1;
    }
    /* A native ring wakes through its epoch endpoint. Without one, helpers
     * provide the same wake and deadline cancellation path; a blocking
     * readiness poll cannot be interrupted by the driver's condition wake. */
    if (self->timer_at == 0)
        atomic_store_explicit(&record->deadline, UINT64_MAX - 1u, memory_order_relaxed);
    if (record->request.kind == WF_FILE_SLEEP) {
        if (wf_file_monotonic_ns() >= self->timer_at)
            wf_bridge_complete_empty(record);
        else record->route = WF_COMPLETION_ROUTE_TIMER;
    } else if (record->request.kind == WF_FILE_STOP_NEXT) {
        record->route = WF_COMPLETION_ROUTE_STOP;
        wf__stop_next(record);
    } else wf_bridge_dispatch_bound(record, 1, 0);
    return 2;
}

static wf_completion_record *wf_bridge_file_read_begin(int descriptor, void *buffer, uint64_t count, void *record) {
    wf_completion_record *held = wf_bridge_begin(record);
    if ((buffer == NULL && count != 0) || (uint64_t)(size_t)count != count) {
        wf_bridge_fail(
            "a read was submitted with a buffer and a count that do not describe a range"
        );
    }
    held->request.kind = WF_FILE_READ;
    held->request.operation.read.descriptor = descriptor;
    held->request.operation.read.buffer = buffer;
    held->request.operation.read.count = (size_t)count;
    return held;
}

void wf__completion_file_read_submit(int descriptor, void *buffer, uint64_t count, void *record) {
    wf_completion_record *held = wf_bridge_file_read_begin(descriptor, buffer, count, record);
    wf_bridge_dispatch(held);
}

int wf__completion_file_read_watched_submit(int descriptor, void *buffer, uint64_t count, void *cancel, void *record) {
    return wf_bridge_dispatch_watched(wf_bridge_file_read_begin(descriptor, buffer, count, record), cancel);
}

/* Publishes a refusal the host itself would have made, without asking it.
 *
 * A failed outcome and a terminated process are different things, and only
 * one of them is what an offset the target ABI cannot express deserves: the
 * writer may spell any `u64` offset, and the host answers an offset above
 * `INT64_MAX` with EINVAL.  The record is completed with exactly that answer,
 * so the ordinary linked caller builds its failed outcome from that error.
 * No host request is executed, so the inline-execution count
 * is untouched; the publication count is not, because this is one record's
 * one terminal completion. */
static void wf_bridge_complete_refused(
    wf_completion_record *record,
    int error_code
) {
    record->route = WF_COMPLETION_ROUTE_INLINE;
    record->result.kind = record->request.kind;
    record->result.value = -1;
    record->result.error_code = error_code;
    wf_completion_record_complete(record);
}

void wf__completion_file_pread_submit(
    int descriptor,
    void *buffer,
    uint64_t count,
    uint64_t file_offset,
    void *record
) {
    wf_completion_record *held = wf_bridge_begin(record);
    if ((buffer == NULL && count != 0) || (uint64_t)(size_t)count != count) {
        wf_bridge_fail(
            "a positioned read was submitted with a buffer and a count that do not describe a range"
        );
    }
    held->request.kind = WF_FILE_PREAD;
    held->request.operation.pread.descriptor = descriptor;
    held->request.operation.pread.buffer = buffer;
    held->request.operation.pread.count = (size_t)count;
    if (file_offset > (uint64_t)INT64_MAX) {
        wf_bridge_complete_refused(held, EINVAL);
        return;
    }
    held->request.operation.pread.offset = (int64_t)file_offset;
    if (wf_bridge_file_request_is_empty(&held->request)) {
        wf_bridge_complete_empty(held);
        return;
    }
    /* The ring first, then the throughput choice below, then the queue.  A
     * positioned read the ring takes is never a candidate for running inside
     * submit: the ring has no wait for this thread to overlap. */
    if (wf_bridge_ring_offer(held)) {
        return;
    }
    if (wf_bridge_positioned_read_runs_on_caller(count)) {
        wf_bridge_execute_here(held);
        return;
    }
    wf_bridge_submit_file(held);
}

static wf_completion_record *wf_bridge_file_write_begin(int descriptor, const void *buffer, uint64_t count, void *record) {
    wf_completion_record *held = wf_bridge_begin(record);
    if ((buffer == NULL && count != 0) || (uint64_t)(size_t)count != count) {
        wf_bridge_fail(
            "a write was submitted with a buffer and a count that do not describe a range"
        );
    }
    /* write_once is an unpositioned OutputStream operation. The native adapter's
     * write request fixes an explicit offset, which would change regular
     * file-offset semantics and is not a meaningful stream offset. Until a
     * Linux request kind is qualified for exact write(2) current-position and
     * append/stream behavior, this stays on the bounded typed adapter, which
     * `wf_linux_io_uring_carries` answers by having no form for WF_FILE_WRITE. */
    held->request.kind = WF_FILE_WRITE;
    held->request.operation.write.descriptor = descriptor;
    held->request.operation.write.buffer = buffer;
    held->request.operation.write.count = (size_t)count;
    return held;
}

void wf__completion_file_write_submit(int descriptor, const void *buffer, uint64_t count, void *record) {
    wf_completion_record *held = wf_bridge_file_write_begin(descriptor, buffer, count, record);
    wf_bridge_dispatch(held);
}

int wf__completion_file_write_watched_submit(int descriptor, const void *buffer, uint64_t count, void *cancel, void *record) {
    return wf_bridge_dispatch_watched(wf_bridge_file_write_begin(descriptor, buffer, count, record), cancel);
}

/* The one place an ABI the emitter emits per target reaches this unit.
 *
 * A Windows open has to know which resource the descriptor will become before
 * it opens, because the access and the create options it asks the namespace
 * for differ by that answer; no other target's open does, and every other
 * target's leaf ignores the field the argument fills.  So the emitter emits
 * one more argument on that target alone (`emitter/completion.rs`,
 * COMPLETION_WINDOWS_RUNTIME_DECLARATIONS) and this signature follows it.
 * Nothing else in this unit is `#if`-forked, and this is a difference in an
 * ABI rather than a fork of any logic: both arms fill the same record and both
 * fall into the same routing below. */
void wf__completion_file_open_at_submit(
    int directory,
    const char *path,
    int flags,
    unsigned mode,
    unsigned has_mode,
    unsigned expected_kind,
#if defined(_WIN32)
    unsigned descriptor_class,
#endif
    void *record
) {
    wf_completion_record *held = wf_bridge_begin(record);
    if (path == NULL || has_mode > 1u
        || expected_kind > WF_FILE_EXPECT_DIRECTORY) {
        wf_bridge_fail(
            "an open was submitted with no path, or with a mode or expected kind out of range"
        );
    }
    /* The name is the submitting frame's own and stays live until the join,
     * so nothing is copied and no length can refuse the completion path
     * (design §5). */
    held->request.kind = WF_FILE_OPEN_AT;
    held->request.operation.open_at.directory = directory;
    held->request.operation.open_at.path = path;
    held->request.operation.open_at.flags = flags;
    held->request.operation.open_at.mode = mode;
    held->request.operation.open_at.has_mode = has_mode;
    held->request.operation.open_at.expected_kind =
        (enum wf_file_expected_kind)expected_kind;
#if defined(_WIN32)
    held->request.operation.open_at.descriptor_class = descriptor_class;
#endif
    wf_bridge_dispatch(held);
}

void wf__completion_file_close_submit(
    int descriptor,
    void *record
) {
    wf_completion_record *held = wf_bridge_begin(record);
    held->request.kind = WF_FILE_CLOSE;
    held->request.operation.close.descriptor = descriptor;
    wf_bridge_dispatch(held);
}

int wf__completion_snapshot_finish_submit(void *owner, uint32_t abort_requested,
                                         void *record) {
    wf_completion_record *held = wf_bridge_begin(record);
    if (owner == NULL || abort_requested > 1u) {
        wf_bridge_fail("a snapshot completion has no owned job");
    }
    held->request.kind = WF_FILE_SNAPSHOT_FINISH;
    held->request.operation.snapshot.owner = owner;
    held->request.operation.snapshot.abort_requested = abort_requested;
    /* A child can wait for output capacity. Its collector must run off the
     * executor so other contexts continue, including the writer being served.
     * No deadline is invented; finish and abort await confirmed termination. */
    wf_bridge_dispatch_bound(held, 1, 0);
    return wf__completion_pending(held) ? 2 : 1;
}

void wf__completion_file_append_submit(
    int descriptor,
    const void *buffer,
    uint64_t count,
    void *record
) {
    wf_completion_record *held = wf_bridge_begin(record);
    if ((buffer == NULL && count != 0) || (uint64_t)(size_t)count != count) {
        wf_bridge_fail(
            "an append was submitted with a buffer and a count that do not describe a range"
        );
    }
    held->request.kind = WF_FILE_APPEND;
    held->request.operation.write.descriptor = descriptor;
    held->request.operation.write.buffer = buffer;
    held->request.operation.write.count = (size_t)count;
    wf_bridge_dispatch(held);
}

void wf__completion_file_sync_submit(
    int descriptor,
    void *record
) {
    wf_completion_record *held = wf_bridge_begin(record);
    held->request.kind = WF_FILE_SYNC;
    held->request.operation.close.descriptor = descriptor;
    wf_bridge_dispatch(held);
}

void wf__completion_directory_write_open_submit(int directory, const void *path, void *record) {
    wf_completion_record *held = wf_bridge_begin(record);
    held->request.kind = WF_FILE_OPEN_DIRECTORY_WRITE;
    held->request.operation.open_at.directory = directory;
    held->request.operation.open_at.path = path;
    wf_bridge_dispatch(held);
}

void wf__completion_file_rename_submit(
    int directory, const void *from, const void *to, void *record
) {
    wf_completion_record *held = wf_bridge_begin(record);
    held->request.kind = WF_FILE_RENAME;
    held->request.operation.rename.directory = directory;
    held->request.operation.rename.to_directory = directory;
    held->request.operation.rename.from = from;
    held->request.operation.rename.to = to;
    wf_bridge_dispatch(held);
}

void wf__completion_file_move_submit(
    int from_directory, const void *from, int to_directory, const void *to, void *record
) {
    wf_completion_record *held = wf_bridge_begin(record);
    held->request.kind = WF_FILE_MOVE;
    held->request.operation.rename.directory = from_directory;
    held->request.operation.rename.to_directory = to_directory;
    held->request.operation.rename.from = from;
    held->request.operation.rename.to = to;
    wf_bridge_dispatch(held);
}

void wf__completion_file_remove_submit(int directory, const void *path, void *record) {
    wf_completion_record *held = wf_bridge_begin(record);
    held->request.kind = WF_FILE_REMOVE;
    held->request.operation.remove.directory = directory;
    held->request.operation.remove.path = path;
    wf_bridge_dispatch(held);
}

void wf__completion_directory_sync_submit(int directory, void *record) {
    wf_completion_record *held = wf_bridge_begin(record);
    held->request.kind = WF_FILE_SYNC_DIRECTORY;
    held->request.operation.close.descriptor = directory;
    wf_bridge_dispatch(held);
}

void wf__completion_file_truncate_submit(
    int descriptor,
    uint64_t length,
    void *record
) {
    wf_completion_record *held = wf_bridge_begin(record);
    held->request.kind = WF_FILE_TRUNCATE;
    held->request.operation.truncate.descriptor = descriptor;
    held->request.operation.truncate.length = length;
    wf_bridge_dispatch(held);
}

/* A sleep has no engine: the driver whose context waits on the record
 * completes it at its deadline, and one already reached completes here. */
void wf__completion_sleep_submit(
    uint64_t deadline,
    void *record
) {
    wf_completion_record *held = wf_bridge_begin(record);
    held->request.kind = WF_FILE_SLEEP;
    atomic_store_explicit(&held->deadline, deadline, memory_order_relaxed);
    if (wf_file_monotonic_ns() >= deadline) {
        wf_bridge_complete_empty(held);
        return;
    }
    held->route = WF_COMPLETION_ROUTE_TIMER;
}

void wf__completion_stop_next_submit(void *record) {
    wf_completion_record *held = wf_bridge_begin(record);
    held->request.kind = WF_FILE_STOP_NEXT;
    held->route = WF_COMPLETION_ROUTE_STOP;
    wf__stop_next(held);
}

int wf__completion_sleep_watched_submit(uint64_t deadline, void *cancel, void *record) {
    wf_completion_record *held = wf_bridge_begin(record);
    held->request.kind = WF_FILE_SLEEP;
    atomic_store_explicit(&held->deadline, deadline, memory_order_relaxed);
    return wf_bridge_dispatch_watched(held, cancel);
}

int wf__completion_stop_next_watched_submit(void *cancel, void *record) {
    wf_completion_record *held = wf_bridge_begin(record);
    held->request.kind = WF_FILE_STOP_NEXT;
    return wf_bridge_dispatch_watched(held, cancel);
}

void wf__completion_stop_close_submit(void *record) {
    wf_completion_record *held = wf_bridge_begin(record);
    held->request.kind = WF_FILE_STOP_CLOSE;
    held->route = WF_COMPLETION_ROUTE_INLINE;
    int error = wf__stop_close();
    held->result.kind = held->request.kind;
    held->result.value = error == 0 ? 0 : -1;
    held->result.error_code = error;
    wf_completion_record_complete(held);
}

/* The six TCP submits.
 *
 * Each fills one arm of the request union and falls into the one routing
 * `wf_bridge_dispatch` performs for every kind: the ring where it has a form,
 * the bounded adapter otherwise, and the engine here when neither applies.
 * The addresses arrive as the three scalars an emitted `SocketAddress` value
 * is and are stored in the record in that form; whichever engine takes the
 * operation converts them into the host's own record, because the shape of
 * that record is the leaf's business and not this unit's. */
static void wf_bridge_socket_endpoint(
    wf_completion_record *held,
    uint64_t address_low,
    uint64_t address_high,
    uint32_t port_and_family
) {
    held->request.operation.endpoint.descriptor = -1;
    held->request.operation.endpoint.address_length = 0u;
    held->request.operation.endpoint.address.portable.words[0] = address_low;
    held->request.operation.endpoint.address.portable.words[1] = address_high;
    held->request.operation.endpoint.address.portable.port_and_family =
        port_and_family;
}

void wf__completion_socket_listen_submit(
    uint64_t address_low,
    uint64_t address_high,
    uint32_t port_and_family,
    void *record
) {
    wf_completion_record *held = wf_bridge_begin(record);
    held->request.kind = WF_FILE_SOCKET_LISTEN;
    wf_bridge_socket_endpoint(held, address_low, address_high, port_and_family);
    wf_bridge_dispatch(held);
}

static wf_completion_record *wf_bridge_accept_begin(int listener, void *record) {
    wf_completion_record *held = wf_bridge_begin(record);
    if (listener < 0) {
        wf_bridge_fail(
            "an accept was submitted with no listener"
        );
    }
    held->request.kind = WF_FILE_SOCKET_ACCEPT;
    held->request.operation.accept.descriptor = listener;
    /* The whole of the storage the host may write, so a peer of either family
     * fits and the host reports back what it actually used. */
    held->request.operation.accept.peer_length =
        (unsigned)sizeof(held->request.operation.accept.peer.native);
    return held;
}

void wf__completion_socket_accept_submit(int listener, void *record) {
    wf_bridge_dispatch(wf_bridge_accept_begin(listener, record));
}

int wf__completion_socket_accept_watched_submit(int listener, void *cancel, void *record) {
    return wf_bridge_dispatch_watched(wf_bridge_accept_begin(listener, record), cancel);
}

static wf_completion_record *wf_bridge_socket_connect_begin(uint64_t address_low, uint64_t address_high, uint32_t port_and_family, void *record) {
    wf_completion_record *held = wf_bridge_begin(record);
    held->request.kind = WF_FILE_SOCKET_CONNECT;
    wf_bridge_socket_endpoint(held, address_low, address_high, port_and_family);
    return held;
}

void wf__completion_socket_connect_submit(uint64_t address_low, uint64_t address_high, uint32_t port_and_family, void *record) {
    wf_completion_record *held = wf_bridge_socket_connect_begin(address_low, address_high, port_and_family, record);
    wf_bridge_dispatch(held);
}

int wf__completion_socket_connect_watched_submit(uint64_t address_low, uint64_t address_high, uint32_t port_and_family, void *cancel, void *record) {
    return wf_bridge_dispatch_watched(wf_bridge_socket_connect_begin(address_low, address_high, port_and_family, record), cancel);
}

static wf_completion_record *wf_bridge_receive_begin(int descriptor, void *buffer,
                                                      uint64_t count, void *record) {
    wf_completion_record *held = wf_bridge_begin(record);
    if ((buffer == NULL && count != 0) || (uint64_t)(size_t)count != count) {
        wf_bridge_fail(
            "a receive was submitted with a buffer and a count that do not describe a range"
        );
    }
    held->request.kind = WF_FILE_SOCKET_RECEIVE;
    held->request.operation.receive.descriptor = descriptor;
    held->request.operation.receive.buffer = buffer;
    held->request.operation.receive.count = (size_t)count;
    return held;
}

int wf__completion_socket_receive_watched_submit(int descriptor, void *buffer,
                                                uint64_t count, void *cancel, void *record) {
    return wf_bridge_dispatch_watched(
        wf_bridge_receive_begin(descriptor, buffer, count, record), cancel);
}

void wf__completion_socket_receive_submit(int descriptor, void *buffer,
                                          uint64_t count, void *record) {
    wf_completion_record *held = wf_bridge_receive_begin(descriptor, buffer, count, record);
    /* With other contexts live and a ring to wait in, the receive goes to the
     * ring at once: the scheduler submits it with every other staged
     * operation in one entry, where a first attempt here costs a system call
     * of its own and, when the peer has not answered yet, gains nothing
     * (`WAITS.md`, Experiment 2). */
    if (!(atomic_load_explicit(&wf_context_live, memory_order_relaxed) != 0u
          && wf_bridge_ring_ready())
        && wf_bridge_transfer_now(held)) {
        return;
    }
    wf_bridge_dispatch(held);
}

static wf_completion_record *wf_bridge_socket_send_begin(int descriptor, const void *buffer, uint64_t count, void *record) {
    wf_completion_record *held = wf_bridge_begin(record);
    if ((buffer == NULL && count != 0) || (uint64_t)(size_t)count != count) {
        wf_bridge_fail(
            "a send was submitted with a buffer and a count that do not describe a range"
        );
    }
    held->request.kind = WF_FILE_SOCKET_SEND;
    held->request.operation.send.descriptor = descriptor;
    held->request.operation.send.buffer = buffer;
    held->request.operation.send.count = (size_t)count;
    return held;
}

void wf__completion_socket_send_submit(int descriptor, const void *buffer, uint64_t count, void *record) {
    wf_completion_record *held = wf_bridge_socket_send_begin(descriptor, buffer, count, record);
    if (wf_bridge_transfer_now(held)) {
        return;
    }
    wf_bridge_dispatch(held);
}

int wf__completion_socket_send_watched_submit(int descriptor, const void *buffer, uint64_t count, void *cancel, void *record) {
    return wf_bridge_dispatch_watched(wf_bridge_socket_send_begin(descriptor, buffer, count, record), cancel);
}

void wf__completion_socket_shutdown_submit(
    int descriptor,
    unsigned direction,
    void *record
) {
    wf_completion_record *held = wf_bridge_begin(record);
    if (direction > (unsigned)WF_SOCKET_DIRECTION_SEND) {
        wf_bridge_fail(
            "a half-close was submitted with a direction this contract cannot mean"
        );
    }
    held->request.kind = WF_FILE_SOCKET_SHUTDOWN;
    held->request.operation.shutdown.descriptor = descriptor;
    held->request.operation.shutdown.direction =
        (enum wf_socket_direction)direction;
    wf_bridge_dispatch(held);
}

int wf__completion_socket_local_address(
    int descriptor,
    uint64_t *address_low,
    uint64_t *address_high,
    uint32_t *port_and_family
) {
    wf_socket_address address;
    int refusal;
    if (address_low == NULL || address_high == NULL || port_and_family == NULL) {
        wf_bridge_fail(
            "a local-address query was given no place to publish its result"
        );
    }
    refusal = wf_file_socket_local_address(descriptor, &address);
    *address_low = address.words[0];
    *address_high = address.words[1];
    *port_and_family = address.port_and_family;
    return refusal;
}

void wf__completion_directory_next_submit(
    int descriptor,
    void *buffer,
    uint64_t count,
    int64_t *position,
    void *record
) {
#if defined(WF_FILE_HAS_DIRECTORY_NEXT)
    wf_completion_record *held = wf_bridge_begin(record);
    if (position == NULL || (buffer == NULL && count != 0)
        || (uint64_t)(size_t)count != count) {
        wf_bridge_fail(
            "a directory read was submitted with no position, or with a buffer and a count that do not describe a range"
        );
    }
    held->request.kind = WF_FILE_DIRECTORY_NEXT;
    held->request.operation.directory_next.descriptor = descriptor;
    held->request.operation.directory_next.buffer = buffer;
    held->request.operation.directory_next.count = (size_t)count;
    held->request.operation.directory_next.position = position;
    wf_bridge_dispatch(held);
#else
    /* This private engine build has no enumeration request kind. A linked
     * library must not call an engine facility absent from its build. */
    (void)descriptor;
    (void)buffer;
    (void)count;
    (void)position;
    (void)record;
    wf_bridge_fail(
        "this target has no directory enumeration facility and no such request may reach this entry"
    );
#endif
}

/* ------------------------------------------------------- the statistics */

uint64_t wf__completion_wait_announcements(void) {
    return atomic_load_explicit(&wf_bridge_wake_ready, memory_order_acquire) == 0
        ? 0
        : atomic_load_explicit(&wf_bridge_runtime.stat_parks, memory_order_relaxed);
}

uint64_t wf__completion_wait_signals(void) {
    return atomic_load_explicit(&wf_bridge_wake_ready, memory_order_acquire) == 0
        ? 0
        : atomic_load_explicit(&wf_bridge_runtime.stat_wake_signals, memory_order_relaxed);
}

uint64_t wf__completion_file_submissions(void) {
    uint64_t submissions = wf_bridge_file_ready == 0
        ? 0
        : wf_file_adapter_statistics_snapshot(&wf_bridge_adapter).submissions;
    return submissions + wf_bridge_ring_submissions();
}

uint64_t wf__completion_file_fallback_submissions(void) {
    return wf_bridge_file_ready == 0
        ? 0
        : wf_file_adapter_statistics_snapshot(&wf_bridge_adapter).submissions;
}

/* Calls this process made to carry staged submissions to the kernel, where the
 * ring defers its doorbell.  With `io_uring`'s doorbell deferred this stays far
 * below the submission count, and the distance between the two is what
 * deferring bought; a ring that carries each request inside the call that
 * issues it, as the completion port does, answers zero. */
uint64_t wf__completion_native_ring_submission_enters(void) {
    return wf_bridge_ring_submission_enters();
}

uint64_t wf__completion_file_helper_executions(void) {
    return wf_bridge_file_ready == 0
        ? 0
        : wf_file_adapter_statistics_snapshot(&wf_bridge_adapter)
            .helper_executions;
}

uint64_t wf__completion_target_helper_count(void) {
    return (uint64_t)wf_file_adapter_helper_count(&wf_bridge_adapter);
}

uint64_t wf__completion_target_helper_executions(void) {
    return wf__completion_file_helper_executions();
}

uint64_t wf__completion_publications(void) {
    return atomic_load_explicit(&wf_bridge_publications, memory_order_relaxed);
}

uint64_t wf__completion_inline_executions(void) {
    return atomic_load_explicit(
        &wf_bridge_inline_executions,
        memory_order_relaxed
    );
}

uint64_t wf__completion_native_ring_submissions(void) {
    return wf_bridge_ring_submissions();
}

/* The ceiling of this bridge's own WF_IO_HELPERS setting, answered for the
 * core's entry so that a setting this runtime cannot mean ends the run before
 * the program body rather than at its first operation (`sched/entry.h`). */
unsigned long wf__sched_helper_ceiling(void) {
    return (unsigned long)WF_BRIDGE_MAX_HELPERS;
}

/* ---------------------------------------------------- deadline records */

void wf__completion_next_deadline(uint64_t deadline) {
    wf_bridge_next_deadline = deadline;
}

static int wf_bridge_bound_ended(const void *record) {
    const wf_completion_record *held = (const wf_completion_record *)record;
    return atomic_load_explicit(&held->deadline, memory_order_acquire)
            == WF_COMPLETION_DEADLINE_FIRED
        && held->result.value < 0
        && wf_file_error_is_cancellation(held->result.error_code);
}

int wf__completion_deadline_passed(const void *record) {
    return wf_bridge_bound_ended(record) && !((const wf_completion_record *)record)->wait_cancelled;
}

int wf__completion_cancelled(const void *record) {
    return wf_bridge_bound_ended(record) && ((const wf_completion_record *)record)->wait_cancelled;
}

uint64_t wf__completion_monotonic_ns(void) {
    return wf_file_monotonic_ns();
}

/* Asks the route that holds a record whose deadline has passed to give its
 * operation up [PRE-2].  Returns nonzero when the driver should ask again,
 * because a helper may not have entered its host call when it was asked. */
static int wf_bridge_cancel(wf_completion_record *record) {
    if (wf_bridge_record_state(record) == WF_COMPLETION_DONE) {
        return 0;
    }
    switch (record->route) {
#if defined(__linux__)
        case WF_COMPLETION_ROUTE_LINUX_IO_URING: {
            int error = wf_linux_io_uring_cancel(wf_bridge_linux_current(), record);
            if (error != 0) {
                wf_bridge_fail_with_code(
                    "the io_uring target failed while cancelling an operation",
                    error
                );
            }
            return 0;
        }
#endif
#if defined(_WIN32)
        case WF_COMPLETION_ROUTE_WINDOWS_IOCP:
            wf_windows_iocp_cancel(record);
            return 0;
#endif
        case WF_COMPLETION_ROUTE_STOP:
            wf__stop_cancel(record);
            return 0;
        case WF_COMPLETION_ROUTE_FILE_ADAPTER:
            return wf_file_adapter_cancel(&wf_bridge_adapter, record);
        default:
            return 0;
    }
}
