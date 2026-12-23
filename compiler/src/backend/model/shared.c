/* The runtime's shared objects under GenMC: the production source
 * (completion/bridge.c) with one hand-made driver and context per thread,
 * as shared_take_witness.c makes them. Each CASE is one small client. The
 * object's plain word counts the statements, so two holders at once race; a
 * parked context whose wake is lost spins for ever on its run queue, which
 * --check-liveness reports. run.sh holds the cases, their flags and what
 * each must give. The flags:
 *   DUE   how many vain wakes each statement starts with: at 2, the
 *         runtime's WF_SHARED_HANDOFF, an unlock hands a parked statement
 *         the object; at 0 it wakes it to try again.
 *   AGED  every watch is older than WF_GUARD_TURN_AGE_NS when a write sweeps,
 *         so its notification reserves the object; without it, none is. */
#include <genmc.h>
#define __builtin_ia32_pause() __VERIFIER_assume(0)
#define WF_SHARED_TAKE_WITNESS 1
#define WF_SHARED_SPINS 0u /* a statement that misses parks at once */
#define WF_CONTEXT_RECORD_BUCKETS 1u
/* GenMC's pthread.h and stdio.h lack what other parts of the unit name. */
#define _BITS_PTHREADTYPES_COMMON_H 1
#include <pthread.h>
#include <stddef.h>
typedef struct { int unused; } pthread_cond_t;
int snprintf(char *restrict, size_t, const char *restrict, ...);
unsigned long long strtoull(const char *restrict, char **restrict, int);
#include "completion/file_adapter.h"
/* GenMC sets every byte of static storage up again for each execution. */
#undef WF_FILE_READINESS_BATCH
#define WF_FILE_READINESS_BATCH 1u
/* The spin lock's test-and-set as the compare-and-swap whose failure only
 * reads: GenMC then sees a waiting thread as spinning, not as stopped, and
 * reports a wait that nothing ends. */
static int model_test_and_set(atomic_flag *flag) {
    _Bool clear = 0;
    while (!atomic_compare_exchange_strong_explicit(&flag->_Value, &clear, 1, memory_order_acquire,
                                                    memory_order_relaxed))
        clear = 0;
    return 0;
}
#undef atomic_flag_test_and_set_explicit
#define atomic_flag_test_and_set_explicit(flag, order) model_test_and_set(flag)
/* What the runtime's waits call, inlined: GenMC sees a loop as a wait, which
 * it need not turn again, only when the loop calls nothing. */
#define INLINED __attribute__((always_inline))
typedef struct wf_shared wf_shared;
typedef struct wf_shared_take_claim wf_shared_take_claim;
INLINED void wf_prim_yield(void);
INLINED static void wf_shared_spin(unsigned *spins);
INLINED static int wf_shared_lendable(wf_shared *shared, int exact);
INLINED static void wf_shared_take_witness_missed(void *object, wf_shared_take_claim *claim);
#include "completion/bridge.c"
#include <assert.h>
#include <pthread.h>

int memcmp(const void *a, const void *b, size_t bytes) {
    const unsigned char *x = a, *y = b;
    for (size_t i = 0; i < bytes; i++)
        if (x[i] != y[i]) return x[i] < y[i] ? -1 : 1;
    return 0;
}
/* The host functions the reached code calls. */
void wf_completion_notify_target(wf_completion_runtime *runtime) { (void)runtime; }
static _Thread_local int registering;
#ifdef AGED
uint64_t wf_file_monotonic_ns(void) { return registering ? 1u : 5u * WF_GUARD_TURN_AGE_NS; }
#else
uint64_t wf_file_monotonic_ns(void) { return 1u; }
#endif
void wf_prim_yield(void) {}

typedef struct { wf_driver driver; wf_context context; int frame; } agent;
static agent agents[3];
static _Alignas(64) uint64_t storage[(WF_SHARED_STATE_OFFSET + 8) / 8];
#define OBJECT ((void *)storage)
#define COUNT (storage[WF_SHARED_STATE_OFFSET / 8])

/* A queued take's loop looks again at its grant and at the hint for a hold it
 * may borrow until one of them holds. Waiting for that here, where nothing is
 * written, leaves out only rounds that change nothing and lets GenMC see the
 * loop as a wait. */
static void wf_shared_take_witness_missed(void *object, wf_shared_take_claim *claim) {
    wf_shared *shared = object;
    while (atomic_load_explicit(&claim->granted, memory_order_acquire) == 0u
           && !wf_shared_lendable(shared, 0))
        ;
}

static void bind_agent(agent *a) {
    wf_executor_index = (unsigned)(a - agents);
    wf_driver_self = &a->driver;
    wf_driver_service = &a->driver;
    wf_context_current = &a->context;
}

/* The frame has unwound: what the driver does until it resumes it. */
static void suspend(agent *a) {
    wf_context_current = NULL;
    wf_context_commit_wake(&a->context);
    while (atomic_load_explicit(&a->driver.run_count, memory_order_acquire) == 0u)
        ;
    wf_context *ready = wf_run_take(&a->driver);
    assert(ready == &a->context);
    ready->passes = 0u;
    wf_context_parked_away = 0;
    wf_context_current = ready;
}

static void acquire(agent *a) {
    while (wf__shared_acquire(OBJECT, 1u, &a->frame))
        suspend(a);
}

static void *park(void *arg) { /* a statement that may park */
    agent *a = arg;
    bind_agent(a);
    acquire(a);
    COUNT += 1;
    wf__shared_unlock(OBJECT, 1u);
    return NULL;
}
static void *take(void *arg) { /* a statement that holds something already */
    agent *a = arg;
    bind_agent(a);
    wf__shared_take(OBJECT, 1u);
    COUNT += 1;
    wf__shared_unlock(OBJECT, 1u);
    return NULL;
}
static void *take_twice(void *arg) {
    take(arg);
    return take(arg);
}
static void await_count(agent *a) { /* a guard that waits until COUNT > 0 */
    for (;;) {
        acquire(a);
        if (COUNT != 0)
            break;
        registering = 1;
        int parks = wf__shared_watch(OBJECT, 1u, &a->frame, NULL, "model");
        registering = 0;
        if (parks)
            suspend(a);
    }
}
static void *guarded(void *arg) {
    agent *a = arg;
    bind_agent(a);
    await_count(a);
    COUNT += 1;
    wf__shared_unlock(OBJECT, 1u);
    return NULL;
}
static void *guarded_unwritten(void *arg) { /* its block writes nothing */
    agent *a = arg;
    bind_agent(a);
    await_count(a);
    wf__shared_unlock_unwritten(OBJECT, 1u);
    return NULL;
}

#if CASE == 1
#define THREADS park, park
#elif CASE == 2
#define THREADS park, take
#elif CASE == 3
#define THREADS take, take
#elif CASE == 4
#define THREADS guarded, park
#elif CASE == 5
#define THREADS park, park, park
#elif CASE == 6
#define THREADS park, park, take
#elif CASE == 7
#define THREADS park, take, take
#elif CASE == 8
#define THREADS guarded, park, park
#elif CASE == 9
#define THREADS guarded, guarded, park
#elif CASE == 10
#define THREADS guarded, take
#elif CASE == 11
#define THREADS guarded, park, take
#elif CASE == 12
#define THREADS guarded, take_twice
#define WRITES 3
#elif CASE == 13
#define THREADS guarded_unwritten, guarded_unwritten, park
#define WRITES 1
#else
#error "no such CASE"
#endif
#ifndef WRITES
#define WRITES N /* one of each thread */
#endif

int main(void) {
    void *(*bodies[])(void *) = {THREADS};
    enum { N = sizeof bodies / sizeof *bodies };
    pthread_t threads[N];
    wf_shared *shared = OBJECT;
    atomic_store_explicit(&shared->handles, 1u, memory_order_relaxed);
    for (int i = 0; i < N; i++) {
        agents[i].context.driver = &agents[i].driver;
        agents[i].context.shared_woken = DUE; /* vain wakes so far */
    }
    for (int i = 0; i < N; i++)
        pthread_create(&threads[i], NULL, bodies[i], &agents[i]);
    for (int i = 0; i < N; i++)
        pthread_join(threads[i], NULL);
    assert(COUNT == WRITES);
    assert(shared->waiting_tail == NULL && shared->arbiter == 0u && shared->watched == 0u);
    assert(atomic_load(&shared->holders) == 0u && atomic_load(&shared->granted) == NULL);
    return 0;
}
