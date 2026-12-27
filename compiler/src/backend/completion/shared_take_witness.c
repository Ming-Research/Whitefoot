/* The claims of statements that wait for a later object: their order against
 * each other, parked contexts, newcomers and a guard's reservation, one step
 * at a time, and how many statements overtake a claim while other threads
 * keep taking the object. The bound and its registered criterion are in
 * research/investigations/shared-take-fairness/DESIGN.md.
 *
 * Includes the private bridge as cancel_test.c does to place one real
 * context on each driver and dispatch its handwritten frame retries. In the
 * contended runs X holds a real map entry across wf__shared_take; each Y
 * uses the emitted wf__shared_acquire/unlock entries, including park, wake
 * and handed holds. Driver placement, stealing and compiled coroutines are
 * outside this witness.
 *
 * Usage: shared-take-witness [place|order|newcomer|readers|reservation|contended]
 * Runs every case, or the one named, and exits 1 with a message naming the
 * first broken rule.
 */
#if defined(__linux__)
#define _GNU_SOURCE
#endif
/* Each look of a waiting statement reads the bound, so a case can act between
 * a statement's miss and its park. */
static unsigned spin_bound(void);
#define WF_SHARED_SPINS spin_bound()
#include "bridge.c"

#include <pthread.h>
#include <time.h>

/* A claim waits for the hold in force and one hand-off to a parked context
 * (wf_lock_take, with no claim before it and one holder). */
enum { MAX_Y = 8, OVERTAKES = 2, STATEMENTS = 256, DEADLINE_SECONDS = 60 };
/* The step cases' executors. */
enum { EXECUTORS = 6 };

typedef struct witness_executor {
    wf_driver driver;
    wf_context context;
    pthread_t thread;
    unsigned index;
    int frame;
    uint32_t write;
} witness_executor;

static witness_executor executors[MAX_Y + 1];
static void *object, *map_object, *table;
static unsigned n_y;
static _Atomic unsigned initial_held, claimed, watchdog_done;
static _Atomic uint64_t y_completed;
static uint64_t claimed_count, acquired_count;
static pthread_t watchdog_thread;

#define CHECK(test) do { if (!(test)) { \
    fprintf(stderr, "shared-take-witness:%d: %s\n", __LINE__, #test); \
    fflush(stderr); exit(1); \
} } while (0)

static void (*at_spin)(void);
static unsigned spin_bound(void) {
    void (*act)(void) = at_spin;
    at_spin = NULL;
    if (act != NULL) act();
    return 256u;
}

/* A broken rule, named by its message. */
#define REQUIRE(test, message) do { if (!(test)) { \
    fprintf(stderr, "shared-take-witness: %s\n", message); \
    fflush(stderr); exit(1); \
} } while (0)

static uint64_t *object_count(void) {
    return (uint64_t *)((unsigned char *)object + WF_SHARED_STATE_OFFSET);
}

static void await_flag(_Atomic unsigned *flag) {
    while (atomic_load_explicit(flag, memory_order_acquire) == 0u)
        wf_prim_yield();
}

static void bind_executor(witness_executor *executor) {
    wf_executor_index = executor->index;
    wf_driver_self = &executor->driver;
    wf_driver_service = &executor->driver;
    wf_context_current = &executor->context;
    wf__run_departed = 0u;
    wf_context_parked_away = 0;
}

static void unbind_executor(void) {
    wf_context_current = NULL;
    wf_driver_service = NULL;
    wf_driver_self = NULL;
}

/* The native frame of a take or acquire has unwound when it answers 1.
 * Commits its wake gate just as the real dispatcher does: an early wake then
 * enqueues it; a later wake owns the enqueue. */
static void suspend_executor(witness_executor *executor) {
    CHECK(wf_context_parked_away != 0);
    wf_context_current = NULL;
    wf_context_commit_wake(&executor->context);
}

static void run_ready(witness_executor *executor, wf_context *ready) {
    CHECK(ready == &executor->context);
    CHECK(ready->resume == &executor->frame);
    ready->resume = NULL;
    bind_executor(executor);
}

static void await_ready(witness_executor *executor) {
    wf_context *ready;
    while ((ready = wf_run_take(&executor->driver)) == NULL)
        wf_prim_yield();
    run_ready(executor, ready);
}

static void y_acquire(witness_executor *executor) {
    while (wf__shared_acquire(object, 1u, &executor->frame)) {
        suspend_executor(executor);
        await_ready(executor);
    }
}

static void y_complete(void) {
    *object_count() += 1u;
    /* Completion means the body has taken effect while O is still held.
     * X's acquisition snapshot cannot race this counter's increment. */
    atomic_fetch_add_explicit(&y_completed, 1u, memory_order_relaxed);
    wf__shared_unlock(object, 1u);
}

static void *y_thread(void *opaque) {
    witness_executor *executor = opaque;
    bind_executor(executor);
    y_acquire(executor);
    if (executor->index == 1u) {
        /* The hold X's claim waits behind. */
        atomic_store_explicit(&initial_held, 1u, memory_order_release);
        await_flag(&claimed);
    }
    for (unsigned statement = 1u; statement < STATEMENTS; ++statement) {
        y_complete();
        y_acquire(executor);
    }
    y_complete();
    CHECK(atomic_load_explicit(&executor->context.shared_granted, memory_order_relaxed) == 0u);
    CHECK(wf_run_take(&executor->driver) == NULL);
    unbind_executor();
    return NULL;
}

static uint64_t *lock_e(void *record, uint32_t flags, witness_executor *executor) {
    memset(record, 0, WF_TABLE_ENTRY_SIZE);
    uint64_t *entry = wf__table_lock_entry(table, (const unsigned char *)"E", 1u, flags,
                                          (struct wf_table_entry *)record, &executor->frame);
    CHECK(entry != NULL);
    return entry;
}

static void *x_thread(void *opaque) {
    witness_executor *executor = opaque;
    bind_executor(executor);
    await_flag(&initial_held);
    _Alignas(WF_TABLE_ENTRY_ALIGN) unsigned char record[WF_TABLE_ENTRY_SIZE];
    uint64_t *entry = lock_e(record, 0u, executor);
    CHECK(entry[0] == 1u && entry[1] == 17u);
    REQUIRE(wf__shared_take(object, 1u, &executor->frame) == 1,
            "a statement did not park for an object another held");
    claimed_count = atomic_load_explicit(&y_completed, memory_order_relaxed);
    suspend_executor(executor);
    atomic_store_explicit(&claimed, 1u, memory_order_release);
    await_ready(executor);
    REQUIRE(wf__shared_take(object, 1u, &executor->frame) == 0, "a granted claim did not hold the object");
    acquired_count = atomic_load_explicit(&y_completed, memory_order_relaxed);
    CHECK(entry[0] == 1u && entry[1] == 17u);
    entry[1] = 18u;
    *object_count() += 1u;
    wf__shared_unlock(object, 1u);
    wf__table_unlock_entry((struct wf_table_entry *)record, 1u);
    unbind_executor();
    return NULL;
}

/* Elapsed time is only an invalid-run watchdog; it selects no fairness
 * verdict. A timeout supplies no overtaking measurement or bound failure. */
static void *watchdog(void *unused) {
    (void)unused;
    struct timespec start, now, pause = {0, 100000000};
    CHECK(clock_gettime(CLOCK_MONOTONIC, &start) == 0);
    while (atomic_load_explicit(&watchdog_done, memory_order_acquire) == 0u) {
        CHECK(clock_gettime(CLOCK_MONOTONIC, &now) == 0);
        if (now.tv_sec - start.tv_sec >= DEADLINE_SECONDS) {
            fputs("shared-take-witness: invalid run: watchdog expired\n", stderr);
            fflush(stderr);
            _Exit(1);
        }
        (void)nanosleep(&pause, NULL);
    }
    return NULL;
}

static void executor_init(witness_executor *executor, unsigned index) {
    executor->index = index;
    executor->driver.index = index;
    executor->driver.runtime = &executor->driver.own_runtime;
    atomic_flag_clear(&executor->driver.run_lock);
    atomic_flag_clear(&executor->driver.ingress_lock);
    CHECK(wf_completion_runtime_init(executor->driver.runtime) == 0);
    executor->context.driver = &executor->driver;
}

/* ------------------------------------------------------ the step cases */

/* A statement of executor `index` that holds an earlier target misses the
 * object, queues its claim and parks. */
static void start_claim(unsigned index, uint32_t write) {
    witness_executor *executor = &executors[index];
    executor->write = write;
    bind_executor(executor);
    REQUIRE(wf__shared_take(object, write, &executor->frame) == 1,
            "a take was admitted ahead of a hold or a waiting claim");
    suspend_executor(executor);
    bind_executor(&executors[0]);
}

/* Resumes the statement whose claim was granted, and ends it. */
static void end_claim(unsigned index) {
    witness_executor *executor = &executors[index];
    wf_context *ready = wf_run_take(&executor->driver);
    REQUIRE(ready != NULL, "a granted claim's statement was not made ready");
    run_ready(executor, ready);
    REQUIRE(wf__shared_take(object, executor->write, &executor->frame) == 0,
            "a granted claim did not hold the object");
    wf__shared_unlock(object, executor->write);
    bind_executor(&executors[0]);
}

static unsigned granted_to(unsigned index) {
    return executors[index].context.claim.state == WF_CLAIM_GRANTED;
}

/* The object's claims in queue order, oldest first, under its lock. */
static unsigned claims_in_order(unsigned first, unsigned second) {
    wf_shared *shared = object;
    wf_spin_lock(&shared->lock);
    wf_shared_take_claim *tail = wf_shared_claims(shared);
    unsigned ordered = tail == &executors[second].context.claim
        && tail->next == &executors[first].context.claim && tail->next->next == tail;
    wf_spin_unlock(&shared->lock);
    return ordered;
}

/* Parks executor `index`'s context on the object; `due` primes the count of
 * vain wakes so the next unlock hands it the object. shared_object_test
 * observes real vain wakes through the ordinary dispatcher. */
static void park_executor(unsigned index, uint32_t write, int due) {
    witness_executor *executor = &executors[index];
    bind_executor(executor);
    CHECK(wf__shared_acquire(object, write, &executor->frame) == 1);
    suspend_executor(executor);
    if (due) executor->context.shared_woken = WF_SHARED_HANDOFF;
    bind_executor(&executors[0]);
}

static void resume_executor(unsigned index, uint32_t write) {
    witness_executor *executor = &executors[index];
    wf_context *ready = wf_run_take(&executor->driver);
    CHECK(ready != NULL);
    run_ready(executor, ready);
    CHECK(wf__shared_acquire(object, write, &executor->frame) == 0);
}

static void case_begin(void) {
    object = wf__shared_new(sizeof(uint64_t));
    for (unsigned index = 0; index < EXECUTORS; ++index)
        executor_init(&executors[index], index);
    bind_executor(&executors[0]);
}

static void case_end(void) {
    wf_shared *shared = object;
    bind_executor(&executors[0]);
    CHECK(shared->waiting_tail == NULL);
    CHECK(shared->arbiter == 0u);
    CHECK(shared->take_turn == 0u);
    CHECK(atomic_load_explicit(&shared->holders, memory_order_relaxed) == 0u);
    CHECK(atomic_load_explicit(&shared->granted, memory_order_relaxed) == NULL);
    for (unsigned index = 0; index < EXECUTORS; ++index) {
        CHECK(wf_run_take(&executors[index].driver) == NULL);
        CHECK(executors[index].context.shared_holds == 0u);
    }
    unbind_executor();
    CHECK(wf__shared_release(object) != 0);
    wf__shared_free(object);
    for (unsigned index = 0; index < EXECUTORS; ++index) {
        CHECK(wf_completion_runtime_destroy(executors[index].driver.runtime) == 0);
        memset(&executors[index], 0, sizeof(executors[index]));
    }
}

/* A statement has its place from its first miss, before it parks: at its
 * first look after the miss its claim is queued and a newcomer cannot read
 * beside the reader that holds the object. An unlock then grants it the
 * object while it still runs, without making its context ready. */
static void place_at_spin(void) {
    wf_shared *shared = object;
    wf_shared_take_claim *claim = &executors[1].context.claim;
    REQUIRE(wf_shared_claims(shared) == claim && claim->state == WF_CLAIM_QUEUED,
            "a statement waited after its first miss without a place");
    bind_executor(&executors[2]);
    REQUIRE(wf__shared_try_take(object, 0u) == 0, "a newcomer passed a statement that had missed");
    bind_executor(&executors[0]);
    wf__shared_unlock(object, 0u);
    REQUIRE(granted_to(1u) != 0u, "an unlock did not grant the claim of a running statement");
    bind_executor(&executors[1]);
}
static void case_place(void) {
    case_begin();
    CHECK(wf__shared_acquire(object, 0u, &executors[0].frame) == 0);
    bind_executor(&executors[1]);
    at_spin = place_at_spin;
    REQUIRE(wf__shared_take(object, 1u, &executors[1].frame) == 0,
            "a statement parked though its claim was granted");
    CHECK(at_spin == NULL && wf_context_parked_away == 0);
    CHECK(wf_run_take(&executors[1].driver) == NULL);
    wf__shared_unlock(object, 1u);
    case_end();
}

/* Claims queue in arrival order behind readers already holding the object,
 * refuse a reader that arrives after them, and take turns with parked
 * contexts' hand-offs: the parked head gets its hand-off first, then the
 * oldest claim, then the next due parked context, then the next claim. */
static void case_order(void) {
    case_begin();
    wf_shared *shared = object;
    CHECK(wf__shared_acquire(object, 0u, &executors[0].frame) == 0);
    CHECK(wf__shared_acquire(object, 0u, &executors[0].frame) == 0);
    park_executor(4u, 1u, 1);
    park_executor(5u, 1u, 1);
    start_claim(1u, 1u);
    start_claim(2u, 1u);
    REQUIRE(claims_in_order(1u, 2u), "claims did not queue in arrival order");
    /* A reader arriving while readers hold the object and claims wait. */
    bind_executor(&executors[3]);
    REQUIRE(wf__shared_acquire(object, 0u, &executors[3].frame) == 1,
            "a reader overtook a waiting claim");
    suspend_executor(&executors[3]);
    bind_executor(&executors[0]);
    wf__shared_unlock(object, 0u);
    CHECK(atomic_load_explicit(&shared->holders, memory_order_relaxed) == 1u);
    CHECK(granted_to(1u) == 0u && wf_run_take(&executors[4].driver) == NULL);
    wf__shared_unlock(object, 0u);
    REQUIRE(atomic_load_explicit(&shared->granted, memory_order_relaxed) == &executors[4].context
            && granted_to(1u) == 0u,
            "a claim was granted ahead of the parked head's due hand-off");
    resume_executor(4u, 1u);
    wf__shared_unlock(object, 1u);
    REQUIRE(granted_to(1u) != 0u && wf_run_take(&executors[5].driver) == NULL,
            "a parked context was handed the object again while a claim waited");
    REQUIRE(granted_to(2u) == 0u, "a release granted a later claim first");
    CHECK(wf_run_take(&executors[3].driver) == NULL);
    end_claim(1u);
    REQUIRE(atomic_load_explicit(&shared->granted, memory_order_relaxed) == &executors[5].context
            && granted_to(2u) == 0u,
            "claims took the object twice in a row while a parked context was due");
    resume_executor(5u, 1u);
    wf__shared_unlock(object, 1u);
    REQUIRE(granted_to(2u) != 0u, "a parked context was handed the object again while a claim waited");
    end_claim(2u);
    resume_executor(3u, 0u);
    wf__shared_unlock(object, 0u);
    case_end();
}

/* While a claim waits a newcomer's take queues behind it, also where it
 * reads beside the readers holding the object, and a look that would not
 * wait takes nothing. */
static void case_newcomer(void) {
    case_begin();
    wf_shared *shared = object;
    CHECK(wf__shared_acquire(object, 0u, &executors[0].frame) == 0);
    start_claim(1u, 1u);
    REQUIRE(wf__shared_try_take(object, 0u) == 0, "a look read ahead of a waiting claim");
    start_claim(2u, 0u);
    REQUIRE(atomic_load_explicit(&shared->holders, memory_order_relaxed) == 1u
            && claims_in_order(1u, 2u),
            "a newcomer take read ahead of a waiting claim");
    wf__shared_unlock(object, 0u);
    REQUIRE(granted_to(1u) != 0u && granted_to(2u) == 0u, "a release granted a later claim first");
    end_claim(1u);
    REQUIRE(granted_to(2u) != 0u, "a writing claim's end did not grant the next claim");
    end_claim(2u);
    case_end();
}

/* A release grants a run of reading claims together and stops before the
 * next writing one, which the last of the readers grants. */
static void case_readers(void) {
    case_begin();
    wf_shared *shared = object;
    CHECK(wf__shared_acquire(object, 1u, &executors[0].frame) == 0);
    start_claim(1u, 0u);
    start_claim(2u, 0u);
    start_claim(3u, 1u);
    start_claim(4u, 0u);
    wf__shared_unlock(object, 1u);
    REQUIRE(granted_to(1u) != 0u && granted_to(2u) != 0u
            && atomic_load_explicit(&shared->holders, memory_order_relaxed) == 2u,
            "a release did not grant the reading claims together");
    REQUIRE(granted_to(3u) == 0u && granted_to(4u) == 0u, "a reading claim overtook a writing one");
    end_claim(2u);
    REQUIRE(granted_to(3u) == 0u, "a writing claim was granted beside a reader");
    end_claim(1u);
    REQUIRE(granted_to(3u) != 0u && granted_to(4u) == 0u, "the last reader did not grant the next claim alone");
    end_claim(3u);
    REQUIRE(granted_to(4u) != 0u, "a writing claim's end did not grant the next claim");
    end_claim(4u);
    case_end();
}

/* A guard's reservation, owned by a context that has not retried yet (its
 * guard may need the entry the claim's owner holds), refuses a parked
 * newcomer but not a claim: the unlock grants the claim and wakes no one.
 * The queue keeps the reservation while it names a claim, and gives it
 * back when the last claim is granted; the owner's own retry then ends it
 * and the newcomer gets its turn. The reservation is installed as a
 * notification installs it; shared_object_test covers notifications. */
static void case_reservation(void) {
    case_begin();
    wf_shared *shared = object;
    wf_context *owner = &executors[5].context;
    CHECK(wf__shared_acquire(object, 1u, &executors[0].frame) == 0);
    wf_spin_lock(&shared->lock);
    wf_shared_set_reservation(shared, owner);
    owner->shared_turn = shared;
    owner->guard_reserved = 1u;
    wf_spin_unlock(&shared->lock);
    park_executor(4u, 1u, 0);
    start_claim(1u, 1u);
    wf_spin_lock(&shared->lock);
    unsigned kept = wf_shared_reservation(shared) == owner && wf_shared_claims(shared) != NULL;
    wf_spin_unlock(&shared->lock);
    REQUIRE(kept, "a claim's queue lost the object's reservation");
    wf__shared_unlock(object, 1u);
    REQUIRE(granted_to(1u) != 0u, "a claim waited behind a guard's reservation");
    CHECK(wf_run_take(&executors[4].driver) == NULL);
    REQUIRE(shared->arbiter == (uintptr_t)owner,
            "the last claim's grant lost the object's reservation");
    end_claim(1u);
    CHECK(wf_run_take(&executors[4].driver) == NULL);
    bind_executor(&executors[5]);
    CHECK(wf__shared_acquire(object, 1u, &executors[5].frame) == 0);
    wf__shared_unlock(object, 1u);
    CHECK(owner->shared_turn == NULL && owner->guard_reserved == 0u);
    resume_executor(4u, 1u);
    wf__shared_unlock(object, 1u);
    case_end();
}

/* X's claim among n threads that keep taking the object. */
static void contended(unsigned n) {
    n_y = n;
    atomic_store(&initial_held, 0u);
    atomic_store(&claimed, 0u);
    atomic_store(&y_completed, 0u);
    object = wf__shared_new(sizeof(uint64_t));
    *object_count() = 0u;
    map_object = wf__shared_map_new(2u * sizeof(uint64_t), _Alignof(uint64_t), 0u);
    table = *(void **)((unsigned char *)map_object + WF_SHARED_STATE_OFFSET);
    for (unsigned index = 0u; index <= n_y; ++index)
        executor_init(&executors[index], index);
    _Alignas(WF_TABLE_ENTRY_ALIGN) unsigned char record[WF_TABLE_ENTRY_SIZE];
    bind_executor(&executors[0]);
    uint64_t *entry = lock_e(record, 0u, &executors[0]);
    entry[0] = 1u;
    entry[1] = 17u;
    wf__table_unlock_entry((struct wf_table_entry *)record, 1u);
    unbind_executor();

    for (unsigned index = 1u; index <= n_y; ++index)
        CHECK(pthread_create(&executors[index].thread, NULL, y_thread, &executors[index]) == 0);
    CHECK(pthread_create(&executors[0].thread, NULL, x_thread, &executors[0]) == 0);
    for (unsigned index = 0u; index <= n_y; ++index)
        CHECK(pthread_join(executors[index].thread, NULL) == 0);

    uint64_t total = atomic_load_explicit(&y_completed, memory_order_relaxed);
    CHECK(total == (uint64_t)STATEMENTS * n_y && *object_count() == total + 1u);
    uint64_t overtakes = acquired_count - claimed_count;
    printf("shared-take-witness: %u threads: %llu statements before the claim's\n", n,
           (unsigned long long)overtakes);
    REQUIRE(overtakes <= OVERTAKES, "statements overtook a waiting claim");
    wf_shared *shared = object;
    CHECK(atomic_load_explicit(&shared->holders, memory_order_relaxed) == 0u);
    CHECK(shared->waiting_tail == NULL);
    CHECK(shared->arbiter == 0u);
    CHECK(atomic_load_explicit(&shared->granted, memory_order_relaxed) == NULL);
    bind_executor(&executors[0]);
    entry = lock_e(record, WF_TABLE_READS, &executors[0]);
    CHECK(entry[0] == 1u && entry[1] == 18u);
    wf__table_unlock_entry((struct wf_table_entry *)record, 1u);
    unbind_executor();
    CHECK(wf__keyed_table_count(table, 0u, sizeof(uint64_t), 0u) == 1u);
    while (wf__keyed_table_drain(table) != NULL) {
    }
    wf__keyed_table_free(table);
    CHECK(wf__shared_release(map_object) != 0);
    wf__shared_free(map_object);
    CHECK(wf__shared_release(object) != 0);
    wf__shared_free(object);
    for (unsigned index = 0u; index <= n_y; ++index) {
        CHECK(wf_completion_runtime_destroy(executors[index].driver.runtime) == 0);
        memset(&executors[index], 0, sizeof(executors[index]));
    }
}

static void case_contended(void) {
    contended(1u);
    contended(2u);
    contended(8u);
}

static const struct {
    const char *name;
    void (*run)(void);
} cases[] = {
    {"place", case_place},
    {"order", case_order},
    {"newcomer", case_newcomer},
    {"readers", case_readers},
    {"reservation", case_reservation},
    {"contended", case_contended},
};

int main(int argc, char **argv) {
    CHECK(argc <= 2);
    unsigned ran = 0u;
    CHECK(pthread_create(&watchdog_thread, NULL, watchdog, NULL) == 0);
    for (size_t index = 0; index < sizeof(cases) / sizeof(cases[0]); ++index) {
        if (argc == 2 && strcmp(argv[1], cases[index].name) != 0) continue;
        cases[index].run();
        printf("shared-take-witness: %s passed\n", cases[index].name);
        ran += 1u;
    }
    CHECK(ran != 0u);
    atomic_store_explicit(&watchdog_done, 1u, memory_order_release);
    CHECK(pthread_join(watchdog_thread, NULL) == 0);
    return 0;
}
