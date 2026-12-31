/* Tests the runtime's concurrent map (concurrent_map.c):
 *
 * - one thread's random operations against a plain reference, on a map
 *   created for one key so that it grows many times;
 * - threads whose updates must all reach the sum of the values;
 * - threads inserting and removing, whose counts must match what is left;
 * - recorded histories of threads on few keys, and on many keys while the
 *   table grows, checked key by key for linearizability, which is local to
 *   each object (Herlihy and Wing), by Wing and Gong's search with Lowe's
 *   memoization as Porcupine implements it; the checker is first shown to
 *   refuse a history that is not linearizable and to accept one that is;
 * - interleavings too rare for threads to meet, driven step by step through
 *   the map's own functions, which is why the test includes its source;
 * - a map of entries: one thread's random operations on byte-string keys of
 *   many lengths against a plain reference, through moves; threads counting
 *   on shared keys while another holds the whole map and finds every
 *   entry's sum equal to a total each statement adds to with its entry
 *   locked; threads removing and keeping a few keys, spread or all starting
 *   at one cell so that their claims race in one run, never holding one
 *   key in two statements or two cells; and a drain that hands out every
 *   present entry once;
 * - a keyed statement that waits out its patience and holds the whole map
 *   instead: from inside a claim it gives back, after a lost claim of an
 *   empty or a removed cell, a move or a lost lock it must retry, after a
 *   bounded number of statements on a key others keep locking, and with
 *   every statement doing so while the map moves, holds count and claims
 *   race; and statements over the whole map that hold it in the order they
 *   asked, each after the keyed statements that waited at the map's lock
 *   before it;
 * - many statements in turn on few threads, each suspended wherever it waits
 *   and between its steps, and each step on any thread, against a plain
 *   reference of who holds what;
 * - moves that a statement holding a cell or reading an entry keeps from
 *   ending: the release that starts one ends without waiting, and holds,
 *   scans, exclusive writes, swaps and the drop that come after find every
 *   key;
 * - key sets, in the order their keys are first inserted, and holds of
 *   several entries kept in a statement's frame: positions with repeats,
 *   the order they lock in, the release at each tag width, holds of two
 *   maps at once, holds of the whole map, a hold waiting out a move under
 *   way, swaps of two maps' entries, clears whose entries are released
 *   after the hold, scans in steps across moves that write nothing of the
 *   map, a hold that keeps finding its keys after their bytes change, and
 *   the keyed tables' functions
 *   (keyed_table.c), which the test compiles in with the map, standing in
 *   for the completion runtime they take a driver's number, a statement's
 *   suspensions, the map's lock and guards' watches from.
 *
 * Prints the first failure and exits 1, or exits 0.
 */
#define _GNU_SOURCE
#include <pthread.h>
#include <signal.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/resource.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

#include <sched.h>

/* The host the runtime supplies the map, here from the C library, counting
 * the blocks it has handed out and not had back. */
static _Atomic int64_t blocks_out;
static _Atomic uint64_t allocations;
static _Atomic int64_t mapped_bytes_out;
static void *test_take(size_t bytes);
static void test_give(void *block, size_t bytes);
static size_t test_granted(size_t bytes);
static _Atomic int64_t pool_bytes_out;
static _Thread_local int measure_heap;
static _Thread_local int64_t measured_peak;
static void observe_heap(void) {
    int64_t held = atomic_load(&pool_bytes_out) + atomic_load(&mapped_bytes_out);
    if (measure_heap && held > measured_peak)
        measured_peak = held;
}
static void test_heap_change(int64_t delta) {
    atomic_fetch_add_explicit(&mapped_bytes_out, delta, memory_order_relaxed);
    observe_heap();
}
#define WF_CMAP_TAKE(bytes) test_take((size_t)(bytes))
#define WF_CMAP_GIVE(block, bytes) test_give((block), (size_t)(bytes))
#define WF_CMAP_GRANTED(bytes) test_granted((size_t)(bytes))
/* The times the running thread gave up its processor inside the map. */
static _Thread_local uint64_t yields;
#define WF_CMAP_YIELD() ((void)(yields++, sched_yield()))
#define WF_CMAP_EXHAUSTED() abort()
#define WF_CMAP_HEAP_CHANGE(delta) test_heap_change(delta)
struct wf_cmap;
static void finishing(struct wf_cmap *map);
#define WF_CMAP_FINISHING(map) finishing(map)
/* Run by a swap that holds both maps' locks, before it exchanges anything. */
static void (*at_swap)(struct wf_cmap *a, struct wf_cmap *b);
#define WF_CMAP_SWAPPING(a, b) \
    do { \
        if (at_swap != NULL) \
            at_swap((a), (b)); \
    } while (0)
struct table;
struct cell;
static void before_claim(struct table *t, unsigned long long index);
static void before_lock(struct cell *c);
static uint64_t counted_key(uint64_t k, unsigned char *bytes);
#define WF_CMAP_BEFORE_CLAIM(t, index) before_claim((t), (index))
#define WF_CMAP_BEFORE_LOCK(c) before_lock(c)
static void read_found(struct table *t);
#define WF_CMAP_READ_FOUND(t) read_found(t)
/* The cells and listed nodes exclusive writes looked at. */
static uint64_t own_steps;
#define WF_CMAP_OWN_STEP() ((void)own_steps++)
struct wf_cmap_user;
static uint64_t patience_of(struct wf_cmap_user *u);
static void hold_closed(struct wf_cmap_user *u);
#define WF_CMAP_PATIENCE(u) patience_of(u)
/* A mover's patience with a held cell, the map's own but in the test that
 * leaves many moves unfinished. */
static uint64_t move_patience = 1ull << 16;
#define WF_CMAP_MOVE_PATIENCE move_patience
#define WF_CMAP_HOLD_CLOSED(u) hold_closed(u)
/* What the running statement really waited, counted apart from the map's own
 * count, so that a statement that gives up sooner fails on any host. */
static _Thread_local uint64_t really_waited;
static void gave_up(struct wf_cmap_user *u);
#define WF_CMAP_STARTED(u) ((void)(u), really_waited = 0)
#define WF_CMAP_PAUSED(pauses) ((void)(really_waited += (uint64_t)(pauses)))
#define WF_CMAP_GAVE_UP(u) gave_up(u)
/* The control build lets the runtime's refusals go by: a request that the
 * ordinary build stops then goes on, which shows each refusal is what stops
 * it. */
#ifdef WF_CMAP_REFUSAL_CONTINUES
#define WF_CMAP_REFUSED(reason) ((void)(reason))
#endif

/* The tests a build runs: locked reads change only wf_cmap_get, which only
 * the tests of word keys call, and narrowed hashes change only entries'
 * hashes, which only the tests of entries use, so each such build runs the
 * tests its change reaches, the default build runs both, and it alone runs
 * the tests of turns and bounds on one key, which neither change reaches. */
#ifdef WF_CMAP_TAG_MASK
#define WORD_TESTS 0
#else
#define WORD_TESTS 1
#endif
/* Whether timing ratios between threads hold in this build. ThreadSanitizer
 * slows every thread by an unequal factor, so waits outlast their patience
 * far more often than on real hardware; its build checks for races, and the
 * ordinary builds keep the ratios. */
#if defined(__SANITIZE_THREAD__)
#define TIMED_RATIOS 0
#elif defined(__has_feature)
#if __has_feature(thread_sanitizer)
#define TIMED_RATIOS 0
#endif
#endif
#ifndef TIMED_RATIOS
#define TIMED_RATIOS 1
#endif

#if defined(__SANITIZE_ADDRESS__)
#define CHECK_CELL_ADDRESSES 1
#elif defined(__has_feature)
#if __has_feature(address_sanitizer)
#define CHECK_CELL_ADDRESSES 1
#endif
#endif
#ifdef CHECK_CELL_ADDRESSES
#include <sanitizer/asan_interface.h>
#endif

/* Whether this build narrows entries' hashes, so that most keys share one;
 * the map's source defines the mask itself when the build does not. */
#define SHARED_HASHES (!WORD_TESTS)
#ifdef WF_CMAP_LOCKED_READ
#define ENTRY_TESTS 0
#else
#define ENTRY_TESTS 1
#endif

#include "keyed_table.c"

/* The completion pool grants powers of two from 512 through 2 MiB, then
 * 64 KiB multiples (completion/bridge.c). Count grants on take/give, plus
 * the direct-map/entry deltas, exactly the two counters heap_in_use sums. */
static size_t test_granted(size_t bytes) {
    if (bytes > 2u * 1024u * 1024u)
        return (bytes + 65535u) / 65536u * 65536u;
    size_t granted = 512;
    while (granted < bytes)
        granted *= 2;
    return granted;
}

static void *test_take(size_t bytes) {
    atomic_fetch_add(&allocations, 1);
    atomic_fetch_add(&blocks_out, 1);
    size_t granted = test_granted(bytes);
    atomic_fetch_add(&pool_bytes_out, (int64_t)granted);
    observe_heap();
    return aligned_alloc(16, granted);
}

static void test_give(void *block, size_t bytes) {
    atomic_fetch_sub(&blocks_out, 1);
    atomic_fetch_sub(&pool_bytes_out, (int64_t)test_granted(bytes));
    free(block);
}

/* What keyed_table.c takes from the completion runtime, here: each test
 * thread names the driver it stands for, and a guard's watch is counted on
 * its table, whose wakes are counted. */
static _Thread_local unsigned test_driver;
static _Atomic uint64_t written_calls;

/* The standalone map harness does not run ordinary object holds. */
void *wf__shared_new(uint64_t bytes) { return test_take(WF_SHARED_STATE_OFFSET + bytes); }
int wf__shared_take(void *object, uint32_t write, void *frame) {
    (void)object; (void)write; (void)frame; abort();
}
int wf__shared_acquire(void *object, uint32_t write, void *frame) {
    (void)object; (void)write; (void)frame; abort();
}
void wf__shared_unlock(void *object, uint32_t write) { (void)object; (void)write; abort(); }
void wf__shared_unlock_unwritten(void *object, uint32_t write) { (void)object; (void)write; abort(); }

unsigned wf__driver_index(void) { return test_driver; }

/* A test thread stands for one context: a call that would suspend it answers
 * so, and the test_ calls below then wait on the thread and call again, as a
 * compiled statement does once its context runs again. */
typedef struct {
    _Atomic int woken;  /* set by the statement that wakes a parked one */
    int parked;         /* between wf__hold_park and the call it resumes */
    void *queued_in;    /* the lock a ticket was taken in, or NULL */
    uint32_t ticket;
    uint32_t queued_write; /* the ticket is a writer's */
    uint64_t queued_at; /* the hold clock when the last ticket was taken */
    int pass;           /* the next first take is to let other contexts run */
} test_context;
static _Thread_local test_context own_context;
/* The context a thread runs when it runs several in turn, else NULL. */
static _Thread_local test_context *running_context;
static test_context *this_context(void) { return running_context != NULL ? running_context : &own_context; }
#define self (*this_context())
static _Atomic uint64_t *hold_clock;
static void fail(const char *what, unsigned long long a, unsigned long long b);

void *wf__running_context(void) { return &self; }

void *wf__hold_park(void *frame) {
    (void)frame;
    if (self.parked)
        fail("a parked statement parked again", 0, 0);
    atomic_store(&self.woken, 0);
    self.parked = 1;
    return &self;
}

void wf__hold_unpark(void) { self.parked = 0; }

void wf__hold_resumed(void) {
    if (!self.parked || !atomic_load(&self.woken))
        fail("a statement went on that was not woken (parked)", (unsigned)self.parked, 0);
    self.parked = 0;
}

void wf__hold_wake(void *context) { atomic_store(&((test_context *)context)->woken, 1); }

/* The word of the driver whose run a test asks to yield, which moves it. */
static _Thread_local uint64_t run_word;
static const uint64_t word_none;
_Thread_local const uint64_t *wf__run_word = &word_none;
_Thread_local uint64_t wf__run_departed;
static void ask_to_pass(void) {
    self.pass = 1;
    run_word = 1;
    wf__run_word = &run_word;
}

int wf__context_pass(void *frame) {
    (void)frame;
    int pass = self.pass;
    self.pass = 0;
    run_word = 0;
    return pass;
}

/* The lock a map keeps its whole holds in: tickets served in order, a reader
 * letting the next one in as it enters. */
typedef struct {
    _Atomic uint32_t next, serving, readers;
} test_lock;

int wf__lock_take(void *lock, uint32_t write, void *frame) {
    test_lock *l = lock;
    (void)frame;
    if (self.queued_in == NULL) {
        self.ticket = atomic_fetch_add(&l->next, 1);
        self.queued_in = lock;
        self.queued_write = write;
        self.queued_at = hold_clock != NULL ? atomic_load(hold_clock) : 0;
    } else if (self.queued_in != lock) {
        fail("a statement that waits for one lock asked for another", 0, 0);
    }
    if (atomic_load(&l->serving) != self.ticket || (write && atomic_load(&l->readers) != 0))
        return 1;
    self.queued_in = NULL;
    if (!write) {
        atomic_fetch_add(&l->readers, 1);
        atomic_fetch_add(&l->serving, 1);
    }
    return 0;
}

void wf__lock_give(void *lock, uint32_t write) {
    test_lock *l = lock;
    if (write)
        atomic_fetch_add(&l->serving, 1);
    else
        atomic_fetch_sub(&l->readers, 1);
}

/* The statements that hold the map whole or wait at its lock. */
static uint32_t lock_queue(wf_cmap *map) {
    test_lock *l = (test_lock *)(void *)map->hold_lock;
    return atomic_load(&l->next) - atomic_load(&l->serving);
}

/* Waits until a suspended call may go on. */
static void suspended(void) {
    do
        sched_yield();
    while (self.parked && !atomic_load(&self.woken));
}

/* Each call of the map that may suspend, made again until it is done. */
static void *test_lock_entry(wf_cmap_user *u, const unsigned char *key, uint64_t length, int held,
                             wf_cmap_entry *entry) {
    void *slot;
    entry->stage = 0;
    while ((slot = wf_cmap_lock_entry(u, key, length, held, entry, NULL)) == NULL)
        suspended();
    return slot;
}

static const void *test_read_entry(wf_cmap_user *u, const unsigned char *key, uint64_t length,
                                   wf_cmap_entry *entry) {
    const void *slot;
    entry->stage = 0;
    while ((slot = wf_cmap_read_entry(u, key, length, 0, 0, entry, NULL)) == NULL)
        suspended();
    return slot;
}

static void test_hold(wf_cmap_user *u) {
    uint32_t stage = 0;
    while (wf_cmap_hold(u, &stage, NULL))
        suspended();
}

static void test_hold_take(wf_cmap_user *u, wf_cmap_holding *hold) {
    while (wf_cmap_hold_take(u, hold, NULL))
        suspended();
}

static void test_hold_release(wf_cmap_holding *hold, uint64_t tag_offset, uint32_t tag_width, uint64_t none_tag) {
    wf_cmap_hold_release(hold->user, hold, tag_offset, tag_width, none_tag);
}

static void *test_table_entry(void *table, const unsigned char *key, uint64_t length, uint32_t flags,
                              wf_table_entry *entry) {
    void *slot;
    entry->inner.stage = 0;
    while ((slot = wf__table_lock_entry(table, key, length, flags, entry, NULL)) == NULL)
        suspended();
    return slot;
}

static void test_table_hold_take(wf_cmap_holding *hold) {
    while (wf__table_hold_take(hold, 0, NULL))
        suspended();
}

static void test_group_take(wf_atomic_target *targets, uint64_t count) {
    for (uint64_t i = 0; i < count; i++)
        targets[i].step = TARGET_NEW;
    while (wf__atomic_group_take(targets, count, NULL))
        suspended();
}

/* What the scheduler keeps for a statement's parts, on one thread. */
static void **running_statement;
void **wf__par_statement(void) { return running_statement; }
void wf__par_set_statement(void **statement) { running_statement = statement; }

void wf__watch_written(wf_watch_list *list) {
    (void)list;
    atomic_fetch_add(&written_calls, 1);
}

void wf__watch_unit(void *watch, wf_watch_list *list) {
    (void)watch;
    list->count += 1;
}

/* A step the test of moves under way takes once, when the thread standing
 * for driver 1 is about to help a move of pause_map to its end: it waits
 * there until it is let go. */
static wf_cmap *pause_map;
static _Atomic int pause_armed, pause_reached, pause_released;
static cell *old_update_cell;
static uint64_t old_update_key;

#define THREADS 4

/* Each user's patience, the map's own but in the tests that set it. */
static uint64_t patience[WF_CMAP_MAX_USERS];

static uint64_t patience_of(wf_cmap_user *u) { return patience[u - u->map->users]; }

static void set_patience(uint64_t first, uint64_t rest) {
    patience[0] = first;
    for (unsigned i = 1; i < WF_CMAP_MAX_USERS; i++)
        patience[i] = rest;
}

/* What the clock the tests of holds count statements on (hold_clock) read
 * when each user's statement over the whole map closed the gate. */
static uint64_t closed_at[WF_CMAP_MAX_USERS];
static _Atomic int closed_seen[WF_CMAP_MAX_USERS];

static void hold_closed(wf_cmap_user *u) {
    if (hold_clock != NULL)
        closed_at[u - u->map->users] = atomic_load(hold_clock);
    atomic_store(&closed_seen[u - u->map->users], 1);
}

/* Waits up to a second for flag, and fails with what when it stays clear. */
static void wait_for(_Atomic int *flag, const char *what) {
    struct timespec pause = {0, 100000};
    for (unsigned waited = 0; !atomic_load(flag); waited++) {
        if (waited == 10000)
            fail(what, 0, 0);
        nanosleep(&pause, NULL);
    }
}

/* The same until `count` statements hold the map whole or wait at its lock. */
static void wait_for_queue(wf_cmap *map, uint32_t count, const char *what) {
    struct timespec pause = {0, 100000};
    for (unsigned waited = 0; lock_queue(map) < count; waited++) {
        if (waited == 10000)
            fail(what, lock_queue(map), count);
        nanosleep(&pause, NULL);
    }
}

static uint64_t mix64(uint64_t z) {
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ull;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBull;
    return z ^ (z >> 31);
}

static void fail(const char *what, unsigned long long a, unsigned long long b) {
    printf("concurrent-map-test: %s (%llu, %llu)\n", what, a, b);
    exit(1);
}

/* Set for a statement whose wait for a held cell must keep its thread:
 * what it yielded before it gave up, plus one. */
static _Atomic uint64_t yields_at_give_up;
static _Thread_local int watch_give_up;

static void gave_up(wf_cmap_user *u) {
    if (watch_give_up)
        atomic_store(&yields_at_give_up, yields + 1);
    if (really_waited <= patience_of(u))
        fail("a statement gave up before it had waited its patience (waited, patience)", really_waited, patience_of(u));
}

static void finishing(struct wf_cmap *map) {
    if (old_update_cell != NULL) {
        /* The updater still publishes the old table here. Check before
         * helping the move, which can wait for this very cell. */
        uint64_t key = atomic_load(&old_update_cell->key);
        if (key != old_update_key)
            fail("a non-inserting update did not restore the old cell before helping the move", key, old_update_key);
        old_update_cell = NULL;
    }
    if (map != pause_map || test_driver != 1 || !atomic_exchange(&pause_armed, 0))
        return;
    atomic_store(&pause_reached, 1);
    while (!atomic_load(&pause_released))
        sched_yield();
}

/* What a thread that has run its quota owes another thread's first act:
 * `seen` counts the acts the other thread has made, and the thread goes on
 * with its own statements, which are what the act is to meet, until `seen`
 * reaches `want`. That the act comes at all is not left to the scheduler, as
 * a host with fewer processors than threads may run the other thread only
 * after this one has finished; but a thread that never acts must fail the
 * test with its message, not leave it to the alarm, so the wait ends in 10 s
 * (a scheduler's delay is milliseconds), read from the clock every 1024th
 * call. `since` is the caller's own, zeroed. */
typedef struct {
    uint64_t calls;
    struct timespec start;
} owed_since;

static int owed(_Atomic uint64_t *seen, uint64_t want, owed_since *since, const char *what) {
    uint64_t now = atomic_load(seen);
    if (now >= want)
        return 0;
    if (since->calls++ == 0)
        clock_gettime(CLOCK_MONOTONIC, &since->start);
    if (since->calls % 1024 == 0) {
        struct timespec at;
        clock_gettime(CLOCK_MONOTONIC, &at);
        if (at.tv_sec - since->start.tv_sec >= 10)
            fail(what, now, want);
    }
    return 1;
}

static uint64_t next(uint64_t *state) {
    *state += 0x9E3779B97F4A7C15ull;
    return mix64(*state);
}

/* Distinct keys in the map's range [1, 2^62 - 2]: the finalizer's steps
 * taken modulo 2^62 are a bijection, and the two values it could give that
 * fall outside the range are checked for. */
static uint64_t key_of(uint64_t index) {
    const uint64_t mask = (1ull << 62) - 1;
    uint64_t x = index & mask;
    x ^= x >> 31;
    x = (x * 0xBF58476D1CE4E5B9ull) & mask;
    x ^= x >> 29;
    x = (x * 0x94D049BB133111EBull) & mask;
    x ^= x >> 32;
    if (x + 1 >= mask)
        fail("a test key falls outside the map's range", index, x);
    return x + 1;
}


static void add_one(uint64_t *value, void *env) {
    (void)env;
    *value += 1;
}

static void sequential(void) {
    enum { KEYS = 4096, OPS = 1000000 };
    static uint8_t present[KEYS];
    static uint64_t value[KEYS];
    wf_cmap *map = wf_cmap_create(1);
    wf_cmap_user *user = wf_cmap_enter(map);
    uint64_t state = 7;
    for (unsigned i = 0; i < OPS; i++) {
        uint64_t r = next(&state);
        unsigned k = (unsigned)((r >> 8) % KEYS);
        uint64_t key = key_of(k), got = 0;
        int result;
        switch (r & 3) {
        case 0:
            result = wf_cmap_get(user, key, &got);
            if (result != present[k] || (result && got != value[k]))
                fail("a get disagrees with the reference", k, got);
            break;
        case 1:
            result = wf_cmap_insert(user, key, r);
            if (result != !present[k])
                fail("an insert disagrees with the reference", k, (unsigned long long)result);
            present[k] = 1;
            value[k] = r;
            break;
        case 2:
            result = wf_cmap_remove(user, key);
            if (result != present[k])
                fail("a remove disagrees with the reference", k, (unsigned long long)result);
            present[k] = 0;
            break;
        default:
            result = wf_cmap_update(user, key, add_one, NULL);
            if (result != present[k])
                fail("an update disagrees with the reference", k, (unsigned long long)result);
            value[k] += (uint64_t)present[k];
            break;
        }
    }
    for (unsigned k = 0; k < KEYS; k++) {
        uint64_t got = 0;
        int result = wf_cmap_get(user, key_of(k), &got);
        if (result != present[k] || (result && got != value[k]))
            fail("a key's final state disagrees with the reference", k, got);
    }
    wf_cmap_leave(user);
    wf_cmap_destroy(map);
}

enum { SHARED_KEYS = 1 << 14 };

typedef struct {
    wf_cmap *map;
    unsigned thread;
    uint64_t updates, inserted, removed;
    int churn;
} worker_t;

static void *work(void *arg) {
    worker_t *w = arg;
    uint64_t state = mix64(0xC0FFEEull + w->thread);
    wf_cmap_user *user = wf_cmap_enter(w->map);
    for (unsigned i = 0; i < 200000; i++) {
        uint64_t r = next(&state);
        if (!w->churn) {
            w->updates += (uint64_t)wf_cmap_update(user, key_of((r >> 8) % SHARED_KEYS), add_one, NULL);
        } else {
            uint64_t key = key_of((r >> 8) % (2 * SHARED_KEYS));
            if (r & 1)
                w->inserted += (uint64_t)wf_cmap_insert(user, key, r);
            else
                w->removed += (uint64_t)wf_cmap_remove(user, key);
        }
    }
    wf_cmap_leave(user);
    return NULL;
}

/* Runs THREADS workers on a map holding the keys below SHARED_KEYS, with
 * value equal to their index, and checks what is left. */
static void concurrent(int churn) {
    wf_cmap *map = wf_cmap_create(churn ? 1 : SHARED_KEYS);
    wf_cmap_user *user = wf_cmap_enter(map);
    for (uint64_t i = 0; i < SHARED_KEYS; i++)
        wf_cmap_insert(user, key_of(i), i);
    pthread_t t[THREADS];
    worker_t w[THREADS];
    for (unsigned i = 0; i < THREADS; i++) {
        w[i] = (worker_t){map, i, 0, 0, 0, churn};
        pthread_create(&t[i], NULL, work, &w[i]);
    }
    uint64_t updates = 0, inserted = 0, removed = 0;
    for (unsigned i = 0; i < THREADS; i++) {
        pthread_join(t[i], NULL);
        updates += w[i].updates;
        inserted += w[i].inserted;
        removed += w[i].removed;
    }
    uint64_t sum = 0, live = 0;
    for (uint64_t i = 0; i < 2 * SHARED_KEYS; i++) {
        uint64_t v;
        if (wf_cmap_get(user, key_of(i), &v)) {
            live++;
            sum += v;
        }
    }
    if (!churn && (live != SHARED_KEYS || sum != (uint64_t)SHARED_KEYS * (SHARED_KEYS - 1) / 2 + updates))
        fail("an update was lost", live, sum);
    if (churn && live != SHARED_KEYS + inserted - removed)
        fail("the live count after churn is wrong", live, SHARED_KEYS + inserted - removed);
    wf_cmap_leave(user);
    wf_cmap_destroy(map);
}

/* Linearizability. */

enum { GET, INSERT, REMOVE, UPDATE };

typedef struct {
    uint64_t call, ret, arg, out;
    int kind, key, result;
    unsigned thread;
} op_t;

typedef struct {
    wf_cmap *map;
    op_t *ops;
    unsigned count, thread, keys;
    _Atomic int *go;
} history_t;

/* What stamps an operation's call and return: one counter, sequentially
 * consistent, so that a return stamped before a call means the first
 * operation happens before the second, the order linearizability asks the
 * map to respect. A clock read is not ordered with the operation's own
 * memory accesses, and two processors' clocks need not agree to within an
 * operation's length, so clocks could order two operations that overlap. */
static _Atomic uint64_t history_clock;

static void *record(void *arg) {
    history_t *h = arg;
    uint64_t state = mix64(0x57AE55ull ^ h->thread);
    wf_cmap_user *user = wf_cmap_enter(h->map);
    while (!atomic_load(h->go)) {
    }
    for (unsigned i = 0; i < h->count; i++) {
        uint64_t r = next(&state);
        op_t *o = &h->ops[i];
        o->key = (int)((r >> 8) % h->keys);
        o->kind = (int)(r & 3);
        /* Distinct values far apart, so that updates never make one value
         * look like another. */
        o->arg = ((uint64_t)(h->thread + 1) << 40) | ((uint64_t)i << 12);
        uint64_t key = key_of((uint64_t)o->key), v = 0;
        o->thread = h->thread;
        o->call = atomic_fetch_add(&history_clock, 1);
        switch (o->kind) {
        case GET:
            o->result = wf_cmap_get(user, key, &v);
            o->out = v;
            break;
        case INSERT:
            o->result = wf_cmap_insert(user, key, o->arg);
            break;
        case REMOVE:
            o->result = wf_cmap_remove(user, key);
            break;
        default:
            o->result = wf_cmap_update(user, key, add_one, NULL);
            break;
        }
        o->ret = atomic_fetch_add(&history_clock, 1);
    }
    wf_cmap_leave(user);
    return NULL;
}

typedef struct {
    int present;
    uint64_t value;
} reg_t;

/* Applies o to the sequential map s; 0 when o's result is not the one the
 * sequential map gives. */
static int apply(reg_t *s, const op_t *o) {
    switch (o->kind) {
    case GET:
        return o->result == s->present && (!o->result || o->out == s->value);
    case INSERT:
        if (o->result != !s->present)
            return 0;
        s->present = 1;
        s->value = o->arg;
        return 1;
    case REMOVE:
        if (o->result != s->present)
            return 0;
        s->present = 0;
        return 1;
    default:
        if (o->result != s->present)
            return 0;
        s->value += (uint64_t)s->present;
        return 1;
    }
}

typedef struct entry {
    struct entry *prev, *next, *match;
    uint64_t time;
    int id, is_call;
} entry_t;

typedef struct {
    uint64_t *bits;
    reg_t state;
} seen_t;

static int order_entries(const void *a, const void *b) {
    const entry_t *x = *(entry_t *const *)a, *y = *(entry_t *const *)b;
    if (x->time != y->time)
        return x->time < y->time ? -1 : 1;
    return y->is_call - x->is_call;
}

static uint64_t hash_seen(const uint64_t *bits, unsigned words, reg_t s) {
    uint64_t h = (uint64_t)s.present * 31 + s.value;
    for (unsigned i = 0; i < words; i++)
        h = mix64(h ^ bits[i]);
    return h;
}

/* 1 when some order of ops consistent with their real-time order explains
 * every result. */
static int linearizable(op_t **ops, unsigned n) {
    if (n == 0)
        return 1;
    entry_t *entries = calloc(2 * (size_t)n, sizeof *entries);
    entry_t **order = malloc(2 * (size_t)n * sizeof *order);
    for (unsigned i = 0; i < n; i++) {
        entries[2 * i] = (entry_t){.time = ops[i]->call, .id = (int)i, .is_call = 1};
        entries[2 * i + 1] = (entry_t){.time = ops[i]->ret, .id = (int)i, .is_call = 0};
        entries[2 * i].match = &entries[2 * i + 1];
        order[2 * i] = &entries[2 * i];
        order[2 * i + 1] = &entries[2 * i + 1];
    }
    qsort(order, 2 * (size_t)n, sizeof *order, order_entries);
    entry_t head = {0};
    entry_t *last = &head;
    for (unsigned i = 0; i < 2 * n; i++) {
        last->next = order[i];
        order[i]->prev = last;
        last = order[i];
    }
    unsigned words = (n + 63) / 64;
    uint64_t *bits = calloc(words, sizeof *bits);
    size_t cap = 1u << 16, used = 0;
    seen_t *cache = calloc(cap, sizeof *cache);
    typedef struct {
        entry_t *call;
        reg_t state;
    } frame_t;
    frame_t *stack = malloc((size_t)n * sizeof *stack);
    unsigned depth = 0;
    reg_t state = {0, 0};
    entry_t *e = head.next;
    int ok = 1;
    while (head.next != NULL) {
        if (e != NULL && e->is_call) {
            reg_t after = state;
            int fresh = 0;
            if (apply(&after, ops[e->id])) {
                bits[e->id / 64] |= 1ull << (e->id % 64);
                size_t slot = hash_seen(bits, words, after) & (cap - 1);
                fresh = 1;
                while (cache[slot].bits != NULL) {
                    if (cache[slot].state.present == after.present && cache[slot].state.value == after.value &&
                        memcmp(cache[slot].bits, bits, words * sizeof *bits) == 0) {
                        fresh = 0;
                        break;
                    }
                    slot = (slot + 1) & (cap - 1);
                }
                if (fresh) {
                    cache[slot].bits = malloc(words * sizeof *bits);
                    memcpy(cache[slot].bits, bits, words * sizeof *bits);
                    cache[slot].state = after;
                    if (++used * 2 > cap) {
                        size_t old_cap = cap;
                        seen_t *old = cache;
                        cap *= 2;
                        cache = calloc(cap, sizeof *cache);
                        for (size_t k = 0; k < old_cap; k++) {
                            if (old[k].bits == NULL)
                                continue;
                            size_t s = hash_seen(old[k].bits, words, old[k].state) & (cap - 1);
                            while (cache[s].bits != NULL)
                                s = (s + 1) & (cap - 1);
                            cache[s] = old[k];
                        }
                        free(old);
                    }
                } else {
                    bits[e->id / 64] &= ~(1ull << (e->id % 64));
                }
            }
            if (fresh) {
                stack[depth++] = (frame_t){e, state};
                state = after;
                e->prev->next = e->next;
                if (e->next)
                    e->next->prev = e->prev;
                entry_t *r = e->match;
                r->prev->next = r->next;
                if (r->next)
                    r->next->prev = r->prev;
                e = head.next;
            } else {
                e = e->next;
            }
        } else {
            if (depth == 0) {
                ok = 0;
                break;
            }
            frame_t f = stack[--depth];
            entry_t *c = f.call, *r = c->match;
            state = f.state;
            bits[c->id / 64] &= ~(1ull << (c->id % 64));
            r->prev->next = r;
            if (r->next)
                r->next->prev = r;
            c->prev->next = c;
            if (c->next)
                c->next->prev = c;
            e = c->next;
        }
    }
    for (size_t k = 0; k < cap; k++)
        free(cache[k].bits);
    free(cache);
    free(stack);
    free(bits);
    free(order);
    free(entries);
    return ok;
}

/* The checker refuses a get that returns a value no insert stored before
 * it, and accepts a get that overlaps the insert and finds nothing. */
static void checker_self_test(void) {
    op_t insert = {.call = 0, .ret = 10, .arg = 5, .kind = INSERT, .result = 1};
    op_t wrong = {.call = 20, .ret = 30, .out = 7, .kind = GET, .result = 1};
    op_t *refused[] = {&insert, &wrong};
    if (linearizable(refused, 2))
        fail("the checker accepted a get of a value never stored", 0, 0);
    op_t long_insert = {.call = 0, .ret = 30, .arg = 5, .kind = INSERT, .result = 1};
    op_t miss = {.call = 10, .ret = 20, .kind = GET, .result = 0};
    op_t *accepted[] = {&long_insert, &miss};
    if (!linearizable(accepted, 2))
        fail("the checker refused a get that overlaps the insert", 0, 0);
}

static void histories(unsigned rounds) {
    enum { OPS = 4000, FEW = 4, MANY = 256 };
    for (unsigned round = 0; round < rounds; round++) {
        /* Few keys on a map sized for them, where operations contend, and
         * many on a map created for one, where they cross table moves. */
        unsigned keys = round % 2 ? FEW : MANY;
        wf_cmap *map = wf_cmap_create(round % 2 ? FEW : 1);
        _Atomic int go = 0;
        pthread_t t[THREADS];
        history_t h[THREADS];
        for (unsigned i = 0; i < THREADS; i++) {
            h[i] = (history_t){map, calloc(OPS, sizeof(op_t)), OPS, i + round * THREADS, keys, &go};
            pthread_create(&t[i], NULL, record, &h[i]);
        }
        atomic_store(&go, 1);
        for (unsigned i = 0; i < THREADS; i++)
            pthread_join(t[i], NULL);
        op_t **per_key = malloc((size_t)THREADS * OPS * sizeof *per_key);
        for (unsigned k = 0; k < keys; k++) {
            unsigned n = 0;
            for (unsigned i = 0; i < THREADS; i++)
                for (unsigned j = 0; j < OPS; j++)
                    if (h[i].ops[j].key == (int)k)
                        per_key[n++] = &h[i].ops[j];
            if (!linearizable(per_key, n)) {
                /* The history, so that a failure can be read. */
                for (unsigned i = 0; i < n; i++)
                    printf("thread %u kind %d arg %llx result %d out %llx call %llu ret %llu\n", per_key[i]->thread,
                           per_key[i]->kind, (unsigned long long)per_key[i]->arg, per_key[i]->result,
                           (unsigned long long)per_key[i]->out, (unsigned long long)per_key[i]->call,
                           (unsigned long long)per_key[i]->ret);
                fail("a key's history is not linearizable (round, key)", round, k);
            }
        }
        free(per_key);
        for (unsigned i = 0; i < THREADS; i++)
            free(h[i].ops);
        wf_cmap_destroy(map);
    }
}

/* Two writers claim cells for two keys that start at the same cell, so the
 * second claims the cell after the first's. The second finishes before a
 * move begins and the first sees the move: the first's cell must stay in the
 * probe, or a read of the second key stops short of it in the table that is
 * still current. */
static void claim_given_back(void) {
    wf_cmap *map = wf_cmap_create(1);
    wf_cmap_user *first = wf_cmap_enter(map), *second = wf_cmap_enter(map);
    table *t = atomic_load(&map->current);
    uint64_t a = key_of(0), b = 0;
    for (uint64_t i = 1; b == 0; i++)
        if (start_of(t, key_of(i)) == start_of(t, a))
            b = key_of(i);
    cell *ca = NULL, *cb = NULL;
    if (acquire(t, a, 1, &ca) != CLAIMED || acquire(t, b, 1, &cb) != CLAIMED || cb == ca)
        fail("the two claims did not take two cells", 0, 0);
    if (!keep_cell(t, cb, CLAIMED, b))
        fail("a claim before any move was given back", 0, 0);
    atomic_store(&cb->value, 7);
    unlock(cb, b);
    count(second, 1, 1);
    start_move(map, t);
    if (keep_cell(t, ca, CLAIMED, a))
        fail("a claim kept its cell after a move began", 0, 0);
    uint64_t v = 0;
    if (!wf_cmap_get(first, b, &v) || v != 7)
        fail("a key claimed past a cell given back was lost", v, 0);
    /* An insert helps the move to its end; t may be freed after it, and with
     * locked reads the get above already moved it. */
    if (wf_cmap_insert(second, b, 7) != 0)
        fail("the move lost a key", 0, 0);
    if (!wf_cmap_get(first, b, &v) || v != 7 || wf_cmap_get(first, a, &v))
        fail("the move did not carry the keys as they were", v, 0);
    wf_cmap_leave(first);
    wf_cmap_leave(second);
    wf_cmap_destroy(map);
}

/* Entries. */

/* At rest, a map's used cells less those counted before its table became
 * current are exactly the cells of that table that are not empty: every
 * claim of an empty cell is counted once, whether it is kept or given back. */
static void check_cells(wf_cmap *map, const char *what) {
    table *t = atomic_load(&map->current);
    int64_t used, live, taken = 0;
    totals(map, &used, &live);
    for (uint64_t i = 0; i < t->capacity; i++)
        taken += atomic_load(&t->cells[i].key) != EMPTY;
    if (used - t->base != taken)
        fail(what, (uint64_t)(used - t->base), (uint64_t)taken);
}

/* A step another writer takes once, when the writer under test is about to
 * claim the cell at index; the claim tests below set it. Threads of the
 * other tests pass here too, finding no step, so the step is taken by one
 * exchange after a plain look. */
typedef void (*claim_step)(struct table *t, unsigned long long index);
static _Atomic(claim_step) at_claim;

static void before_claim(struct table *t, unsigned long long index) {
    claim_step step = atomic_load_explicit(&at_claim, memory_order_relaxed);
    if (step != NULL && (step = atomic_exchange(&at_claim, NULL)) != NULL)
        step(t, index);
}

/* The same, when the writer under test is about to lock a cell of its key's
 * hash. */
typedef void (*lock_step)(struct cell *c);
static _Atomic(lock_step) at_lock;

static void before_lock(struct cell *c) {
    lock_step step = atomic_load_explicit(&at_lock, memory_order_relaxed);
    if (step != NULL && (step = atomic_exchange(&at_lock, NULL)) != NULL)
        step(c);
}

/* The other writer and the keys the claim tests use. */
static wf_cmap_user *other_user;
static const unsigned char *claim_key, *gone_key;
static uint64_t claim_length, gone_length;

/* A simulated competing removal must release its node and live count,
 * just as a real writer does, before another claim replaces the cell. */
static void remove_between_steps(wf_cmap_user *u, cell *c) {
    node *n = node_at(c);
    free_node(u, n, node_bytes(u->map, n->length));
    count(u, 0, -1);
    atomic_store(&c->key, REMOVED);
}

/* As a writer of claim_key that read the cell after index empty before the
 * writer under test did: claims that cell and stores 7 there. */
static void claim_after(struct table *t, unsigned long long index) {
    wf_cmap *map = other_user->map;
    cell *c = &t->cells[(index + 1) & t->mask];
    uint64_t tag = tag_of(claim_key, claim_length), empty = EMPTY;
    if (!atomic_compare_exchange_strong(&c->key, &empty, tag | LOCKED))
        fail("the cell after the removed one was not empty", index, 0);
    node *n = new_node(other_user, node_bytes(map, claim_length));
    n->length = claim_length;
    memcpy(n->bytes, claim_key, (size_t)claim_length);
    memset(slot_of(map, n), 0, (size_t)map->slot_size);
    ((uint64_t *)slot_of(map, n))[0] = 7;
    atomic_store(&c->value, (uint64_t)(uintptr_t)n);
    count(other_user, 1, 1);
    unlock(c, tag);
}

/* As other writers that ran after the writer under test passed gone_key's
 * cell: removes gone_key, and then stores 7 under claim_key, which reuses
 * that cell, behind the one the writer under test is about to claim. */
static void insert_behind(struct table *t, unsigned long long index) {
    (void)t;
    (void)index;
    wf_cmap_entry entry;
    test_lock_entry(other_user, gone_key, gone_length, 0, &entry);
    wf_cmap_unlock_entry(other_user, &entry, 0);
    uint64_t *slot = test_lock_entry(other_user, claim_key, claim_length, 0, &entry);
    if (!entry.fresh)
        fail("the other writer found the key before inserting it", 0, 0);
    slot[0] = 7;
    wf_cmap_unlock_entry(other_user, &entry, 1);
}

/* Bytes of the first counted key after skip, other than k, that starts
 * where k does in t. */
static uint64_t key_beside(table *t, const unsigned char *k, uint64_t k_length, uint64_t *skip,
                           unsigned char *bytes) {
    for (;;) {
        uint64_t length = counted_key(++*skip, bytes);
        if (start_of(t, tag_of(bytes, length)) == start_of(t, tag_of(k, k_length)))
            return length;
    }
}

/* Key k claims a removed cell while a second writer of k claims the empty
 * cell after it, which the first read as empty before the second claimed it:
 * the first must find the second's cell and give its own back, or k holds
 * two cells. */
static void claim_ahead(void) {
    wf_cmap *map = wf_cmap_create_entries(8, 8, 0);
    wf_cmap_user *first = wf_cmap_user_at(map, 0);
    table *t = atomic_load(&map->current);
    unsigned char k[16], other[16];
    uint64_t k_length = counted_key(0, k), skip = 0;
    uint64_t other_length = key_beside(t, k, k_length, &skip, other);
    wf_cmap_entry entry;
    test_lock_entry(first, other, other_length, 0, &entry);
    wf_cmap_unlock_entry(first, &entry, 0);
    other_user = wf_cmap_user_at(map, 1);
    claim_key = k;
    claim_length = k_length;
    at_claim = claim_after;
    uint64_t *slot = test_lock_entry(first, k, k_length, 0, &entry);
    if (at_claim != NULL)
        fail("the key did not claim the removed cell", 0, 0);
    if (entry.fresh || slot[0] != 7)
        fail("a key claimed a removed cell beside its own claimed cell", entry.fresh, slot[0]);
    wf_cmap_unlock_entry(first, &entry, 1);
    if (wf_cmap_count(map) != 1)
        fail("the key counted twice", wf_cmap_count(map), 1);
    wf_cmap_destroy(map);
}

/* Key k is about to claim a cell, a removed one when spare is set and the
 * empty one after the removed cells otherwise, when other writers remove
 * the key whose cell its probe passed before it and then insert k there:
 * the first must find k behind its own claim and give its claim back, or k
 * holds two cells. */
static void claim_behind(int spare) {
    wf_cmap *map = wf_cmap_create_entries(8, 8, 0);
    wf_cmap_user *first = wf_cmap_user_at(map, 0);
    table *t = atomic_load(&map->current);
    unsigned char k[16], gone[16], removed[16];
    uint64_t k_length = counted_key(0, k), skip = 0;
    uint64_t gone_bytes = key_beside(t, k, k_length, &skip, gone);
    wf_cmap_entry entry;
    test_lock_entry(first, gone, gone_bytes, 0, &entry);
    wf_cmap_unlock_entry(first, &entry, 1);
    if (spare) {
        uint64_t removed_length = key_beside(t, k, k_length, &skip, removed);
        test_lock_entry(first, removed, removed_length, 0, &entry);
        wf_cmap_unlock_entry(first, &entry, 0);
    }
    other_user = wf_cmap_user_at(map, 1);
    claim_key = k;
    claim_length = k_length;
    gone_key = gone;
    gone_length = gone_bytes;
    at_claim = insert_behind;
    uint64_t *slot = test_lock_entry(first, k, k_length, 0, &entry);
    if (at_claim != NULL)
        fail("the key never came to claim a cell", (uint64_t)spare, 0);
    if (entry.fresh || slot[0] != 7)
        fail("a key claimed a cell after its own cell behind (spare, fresh)", (uint64_t)spare, entry.fresh);
    wf_cmap_unlock_entry(first, &entry, 1);
    if (wf_cmap_count(map) != 1)
        fail("the key counted twice (spare)", (uint64_t)spare, wf_cmap_count(map));
    /* Two cells taken either way: the passed key's and the removed key's, or
     * the passed key's and the empty one claimed and given back. */
    int64_t used, live;
    totals(map, &used, &live);
    if (used != 2)
        fail("taken cells miscounted (spare, used)", (uint64_t)spare, (uint64_t)used);
    uint64_t drained = 0;
    for (uint64_t *left; (left = wf_cmap_drain(map)) != NULL;)
        drained++;
    if (drained != 1)
        fail("the key holds two cells (spare, cells)", (uint64_t)spare, drained);
    wf_cmap_destroy(map);
}

/* settle_claim on cells set by hand to two pending claims of one hash: the
 * claim ahead gives way to the one behind, and the one behind waits until
 * the claim ahead is given back and then settles. */
static void *give_back_later(void *arg) {
    cell *c = arg;
    struct timespec pause = {0, 2000000};
    nanosleep(&pause, NULL);
    atomic_store(&c->key, REMOVED);
    return NULL;
}

static void settle_pending(void) {
    wf_cmap *map = wf_cmap_create_entries(8, 8, 0);
    wf_cmap_user *u = wf_cmap_user_at(map, 0);
    attempt a = {u, NULL, 0, UINT64_MAX};
    table *t = atomic_load(&map->current);
    unsigned char k[16];
    uint64_t length = counted_key(0, k), tag = tag_of(k, length);
    uint64_t at = start_of(t, tag), next = (at + 1) & t->mask;
    cell *behind = &t->cells[at], *ahead = &t->cells[next], *out = NULL;
    atomic_store(&behind->key, tag | LOCKED | PENDING);
    atomic_store(&ahead->key, tag | LOCKED | PENDING);
    if (settle_claim(&a, t, at, next, tag, k, length, &out) != YIELDED || atomic_load(&ahead->key) != REMOVED)
        fail("a claim ahead of a pending claim of its hash did not give way", 0, 0);
    atomic_store(&ahead->key, tag | LOCKED | PENDING);
    pthread_t thread;
    pthread_create(&thread, NULL, give_back_later, ahead);
    int r = settle_claim(&a, t, at, at, tag, k, length, &out);
    uint64_t seen = atomic_load(&ahead->key);
    pthread_join(thread, NULL);
    if (r != SETTLED || out != behind || seen != REMOVED || atomic_load(&behind->key) != (tag | LOCKED))
        fail("a claim behind a pending claim did not wait it out and settle", (uint64_t)r, seen);
    /* This synthetic claim has no node: give it back before destruction. */
    atomic_store(&behind->key, REMOVED);
    wf_cmap_destroy(map);
}

/* As another writer of claim_key that claimed the cell of the key the
 * writer under test passed, removed meanwhile, and gives its claim back a
 * little later: marks that cell pending for claim_key. */
static pthread_t pending_thread;

static void claim_pending_behind(struct table *t, unsigned long long index) {
    (void)index;
    uint64_t tag = tag_of(claim_key, claim_length);
    cell *c = &t->cells[start_of(t, tag)];
    remove_between_steps(other_user, c);
    atomic_store(&c->key, tag | LOCKED | PENDING);
    pthread_create(&pending_thread, NULL, give_back_later, c);
}

/* Key k claims the empty cell after a live key's cell that another writer of
 * k has meanwhile claimed, pending: k gives its empty cell back, counted as
 * taken, and claims again once the other claim is given back. */
static void claim_yields(void) {
    wf_cmap *map = wf_cmap_create_entries(8, 8, 0);
    wf_cmap_user *first = wf_cmap_user_at(map, 0);
    other_user = wf_cmap_user_at(map, 1);
    table *t = atomic_load(&map->current);
    unsigned char k[16], gone[16];
    uint64_t k_length = counted_key(0, k), skip = 0;
    uint64_t gone_bytes = key_beside(t, k, k_length, &skip, gone);
    wf_cmap_entry entry;
    test_lock_entry(first, gone, gone_bytes, 0, &entry);
    wf_cmap_unlock_entry(first, &entry, 1);
    claim_key = k;
    claim_length = k_length;
    at_claim = claim_pending_behind;
    uint64_t *slot = test_lock_entry(first, k, k_length, 0, &entry);
    pthread_join(pending_thread, NULL);
    if (at_claim != NULL || !entry.fresh)
        fail("the key did not claim again after giving way", at_claim == NULL, entry.fresh);
    slot[0] = 1;
    wf_cmap_unlock_entry(first, &entry, 1);
    check_cells(map, "an empty cell claimed and given back went uncounted (counted, taken)");
    wf_cmap_destroy(map);
}

/* As another writer of claim_key that reused the cell of the key the writer
 * under test passed, removed meanwhile, and holds it until the impatient
 * writer has closed the map's gate: k's cell, holding 7, locked there until
 * a thread lets it go. Letting go after a fixed pause instead raced a slow
 * (sanitized) claimer, which then found the cell free and never upgraded. */
static pthread_t holding_thread;

static void *let_go_later(void *arg) {
    cell *c = arg;
    struct timespec pause = {0, 100000};
    /* Bounded so a claimer that never upgrades fails its check, not the run. */
    for (int waited = 0; waited < 100000 && atomic_load(&other_user->map->gate) == 0; waited++)
        nanosleep(&pause, NULL);
    atomic_store(&c->key, atomic_load(&c->key) & ~LOCKED);
    return NULL;
}

static void hold_behind(struct table *t, unsigned long long index) {
    (void)index;
    wf_cmap *map = other_user->map;
    uint64_t tag = tag_of(claim_key, claim_length);
    cell *c = &t->cells[start_of(t, tag)];
    remove_between_steps(other_user, c);
    node *n = new_node(other_user, node_bytes(map, claim_length));
    n->length = claim_length;
    memcpy(n->bytes, claim_key, (size_t)claim_length);
    memset(slot_of(map, n), 0, (size_t)map->slot_size);
    ((uint64_t *)slot_of(map, n))[0] = 7;
    atomic_store(&c->value, (uint64_t)(uintptr_t)n);
    count(other_user, 0, 1);
    atomic_store(&c->key, tag | LOCKED);
    pthread_create(&holding_thread, NULL, let_go_later, c);
}

/* Key k, with no patience, claims the empty cell after a live key's cell
 * that another writer of k has meanwhile reused and holds: k gives its claim
 * back, counted as taken, holds the whole map, and then finds the other
 * writer's cell once it is let go. */
static void claim_impatient(void) {
    wf_cmap *map = wf_cmap_create_entries(8, 8, 0);
    wf_cmap_user *first = wf_cmap_user_at(map, 0);
    table *t = atomic_load(&map->current);
    unsigned char k[16], gone[16];
    uint64_t k_length = counted_key(0, k), skip = 0;
    uint64_t gone_bytes = key_beside(t, k, k_length, &skip, gone);
    wf_cmap_entry entry;
    test_lock_entry(first, gone, gone_bytes, 0, &entry);
    wf_cmap_unlock_entry(first, &entry, 1);
    other_user = wf_cmap_user_at(map, 1);
    claim_key = k;
    claim_length = k_length;
    at_claim = hold_behind;
    set_patience(0, PATIENCE);
    uint64_t *slot = test_lock_entry(first, k, k_length, 0, &entry);
    pthread_join(holding_thread, NULL);
    set_patience(PATIENCE, PATIENCE);
    cell *claimed = &t->cells[(start_of(t, tag_of(k, k_length)) + 1) & t->mask];
    if (at_claim != NULL || !entry.upgraded || entry.fresh || slot[0] != 7)
        fail("an impatient claim did not hold the map and find its key (upgraded, fresh)", entry.upgraded,
             entry.fresh);
    if (atomic_load(&claimed->key) != REMOVED)
        fail("an impatient claim kept its cell", atomic_load(&claimed->key), 0);
    wf_cmap_unlock_entry(first, &entry, 1);
    if (atomic_load(&map->gate) != 0 || lock_queue(map) != 0)
        fail("an impatient statement left the map held (gate, turns behind)", (uint64_t)atomic_load(&map->gate),
             lock_queue(map));
    check_cells(map, "an impatient claim's cell went uncounted (counted, taken)");
    wf_cmap_destroy(map);
}

/* As another writer that begins a move just after a reader has found its
 * entry and before the reader looks for one. */
static _Atomic(wf_cmap *) read_found_map;

static void read_found(struct table *t) {
    wf_cmap *map = atomic_load_explicit(&read_found_map, memory_order_relaxed);
    if (map != NULL && (map = atomic_exchange(&read_found_map, NULL)) != NULL)
        start_move(map, t);
}

/* A read that found its entry in a table a move has begun leaves it and
 * reads the entry in the next table, where writers then work. */
static void reads_follow_moves(void) {
    wf_cmap *map = wf_cmap_create_entries(8, 8, 0);
    wf_cmap_user *u = wf_cmap_user_at(map, 0);
    unsigned char k[16];
    uint64_t k_length = counted_key(3, k);
    wf_cmap_entry entry;
    uint64_t *slot = test_lock_entry(u, k, k_length, 0, &entry);
    slot[0] = 41;
    wf_cmap_unlock_entry(u, &entry, 1);
    table *first = atomic_load(&map->current);
    read_found_map = map;
    const uint64_t *read = test_read_entry(u, k, k_length, &entry);
    if (read_found_map != NULL || read == NULL || read[0] != 41)
        fail("a read across a move lost its entry (found, value)", read != NULL, read != NULL ? read[0] : 0);
    if (entry.table == first || entry.table != atomic_load(&map->current))
        fail("a read kept its entry in a table a move had begun (moved, current)", first != atomic_load(&map->current),
             entry.table == atomic_load(&map->current));
    wf_cmap_unread_entry(u, &entry);
    wf_cmap_destroy(map);
}

/* A mover waits for the reads under way in the table it moves only for a
 * bounded time: while one user reads an entry, another's move leaves the
 * entry's block, the table it moves stays current, and the next hold of the
 * whole map, once the read has ended, finishes the move. */
static wf_cmap *move_map;

static void *move_now(void *arg) {
    (void)arg;
    wf_cmap_user *u = wf_cmap_user_at(move_map, 1), *marked;
    uint32_t stage = 0;
    if (enter_keyed(u, &marked, &stage, NULL))
        fail("a statement did not enter a map nothing holds", stage, 0);
    table *t = use_current(u);
    start_move(move_map, t);
    if (finish_move(move_map, t))
        fail("a move finished while a read of its table was under way", 0, 0);
    leave_keyed(move_map, marked);
    return NULL;
}

static void reads_block_moves(void) {
    move_map = wf_cmap_create_entries(8, 8, 0);
    wf_cmap_user *u = wf_cmap_user_at(move_map, 0);
    unsigned char k[16];
    uint64_t k_length = counted_key(5, k);
    wf_cmap_entry entry;
    uint64_t *slot = test_lock_entry(u, k, k_length, 0, &entry);
    slot[0] = 7;
    wf_cmap_unlock_entry(u, &entry, 1);
    table *first = atomic_load(&move_map->current);
    const uint64_t *read = test_read_entry(u, k, k_length, &entry);
    pthread_t mover;
    pthread_create(&mover, NULL, move_now, NULL);
    pthread_join(mover, NULL);
    if (atomic_load(&move_map->current) != first || atomic_load(&move_map->listed) == NULL || read[0] != 7)
        fail("a mover did not leave the block of an entry that is read (moved, value)",
             atomic_load(&move_map->current) != first, read[0]);
    wf_cmap_unread_entry(u, &entry);
    test_hold(u);
    if (atomic_load(&move_map->current) == first || atomic_load(&move_map->listed) != NULL)
        fail("a hold of the whole map did not finish the move left to it", 0, 0);
    wf_cmap_unhold(u);
    read = test_read_entry(u, k, k_length, &entry);
    if (entry.cell == NULL || read[0] != 7)
        fail("a moved entry was lost (found, value)", entry.cell != NULL, read[0]);
    wf_cmap_unread_entry(u, &entry);
    wf_cmap_destroy(move_map);
}

/* A wait that patience bounds keeps its thread: each yield hands the
 * processor to another thread for as long as the host likes, so a wait counted
 * in pauses would no longer be bounded, and the driver's other contexts would
 * wait with it. A mover leaves the block of a cell locked or being read, and a
 * writer gives up on a reader, without yielding. arg says what a yielding
 * mover reports. */
static void *move_past_a_held_cell(void *arg) {
    wf_cmap_user *u = wf_cmap_user_at(move_map, 1), *marked;
    uint32_t stage = 0;
    if (enter_keyed(u, &marked, &stage, NULL))
        fail("a statement did not enter a map nothing holds", stage, 0);
    table *t = use_current(u);
    start_move(move_map, t);
    uint64_t before = yields;
    if (finish_move(move_map, t))
        fail("a move finished while a cell of its table was held", 0, 0);
    if (yields != before)
        fail(arg, yields - before, 0);
    leave_keyed(move_map, marked);
    return NULL;
}

static void *write_past_a_reader(void *arg) {
    (void)arg;
    wf_cmap_user *u = wf_cmap_user_at(move_map, 1);
    unsigned char k[16];
    uint64_t k_length = counted_key(5, k);
    wf_cmap_entry entry;
    yields = 0;
    watch_give_up = 1;
    uint64_t *slot = test_lock_entry(u, k, k_length, 0, &entry);
    slot[0] = 8;
    wf_cmap_unlock_entry(u, &entry, 1);
    return NULL;
}

static void bounded_waits_keep_their_thread(void) {
    move_map = wf_cmap_create_entries(8, 8, 0);
    wf_cmap_user *u = wf_cmap_user_at(move_map, 0);
    unsigned char k[16];
    uint64_t k_length = counted_key(5, k);
    wf_cmap_entry entry;
    uint64_t *slot = test_lock_entry(u, k, k_length, 0, &entry);
    slot[0] = 7;
    pthread_t other;
    pthread_create(&other, NULL, move_past_a_held_cell,
                   "a mover yielded its thread while it waited for a held cell (yields)");
    pthread_join(other, NULL);
    wf_cmap_unlock_entry(u, &entry, 1);
    test_hold(u);
    wf_cmap_unhold(u);
    const uint64_t *read = test_read_entry(u, k, k_length, &entry);
    if (read == NULL || read[0] != 7)
        fail("a moved entry was lost (found, value)", read != NULL, read != NULL ? read[0] : 0);
    pthread_create(&other, NULL, move_past_a_held_cell,
                   "a mover yielded its thread while it waited for a reader (yields)");
    pthread_join(other, NULL);
    wf_cmap_unread_entry(u, &entry);
    test_hold(u);
    wf_cmap_unhold(u);
    read = test_read_entry(u, k, k_length, &entry);
    if (read == NULL || read[0] != 7)
        fail("an entry moved past its reader was lost (found, value)", read != NULL, read != NULL ? read[0] : 0);
    atomic_store(&yields_at_give_up, 0);
    pthread_create(&other, NULL, write_past_a_reader, NULL);
    while (atomic_load(&yields_at_give_up) == 0)
        sched_yield();
    wf_cmap_unread_entry(u, &entry);
    pthread_join(other, NULL);
    if (atomic_load(&yields_at_give_up) != 1)
        fail("a writer yielded its thread while it waited for a reader (yields)",
             atomic_load(&yields_at_give_up) - 1, 0);
    wf_cmap_destroy(move_map);
}

/* A cell counts at most half the readers its count has room for: a reader
 * that finds as many under way leaves the count as it was and waits, holding
 * the whole map once its patience ends, where it reads the entry when the
 * others have left. The test adds the others to the count by hand and takes
 * the same number off, since the reader, which looks again and again, counts
 * itself for a moment at each look: a look at the count may find it there,
 * but not every look for ten seconds. */
static void *leave_full_cell(void *arg) {
    cell *c = arg;
    wait_for(&closed_seen[0], "a reader of a full cell never held the map");
    struct timespec pause = {0, 1000000};
    uint64_t readers;
    for (unsigned looks = 0; (readers = atomic_load(&c->value) >> READER_SHIFT) != READERS_FULL >> READER_SHIFT;
         looks++) {
        if (looks == 10000)
            fail("a reader that found a cell full stayed counted (readers, expected)", readers,
                 READERS_FULL >> READER_SHIFT);
        nanosleep(&pause, NULL);
    }
    atomic_fetch_sub(&c->value, READERS_FULL);
    return NULL;
}

static void readers_are_bounded(void) {
    wf_cmap *map = wf_cmap_create_entries(8, 8, 0);
    wf_cmap_user *u = wf_cmap_user_at(map, 0);
    unsigned char k[16];
    uint64_t k_length = counted_key(5, k);
    wf_cmap_entry entry;
    uint64_t *slot = test_lock_entry(u, k, k_length, 0, &entry);
    slot[0] = 7;
    cell *c = entry.cell;
    wf_cmap_unlock_entry(u, &entry, 1);
    atomic_fetch_or(&c->value, READERS_FULL);
    atomic_store(&closed_seen[0], 0);
    set_patience(0, PATIENCE);
    pthread_t thread;
    pthread_create(&thread, NULL, leave_full_cell, c);
    const uint64_t *read = test_read_entry(u, k, k_length, &entry);
    pthread_join(thread, NULL);
    set_patience(PATIENCE, PATIENCE);
    if (!entry.upgraded || read[0] != 7)
        fail("a reader of a full cell did not hold the map and read its entry (upgraded, value)", entry.upgraded,
             read[0]);
    wf_cmap_unread_entry(u, &entry);
    if (atomic_load(&c->value) >> READER_SHIFT != 0)
        fail("a reader stayed counted after it ended (readers)", atomic_load(&c->value) >> READER_SHIFT, 0);
    wf_cmap_destroy(map);
}

/* The retries a keyed statement makes without waiting for a held cell. */
enum { LOST_EMPTY_CLAIM, CLAIM_MOVED, LOST_REMOVED_CLAIM, LOST_LOCK };

/* As another writer that, just before the writer under test claims the
 * empty cell at index, either makes that cell removed, so the claim's
 * compare-and-swap loses, or begins a move, so the claim is given back. */
static void lose_claim(struct table *t, unsigned long long index) {
    count(other_user, 1, 0);
    atomic_store(&t->cells[index].key, REMOVED);
}

static void move_under_claim(struct table *t, unsigned long long index) {
    (void)index;
    start_move(other_user->map, t);
}

/* As the writer of gone_key that, just before the writer under test claims
 * the removed cell at index, gone_key's own, reuses it for gone_key. */
static void reuse_removed(struct table *t, unsigned long long index) {
    wf_cmap *map = other_user->map;
    node *n = new_node(other_user, node_bytes(map, gone_length));
    n->length = gone_length;
    memcpy(n->bytes, gone_key, (size_t)gone_length);
    memset(slot_of(map, n), 0, (size_t)map->slot_size);
    atomic_store(&t->cells[index].value, (uint64_t)(uintptr_t)n);
    count(other_user, 0, 1);
    atomic_store(&t->cells[index].key, tag_of(gone_key, gone_length));
}

/* As another writer that removes the key in c just before the writer under
 * test locks it, so the lock's compare-and-swap loses. */
static void remove_under_lock(struct cell *c) { remove_between_steps(other_user, c); }

/* A statement with no patience that never waits for a held cell still runs
 * out of it when it must try again: after a lost claim of an empty or a
 * removed cell, after a claim given back to a move, and after a lost lock of
 * its key's cell. Each retry makes it hold the whole map. */
static void retries_count(int how) {
    wf_cmap *map = wf_cmap_create_entries(8, 8, 0);
    wf_cmap_user *first = wf_cmap_user_at(map, 0);
    table *t = atomic_load(&map->current);
    other_user = wf_cmap_user_at(map, 1);
    unsigned char k[16], gone[16];
    uint64_t k_length = counted_key(0, k), skip = 0;
    wf_cmap_entry entry;
    uint64_t *slot;
    if (how == LOST_REMOVED_CLAIM) {
        uint64_t gone_bytes = key_beside(t, k, k_length, &skip, gone);
        test_lock_entry(first, gone, gone_bytes, 0, &entry);
        wf_cmap_unlock_entry(first, &entry, 0);
        gone_key = gone;
        gone_length = gone_bytes;
    } else if (how == LOST_LOCK) {
        slot = test_lock_entry(first, k, k_length, 0, &entry);
        slot[0] = 5;
        wf_cmap_unlock_entry(first, &entry, 1);
    }
    at_claim = how == LOST_EMPTY_CLAIM ? lose_claim
               : how == CLAIM_MOVED    ? move_under_claim
               : how == LOST_REMOVED_CLAIM ? reuse_removed
                                           : NULL;
    at_lock = how == LOST_LOCK ? remove_under_lock : NULL;
    set_patience(0, PATIENCE);
    slot = test_lock_entry(first, k, k_length, 0, &entry);
    set_patience(PATIENCE, PATIENCE);
    if (at_claim != NULL || at_lock != NULL || !entry.upgraded || !entry.fresh)
        fail("a retry did not count against patience (retry, upgraded)", (uint64_t)how, entry.upgraded);
    slot[0] = 1;
    wf_cmap_unlock_entry(first, &entry, 1);
    slot = test_lock_entry(first, k, k_length, 0, &entry);
    if (entry.fresh || slot[0] != 1)
        fail("the key was lost after the retry (retry, fresh)", (uint64_t)how, entry.fresh);
    wf_cmap_unlock_entry(first, &entry, 1);
    wf_cmap_destroy(map);
}

enum { ENTRY_KEYS = 3000, ENTRY_KEY_BYTES = 600 };

/* Key k's bytes: k's own eight bytes, so that keys differ, then up to 55
 * bytes drawn from k, or for every 97th key about 500, so that its node is
 * larger than the chunks' largest grain. */
static uint64_t entry_key(uint64_t k, unsigned char *bytes) {
    uint64_t length = 8 + mix64(k * 7 + 1) % 56;
    if (k % 97 == 0)
        length = 500 + k % 100;
    memcpy(bytes, &k, 8);
    for (uint64_t i = 8; i < length; i++)
        bytes[i] = (unsigned char)(mix64(k ^ (i << 32)) >> 56);
    return length;
}

static void entries_sequential(void) {
    enum { OPS = 400000 };
    static uint8_t present[ENTRY_KEYS];
    static uint64_t value[ENTRY_KEYS];
    unsigned char bytes[ENTRY_KEY_BYTES];
    wf_cmap *map = wf_cmap_create_entries(16, 8, 0);
    wf_cmap_user *user = wf_cmap_user_at(map, 0);
    uint64_t state = 11, live = 0;
    for (unsigned i = 0; i < OPS; i++) {
        uint64_t r = next(&state);
        unsigned k = (unsigned)((r >> 8) % ENTRY_KEYS);
        uint64_t length = entry_key(k, bytes);
        wf_cmap_entry entry;
        uint64_t *slot = test_lock_entry(user, bytes, length, 0, &entry);
        if (entry.fresh != !present[k])
            fail("an entry's freshness disagrees with the reference", k, entry.fresh);
        if (entry.fresh && (slot[0] != 0 || slot[1] != 0))
            fail("a fresh entry's slot is not zero", k, slot[0]);
        if (present[k] && slot[0] != value[k])
            fail("an entry's value disagrees with the reference", k, slot[0]);
        int keep = (r & 3) != 0;
        if (keep) {
            slot[0] = r;
            value[k] = r;
        }
        live += (uint64_t)keep - (uint64_t)present[k];
        present[k] = (uint8_t)keep;
        wf_cmap_unlock_entry(user, &entry, keep);
    }
    if (wf_cmap_count(map) != live)
        fail("the count of entries disagrees with the reference", wf_cmap_count(map), live);
    check_cells(map, "claims miscounted the cells they took (counted, taken)");
    uint64_t drained = 0;
    for (uint64_t *slot; (slot = wf_cmap_drain(map)) != NULL;)
        drained++;
    if (drained != live)
        fail("the drain did not hand out every entry once", drained, live);
    wf_cmap_destroy(map);
}

enum { COUNTED_KEYS = 64, COUNTING = 100000 };
/* Statements each thread of a counting or churning test runs: a quarter as
 * many where every statement that waits holds the map, which still holds it
 * thousands of times. */
static uint64_t statements;

typedef struct {
    wf_cmap *map;
    unsigned index;
    _Atomic uint64_t *total;
    _Atomic int *stop;
} counter_t;

static uint64_t counted_key(uint64_t k, unsigned char *bytes) {
    memcpy(bytes, "key:", 4);
    for (int i = 0; i < 8; i++)
        bytes[4 + i] = (unsigned char)('0' + (k >> (3 * i)) % 8);
    return 12;
}

/* The holds the holder has made, which the counting threads go on until at
 * least one has been made, so that a hold meets running statements. */
static _Atomic uint64_t held_holds;

static void *count_entries(void *arg) {
    counter_t *c = arg;
    wf_cmap_user *user = wf_cmap_user_at(c->map, c->index);
    unsigned char bytes[16];
    uint64_t state = mix64(c->index + 99);
    owed_since since = {0};
    for (uint64_t i = 0; i < statements || owed(&held_holds, 1, &since, "the holder never held the map"); i++) {
        uint64_t k = next(&state) % COUNTED_KEYS;
        uint64_t length = counted_key(k, bytes);
        wf_cmap_entry entry;
        uint64_t *slot = test_lock_entry(user, bytes, length, 0, &entry);
        if (entry.fresh)
            slot[0] = 0;
        /* The total moves first, the entry a little later, both inside the
         * statement. */
        atomic_fetch_add(c->total, 1);
        for (volatile int spin = 0; spin < 20; spin++) {
        }
        slot[0] += 1;
        wf_cmap_unlock_entry(user, &entry, 1);
    }
    return NULL;
}

static void *hold_entries(void *arg) {
    counter_t *c = arg;
    wf_cmap_user *user = wf_cmap_user_at(c->map, c->index);
    unsigned char bytes[16];
    while (!atomic_load(c->stop)) {
        test_hold(user);
        uint64_t sum = 0, total = atomic_load(c->total);
        for (uint64_t k = 0; k < COUNTED_KEYS; k++) {
            uint64_t length = counted_key(k, bytes);
            wf_cmap_entry entry;
            uint64_t *slot = test_lock_entry(user, bytes, length, 1, &entry);
            if (!entry.fresh)
                sum += slot[0];
            wf_cmap_unlock_entry(user, &entry, !entry.fresh);
        }
        if (sum != total || wf_cmap_count(c->map) > COUNTED_KEYS)
            fail("a hold saw a keyed statement half done (sum, total)", sum, total);
        wf_cmap_unhold(user);
        atomic_fetch_add(&held_holds, 1);
    }
    return NULL;
}

/* With capacity 1 and no patience, the map moves while the counted keys
 * arrive, and every statement that waits holds the whole map. */
static void entries_held(uint64_t capacity, uint64_t patient) {
    wf_cmap *map = wf_cmap_create_entries(8, 8, capacity);
    set_patience(patient, patient);
    statements = patient == 0 ? COUNTING / 4 : COUNTING;
    atomic_store(&held_holds, 0);
    _Atomic uint64_t total = 0;
    _Atomic int stop = 0;
    pthread_t t[THREADS + 1];
    counter_t c[THREADS + 1];
    for (unsigned i = 0; i <= THREADS; i++) {
        c[i] = (counter_t){map, i, &total, &stop};
        pthread_create(&t[i], NULL, i == THREADS ? hold_entries : count_entries, &c[i]);
    }
    for (unsigned i = 0; i < THREADS; i++)
        pthread_join(t[i], NULL);
    atomic_store(&stop, 1);
    pthread_join(t[THREADS], NULL);
    uint64_t sum = 0;
    for (uint64_t *slot; (slot = wf_cmap_drain(map)) != NULL;)
        sum += slot[0];
    if (sum != atomic_load(&total))
        fail("a keyed statement's count was lost (sum, patience)", sum, patient);
    set_patience(PATIENCE, PATIENCE);
    wf_cmap_destroy(map);
}

/* Statements that find their key absent and leave it absent take no cell
 * for good: the same key missed many times keeps the table it started in. */
static void entries_misses(void) {
    wf_cmap *map = wf_cmap_create_entries(8, 8, 0);
    wf_cmap_user *user = wf_cmap_user_at(map, 0);
    table *first = atomic_load(&map->current);
    unsigned char bytes[16];
    for (uint64_t round = 0; round < 20000; round++) {
        uint64_t length = counted_key(round % 3, bytes);
        wf_cmap_entry entry;
        uint64_t *slot = test_lock_entry(user, bytes, length, 0, &entry);
        if (slot[0] != 0)
            fail("an absent key's slot was not empty", round, slot[0]);
        wf_cmap_unlock_entry(user, &entry, 0);
    }
    int64_t used, live;
    totals(map, &used, &live);
    if (atomic_load(&map->current) != first || used > 3 || live != 0)
        fail("misses of three keys took cells for good (used, live)", (uint64_t)used, (uint64_t)live);
    wf_cmap_destroy(map);
}

/* Statements on a few keys that remove them as often as they keep them,
 * from several threads: no two statements hold one key at once, and no
 * increment is lost. Crowded, the keys all start at one cell, so that their
 * claims of removed and empty cells race in one run of cells. */
enum { CHURN_KEYS = 6, CHURN_OPS = 200000 };
static unsigned char churn_bytes[CHURN_KEYS][16];
static uint64_t churn_lengths[CHURN_KEYS];
static _Atomic int churn_holding[CHURN_KEYS];
static _Atomic uint64_t churn_removed;

static void *churn_entries(void *arg) {
    counter_t *c = arg;
    wf_cmap_user *user = wf_cmap_user_at(c->map, c->index);
    uint64_t state = 0x9e3779b97f4a7c15ull * (c->index + 1);
    for (uint64_t i = 0; i < statements; i++) {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        uint64_t k = state % CHURN_KEYS;
        wf_cmap_entry entry;
        uint64_t *slot = test_lock_entry(user, churn_bytes[k], churn_lengths[k], 0, &entry);
        if (atomic_exchange(&churn_holding[k], 1))
            fail("two statements held one key at once", k, i);
        uint64_t next = slot[0] + 1;
        atomic_store(&churn_holding[k], 0);
        if ((state >> 20) % 2 == 0) {
            atomic_fetch_add(&churn_removed, next);
            wf_cmap_unlock_entry(user, &entry, 0);
        } else {
            slot[0] = next;
            wf_cmap_unlock_entry(user, &entry, 1);
        }
    }
    return NULL;
}

static void entries_churn(int crowded, uint64_t patient) {
    wf_cmap *map = wf_cmap_create_entries(8, 8, 0);
    set_patience(patient, patient);
    statements = patient == 0 ? CHURN_OPS / 4 : CHURN_OPS;
    table *t = atomic_load(&map->current);
    uint64_t skip = 0;
    churn_lengths[0] = counted_key(0, churn_bytes[0]);
    for (uint64_t k = 1; k < CHURN_KEYS; k++)
        churn_lengths[k] = crowded ? key_beside(t, churn_bytes[0], churn_lengths[0], &skip, churn_bytes[k])
                                   : counted_key(k, churn_bytes[k]);
    atomic_store(&churn_removed, 0);
    pthread_t threads[THREADS];
    counter_t c[THREADS];
    for (unsigned i = 0; i < THREADS; i++) {
        c[i] = (counter_t){map, i, NULL, NULL};
        pthread_create(&threads[i], NULL, churn_entries, &c[i]);
    }
    for (unsigned i = 0; i < THREADS; i++)
        pthread_join(threads[i], NULL);
    if (wf_cmap_count(map) > CHURN_KEYS)
        fail("churned keys counted more than once (crowded, count)", (uint64_t)crowded, wf_cmap_count(map));
    check_cells(map, "churned claims miscounted the cells they took (counted, taken)");
    uint64_t sum = atomic_load(&churn_removed), cells = 0;
    for (uint64_t *slot; (slot = wf_cmap_drain(map)) != NULL; cells++)
        sum += slot[0];
    if (cells > CHURN_KEYS)
        fail("a churned key holds two cells (crowded, cells)", (uint64_t)crowded, cells);
    if (sum != THREADS * statements)
        fail("a churned key's increment was lost (sum, patience)", sum, patient);
    set_patience(PATIENCE, PATIENCE);
    wf_cmap_destroy(map);
}

/* Statements on one key whose blocks only read it beside statements that
 * write it: two threads write all eight words of the slot to one new value
 * and count it, two read the slot and check that its words agree and never
 * fall, and every statement marks itself inside, so that a reader and a
 * writer inside at once fail the test. With moves, the writers also insert
 * keys of their own, so the map moves under the readers, and readers also
 * read keys that are absent. */
enum { READ_WORDS = 8, READ_OPS = 100000 };
static unsigned char read_key[16];
static uint64_t read_length;
static _Atomic int read_writing, read_readers, read_most, read_done;
static _Atomic uint64_t read_writes;
/* The reads each reader has completed, which the writers go on until each
 * reader has made one, so that a read meets running writers. */
static _Atomic uint64_t read_by[2];

static void *write_shared(void *arg) {
    counter_t *c = arg;
    wf_cmap_user *user = wf_cmap_user_at(c->map, c->index);
    unsigned char bytes[16];
    owed_since first = {0}, second = {0};
    /* Both are asked, so that each is bounded. */
    for (uint64_t i = 0; i < statements ||
                        (owed(&read_by[0], 1, &first, "no reader read the key (reader 0)") |
                         owed(&read_by[1], 1, &second, "no reader read the key (reader 1)"));
         i++) {
        wf_cmap_entry entry;
        uint64_t *slot = test_lock_entry(user, read_key, read_length, 0, &entry);
        if (atomic_exchange(&read_writing, 1) || atomic_load(&read_readers) != 0)
            fail("a writer of a key ran beside its readers (writer, readers)", 1, atomic_load(&read_readers));
        uint64_t next = slot[0] + 1;
        for (int w = 0; w < READ_WORDS; w++)
            slot[w] = next;
        atomic_store(&read_writing, 0);
        atomic_fetch_add(&read_writes, 1);
        wf_cmap_unlock_entry(user, &entry, 1);
        /* The moves come within the quota; the statements past it write the
         * read key alone. */
        if (c->total != NULL && i < statements && i % 8 == 0) {
            uint64_t length = counted_key(1000 + c->index * statements + i, bytes);
            uint64_t *other = test_lock_entry(user, bytes, length, 0, &entry);
            other[0] = i;
            wf_cmap_unlock_entry(user, &entry, 1);
        }
    }
    return NULL;
}

static void *read_shared(void *arg) {
    counter_t *c = arg;
    wf_cmap_user *user = wf_cmap_user_at(c->map, c->index);
    unsigned char absent[16];
    uint64_t absent_length = counted_key(999, absent), last = 0;
    while (!atomic_load(&read_done)) {
        wf_cmap_entry entry;
        const uint64_t *slot = test_read_entry(user, read_key, read_length, &entry);
        int inside = atomic_fetch_add(&read_readers, 1) + 1;
        if (atomic_load(&read_writing))
            fail("a reader of a key ran beside its writer (readers, writing)", (uint64_t)inside, 1);
        int most = atomic_load(&read_most);
        while (inside > most && !atomic_compare_exchange_weak(&read_most, &most, inside)) {
        }
        uint64_t first = slot[0];
        for (volatile int spin = 0; spin < 50; spin++) {
        }
        for (int w = 1; w < READ_WORDS; w++)
            if (slot[w] != first)
                fail("a reader saw a torn value (first, word)", first, slot[w]);
        if (first < last)
            fail("a reader saw a key's value fall (last, now)", last, first);
        last = first;
        atomic_fetch_sub(&read_readers, 1);
        wf_cmap_unread_entry(user, &entry);
        const uint64_t *none = test_read_entry(user, absent, absent_length, &entry);
        if (none == NULL || entry.cell != NULL)
            fail("a reader found a key never written (slot, cell)", none != NULL, entry.cell != NULL);
        for (int w = 0; w < READ_WORDS; w++)
            if (none[w] != 0)
                fail("an absent key's slot did not read None (word, value)", (uint64_t)w, none[w]);
        wf_cmap_unread_entry(user, &entry);
        atomic_fetch_add(&read_by[c->index - 2], 1);
    }
    return NULL;
}

static void entries_shared_reads(int moves) {
    wf_cmap *map = wf_cmap_create_entries(READ_WORDS * 8, 8, moves ? 1 : 0);
    read_length = counted_key(7, read_key);
    statements = READ_OPS;
    atomic_store(&read_writes, 0);
    atomic_store(&read_most, 0);
    atomic_store(&read_done, 0);
    atomic_store(&read_by[0], 0);
    atomic_store(&read_by[1], 0);
    wf_cmap_entry entry;
    uint64_t *slot = test_lock_entry(wf_cmap_user_at(map, 0), read_key, read_length, 0, &entry);
    for (int w = 0; w < READ_WORDS; w++)
        slot[w] = 0;
    wf_cmap_unlock_entry(wf_cmap_user_at(map, 0), &entry, 1);
    _Atomic uint64_t marker = 0;
    pthread_t t[THREADS];
    counter_t c[THREADS];
    for (unsigned i = 0; i < THREADS; i++) {
        c[i] = (counter_t){map, i, moves ? &marker : NULL, NULL};
        pthread_create(&t[i], NULL, i < 2 ? write_shared : read_shared, &c[i]);
    }
    for (unsigned i = 0; i < 2; i++)
        pthread_join(t[i], NULL);
    atomic_store(&read_done, 1);
    for (unsigned i = 2; i < THREADS; i++)
        pthread_join(t[i], NULL);
    slot = test_lock_entry(wf_cmap_user_at(map, 0), read_key, read_length, 0, &entry);
    if (slot[0] != atomic_load(&read_writes))
        fail("a write to a read key was lost (value, writes)", slot[0], atomic_load(&read_writes));
    wf_cmap_unlock_entry(wf_cmap_user_at(map, 0), &entry, 1);
    if (getenv("CMAP_SHARED_VERBOSE"))
        printf("shared reads (moves %d): %llu reads, at most %d readers at once\n", moves,
               (unsigned long long)(atomic_load(&read_by[0]) + atomic_load(&read_by[1])), atomic_load(&read_most));
    wf_cmap_destroy(map);
}

/* Statements on one key from every thread at once, where only the first
 * thread's run out of patience: each of those that holds the map is
 * overtaken, once it has closed the gate, by at most the one statement of
 * each other thread already under way. Another user holds the key until the
 * first thread's first statement has closed its gate, so at least that one
 * holds the map whatever the host runs in parallel. */
enum { HOT_OPS = 2000 };
static _Atomic uint64_t hot_clock;
static _Atomic int hot_done;
static unsigned char hot_key[16];
static uint64_t hot_length, hot_upgraded, hot_worst;

static void *hot_statements(void *arg) {
    counter_t *c = arg;
    wf_cmap_user *user = wf_cmap_user_at(c->map, c->index);
    uint64_t upgraded = 0, worst = 0;
    for (uint64_t i = 0; c->index == 0 ? i < HOT_OPS : !atomic_load(&hot_done); i++) {
        wf_cmap_entry entry;
        uint64_t *slot = test_lock_entry(user, hot_key, hot_length, 0, &entry);
        uint64_t now = atomic_fetch_add(&hot_clock, 1);
        if (entry.upgraded) {
            upgraded++;
            if (now - closed_at[c->index] > worst)
                worst = now - closed_at[c->index];
        }
        for (volatile int spin = 0; spin < 50; spin++) {
        }
        slot[0] += 1;
        wf_cmap_unlock_entry(user, &entry, 1);
    }
    if (c->index == 0) {
        hot_upgraded = upgraded;
        hot_worst = worst;
        atomic_store(&hot_done, 1);
    }
    return NULL;
}

static void entries_bounded(void) {
    wf_cmap *map = wf_cmap_create_entries(8, 8, 0);
    hot_length = counted_key(1, hot_key);
    atomic_store(&hot_clock, 0);
    atomic_store(&hot_done, 0);
    atomic_store(&closed_seen[0], 0);
    set_patience(0, UINT64_MAX);
    hold_clock = &hot_clock;
    wf_cmap_user *first = wf_cmap_user_at(map, THREADS);
    wf_cmap_entry held;
    test_lock_entry(first, hot_key, hot_length, 0, &held);
    pthread_t threads[THREADS];
    counter_t c[THREADS];
    for (unsigned i = 0; i < THREADS; i++) {
        c[i] = (counter_t){map, i, NULL, NULL};
        pthread_create(&threads[i], NULL, hot_statements, &c[i]);
    }
    struct timespec pause = {0, 1000000};
    for (unsigned waited = 0; !atomic_load(&closed_seen[0]); waited++) {
        if (waited == 10000)
            fail("a statement out of patience never held the map", 0, 0);
        nanosleep(&pause, NULL);
    }
    wf_cmap_unlock_entry(first, &held, 1);
    for (unsigned i = 0; i < THREADS; i++)
        pthread_join(threads[i], NULL);
    hold_clock = NULL;
    set_patience(PATIENCE, PATIENCE);
    if (hot_upgraded == 0)
        fail("a statement out of patience never held the map", 0, 0);
    if (hot_worst > THREADS - 1)
        fail("a statement holding the map was overtaken past the bound (overtaken, bound)", hot_worst,
             THREADS - 1);
    uint64_t *slot = wf_cmap_drain(map);
    if (slot == NULL || slot[0] != atomic_load(&hot_clock))
        fail("a statement on the one key was lost (count, statements)", slot ? slot[0] : 0, atomic_load(&hot_clock));
    wf_cmap_destroy(map);
}

/* A keyed statement that meets a map held whole waits at the map's lock: it
 * enters before a hold that asked after it, however long the entry is held. */
static _Atomic int door_entered, door_release, door_held;

static void *enter_at_door(void *arg) {
    wf_cmap *map = arg;
    test_driver = 1;
    wf_cmap_user *user = wf_cmap_user_at(map, 1);
    unsigned char bytes[16];
    wf_cmap_entry entry;
    test_lock_entry(user, bytes, counted_key(0, bytes), 0, &entry);
    atomic_store(&door_entered, 1);
    while (!atomic_load(&door_release))
        sched_yield();
    if (atomic_load(&door_held))
        fail("a hold that asked later held the map before a keyed statement left", 0, 0);
    wf_cmap_unlock_entry(user, &entry, 1);
    return NULL;
}

static void *hold_behind_door(void *arg) {
    wf_cmap *map = arg;
    test_driver = 2;
    wf_cmap_user *user = wf_cmap_user_at(map, 2);
    test_hold(user);
    atomic_store(&door_held, 1);
    wf_cmap_unhold(user);
    return NULL;
}

static void holds_wait_behind_the_door(void) {
    wf_cmap *map = wf_cmap_create_entries(8, 8, 0);
    wf_cmap_user *user = wf_cmap_user_at(map, 0);
    atomic_store(&door_entered, 0);
    atomic_store(&door_release, 0);
    atomic_store(&door_held, 0);
    test_hold(user);
    pthread_t keyed, holder;
    pthread_create(&keyed, NULL, enter_at_door, map);
    wait_for_queue(map, 2, "a keyed statement did not wait at a held map's lock");
    pthread_create(&holder, NULL, hold_behind_door, map);
    wait_for_queue(map, 3, "a hold did not wait at a held map's lock");
    wf_cmap_unhold(user);
    wait_for(&door_entered, "a keyed statement did not enter before the hold behind it");
    struct timespec pause = {0, 5000000};
    nanosleep(&pause, NULL);
    atomic_store(&door_release, 1);
    pthread_join(keyed, NULL);
    pthread_join(holder, NULL);
    if (!atomic_load(&door_held) || atomic_load(&map->gate) != 0)
        fail("a hold did not follow the keyed statement before it (held, gate)", (uint64_t)atomic_load(&door_held),
             (uint64_t)atomic_load(&map->gate));
    wf_cmap_destroy(map);
}

/* Two threads holding the whole map again and again: once the second has
 * taken its place in line, the first holds the map at most once before the
 * second does. */
enum { TURN_HOLDS = 2000 };
static _Atomic uint64_t first_holds;
static _Atomic int turn_done;
static uint64_t turn_worst;

static void *hold_again(void *arg) {
    counter_t *c = arg;
    wf_cmap_user *user = wf_cmap_user_at(c->map, c->index);
    uint64_t worst = 0;
    for (uint64_t i = 0; c->index == 1 ? i < TURN_HOLDS : !atomic_load(&turn_done); i++) {
        test_hold(user);
        if (c->index == 0)
            atomic_fetch_add(&first_holds, 1);
        else if (atomic_load(&first_holds) - self.queued_at > worst)
            worst = atomic_load(&first_holds) - self.queued_at;
        wf_cmap_unhold(user);
    }
    if (c->index == 1) {
        turn_worst = worst;
        atomic_store(&turn_done, 1);
    }
    return NULL;
}

static void holds_in_turn(void) {
    wf_cmap *map = wf_cmap_create_entries(8, 8, 0);
    atomic_store(&first_holds, 0);
    atomic_store(&turn_done, 0);
    hold_clock = &first_holds;
    pthread_t threads[2];
    counter_t c[2];
    for (unsigned i = 0; i < 2; i++) {
        c[i] = (counter_t){map, i, NULL, NULL};
        pthread_create(&threads[i], NULL, hold_again, &c[i]);
    }
    for (unsigned i = 0; i < 2; i++)
        pthread_join(threads[i], NULL);
    hold_clock = NULL;
    if (turn_worst > 1)
        fail("a statement over the map was overtaken by later ones (holds, bound)", turn_worst, 1);
    wf_cmap_destroy(map);
}

/* Holds of several entries (wf_cmap_hold_take). The slots of these tests
 * keep a value in their first word, which is also their tag: zero is None. */
#define VALUE_TAG 0, 8, 0

enum { SET_KEYS = 8 };

/* One thread's holds of up to eight keys, some of them repeated, against a
 * plain reference: each key's position is the order it was added in,
 * repeated keys share one slot and different keys do not, the keys are
 * ranked in the hold's lock order, an entry is fresh exactly when the reference lacks
 * it and holds the reference's value otherwise, and what a release keeps
 * and removes is what the next hold finds. The map starts with one cell, so
 * the holds cross many moves. */
static void holds_sequential(void) {
    enum { OPS = 15000 };
    static uint8_t present[ENTRY_KEYS];
    static uint64_t value[ENTRY_KEYS];
    static unsigned char bytes[SET_KEYS][ENTRY_KEY_BYTES];
    wf_cmap *map = wf_cmap_create_entries(16, 8, 1);
    wf_cmap_user *user = wf_cmap_user_at(map, 0);
    wf_cmap_holding hold;
    uint64_t state = 23, live = 0, whole = 0;
    /* A hold that meets a cell it holds itself, which two of its keys of one
     * hash make it do, holds the map at once: one that waited for that cell
     * would wait for ever here. */
    set_patience(UINT64_MAX, PATIENCE);
    for (unsigned i = 0; i < OPS; i++) {
        uint64_t r = next(&state);
        unsigned count = 1 + (unsigned)(r % SET_KEYS);
        unsigned keys[SET_KEYS];
        wf_cmap_hold_begin(&hold, map);
        for (unsigned j = 0; j < count; j++) {
            /* Every fourth key repeats the one before it. */
            keys[j] = j > 0 && (next(&state) & 3) == 0 ? keys[j - 1] : (unsigned)(next(&state) % ENTRY_KEYS);
            uint64_t length = entry_key(keys[j], bytes[j]);
            if (wf_cmap_hold_key(&hold, bytes[j], length) != j)
                fail("a key's position is not the order it was added in", j, i);
        }
        test_hold_take(user, &hold);
        whole += hold.whole;
        wf_cmap_held *held = held_keys(&hold);
        for (unsigned j = 1; j < count; j++)
            if (held_order(ranked(held, j - 1), ranked(held, j)) > 0)
                fail("a hold's keys are not ranked in its lock order", j, i);
        for (unsigned j = 0; j < count; j++) {
            unsigned k = keys[j];
            uint64_t *slot = wf_cmap_hold_slot(&hold, j);
            for (unsigned m = 0; m < j; m++)
                if ((keys[m] == k) != (wf_cmap_hold_slot(&hold, m) == slot))
                    fail("repeated keys do not share one slot, or different keys do (key, other)", k, keys[m]);
            if (present[k] ? slot[0] != value[k] : (slot[0] != 0 || slot[1] != 0))
                fail("a held entry disagrees with the reference (key, value)", k, slot[0]);
            if (held[j].leads && (held[j].fresh != 0) != !present[k])
                fail("a held entry's freshness disagrees with the reference", k, held[j].fresh);
        }
        for (unsigned j = 0; j < count; j++) {
            unsigned k = keys[j];
            int first = 1;
            for (unsigned m = 0; m < j; m++)
                first &= keys[m] != k;
            if (!first)
                continue;
            uint64_t change = next(&state) | 1;
            int keep = (change & 6) != 0;
            uint64_t *slot = wf_cmap_hold_slot(&hold, j);
            /* A slot left empty is zero again, as a fresh one is. */
            slot[0] = keep ? change : 0;
            value[k] = change;
            live += (uint64_t)keep - (uint64_t)present[k];
            present[k] = (uint8_t)keep;
        }
        test_hold_release(&hold, VALUE_TAG);
    }
    set_patience(PATIENCE, PATIENCE);
    if (!SHARED_HASHES && whole != 0)
        fail("a hold of keys with different hashes held the whole map", whole, 0);
    /* With hashes narrowed, most holds of several keys share one. */
    if (SHARED_HASHES && whole == 0)
        fail("no hold of keys sharing a hash held the whole map", whole, 0);
    if (wf_cmap_count(map) != live)
        fail("the count of entries disagrees with the reference after holds", wf_cmap_count(map), live);
    check_cells(map, "holds miscounted the cells they took (counted, taken)");
    unsigned char probe[ENTRY_KEY_BYTES];
    for (unsigned k = 0; k < ENTRY_KEYS; k++) {
        wf_cmap_entry entry;
        uint64_t length = entry_key(k, probe);
        uint64_t *slot = test_lock_entry(user, probe, length, 0, &entry);
        if (entry.fresh == present[k] || (present[k] && slot[0] != value[k]))
            fail("a keyed statement disagrees with what the holds left", k, entry.fresh);
        wf_cmap_unlock_entry(user, &entry, present[k]);
    }
    wf_cmap_destroy(map);
}

/* Two keys absent from map whose hashes differ, the first before the second
 * in a hold's lock order. */
static void ordered_pair(unsigned char first[16], unsigned char second[16]) {
    uint64_t k = 0;
    counted_key(k++, first);
    do
        counted_key(k++, second);
    while (tag_of(first, 12) == tag_of(second, 12));
    if (tag_of(first, 12) > tag_of(second, 12)) {
        unsigned char swap[16];
        memcpy(swap, first, 16);
        memcpy(first, second, 16);
        memcpy(second, swap, 16);
    }
}

/* As another writer that, just before the hold under test claims its first
 * cell, moves the whole table, so the claim lands in a table that is no
 * longer current. */
static void move_all(struct table *t, unsigned long long index) {
    (void)index;
    start_move(other_user->map, t);
    help(other_user->map, t);
}

/* A hold that claims a cell in a table a move has left gives the cell back
 * and holds its keys in the next table: kept where it was claimed, its
 * entries would stay in a table no statement reads again. */
static void holds_follow_moves(void) {
    wf_cmap *map = wf_cmap_create_entries(8, 8, 0);
    wf_cmap_user *first = wf_cmap_user_at(map, 0);
    other_user = wf_cmap_user_at(map, 1);
    unsigned char a[16], b[16];
    ordered_pair(a, b);
    wf_cmap_holding hold;
    wf_cmap_hold_begin(&hold, map);
    wf_cmap_hold_key(&hold, a, 12);
    wf_cmap_hold_key(&hold, b, 12);
    at_claim = move_all;
    test_hold_take(first, &hold);
    if (at_claim != NULL || hold.whole)
        fail("the hold met no move, or held the whole map for one (whole)", hold.whole, 0);
    for (unsigned i = 0; i < 2; i++)
        *(uint64_t *)wf_cmap_hold_slot(&hold, i) = 5 + i;
    test_hold_release(&hold, VALUE_TAG);
    for (unsigned i = 0; i < 2; i++) {
        wf_cmap_entry entry;
        uint64_t *slot = test_lock_entry(first, i == 0 ? a : b, 12, 0, &entry);
        if (entry.fresh || slot[0] != 5 + i)
            fail("a hold's entry was left in a table that had moved (key, fresh)", i, entry.fresh);
        wf_cmap_unlock_entry(first, &entry, 1);
    }
    wf_cmap_destroy(map);
}

/* As another writer that, just before the statement under test locks a cell
 * of its key's hash, moves the whole table, so the lock is taken in a table
 * that is no longer current. */
static void move_at_lock(struct cell *c) {
    (void)c;
    wf_cmap *map = other_user->map;
    table *t = atomic_load(&map->current);
    start_move(map, t);
    help(map, t);
}

/* An existing-entry writer can meet a move at its cell lock or after
 * finding the entry. Both paths must give back the old cell. */
static void present_update_follows_move(int after_found) {
    test_driver = 0;
    wf_cmap *map = wf_cmap_create_entries(16, 8, 0);
    other_user = wf_cmap_user_at(map, 1);
    uint64_t capacity = atomic_load(&map->current)->capacity;
    wf_table_entry entry;
    cell *first_cell = NULL;
    /* Insert the target first, so even with narrowed hashes its cell is
     * the first match. Fill to half so the forced move grows the table. */
    for (uint64_t key = 0; key < capacity / 2; key++) {
        uint64_t *slot = test_table_entry(map, (const unsigned char *)&key, sizeof key, 0, &entry);
        slot[0] = 1;
        slot[1] = 11 + key;
        if (key == 0)
            first_cell = entry.inner.cell;
        wf__table_unlock_entry(&entry, 1);
    }
    if (first_cell == NULL)
        fail("the growth test did not seed its existing entry", 0, 1);

    const uint64_t zero = 0;
    const unsigned char *key = (const unsigned char *)&zero;
    old_update_key = tag_of(key, sizeof zero);
    old_update_cell = first_cell;
    if (after_found)
        read_found_map = map;
    else
        at_lock = move_at_lock;
    uint64_t *slot = test_table_entry(map, key, sizeof zero, 4, &entry);
    table *current = atomic_load(&map->current);
    if (at_lock != NULL || read_found_map != NULL || old_update_cell != NULL || current->capacity <= capacity)
        fail("a non-inserting update did not follow the forced growth", current->capacity, capacity);
    cell *updated = entry.inner.cell;
    if (updated == NULL || entry.inner.table != current || entry.inner.fresh || entry.inner.upgraded ||
        !(atomic_load(&updated->key) & LOCKED) || slot[0] != 1 || slot[1] != 11)
        fail("a non-inserting update did not lock its existing entry in the new table", slot[0], slot[1]);
    slot[1] = 77;
    wf__table_unlock_entry(&entry, 1);

    test_driver = 1;
    const uint64_t *read = test_table_entry(map, key, sizeof zero, 1, &entry);
    if (read[0] != 1 || read[1] != 77 || wf_cmap_count(map) != capacity / 2)
        fail("a non-inserting update was not retained after growth", read[1], wf_cmap_count(map));
    wf__table_unlock_entry(&entry, 1);
    test_driver = 0;
    wf_cmap_destroy(map);
}

/* A statement that locks its key's cell in a table a move has left reads
 * nothing through the cell, whose node a statement in the next table may
 * have freed, gives the cell back as it was and locks the key in the next
 * table: a keyed statement, and a hold, which holds no cell for that key
 * while it does. */
static void locks_follow_moves(void) {
    wf_cmap *map = wf_cmap_create_entries(8, 8, 0);
    wf_cmap_user *first = wf_cmap_user_at(map, 0);
    other_user = wf_cmap_user_at(map, 1);
    unsigned char a[16], b[16];
    ordered_pair(a, b);
    wf_cmap_entry entry;
    for (unsigned i = 0; i < 2; i++) {
        uint64_t *slot = test_lock_entry(first, i == 0 ? a : b, 12, 0, &entry);
        slot[0] = 3 + i;
        wf_cmap_unlock_entry(first, &entry, 1);
    }
    at_lock = move_at_lock;
    uint64_t *slot = test_lock_entry(first, a, 12, 0, &entry);
    if (at_lock != NULL || entry.fresh || entry.upgraded || slot[0] != 3)
        fail("a keyed statement lost its key to a move at its lock (fresh, value)", entry.fresh, slot[0]);
    slot[0] = 7;
    wf_cmap_unlock_entry(first, &entry, 1);
    wf_cmap_holding hold;
    wf_cmap_hold_begin(&hold, map);
    wf_cmap_hold_key(&hold, a, 12);
    wf_cmap_hold_key(&hold, b, 12);
    at_lock = move_at_lock;
    test_hold_take(first, &hold);
    if (at_lock != NULL || hold.whole)
        fail("a hold met no move at its lock, or held the whole map for one (whole)", hold.whole, 0);
    for (unsigned i = 0; i < 2; i++) {
        wf_cmap_held *held = &held_keys(&hold)[i];
        if (held->fresh || *(uint64_t *)wf_cmap_hold_slot(&hold, i) != (i == 0 ? 7u : 4u))
            fail("a hold lost a key to a move at its lock (key, fresh)", i, held->fresh);
    }
    test_hold_release(&hold, VALUE_TAG);
    check_cells(map, "a move at a lock miscounted the cells taken (counted, taken)");
    wf_cmap_destroy(map);
}

/* The key a writer in the next table removes, and its length. */
static const unsigned char *freed_key;
static uint64_t freed_length;

/* As move_at_lock, and then as a statement in the next table that removes
 * freed_key, so that its node is freed while the old table's cell still
 * names it. */
static void move_and_remove_at_lock(struct cell *c) {
    move_at_lock(c);
    wf_cmap_entry entry;
    test_lock_entry(other_user, freed_key, freed_length, 0, &entry);
    wf_cmap_unlock_entry(other_user, &entry, 0);
}

/* A statement that locks its key's cell in a table a move has left, after a
 * statement in the next table has removed the key and freed its node, reads
 * nothing of that node: the key is long, so its node went back to the host,
 * and a build that checks memory sees a read of it. The statement finds the
 * key absent in the next table. */
static void locks_read_no_freed_node(void) {
    enum { LONG = 600 };
    static unsigned char key[LONG];
    for (unsigned i = 0; i < LONG; i++)
        key[i] = (unsigned char)(i * 7 + 1);
    for (int with_hold = 0; with_hold < 2; with_hold++) {
        wf_cmap *map = wf_cmap_create_entries(8, 8, 0);
        wf_cmap_user *first = wf_cmap_user_at(map, 0);
        other_user = wf_cmap_user_at(map, 1);
        wf_cmap_entry entry;
        uint64_t *slot = test_lock_entry(first, key, LONG, 0, &entry);
        slot[0] = 9;
        wf_cmap_unlock_entry(first, &entry, 1);
        freed_key = key;
        freed_length = LONG;
        at_lock = move_and_remove_at_lock;
        if (with_hold) {
            wf_cmap_holding hold;
            wf_cmap_hold_begin(&hold, map);
            wf_cmap_hold_key(&hold, key, LONG);
            test_hold_take(first, &hold);
            if (at_lock != NULL || hold.whole || !held_keys(&hold)[0].fresh)
                fail("a hold found a key removed in the next table (whole, hold)", hold.whole, 1);
            test_hold_release(&hold, VALUE_TAG);
        } else {
            test_lock_entry(first, key, LONG, 0, &entry);
            if (at_lock != NULL || !entry.fresh)
                fail("a statement found a key removed in the next table (fresh, hold)", entry.fresh, 0);
            wf_cmap_unlock_entry(first, &entry, 0);
        }
        if (wf_cmap_count(map) != 0)
            fail("a removed key was counted after a move at a lock (count, hold)", wf_cmap_count(map),
                 (uint64_t)with_hold);
        wf_cmap_destroy(map);
    }
}

/* A hold with no patience that has claimed a cell for its first key and then
 * loses the lock of its second gives the claim back, counted as a cell
 * taken, and holds the whole map. Its keys come in the reverse of byte
 * order, which is the order it locks them in. */
static void holds_give_back_counted(void) {
    wf_cmap *map = wf_cmap_create_entries(8, 8, 0);
    wf_cmap_user *first = wf_cmap_user_at(map, 0);
    other_user = wf_cmap_user_at(map, 1);
    unsigned char a[16], b[16];
    ordered_pair(a, b);
    wf_cmap_entry entry;
    uint64_t *slot = test_lock_entry(first, b, 12, 0, &entry);
    slot[0] = 9;
    wf_cmap_unlock_entry(first, &entry, 1);
    wf_cmap_holding hold;
    wf_cmap_hold_begin(&hold, map);
    wf_cmap_hold_key(&hold, b, 12);
    wf_cmap_hold_key(&hold, a, 12);
    at_lock = remove_under_lock;
    set_patience(0, PATIENCE);
    test_hold_take(first, &hold);
    set_patience(PATIENCE, PATIENCE);
    if (at_lock != NULL || !hold.whole)
        fail("a hold that lost a lock did not hold the whole map (whole)", hold.whole, 0);
    test_hold_release(&hold, VALUE_TAG);
    check_cells(map, "a hold's given-back claim was not counted (counted, taken)");
    wf_cmap_destroy(map);
}

/* Threads holding several entries while others hold single entries and one
 * holds every account. A hold's statement moves an amount from its first
 * key to its others, one write at a time, so the keys' sum is unchanged only
 * once the statement has ended; a keyed statement adds one to the total and
 * then to its key; a statement holding every key, as one hold, as one hold
 * of the whole map, and as the whole map with each key locked under it,
 * must find the sum equal to the total, and the map held whole counts its
 * entries exactly. */
enum { ACCOUNTS = 48, TRANSFERS = 4000 };
static _Atomic uint64_t set_wholes, set_holds;
/* The audit's checks, which the movers go on transferring past their quota
 * to wait for, so that the audit holds the accounts every way while
 * transfers run even where its thread takes turns with five others on three
 * CPUs, as a hosted macOS runner's did. */
static _Atomic uint64_t audits;

typedef struct {
    wf_cmap *map;
    unsigned index;
    _Atomic uint64_t *total;
    _Atomic int *stop;
    uint64_t checks;
} mover_t;

static void *move_between(void *arg) {
    mover_t *m = arg;
    test_driver = m->index;
    wf_cmap_user *user = wf_cmap_user_at(m->map, m->index);
    unsigned char bytes[SET_KEYS][16];
    wf_cmap_holding hold;
    uint64_t state = mix64(m->index + 7);
    for (uint64_t i = 0; i < statements || atomic_load(&audits) < 3; i++) {
        unsigned count = 2 + (unsigned)(next(&state) % (SET_KEYS - 1));
        wf_cmap_hold_begin(&hold, m->map);
        for (unsigned j = 0; j < count; j++)
            wf_cmap_hold_key(&hold, bytes[j], counted_key(next(&state) % ACCOUNTS, bytes[j]));
        test_hold_take(user, &hold);
        atomic_fetch_add(&set_holds, 1);
        if (hold.whole)
            atomic_fetch_add(&set_wholes, 1);
        for (unsigned j = 0; j < count; j++) {
            uint64_t *slot = wf_cmap_hold_slot(&hold, j);
            slot[0] += j == 0 ? (uint64_t)(count - 1) * 3 : (uint64_t)0 - 3;
            for (volatile int spin = 0; spin < 20; spin++) {
            }
        }
        test_hold_release(&hold, VALUE_TAG);
    }
    return NULL;
}

static void *count_account(void *arg) {
    mover_t *m = arg;
    wf_cmap_user *user = wf_cmap_user_at(m->map, m->index);
    unsigned char bytes[16];
    uint64_t state = mix64(m->index + 31);
    for (uint64_t i = 0; i < statements; i++) {
        uint64_t length = counted_key(next(&state) % ACCOUNTS, bytes);
        wf_cmap_entry entry;
        uint64_t *slot = test_lock_entry(user, bytes, length, 0, &entry);
        atomic_fetch_add(m->total, 1);
        slot[0] += 1;
        wf_cmap_unlock_entry(user, &entry, slot[0] != 0);
    }
    return NULL;
}

static void *audit_accounts(void *arg) {
    mover_t *m = arg;
    test_driver = m->index;
    wf_cmap_user *user = wf_cmap_user_at(m->map, m->index);
    static unsigned char bytes[ACCOUNTS][16];
    wf_cmap_holding hold;
    while (!atomic_load(m->stop)) {
        uint64_t sum = 0, total, way = m->checks % 3;
        if (way < 2) {
            wf_cmap_hold_begin(&hold, m->map);
            if (way == 1)
                wf_cmap_hold_whole(&hold);
            for (unsigned k = 0; k < ACCOUNTS; k++)
                wf_cmap_hold_key(&hold, bytes[k], counted_key(k, bytes[k]));
            test_hold_take(user, &hold);
            total = atomic_load(m->total);
            uint64_t present = 0;
            for (unsigned k = 0; k < ACCOUNTS; k++) {
                uint64_t value = *(uint64_t *)wf_cmap_hold_slot(&hold, k);
                sum += value;
                present += value != 0;
            }
            /* An account is kept exactly when it holds a value, and every
             * account is held here as it stood. */
            if (way == 1 && wf_cmap_count(m->map) != present)
                fail("a map held whole miscounted its entries (count, present)", wf_cmap_count(m->map), present);
            test_hold_release(&hold, VALUE_TAG);
        } else {
            test_hold(user);
            total = atomic_load(m->total);
            for (unsigned k = 0; k < ACCOUNTS; k++) {
                wf_cmap_entry entry;
                uint64_t *slot = test_lock_entry(user, bytes[k], counted_key(k, bytes[k]), 1, &entry);
                sum += slot[0];
                wf_cmap_unlock_entry(user, &entry, !entry.fresh);
            }
            wf_cmap_unhold(user);
        }
        if (sum != total)
            fail("an audit saw a statement half done (sum, total)", sum, total);
        m->checks++;
        atomic_fetch_add(&audits, 1);
    }
    return NULL;
}

/* With capacity 1 the map moves while holds are taken and locked, with no
 * patience every hold that waits holds the whole map instead, and with
 * patience that never runs out none does for having waited. */
static void holds_move_amounts(uint64_t capacity, uint64_t patient) {
    enum { MOVERS = 3, COUNTERS = 2 };
    wf_cmap *map = wf_cmap_create_entries(8, 8, capacity);
    set_patience(patient, patient);
    statements = patient == 0 ? TRANSFERS / 4 : TRANSFERS;
    atomic_store(&set_wholes, 0);
    atomic_store(&set_holds, 0);
    atomic_store(&audits, 0);
    _Atomic uint64_t total = 0;
    _Atomic int stop = 0;
    pthread_t t[MOVERS + COUNTERS + 1];
    mover_t m[MOVERS + COUNTERS + 1];
    for (unsigned i = 0; i <= MOVERS + COUNTERS; i++) {
        m[i] = (mover_t){map, i, &total, &stop, 0};
        pthread_create(&t[i], NULL, i < MOVERS ? move_between : i < MOVERS + COUNTERS ? count_account : audit_accounts,
                       &m[i]);
    }
    for (unsigned i = 0; i < MOVERS + COUNTERS; i++)
        pthread_join(t[i], NULL);
    atomic_store(&stop, 1);
    pthread_join(t[MOVERS + COUNTERS], NULL);
    if (m[MOVERS + COUNTERS].checks < 3)
        fail("the audit never held the accounts every way", m[MOVERS + COUNTERS].checks, 3);
    /* Keys with different hashes and patience that never runs out: a hold
     * holds the map only when the table is full or its move was left
     * unfinished, so nearly every hold holds its entries. A wait's length, which the host's load decides, does not
     * enter. */
    if (TIMED_RATIOS && !SHARED_HASHES && patient == UINT64_MAX &&
        atomic_load(&set_wholes) * 20 > atomic_load(&set_holds))
        fail("holds held the whole map more than once in twenty (whole, holds)", atomic_load(&set_wholes),
             atomic_load(&set_holds));
    check_cells(map, "holds and keyed statements miscounted the cells they took (counted, taken)");
    uint64_t sum = 0;
    for (uint64_t *slot; (slot = wf_cmap_drain(map)) != NULL;)
        sum += slot[0];
    if (sum != COUNTERS * statements)
        fail("a statement's change was lost under holds (sum, patience)", sum, patient);
    set_patience(PATIENCE, PATIENCE);
    wf_cmap_destroy(map);
}

/* Two threads whose holds name the same two keys in opposite orders, with
 * patience that never runs out: each locks them in the hold's order, so neither
 * waits for the other while it holds a key the other waits for, and each
 * key's slot is at the position it was added at. Holds locking their keys
 * in the order they were added would stop here until the alarm. */
static unsigned char pair_bytes[2][16];

static void *hold_pair(void *arg) {
    mover_t *m = arg;
    test_driver = m->index;
    wf_cmap_user *user = wf_cmap_user_at(m->map, m->index);
    wf_cmap_holding hold;
    for (uint64_t i = 0; i < statements; i++) {
        wf_cmap_hold_begin(&hold, m->map);
        wf_cmap_hold_key(&hold, pair_bytes[m->index], 12);
        wf_cmap_hold_key(&hold, pair_bytes[1 - m->index], 12);
        test_hold_take(user, &hold);
        if (hold.whole)
            fail("a pair of keys with patience to spare held the whole map", m->index, i);
        /* The first position counts in the low half and the second in the
         * high, so that a slot answered for the wrong position shows. */
        *(uint64_t *)wf_cmap_hold_slot(&hold, 0) += 1;
        *(uint64_t *)wf_cmap_hold_slot(&hold, 1) += 1ull << 32;
        test_hold_release(&hold, VALUE_TAG);
    }
    return NULL;
}

static void holds_in_one_order(void) {
    wf_cmap *map = wf_cmap_create_entries(8, 8, 0);
    set_patience(UINT64_MAX, UINT64_MAX);
    statements = 20000;
    /* Two keys whose hashes differ under every build's hash. */
    uint64_t second = 1;
    counted_key(0, pair_bytes[0]);
    do
        counted_key(second++, pair_bytes[1]);
    while (tag_of(pair_bytes[0], 12) == tag_of(pair_bytes[1], 12));
    pthread_t t[2];
    mover_t m[2];
    for (unsigned i = 0; i < 2; i++) {
        m[i] = (mover_t){map, i, NULL, NULL, 0};
        pthread_create(&t[i], NULL, hold_pair, &m[i]);
    }
    for (unsigned i = 0; i < 2; i++)
        pthread_join(t[i], NULL);
    /* Each key stands first in one thread's holds and second in the
     * other's. */
    for (unsigned k = 0; k < 2; k++) {
        wf_cmap_entry entry;
        uint64_t *slot = test_lock_entry(wf_cmap_user_at(map, 0), pair_bytes[k], 12, 0, &entry);
        if (slot[0] != (statements | statements << 32))
            fail("a pair's slot was reached at the wrong position or lost a change (key, value)", k, slot[0]);
        wf_cmap_unlock_entry(wf_cmap_user_at(map, 0), &entry, 1);
    }
    set_patience(PATIENCE, PATIENCE);
    wf_cmap_destroy(map);
}

/* Key sets: distinct keys in the order each was first inserted, a key
 * inserted again answering the index of its first insertion; a set grows
 * past its capacity, a capacity past the first store's limit asks for the
 * limit, and a release, of the set or of its memory alone, gives back every
 * block the set took. */
static int key_is(const wf_key_set *set, uint64_t index, const char *bytes, uint64_t length) {
    uint64_t got;
    const unsigned char *key = wf_cmap_key_set_key(set, index, &got);
    return got == length && (length == 0 || memcmp(key, bytes, (size_t)length) == 0);
}

typedef uint64_t (*key_set_byte_reader)(const wf_key_set *set);

static int64_t held_heap(void) {
    return atomic_load(&pool_bytes_out) + atomic_load(&mapped_bytes_out);
}

/* Read-only means the query changes neither the set nor its allocation
 * lifetime. The independent oracle is the host's live-grant meter, not the
 * scan preflight or the query's own store-size calculation. */
static uint64_t read_key_set_bytes(const wf_key_set *set, key_set_byte_reader read) {
    uint64_t len = set->len;
    void *store = set->store;
    uint64_t takes = atomic_load(&allocations);
    int64_t heap = held_heap();
    uint64_t bytes = read(set);
    if (set->len != len || set->store != store || atomic_load(&allocations) != takes || held_heap() != heap)
        fail("key_set_bytes changed its set or heap", bytes, len);
    return bytes;
}

/* The deliberate wrong variant counts the arena but freezes the item/index
 * grant at its initial minimum, omitting later storage growth. It runs the
 * same meter oracle and must fail at the ninth distinct insertion. */
static uint64_t key_set_bytes_omit_store_growth(const wf_key_set *set) {
    const key_store *s = set->store;
    if (s == NULL)
        return 0;
    return test_granted(store_bytes(KEY_SET_MIN_ROOM)) +
           (s->bytes == NULL ? 0 : test_granted((size_t)s->bytes_room));
}

/* Guards the complete current holding, unused capacity, metadata and arena
 * growth, duplicate insertion, and immediate source release. A release that
 * kept small grants as a spare still counted by the meter would report a
 * zero decrease for a nonempty set. */
static void key_set_retained_bytes(key_set_byte_reader read) {
    int64_t before = held_heap();
    wf_key_set set;
    wf__key_set_new(&set, 0);
    if (read_key_set_bytes(&set, read) != 0)
        fail("a storeless KeySet reported retained bytes", read(&set), 0);
    for (unsigned i = 0; i < 18; i++) {
        unsigned char key[2] = {'k', (unsigned char)i};
        wf__key_set_insert(&set, key, i == 0 ? 0 : sizeof key);
        uint64_t reported = read_key_set_bytes(&set, read);
        uint64_t actual = (uint64_t)(held_heap() - before);
        if (reported != actual)
            fail("key_set_bytes disagreed with the heap meter after insertion", reported, actual);
    }
    uint64_t bytes = read_key_set_bytes(&set, read);
    uint64_t takes = atomic_load(&allocations);
    wf__key_set_insert(&set, (const unsigned char *)"", 0);
    if (read_key_set_bytes(&set, read) != bytes || atomic_load(&allocations) != takes)
        fail("a duplicate insertion changed retained bytes", read(&set), bytes);
    int64_t occupied = held_heap();
    wf__key_set_free(set.store);
    if ((uint64_t)(occupied - held_heap()) != bytes || held_heap() != before)
        fail("a source KeySet release did not return key_set_bytes", (uint64_t)(occupied - held_heap()), bytes);

    /* Empty reserved storage still belongs to the set. */
    wf__key_set_new(&set, 64);
    bytes = read_key_set_bytes(&set, read);
    if (set.len != 0 || bytes == 0 || bytes != (uint64_t)(held_heap() - before))
        fail("key_set_bytes omitted unused reserved capacity", bytes, (uint64_t)(held_heap() - before));
    occupied = held_heap();
    wf__key_set_free(set.store);
    if ((uint64_t)(occupied - held_heap()) != bytes)
        fail("an empty reserved KeySet release did not return key_set_bytes", (uint64_t)(occupied - held_heap()), bytes);

    /* Cross arena grants independently of item/index growth. */
    static unsigned char long_key[70000];
    wf__key_set_new(&set, 1);
    for (unsigned i = 0; i < 2; i++) {
        memset(long_key, (int)i, sizeof long_key);
        wf__key_set_insert(&set, long_key, i == 0 ? 40000 : sizeof long_key);
        bytes = read_key_set_bytes(&set, read);
        if (bytes != (uint64_t)(held_heap() - before))
            fail("key_set_bytes omitted byte-arena growth", bytes, (uint64_t)(held_heap() - before));
    }
    occupied = held_heap();
    wf__key_set_free(set.store);
    if ((uint64_t)(occupied - held_heap()) != bytes || held_heap() != before)
        fail("a large KeySet release did not return key_set_bytes", (uint64_t)(occupied - held_heap()), bytes);
    wf__key_set_free(NULL);
}

/* A kept spare is released memory the meter does not count [PRE-2]: keeping
 * it lowers the meter by exactly key_set_bytes, as giving it back does; a
 * set that takes it raises the meter by the spare's granted bytes, which its
 * key_set_bytes then reports, even past a fresh store's; replacing, passing
 * over or dropping a spare leaves new+insert+release a zero net change. A
 * tree without a spare fails the reuse checks; a spare left in the meter
 * fails the release decrease; a take or a give of a spare not recorded
 * fails the meter after reuse, replacement or drop. */
static void key_set_spare_metering(void) {
    wf_cmap_key_set_drop_spare();
    const int64_t blocks = atomic_load(&blocks_out), before = held_heap();
    wf_key_set set;
    wf__key_set_new(&set, 2);
    wf__key_set_insert(&set, (const unsigned char *)"metered", 7);
    wf__key_set_insert(&set, (const unsigned char *)"spare", 5);
    const uint64_t small = wf__key_set_bytes(&set);
    void *small_store = set.store;
    if (small == 0 || (uint64_t)(held_heap() - before) != small)
        fail("a fresh set's bytes disagreed with the meter", small, (uint64_t)(held_heap() - before));
    int64_t occupied = held_heap();
    wf__key_set_free(set.store);
    if ((uint64_t)(occupied - held_heap()) != small || held_heap() != before)
        fail("keeping a spare did not lower the meter by key_set_bytes", (uint64_t)(occupied - held_heap()), small);
    if (wf_key_set_spare != small_store || atomic_load(&blocks_out) != blocks + 2)
        fail("a released small set was not kept as the spare (blocks)",
             (uint64_t)(atomic_load(&blocks_out) - blocks), 2);
    uint64_t takes = atomic_load(&allocations);
    wf__key_set_new(&set, 1);
    wf__key_set_insert(&set, (const unsigned char *)"k", 1);
    if (set.store != small_store || wf_key_set_spare != NULL || atomic_load(&allocations) != takes ||
        set.len != 1 || !key_is(&set, 0, "k", 1))
        fail("the next set did not reuse the spare whole (takes, len)", atomic_load(&allocations) - takes, set.len);
    if (wf__key_set_bytes(&set) != small || (uint64_t)(held_heap() - before) != small)
        fail("taking the spare was not recorded as its grant", (uint64_t)(held_heap() - before), small);
    wf__key_set_free(set.store);
    if (held_heap() != before)
        fail("new, insert and release of a reused spare changed the meter", (uint64_t)(held_heap() - before), 0);

    /* A larger set passes the small spare over, uncounted beside it, and
     * replaces it; the next small set then holds, and is charged, more than
     * a fresh store would be. */
    wf__key_set_new(&set, 100);
    for (unsigned i = 0; i < 100; i++) {
        unsigned char key[3] = {'m', (unsigned char)('0' + i / 10), (unsigned char)('0' + i % 10)};
        wf__key_set_insert(&set, key, 3);
    }
    const uint64_t large = wf__key_set_bytes(&set);
    void *large_store = set.store;
    if (large_store == small_store || large <= small || (uint64_t)(held_heap() - before) != large)
        fail("a set beside the spare disagreed with the meter", large, (uint64_t)(held_heap() - before));
    occupied = held_heap();
    wf__key_set_free(set.store);
    if ((uint64_t)(occupied - held_heap()) != large || held_heap() != before || wf_key_set_spare != large_store ||
        atomic_load(&blocks_out) != blocks + 2)
        fail("replacing the spare changed the meter by other than key_set_bytes",
             (uint64_t)(occupied - held_heap()), large);
    wf__key_set_new(&set, 1);
    if (set.store != large_store || wf__key_set_bytes(&set) != large || (uint64_t)(held_heap() - before) != large)
        fail("a larger reused spare was not charged its own bytes", wf__key_set_bytes(&set),
             (uint64_t)(held_heap() - before));
    wf__key_set_free(set.store);
    wf_cmap_key_set_drop_spare();
    if (held_heap() != before || atomic_load(&blocks_out) != blocks)
        fail("dropping the spare changed the meter or kept blocks", (uint64_t)(held_heap() - before),
             (uint64_t)(atomic_load(&blocks_out) - blocks));

    /* A spare holding more granted bytes is kept over a store with more
     * room, which is given back: either way release lowers the meter by
     * key_set_bytes. */
    static unsigned char long_key[60000];
    memset(long_key, 'l', sizeof long_key);
    wf__key_set_new(&set, 1);
    wf__key_set_insert(&set, long_key, sizeof long_key);
    void *arena_store = set.store;
    wf__key_set_free(set.store);
    wf__key_set_new(&set, 16);
    for (unsigned i = 0; i < 9; i++) {
        unsigned char key[2] = {'r', (unsigned char)i};
        wf__key_set_insert(&set, key, 2);
    }
    const uint64_t roomier = wf__key_set_bytes(&set);
    occupied = held_heap();
    wf__key_set_free(set.store);
    if (wf_key_set_spare != arena_store || (uint64_t)(occupied - held_heap()) != roomier || held_heap() != before)
        fail("a store passed over for the spare did not return key_set_bytes", (uint64_t)(occupied - held_heap()),
             roomier);
    wf_cmap_key_set_drop_spare();
    if (held_heap() != before || atomic_load(&blocks_out) != blocks)
        fail("dropping a large-arena spare changed the meter or kept blocks", (uint64_t)(held_heap() - before),
             (uint64_t)(atomic_load(&blocks_out) - blocks));
}

static void key_sets(void) {
    static const struct {
        const char *bytes;
        uint64_t length;
    } words[] = {{"b", 1}, {"ab", 2}, {"", 0}, {"abc", 3}, {"a", 1}, {"\xff", 1}, {"a\0", 2}, {"abd", 3}, {"B", 1}};
    enum { WORDS = sizeof words / sizeof words[0] };
    wf_cmap_key_set_drop_spare();
    int64_t before = atomic_load(&blocks_out);
    wf_key_set set;
    wf_cmap_key_set_new(&set, 0);
    if (set.len != 0 || set.store != NULL)
        fail("a set of no capacity took memory (len, store)", set.len, set.store != NULL);
    for (unsigned i = 0; i < WORDS; i++)
        if (wf_cmap_key_set_insert(&set, (const unsigned char *)words[i].bytes, words[i].length) != i)
            fail("a new key's index is not the set's length (word, index)", i, i);
    if (set.len != WORDS)
        fail("a set lost or repeated a key (len, words)", set.len, WORDS);
    for (unsigned i = 0; i < WORDS; i++)
        if (!key_is(&set, i, words[i].bytes, words[i].length))
            fail("a set's keys are not in insertion order (index, word)", i, i);
    /* "ab" was inserted second, "a" fifth; "zz" is new, once. */
    uint64_t ab = wf_cmap_key_set_insert(&set, (const unsigned char *)"ab", 2);
    uint64_t zz = wf_cmap_key_set_insert(&set, (const unsigned char *)"zz", 2);
    uint64_t zz_again = wf_cmap_key_set_insert(&set, (const unsigned char *)"zz", 2);
    uint64_t a = wf_cmap_key_set_insert(&set, (const unsigned char *)"a", 1);
    uint64_t prefix = wf_cmap_key_set_insert(&set, (const unsigned char *)"a\0", 2);
    if (set.len != WORDS + 1 || ab != 1 || zz != WORDS || zz_again != WORDS || a != 4 || prefix != 6 ||
        !key_is(&set, WORDS, "zz", 2) || !key_is(&set, 0, "b", 1))
        fail("a repeated key did not answer its first index (len, index of ab)", set.len, ab);
    void *released_store = set.store;
    wf_cmap_key_set_release(&set);
    /* A released set's store and arena stay as the thread's spare, two
     * blocks, which the next set reuses whole and a drop gives back. */
    int64_t kept = atomic_load(&blocks_out) - before;
    if (set.len != 0 || set.store != NULL || kept > 2)
        fail("a released set kept more than its spare (len, blocks)", set.len, (uint64_t)kept);
    uint64_t takes = atomic_load(&allocations);
    wf_cmap_key_set_new(&set, 4);
    wf_cmap_key_set_insert(&set, (const unsigned char *)"spare", 5);
    wf_cmap_key_set_insert(&set, (const unsigned char *)"kept", 4);
    if (set.store != released_store || atomic_load(&allocations) != takes)
        fail("a set built after a released one did not reuse its store (takes)",
             atomic_load(&allocations) - takes, set.store == released_store);
    if (atomic_load(&blocks_out) - before != kept || set.len != 2 || !key_is(&set, 0, "spare", 5) ||
        !key_is(&set, 1, "kept", 4) || wf_cmap_key_set_insert(&set, (const unsigned char *)"spare", 5) != 0)
        fail("a set built after a released one took memory or lost keys (blocks, len)",
             (uint64_t)(atomic_load(&blocks_out) - before), set.len);
    wf_cmap_key_set_release(&set);
    wf_cmap_key_set_drop_spare();
    if (atomic_load(&blocks_out) != before)
        fail("a dropped spare kept memory (blocks)", (uint64_t)(atomic_load(&blocks_out) - before), 0);
    /* A spare too small for a set is passed over, and the larger store that
     * set leaves replaces it, so the next set of that size takes nothing. */
    wf_cmap_key_set_new(&set, 1);
    wf_cmap_key_set_insert(&set, (const unsigned char *)"a", 1);
    wf_cmap_key_set_release(&set);
    wf_cmap_key_set_new(&set, 10);
    for (unsigned i = 0; i < 10; i++) {
        unsigned char key[2] = {'k', (unsigned char)('0' + i)};
        wf_cmap_key_set_insert(&set, key, 2);
    }
    wf_cmap_key_set_release(&set);
    int64_t larger = atomic_load(&blocks_out);
    wf_cmap_key_set_new(&set, 10);
    for (unsigned i = 0; i < 10; i++) {
        unsigned char key[2] = {'k', (unsigned char)('0' + i)};
        wf_cmap_key_set_insert(&set, key, 2);
    }
    if (atomic_load(&blocks_out) != larger || set.len != 10)
        fail("a set after a larger one was freed took memory (blocks, len)",
             (uint64_t)(atomic_load(&blocks_out) - larger), set.len);
    wf_cmap_key_set_release(&set);
    wf_cmap_key_set_drop_spare();
    /* A small set built in a large spare finds none of the spare's earlier
     * keys: their index slots were cleared, not left to answer old indices. */
    wf_cmap_key_set_new(&set, 100);
    for (unsigned i = 0; i < 100; i++) {
        unsigned char key[3] = {'s', (unsigned char)('0' + i / 10), (unsigned char)('0' + i % 10)};
        wf_cmap_key_set_insert(&set, key, 3);
    }
    wf_cmap_key_set_release(&set);
    wf_cmap_key_set_new(&set, 2);
    uint64_t reused_first = wf_cmap_key_set_insert(&set, (const unsigned char *)"s57", 3);
    uint64_t reused_second = wf_cmap_key_set_insert(&set, (const unsigned char *)"s05", 3);
    uint64_t reused_again = wf_cmap_key_set_insert(&set, (const unsigned char *)"s57", 3);
    if (reused_first != 0 || reused_second != 1 || reused_again != 0 || set.len != 2)
        fail("a set in a reused spare found an earlier set's key (first, second)", reused_first, reused_second);
    wf_cmap_key_set_release(&set);
    wf_cmap_key_set_drop_spare();
    /* A set whose bytes pass the spare's bound is given back whole. */
    static unsigned char long_key[40000];
    memset(long_key, 'x', sizeof long_key);
    wf_cmap_key_set_new(&set, 2);
    long_key[0] = 'a';
    wf_cmap_key_set_insert(&set, long_key, sizeof long_key);
    long_key[0] = 'b';
    wf_cmap_key_set_insert(&set, long_key, sizeof long_key);
    wf_cmap_key_set_release(&set);
    if (atomic_load(&blocks_out) != before)
        fail("a set past the spare's bytes was kept (blocks)", (uint64_t)(atomic_load(&blocks_out) - before), 0);
    /* Many keys of many lengths, inserted in no order, some of them again,
     * against the index each first got. */
    enum { MANY = 1000 };
    static uint64_t first_index[MANY];
    static unsigned char bytes[ENTRY_KEY_BYTES];
    for (unsigned k = 0; k < MANY; k++)
        first_index[k] = UINT64_MAX;
    wf_cmap_key_set_new(&set, 3);
    uint64_t state = 41, distinct = 0;
    for (unsigned i = 0; i < 2 * MANY; i++) {
        unsigned k = (unsigned)(next(&state) % MANY);
        uint64_t length = entry_key(k, bytes);
        uint64_t index = wf_cmap_key_set_insert(&set, bytes, length);
        if (first_index[k] == UINT64_MAX) {
            if (index != distinct)
                fail("a grown set gave a new key another index (index, distinct)", index, distinct);
            first_index[k] = index;
            distinct += 1;
        } else if (index != first_index[k]) {
            fail("a grown set moved a key (index, first)", index, first_index[k]);
        }
    }
    if (set.len != distinct)
        fail("a grown set lost or repeated keys (len, distinct)", set.len, distinct);
    for (unsigned k = 0; k < MANY; k++)
        if (first_index[k] != UINT64_MAX) {
            uint64_t length = entry_key(k, bytes);
            if (!key_is(&set, first_index[k], (const char *)bytes, length))
                fail("a grown set's key is not at its index (key, index)", k, first_index[k]);
        }
    /* Released through its memory alone, as compiled code does, with the
     * spare it may leave. */
    wf_cmap_key_set_free_store(set.store);
    wf_cmap_key_set_free_store(NULL);
    wf_cmap_key_set_drop_spare();
    if (atomic_load(&blocks_out) != before)
        fail("a set released through its memory kept some (blocks)", (uint64_t)(atomic_load(&blocks_out) - before), 0);
    wf_cmap_key_set_new(&set, 1ull << 60);
    if (((key_store *)set.store)->room != KEY_SET_FIRST_LIMIT)
        fail("a capacity past the limit sized another store (room, limit)", ((key_store *)set.store)->room,
             KEY_SET_FIRST_LIMIT);
    wf_cmap_key_set_insert(&set, (const unsigned char *)"k", 1);
    wf_cmap_key_set_release(&set);
    if (atomic_load(&blocks_out) != before)
        fail("a set sized at the limit kept memory (blocks)", (uint64_t)(atomic_load(&blocks_out) - before), 0);
}

/* Writes the width bytes of a tag at offset of a slot. */
static void put_tag(unsigned char *slot, uint64_t offset, uint32_t width, uint64_t tag) {
    uint8_t one = (uint8_t)tag;
    uint16_t two = (uint16_t)tag;
    uint32_t four = (uint32_t)tag;
    const void *bytes = width == 1 ? (const void *)&one : width == 2 ? (const void *)&two
                      : width == 4 ? (const void *)&four : (const void *)&tag;
    memcpy(slot + offset, bytes, width);
}

/* The entry of key in map read as a keyed statement that only reads does:
 * 1 and its slot's first byte when it is present, else 0. */
static int read_present(wf_cmap_user *user, const unsigned char *key, uint64_t length, unsigned char *first) {
    wf_cmap_entry entry;
    const unsigned char *slot = test_read_entry(user, key, length, &entry);
    int present = entry.cell != NULL;
    *first = slot[0];
    wf_cmap_unread_entry(user, &entry);
    return present;
}

/* A hold of one key set alone takes its entries in the hold's lock order,
 * not in the set's insertion order: eight keys inserted one way are ranked
 * by held_order, and each position still answers its own key's slot. */
static void holds_sort_a_set(void) {
    wf_cmap *map = wf_cmap_create_entries(16, 8, 0);
    wf_cmap_user *user = wf_cmap_user_at(map, 0);
    wf_key_set set;
    wf_cmap_key_set_new(&set, 8);
    unsigned char names[8][2];
    for (unsigned i = 0; i < 8; i++) {
        names[i][0] = 'q';
        names[i][1] = (unsigned char)('7' - i);
        wf_cmap_key_set_insert(&set, names[i], 2);
    }
    wf_cmap_holding hold;
    wf_cmap_hold_begin(&hold, map);
    wf_cmap_hold_keys(&hold, &set);
    test_hold_take(user, &hold);
    wf_cmap_held *keys = held_keys(&hold);
    for (uint64_t i = 1; i < hold.count; i++)
        if (held_order(ranked(keys, i - 1), ranked(keys, i)) >= 0)
            fail("a set's hold is not ranked in lock order (rank, count)", i, hold.count);
    for (uint64_t i = 0; i < hold.count; i++)
        if (keys[i].length != 2 || memcmp(keys[i].key, names[i], 2) != 0)
            fail("a set's hold moved a key from its position (position, count)", i, hold.count);
    test_hold_release(&hold, 0, 1, 0);
    wf_cmap_key_set_release(&set);
    wf_cmap_key_set_drop_spare();
    wf_cmap_destroy(map);
}

/* A hold's positions answer the slot of the key added at each, single keys
 * and a key set's keys alike, repeated keys sharing an entry, and the
 * release keeps exactly the entries whose tag, read at its width, differs
 * from the None tag, whatever the slot's other bytes hold. A hold of more
 * keys than its own room takes memory that its user keeps for the next. */
static void holds_positions(void) {
    for (uint32_t width = 1; width <= 8; width *= 2) {
        uint64_t offset = width == 1 ? 5 : width == 8 ? 8 : 4, none = 3;
        wf_cmap *map = wf_cmap_create_entries(16, 8, 0);
        wf_cmap_user *user = wf_cmap_user_at(map, 0);
        wf_key_set set;
        wf_cmap_key_set_new(&set, 4);
        wf_cmap_key_set_insert(&set, (const unsigned char *)"k6", 2);
        wf_cmap_key_set_insert(&set, (const unsigned char *)"k2", 2);
        wf_cmap_key_set_insert(&set, (const unsigned char *)"k4", 2);
        wf_cmap_holding hold;
        wf_cmap_hold_begin(&hold, map);
        uint64_t five = wf_cmap_hold_key(&hold, (const unsigned char *)"k5", 2);
        uint64_t keys = wf_cmap_hold_keys(&hold, &set);
        uint64_t two = wf_cmap_hold_key(&hold, (const unsigned char *)"k2", 2);
        uint64_t one = wf_cmap_hold_key(&hold, (const unsigned char *)"k1", 2);
        uint64_t again = wf_cmap_hold_key(&hold, (const unsigned char *)"k5", 2);
        if (five != 0 || keys != 1 || two != 4 || one != 5 || again != 6 || hold.count != 7)
            fail("positions are not the order the keys were added in (set, last)", keys, again);
        if (hold.keys == NULL)
            fail("seven keys stayed in a hold's own room (count, room)", hold.count, WF_CMAP_HOLD_INLINE);
        test_hold_take(user, &hold);
        /* The hold locks in its own order whatever order the set's keys
         * were inserted in: its ranks never decrease in held_order. */
        for (uint64_t i = 1; i < hold.count; i++)
            if (held_order(ranked(held_keys(&hold), i - 1), ranked(held_keys(&hold), i)) > 0)
                fail("a hold's ranks are not in its lock order (width, rank)", width, i);
        /* The set's keys keep its insertion order: k6, k2, k4. */
        unsigned char *k5 = wf_cmap_hold_slot(&hold, 0), *k6 = wf_cmap_hold_slot(&hold, 1);
        unsigned char *k2 = wf_cmap_hold_slot(&hold, 2), *k4 = wf_cmap_hold_slot(&hold, 3);
        unsigned char *k1 = wf_cmap_hold_slot(&hold, 5);
        if (wf_cmap_hold_slot(&hold, 4) != k2 || wf_cmap_hold_slot(&hold, 6) != k5)
            fail("a repeated key did not share its entry (width, position)", width, 4);
        unsigned char *distinct[] = {k1, k2, k4, k5, k6};
        for (unsigned i = 0; i < 5; i++)
            for (unsigned j = 0; j < i; j++)
                if (distinct[i] == distinct[j])
                    fail("two keys share a slot (width, key)", width, i);
        memset(k1, 0, 16);
        put_tag(k1, offset, width, none);
        memset(k4, 0xee, 16);
        put_tag(k4, offset, width, none);
        memset(k2, 0, 16);
        put_tag(k2, offset, width, none + 1);
        k2[0] = 22;
        memset(k5, 0, 16);
        put_tag(k5, offset, width, 0);
        k5[0] = 55;
        /* Equal to None in its low byte, and different at the width. */
        memset(k6, 0, 16);
        put_tag(k6, offset, width, width == 1 ? none + 2 : none | 1ull << (8 * width - 8));
        k6[0] = 66;
        test_hold_release(&hold, offset, width, none);
        static const char *const names[] = {"k1", "k2", "k4", "k5", "k6"};
        static const unsigned char kept[] = {0, 22, 0, 55, 66};
        for (unsigned i = 0; i < 5; i++) {
            unsigned char first;
            if (read_present(user, (const unsigned char *)names[i], 2, &first) != (kept[i] != 0) ||
                (kept[i] != 0 && first != kept[i]))
                fail("a release kept or removed an entry against its tag (width, key)", width, i);
        }
        if (wf_cmap_count(map) != 3)
            fail("a release counted its entries wrong (width, count)", width, wf_cmap_count(map));
        if (user->spare_keys == NULL)
            fail("a released hold's memory was not kept for the next (width, room)", width, user->spare_room);
        wf_cmap_hold_begin(&hold, map);
        for (unsigned i = 0; i < 5; i++)
            wf_cmap_hold_key(&hold, (const unsigned char *)"k1", 2);
        if (user->spare_keys != NULL || hold.keys == NULL)
            fail("a hold past its own room did not take its user's spare memory (width, count)", width, hold.count);
        test_hold_take(user, &hold);
        put_tag(wf_cmap_hold_slot(&hold, 3), offset, width, none);
        test_hold_release(&hold, offset, width, none);
        unsigned char first;
        if (read_present(user, (const unsigned char *)"k1", 2, &first))
            fail("a hold of one key added five times kept it against its tag (width)", width, 0);
        wf_cmap_key_set_release(&set);
        wf_cmap_destroy(map);
    }
}

/* Statements holding entries of two maps at once, the first map's before
 * the second's: movers move amounts between accounts of the two, keyed
 * statements count on either, and an audit holds every account of both, by
 * keys or each map whole. The sum over both maps equals the count of keyed
 * statements in every audit and at the end. Patience never runs out where
 * hashes are whole, so holds taken out of order would wait for each other
 * until the alarm. Movers and counters run their counts and then on until
 * the audit has held both maps both ways, by keys and whole, so every
 * observation the audit owes is made while statements still run, whatever
 * the scheduler gives the audit's thread. */
enum { PAIR_ACCOUNTS = 16, PAIR_MOVES = 3000, PAIR_COUNTS = 6000, PAIR_AUDITS = 2 };

typedef struct {
    wf_cmap *maps[2];
    unsigned index;
    _Atomic uint64_t *total;
    _Atomic int *stop;
    _Atomic uint64_t *audits;
    uint64_t checks;
} across_t;

static void *move_across(void *arg) {
    across_t *p = arg;
    test_driver = p->index;
    wf_cmap_user *users[2] = {wf_cmap_user_at(p->maps[0], p->index), wf_cmap_user_at(p->maps[1], p->index)};
    unsigned char bytes[2][3][16];
    wf_cmap_holding holds[2];
    uint64_t state = mix64(p->index + 77);
    for (uint64_t i = 0; i < PAIR_MOVES || atomic_load(p->audits) < PAIR_AUDITS; i++) {
        unsigned counts[2] = {1 + (unsigned)(next(&state) % 3), 1 + (unsigned)(next(&state) % 3)};
        int forward = (int)(next(&state) & 1);
        for (unsigned t = 0; t < 2; t++) {
            wf_cmap_hold_begin(&holds[t], p->maps[t]);
            for (unsigned j = 0; j < counts[t]; j++)
                wf_cmap_hold_key(&holds[t], bytes[t][j], counted_key(next(&state) % PAIR_ACCOUNTS, bytes[t][j]));
        }
        test_hold_take(users[0], &holds[0]);
        test_hold_take(users[1], &holds[1]);
        /* Each of the giving map's keys gives one unit per key of the
         * other, which takes one per key of the giver. */
        for (unsigned t = 0; t < 2; t++)
            for (unsigned j = 0; j < counts[t]; j++) {
                uint64_t *slot = wf_cmap_hold_slot(&holds[t], j);
                uint64_t units = counts[1 - t];
                *slot += (t == 0) == forward ? (uint64_t)0 - units : units;
            }
        test_hold_release(&holds[1], VALUE_TAG);
        test_hold_release(&holds[0], VALUE_TAG);
    }
    return NULL;
}

static void *count_across(void *arg) {
    across_t *p = arg;
    test_driver = p->index;
    unsigned char bytes[16];
    uint64_t state = mix64(p->index + 13);
    for (uint64_t i = 0; i < PAIR_COUNTS || atomic_load(p->audits) < PAIR_AUDITS; i++) {
        wf_cmap *map = p->maps[next(&state) & 1];
        wf_cmap_user *user = wf_cmap_user_at(map, p->index);
        wf_cmap_entry entry;
        uint64_t *slot = test_lock_entry(user, bytes, counted_key(next(&state) % PAIR_ACCOUNTS, bytes), 0, &entry);
        atomic_fetch_add(p->total, 1);
        slot[0] += 1;
        wf_cmap_unlock_entry(user, &entry, slot[0] != 0);
    }
    return NULL;
}

static void *audit_across(void *arg) {
    across_t *p = arg;
    test_driver = p->index;
    static unsigned char bytes[PAIR_ACCOUNTS][16];
    wf_cmap_holding holds[2];
    while (!atomic_load(p->stop)) {
        uint64_t sum = 0;
        for (unsigned t = 0; t < 2; t++) {
            wf_cmap_hold_begin(&holds[t], p->maps[t]);
            if (p->checks % 2 == 1)
                wf_cmap_hold_whole(&holds[t]);
            for (unsigned k = 0; k < PAIR_ACCOUNTS; k++)
                wf_cmap_hold_key(&holds[t], bytes[k], counted_key(k, bytes[k]));
        }
        test_hold_take(wf_cmap_user_at(p->maps[0], p->index), &holds[0]);
        test_hold_take(wf_cmap_user_at(p->maps[1], p->index), &holds[1]);
        uint64_t total = atomic_load(p->total);
        for (unsigned t = 0; t < 2; t++)
            for (unsigned k = 0; k < PAIR_ACCOUNTS; k++)
                sum += *(uint64_t *)wf_cmap_hold_slot(&holds[t], k);
        test_hold_release(&holds[1], VALUE_TAG);
        test_hold_release(&holds[0], VALUE_TAG);
        if (sum != total)
            fail("an audit of two maps saw a statement half done (sum, total)", sum, total);
        p->checks++;
        atomic_store(p->audits, p->checks);
    }
    return NULL;
}

static void holds_across_maps(void) {
    enum { MOVERS = 2, COUNTERS = 2 };
    wf_cmap *maps[2] = {wf_cmap_create_entries(8, 8, 0), wf_cmap_create_entries(8, 8, 0)};
    set_patience(SHARED_HASHES ? PATIENCE : UINT64_MAX, SHARED_HASHES ? PATIENCE : UINT64_MAX);
    _Atomic uint64_t total = 0;
    _Atomic int stop = 0;
    _Atomic uint64_t audits = 0;
    pthread_t t[MOVERS + COUNTERS + 1];
    across_t p[MOVERS + COUNTERS + 1];
    for (unsigned i = 0; i <= MOVERS + COUNTERS; i++) {
        p[i] = (across_t){{maps[0], maps[1]}, i, &total, &stop, &audits, 0};
        pthread_create(&t[i], NULL, i < MOVERS ? move_across : i < MOVERS + COUNTERS ? count_across : audit_across, &p[i]);
    }
    for (unsigned i = 0; i < MOVERS + COUNTERS; i++)
        pthread_join(t[i], NULL);
    atomic_store(&stop, 1);
    pthread_join(t[MOVERS + COUNTERS], NULL);
    if (p[MOVERS + COUNTERS].checks < PAIR_AUDITS)
        fail("the audit never held both maps both ways", p[MOVERS + COUNTERS].checks, PAIR_AUDITS);
    uint64_t sum = 0;
    for (unsigned m = 0; m < 2; m++) {
        for (uint64_t *slot; (slot = wf_cmap_drain(maps[m])) != NULL;)
            sum += slot[0];
        wf_cmap_destroy(maps[m]);
    }
    if (atomic_load(&total) < COUNTERS * PAIR_COUNTS)
        fail("the counters ran fewer statements than their counts (counted, expected)", atomic_load(&total),
             COUNTERS * PAIR_COUNTS);
    if (sum != atomic_load(&total))
        fail("a change was lost across two maps (sum, counted)", sum, atomic_load(&total));
    set_patience(PATIENCE, PATIENCE);
}

/* A hold of the whole map waits out a statement holding an entry, keeps new
 * ones out until its release, and still reaches its added keys' slots,
 * creating the absent ones; the map held whole counts its entries exactly,
 * and the release keeps and removes the hold's entries by their tags. With
 * no key added it only holds the map, as a statement that counts does. */
static wf_cmap *whole_map;
static unsigned char whole_keys[12][16];
static _Atomic int entry_holding, entry_release, whole_taken, beside_started, beside_done;

static void *hold_one_entry(void *arg) {
    (void)arg;
    test_driver = 1;
    wf_cmap_user *user = wf_cmap_user_at(whole_map, 1);
    wf_cmap_entry entry;
    test_lock_entry(user, whole_keys[1], 12, 0, &entry);
    atomic_store(&entry_holding, 1);
    while (!atomic_load(&entry_release))
        sched_yield();
    wf_cmap_unlock_entry(user, &entry, 1);
    return NULL;
}

static void *take_whole(void *arg) {
    test_driver = 2;
    test_hold_take(wf_cmap_user_at(whole_map, 2), arg);
    atomic_store(&whole_taken, 1);
    return NULL;
}

static void *lock_beside(void *arg) {
    (void)arg;
    test_driver = 3;
    wf_cmap_user *user = wf_cmap_user_at(whole_map, 3);
    wf_cmap_entry entry;
    atomic_store(&beside_started, 1);
    uint64_t *slot = test_lock_entry(user, whole_keys[5], 12, 0, &entry);
    slot[0] += 1;
    wf_cmap_unlock_entry(user, &entry, 1);
    atomic_store(&beside_done, 1);
    return NULL;
}

static void holds_whole(void) {
    struct timespec settle = {0, 2000000};
    whole_map = wf_cmap_create_entries(8, 8, 0);
    wf_cmap_user *user = wf_cmap_user_at(whole_map, 0);
    for (unsigned k = 0; k < 12; k++)
        counted_key(k, whole_keys[k]);
    for (unsigned k = 0; k < 10; k++) {
        wf_cmap_entry entry;
        uint64_t *slot = test_lock_entry(user, whole_keys[k], 12, 0, &entry);
        slot[0] = k + 1;
        wf_cmap_unlock_entry(user, &entry, 1);
    }
    atomic_store(&entry_holding, 0);
    atomic_store(&entry_release, 0);
    atomic_store(&whole_taken, 0);
    atomic_store(&beside_started, 0);
    atomic_store(&beside_done, 0);
    atomic_store(&closed_seen[2], 0);
    pthread_t holder, taker, beside;
    pthread_create(&holder, NULL, hold_one_entry, NULL);
    wait_for(&entry_holding, "the statement on an entry never locked it");
    wf_cmap_holding hold;
    wf_cmap_hold_begin(&hold, whole_map);
    wf_cmap_hold_whole(&hold);
    wf_cmap_hold_key(&hold, whole_keys[1], 12);
    wf_cmap_hold_key(&hold, whole_keys[11], 12);
    pthread_create(&taker, NULL, take_whole, &hold);
    wait_for(&closed_seen[2], "a hold of the whole map never closed the gate");
    nanosleep(&settle, NULL);
    if (atomic_load(&whole_taken))
        fail("a hold of the whole map ran beside a statement holding an entry", 0, 0);
    atomic_store(&entry_release, 1);
    pthread_join(holder, NULL);
    pthread_join(taker, NULL);
    if (!hold.whole || hold.held)
        fail("a hold asked for the whole map did not take it itself (whole, held)", hold.whole, hold.held);
    pthread_create(&beside, NULL, lock_beside, NULL);
    wait_for(&beside_started, "the statement beside the hold never began");
    nanosleep(&settle, NULL);
    if (atomic_load(&beside_done))
        fail("a statement on an entry ran while the map was held whole", 0, 0);
    uint64_t *one = wf_cmap_hold_slot(&hold, 0), *eleven = wf_cmap_hold_slot(&hold, 1);
    if (one[0] != 2 || eleven[0] != 0 || !held_keys(&hold)[1].fresh)
        fail("a hold of the whole map did not reach its keys' entries (present, absent)", one[0], eleven[0]);
    if (wf_cmap_count(whole_map) != 10)
        fail("a map held whole miscounted its entries (count, entries)", wf_cmap_count(whole_map), 10);
    one[0] = 0;
    eleven[0] = 42;
    test_hold_release(&hold, VALUE_TAG);
    pthread_join(beside, NULL);
    unsigned char first;
    if (read_present(user, whole_keys[1], 12, &first) || !read_present(user, whole_keys[11], 12, &first) ||
        first != 42)
        fail("a release under the whole map kept or removed an entry against its tag", first, 0);
    if (wf_cmap_count(whole_map) != 10)
        fail("a whole hold's release counted its entries wrong (count, entries)", wf_cmap_count(whole_map), 10);
    wf_cmap_hold_begin(&hold, whole_map);
    wf_cmap_hold_whole(&hold);
    test_hold_take(user, &hold);
    if (!hold.whole || wf_cmap_count(whole_map) != 10)
        fail("a hold of the whole map with no key miscounted (whole, count)", hold.whole, wf_cmap_count(whole_map));
    test_hold_release(&hold, VALUE_TAG);
    wf_cmap_destroy(whole_map);
}

/* A statement whose release starts a move stays inside the map until the
 * move has ended, so a hold of the whole map, which may then swap the map's
 * entries, waits for it rather than closing while the move is under way. */
static _Atomic int moved_hold_done;

static void *insert_until_move(void *arg) {
    wf_cmap *map = arg;
    test_driver = 1;
    wf_cmap_user *user = wf_cmap_user_at(map, 1);
    unsigned char bytes[16];
    table *first = atomic_load(&map->current);
    for (uint64_t k = 0; atomic_load(&map->current) == first; k++) {
        wf_cmap_entry entry;
        uint64_t *slot = test_lock_entry(user, bytes, counted_key(k, bytes), 0, &entry);
        slot[0] = 1;
        wf_cmap_unlock_entry(user, &entry, 1);
    }
    return NULL;
}

static void *hold_after_move(void *arg) {
    wf_cmap *map = arg;
    test_driver = 2;
    wf_cmap_user *user = wf_cmap_user_at(map, 2);
    test_hold(user);
    atomic_store(&moved_hold_done, 1);
    wf_cmap_unhold(user);
    return NULL;
}

static void holds_wait_out_moves(void) {
    struct timespec settle = {0, 2000000};
    wf_cmap *map = wf_cmap_create_entries(8, 8, 1);
    pause_map = map;
    atomic_store(&pause_reached, 0);
    atomic_store(&pause_released, 0);
    atomic_store(&moved_hold_done, 0);
    atomic_store(&closed_seen[2], 0);
    atomic_store(&pause_armed, 1);
    pthread_t mover, holder;
    pthread_create(&mover, NULL, insert_until_move, map);
    wait_for(&pause_reached, "no release started a move");
    pthread_create(&holder, NULL, hold_after_move, map);
    wait_for(&closed_seen[2], "a hold of the whole map never closed the gate");
    nanosleep(&settle, NULL);
    if (atomic_load(&moved_hold_done))
        fail("a hold of the whole map closed while a statement's move was under way", 0, 0);
    atomic_store(&pause_released, 1);
    pthread_join(mover, NULL);
    pthread_join(holder, NULL);
    pause_map = NULL;
    wf_cmap_destroy(map);
}

/* Swapping a held map's entries with another map's: each map then has the
 * other's entries, count and memory, which drain and free as any map's; a
 * statement waiting at the held map's gate during the swap reaches the
 * entries the map has after it; a hold of the held map's entries taken
 * before a swap leaves them to the other map; and the guards' watches stay
 * with each map. */
static wf_cmap *swap_map;
static _Atomic int swap_waited;

static void *lock_after_swap(void *arg) {
    (void)arg;
    test_driver = 1;
    wf_cmap_user *user = wf_cmap_user_at(swap_map, 1);
    unsigned char bytes[16];
    wf_cmap_entry entry;
    uint64_t *slot = test_lock_entry(user, bytes, counted_key(0, bytes), 0, &entry);
    atomic_store(&swap_waited, (int)entry.fresh + 1);
    slot[0] = 77;
    wf_cmap_unlock_entry(user, &entry, 1);
    return NULL;
}

static void put_counted(wf_cmap *map, unsigned user_index, uint64_t k, uint64_t value) {
    unsigned char bytes[16];
    wf_cmap_entry entry;
    wf_cmap_user *user = wf_cmap_user_at(map, user_index);
    uint64_t *slot = test_lock_entry(user, bytes, counted_key(k, bytes), 0, &entry);
    slot[0] = value;
    wf_cmap_unlock_entry(user, &entry, value != 0);
}

static uint64_t counted_value(wf_cmap *map, uint64_t k) {
    unsigned char bytes[16];
    wf_cmap_entry entry;
    wf_cmap_user *user = wf_cmap_user_at(map, 0);
    const uint64_t *slot = test_read_entry(user, bytes, counted_key(k, bytes), &entry);
    uint64_t value = entry.cell != NULL ? slot[0] : 0;
    wf_cmap_unread_entry(user, &entry);
    return value;
}

static uint64_t drain_sum(wf_cmap *map, uint64_t *count) {
    uint64_t sum = 0;
    *count = 0;
    for (uint64_t *slot; (slot = wf_cmap_drain(map)) != NULL; ++*count)
        sum += slot[0];
    return sum;
}

static void maps_swap(void) {
    swap_map = wf_cmap_create_entries(8, 8, 0);
    wf_cmap *other = wf_cmap_create_entries(8, 8, 0);
    for (uint64_t k = 0; k < 5; k++)
        put_counted(swap_map, 0, k, 10 + k);
    put_counted(other, 0, 100, 200);
    put_counted(other, 0, 101, 201);
    wf_cmap_holding hold;
    wf_cmap_hold_begin(&hold, swap_map);
    wf_cmap_hold_whole(&hold);
    test_hold_take(wf_cmap_user_at(swap_map, 0), &hold);
    atomic_store(&swap_waited, 0);
    pthread_t waiter;
    pthread_create(&waiter, NULL, lock_after_swap, NULL);
    wait_for_queue(swap_map, 2, "a statement never waited at a held map's lock");
    wf_cmap_swap(swap_map, other, VALUE_TAG);
    test_hold_release(&hold, VALUE_TAG);
    pthread_join(waiter, NULL);
    if (atomic_load(&swap_waited) != 2 || counted_value(swap_map, 0) != 77)
        fail("a statement that waited out a swap missed the map's new entries (fresh, value)",
             (uint64_t)atomic_load(&swap_waited) - 1, counted_value(swap_map, 0));
    if (wf_cmap_count(swap_map) != 3 || counted_value(swap_map, 100) != 200 || counted_value(swap_map, 101) != 201)
        fail("a swap did not give the map the other's entries (count, value)", wf_cmap_count(swap_map),
             counted_value(swap_map, 100));
    if (wf_cmap_count(other) != 5)
        fail("a swap did not give the other map the held one's entries (count)", wf_cmap_count(other), 5);
    uint64_t drained, sum = drain_sum(other, &drained);
    if (drained != 5 || sum != 10 + 11 + 12 + 13 + 14)
        fail("a swapped-out map did not drain its entries (drained, sum)", drained, sum);
    wf_cmap_destroy(other);
    /* A hold taken before a swap */
    other = wf_cmap_create_entries(8, 8, 0);
    wf_cmap_hold_begin(&hold, swap_map);
    wf_cmap_hold_whole(&hold);
    unsigned char bytes[2][16];
    wf_cmap_hold_key(&hold, bytes[0], counted_key(100, bytes[0]));
    wf_cmap_hold_key(&hold, bytes[1], counted_key(102, bytes[1]));
    test_hold_take(wf_cmap_user_at(swap_map, 0), &hold);
    *(uint64_t *)wf_cmap_hold_slot(&hold, 0) = 0;
    *(uint64_t *)wf_cmap_hold_slot(&hold, 1) = 9;
    wf_cmap_swap(swap_map, other, VALUE_TAG);
    /* The swap settled the hold's entries: none of the other map's cells is
     * left locked, which a later hold of the same keys would wait on for
     * ever once the entries come back. */
    {
        table *moved = atomic_load(&other->current);
        for (uint64_t i = 0; i < moved->capacity; i++)
            if (atomic_load(&moved->cells[i].key) & LOCKED)
                fail("a swap left a hold's cell locked in the other map (cell)", i, 0);
    }
    test_hold_release(&hold, VALUE_TAG);
    if (wf_cmap_count(swap_map) != 0 || counted_value(swap_map, 100) != 0)
        fail("a hold taken before a swap left entries in the map (count)", wf_cmap_count(swap_map), 0);
    /* Swapped back, the entries the hold settled are lockable again. */
    wf_cmap_swap(swap_map, other, VALUE_TAG);
    if (counted_value(swap_map, 102) != 9 || counted_value(swap_map, 100) != 0)
        fail("entries a swap settled are not as the hold left them (kept, removed)", counted_value(swap_map, 102),
             counted_value(swap_map, 100));
    wf_cmap_swap(swap_map, other, VALUE_TAG);
    sum = drain_sum(other, &drained);
    if (drained != 3 || sum != 9 + 201 + 77)
        fail("a hold taken before a swap did not leave its entries to the other map (drained, sum)", drained, sum);
    wf_cmap_destroy(other);
    /* The watches stay with the map */
    other = wf_cmap_create_entries(8, 8, 0);
    swap_map->watch.count = 1;
    wf_cmap_swap(swap_map, other, VALUE_TAG);
    if (swap_map->watch.count != 1 || other->watch.count != 0)
        fail("a swap moved a map's watches (kept, moved)", swap_map->watch.count, other->watch.count);
    swap_map->watch.count = 0;
    wf_cmap_destroy(other);
    /* A map swapped with itself keeps its entries */
    put_counted(swap_map, 0, 7, 70);
    wf_cmap_swap(swap_map, swap_map, VALUE_TAG);
    if (wf_cmap_count(swap_map) != 1 || counted_value(swap_map, 7) != 70)
        fail("a map swapped with itself lost its entries (count, value)", wf_cmap_count(swap_map),
             counted_value(swap_map, 7));
    wf_cmap_destroy(swap_map);
}

/* The keyed tables' functions (keyed_table.c): a table no guard watches
 * never enters a write's slow path; with a watch registered, a statement
 * that may have written enters it as it ends, and one that only read, or
 * held the table whole and only counted, does not, whatever keys its hold
 * has; a whole hold that swapped, or wrote below an entry it looked up,
 * does. Each also does what the map's own function does. */
static void tables_wake_writers(void) {
    test_driver = 0;
    void *table = wf_cmap_create_entries(16, 8, 0);
    wf_table_entry entry;
    wf_cmap_holding hold;
    wf_key_set set;
    unsigned char watch[WF_WATCH_SIZE];
    atomic_store(&written_calls, 0);
    for (int watched = 0; watched < 2; watched++) {
        uint64_t before = atomic_load(&written_calls);
        uint64_t *slot = test_table_entry(table, (const unsigned char *)"key", 3, 0, &entry);
        slot[0] = 5;
        wf__table_unlock_entry(&entry, 1);
        if (atomic_load(&written_calls) != before + (uint64_t)watched)
            fail("a write's end disagrees with the table's watches (watched, wakes)", (uint64_t)watched,
                 atomic_load(&written_calls) - before);
        const uint64_t *read = test_table_entry(table, (const unsigned char *)"key", 3, 1, &entry);
        if (read[0] != 5)
            fail("a read of an entry missed its value", read[0], 5);
        wf__table_unlock_entry(&entry, 0);
        if (atomic_load(&written_calls) != before + (uint64_t)watched)
            fail("a read's end woke a table's watches (watched)", (uint64_t)watched, 0);
        wf__key_set_new(&set, 2);
        wf__key_set_insert(&set, (const unsigned char *)"two", 3);
        wf__key_set_insert(&set, (const unsigned char *)"one", 3);
        wf__table_hold_begin(&hold, table);
        if (wf__table_hold_keys(&hold, &set) != 0 || wf__table_hold_key(&hold, (const unsigned char *)"key", 3) != 2)
            fail("a hold's positions disagree with its keys", 0, 0);
        test_table_hold_take(&hold);
        for (uint64_t i = 0; i < 2; i++)
            *(uint64_t *)wf__table_hold_slot(&hold, i) = (i == 0 ? 2u : 1u) + 10 * (uint64_t)watched;
        wf__table_hold_release_written(&hold, VALUE_TAG);
        wf__key_set_free(set.store);
        if (atomic_load(&written_calls) != before + 2 * (uint64_t)watched)
            fail("a hold's release disagrees with the table's watches (watched)", (uint64_t)watched, 0);
        wf__table_hold_begin(&hold, table);
        wf__table_hold_whole(&hold);
        test_table_hold_take(&hold);
        if (wf__keyed_table_count(table, VALUE_TAG) != 3)
            fail("a table held whole miscounted (count, entries)", wf__keyed_table_count(table, VALUE_TAG), 3);
        wf__table_hold_release(&hold, VALUE_TAG);

        if (atomic_load(&written_calls) != before + 2 * (uint64_t)watched)
            fail("a whole hold that only counted woke a table's watches (watched)", (uint64_t)watched, 0);
        /* A guarded read locks its entry, or holds it through a hold, as a
         * write does, and wakes nothing when released as unwritten. */
        test_table_entry(table, (const unsigned char *)"key", 3, 0, &entry);
        wf__table_unlock_entry_unwritten(&entry, 1);
        wf__table_hold_begin(&hold, table);
        wf__table_hold_key(&hold, (const unsigned char *)"key", 3);
        test_table_hold_take(&hold);
        wf__table_hold_release(&hold, VALUE_TAG);
        if (atomic_load(&written_calls) != before + 2 * (uint64_t)watched)
            fail("an unwritten release of a held entry woke a table's watches (watched)", (uint64_t)watched, 0);
        /* A write below an entry only looked up leaves the hold without a
         * key, so only the release's own word wakes the watches. */
        wf__table_hold_begin(&hold, table);
        wf__table_hold_whole(&hold);
        test_table_hold_take(&hold);
        slot = wf__table_held_entry(table, (const unsigned char *)"key", 3, 0);
        slot[1] = 6;
        if (hold.count != 0)
            fail("a lookup added a key to its hold (keys)", hold.count, 0);
        wf__table_hold_release_written(&hold, VALUE_TAG);
        if (atomic_load(&written_calls) != before + 3 * (uint64_t)watched)
            fail("a written release disagrees with the table's watches (watched, wakes)", (uint64_t)watched,
                 atomic_load(&written_calls) - before);
        if (!watched)
            wf__watch_table(watch, table);
    }
    /* Held whole with keys, a count sees the statement's own writes: a
     * fresh key given a value counts, and a present key emptied does
     * not. */
    wf__table_hold_begin(&hold, table);
    if (wf__table_hold_key(&hold, (const unsigned char *)"new", 3) != 0 ||
        wf__table_hold_key(&hold, (const unsigned char *)"key", 3) != 1)
        fail("a whole hold's positions disagree with its keys", 0, 0);
    wf__table_hold_whole(&hold);
    test_table_hold_take(&hold);
    *(uint64_t *)wf__table_hold_slot(&hold, 0) = 4;
    if (wf__keyed_table_count(table, VALUE_TAG) != 4)
        fail("a count under a whole hold missed the hold's new entry (count)", wf__keyed_table_count(table, VALUE_TAG), 4);
    *(uint64_t *)wf__table_hold_slot(&hold, 1) = 0;
    if (wf__keyed_table_count(table, VALUE_TAG) != 3)
        fail("a count under a whole hold kept the hold's emptied entry (count)", wf__keyed_table_count(table, VALUE_TAG), 3);
    *(uint64_t *)wf__table_hold_slot(&hold, 0) = 0;
    *(uint64_t *)wf__table_hold_slot(&hold, 1) = 5;
    wf__table_hold_release(&hold, VALUE_TAG);
    void *fresh = wf_cmap_create_entries(16, 8, 0);
    uint64_t before = atomic_load(&written_calls);
    wf__table_hold_begin(&hold, table);
    wf__table_hold_whole(&hold);
    test_table_hold_take(&hold);
    wf__keyed_table_swap(table, fresh, VALUE_TAG);
    wf__table_hold_release_written(&hold, VALUE_TAG);
    if (atomic_load(&written_calls) != before + 1 || wf__keyed_table_count(table, VALUE_TAG) != 0 || wf__keyed_table_count(fresh, VALUE_TAG) != 3)
        fail("a whole hold that swapped did not wake the watches, or the swap moved no entries (wakes, count)",
             atomic_load(&written_calls) - before, wf__keyed_table_count(fresh, VALUE_TAG));
    /* A group's release wakes a map once when any of the targets that name
     * it may have written it, and never a map none may have written. Three
     * targets name two maps, `table` first or `beside` last twice; the last
     * target of the pair is the written one. */
    wf_cmap *beside = wf_cmap_create_entries(16, 8, 0);
    for (int pair = 0; pair < 2; pair++) {
        void *maps[3] = {table, pair == 0 ? table : (void *)beside, beside};
        void *written = maps[pair + 1];
        for (int watched = 0; watched < 2; watched++) {
            ((wf_cmap *)table)->watch.count = (written == table) == (watched != 0);
            beside->watch.count = (written == (void *)beside) == (watched != 0);
            wf_cmap_holding holds[3];
            wf_atomic_target targets[3];
            for (int i = 0; i < 3; i++) {
                wf__table_hold_begin(&holds[i], maps[i]);
                wf__table_hold_whole(&holds[i]);
                targets[i] = (wf_atomic_target){.object = maps[i], .hold = &holds[i], .wrote = i == pair + 1};
            }
            uint64_t calls = atomic_load(&written_calls);
            test_group_take(targets, 3);
            wf__atomic_group_release(targets, 3, VALUE_TAG);
            if (atomic_load(&written_calls) != calls + (uint64_t)watched)
                fail("a group's release disagrees with its targets' writes (written map watched, wakes)",
                     (uint64_t)watched, atomic_load(&written_calls) - calls);
        }
    }
    beside->watch.count = 0;
    wf__keyed_table_free(beside);
    uint64_t drained = 0;
    while (wf__keyed_table_drain(fresh) != NULL)
        drained++;
    if (drained != 3)
        fail("a swapped table did not drain its entries (drained)", drained, 3);
    wf__keyed_table_free(fresh);
    ((wf_cmap *)table)->watch.count = 0;
    wf__keyed_table_free(table);
}

/* A capacity past what any table can hold sizes the first table at the
 * limit, and the map works. */
static void entries_huge_capacity(void) {
    wf_cmap *map = wf_cmap_create_entries(8, 8, 1ull << 61);
    wf_cmap_user *user = wf_cmap_user_at(map, 0);
    unsigned char bytes[16];
    uint64_t length = counted_key(1, bytes);
    wf_cmap_entry entry;
    uint64_t *slot = test_lock_entry(user, bytes, length, 0, &entry);
    slot[0] = 5;
    wf_cmap_unlock_entry(user, &entry, 1);
    slot = test_lock_entry(user, bytes, length, 0, &entry);
    if (entry.fresh || slot[0] != 5)
        fail("a map sized past the limit lost its key", entry.fresh, slot[0]);
    wf_cmap_unlock_entry(user, &entry, 1);
    if (atomic_load(&map->current)->capacity > 2 * CAPACITY_LIMIT)
        fail("a capacity past the limit sized a larger table", atomic_load(&map->current)->capacity, 0);
    wf_cmap_destroy(map);
}

/* Whole holds accept block-computed keys. Absent reads allocate nothing;
 * writes survive index growth and are counted before and after release. */
static void tables_held_selection(void) {
    wf_cmap_key_set_drop_spare();
    int64_t before = atomic_load(&blocks_out);
    wf_cmap *map = wf_cmap_create_entries(16, 8, 1);
    const unsigned char absent[] = "absent";
    wf_cmap_holding hold;
    wf__table_hold_begin(&hold, map);
    wf__table_hold_whole(&hold);
    test_table_hold_take(&hold);
    uint64_t *none;
    uint64_t takes;
    takes = atomic_load(&allocations);
    for (unsigned i = 0; i < 1000; i++) {
        none = wf__table_held_entry(map, absent, 6, 0);
        if (none != NULL) fail("an absent whole-held read was not None", 1, i);
    }
    if (atomic_load(&allocations) != takes || hold.count != 0)
        fail("absent whole-held reads materialized cells", atomic_load(&allocations) - takes, hold.count);
    unsigned char key[12];
    for (unsigned i = 0; i < 256; i++) {
        uint64_t *slot = wf__table_held_entry(map, key, counted_key(i, key), 1);
        slot[0] = 1;
        slot[1] = i + 10;
    }
    if (wf__keyed_table_count(map, 0, 4, 0) != 256)
        fail("whole-held writes did not count through growth", wf__keyed_table_count(map, 0, 4, 0), 256);
    for (unsigned i = 0; i < 256; i++) {
        uint64_t *slot = wf__table_held_entry(map, key, counted_key(i, key), 0);
        if (slot[0] != 1 || slot[1] != i + 10)
            fail("whole-held growth lost a value", slot[1], i + 10);
    }
    wf_key_set set;
    wf__key_set_new(&set, 2);
    wf__key_set_insert(&set, key, counted_key(300, key));
    wf__key_set_insert(&set, key, counted_key(301, key));
    struct wf_table_selection entries;
    wf__table_held_entries(map, &set, &entries);
    uint64_t *first = wf_cmap_hold_slot(entries.base, entries.first);
    uint64_t *second = wf_cmap_hold_slot(entries.base, entries.first + 1);
    if (first == second || first[0] != 0 || second[0] != 0)
        fail("in-block set selection had wrong positions or initial values", entries.first, first == second);
    if (wf__table_entries_slot(entries.base, entries.first, &set, 0) != first ||
        wf__table_entries_slot(entries.base, entries.first, &set, 1) != second)
        fail("a write selection's entry is not its position's slot", 0, 0);
    first[0] = 1;
    first[1] = 99;
    second[0] = 0;
    if (wf__keyed_table_count(map, 0, 4, 0) != 257)
        fail("in-block set writes were not counted", wf__keyed_table_count(map, 0, 4, 0), 257);
    wf__table_hold_release(&hold, 0, 4, 0);
    wf__key_set_free(set.store);
    if (wf__keyed_table_count(map, 0, 4, 0) != 257)
        fail("whole-held release changed the count", wf__keyed_table_count(map, 0, 4, 0), 257);
    wf__table_hold_begin(&hold, map);
    wf__table_hold_whole(&hold);
    test_table_hold_take(&hold);
    uint64_t *slot = wf__table_held_entry(map, key, counted_key(400, key), 1);
    slot[0] = 1;
    slot[1] = 44;
    if (wf__keyed_table_count(map, 0, 4, 0) != 258)
        fail("whole-held writes were not counted", wf__keyed_table_count(map, 0, 4, 0), 258);
    wf__table_hold_release(&hold, 0, 4, 0);
    wf__table_hold_begin(&hold, map);
    wf__table_hold_whole(&hold);
    test_table_hold_take(&hold);
    slot = wf__table_held_entry(map, key, counted_key(400, key), 0);
    if (slot[0] != 1 || slot[1] != 44)
        fail("a write did not survive a later whole hold", slot[1], 44);
    wf__table_hold_release(&hold, 0, 4, 0);
    wf__keyed_table_free(map);
    wf_cmap_key_set_drop_spare();
    if (atomic_load(&blocks_out) != before)
        fail("whole-held selection leaked blocks", atomic_load(&blocks_out), before);
}

/* A read has no write side effects, before and after renewing a whole hold.
 * Snapshot the map, concurrent index and shared descriptor independently of
 * the read's value; a descriptor publication would fail even on an absent key. */
static void tables_read_selection(void) {
    wf_cmap_key_set_drop_spare();
    int64_t before = atomic_load(&blocks_out);
    wf_cmap *map = wf_cmap_create_entries(16, 8, 1);
    const unsigned char present[] = "present", absent[] = "absent";
    wf_key_set set;
    wf__key_set_new(&set, 2);
    wf__key_set_insert(&set, present, 7);
    wf__key_set_insert(&set, absent, 6);
    wf_cmap_holding outer;
    wf__table_hold_begin(&outer, map);
    wf__table_hold_whole(&outer);
    test_table_hold_take(&outer);
    uint64_t *slot = wf__table_held_entry(map, present, 7, 1);
    slot[0] = 1;
    slot[1] = 7;
    for (unsigned retained = 0; retained < 2; retained++) {
        if (retained == 1) {
            wf__table_hold_release(&outer, 0, 4, 0);
            wf__table_hold_begin(&outer, map);
            wf__table_hold_whole(&outer);
            test_table_hold_take(&outer);
        }
        unsigned char map_before[sizeof *map];
        memcpy(map_before, map, sizeof *map);
        table *index = atomic_load(&map->current);
        size_t bytes = (size_t)index->capacity * sizeof(cell);
        void *cells_before = malloc(bytes);
        if (cells_before == NULL) abort();
        memcpy(cells_before, index->cells, bytes);
        wf_cmap_holding hold_before;
        if (map->whole_hold != NULL) memcpy(&hold_before, map->whole_hold, sizeof hold_before);
        uint64_t takes = atomic_load(&allocations);
        for (unsigned i = 0; i < 100; i++) {
            slot = wf__table_held_entry(map, present, 7, 0);
            if (slot == NULL || slot[0] != 1 || slot[1] != 7)
                fail("a read selection lost a present value", slot == NULL, i);
            if (wf__table_held_entry(map, absent, 6, 0) != NULL)
                fail("an absent read selection returned a cell", 1, i);
            for (uint64_t k = 0; k < set.len; k++) {
                uint64_t length;
                const unsigned char *key = wf_cmap_key_set_key(&set, k, &length);
                slot = wf__table_entries_slot(map, WF_TABLE_READ_FIRST, &set, k);
                int found = length == 7 && memcmp(key, present, 7) == 0;
                if (slot[0] != (uint64_t)found || (found && slot[1] != 7))
                    fail("read-only entries select the wrong slot", slot[0], found);
                if (!found && slot != map->none)
                    fail("an absent read-only entry is not shared None", 1, k);
            }
        }
        if (memcmp(map_before, map, sizeof *map) != 0 || memcmp(cells_before, index->cells, bytes) != 0 ||
            (map->whole_hold != NULL && memcmp(&hold_before, map->whole_hold, sizeof hold_before) != 0) ||
            atomic_load(&allocations) != takes)
            fail("read selections changed a map, index, shared hold or allocation count", retained, 0);
        free(cells_before);
    }
    wf__table_hold_release(&outer, 0, 4, 0);
    wf__key_set_free(set.store);
    wf__keyed_table_free(map);
    wf_cmap_key_set_drop_spare();
    if (atomic_load(&blocks_out) != before)
        fail("read selections leaked blocks", atomic_load(&blocks_out), before);
}

/* Runs body(arg) in a child with its standard error in a pipe, an alarm and
 * no core, and returns the child's wait status; what it wrote is in report. */
static int child_status(int (*body)(unsigned), unsigned arg, char *report, size_t room) {
    int fds[2];
    if (pipe(fds) != 0) fail("a pipe for the child's report was not made", 0, 0);
    fflush(stdout);
    pid_t pid = fork();
    if (pid < 0) fail("a child was not made", 0, 0);
    if (pid == 0) {
        struct rlimit no_core = {0, 0};
        setrlimit(RLIMIT_CORE, &no_core);
        alarm(2);
        close(fds[0]);
        dup2(fds[1], 2);
        close(fds[1]);
        _exit(body(arg));
    }
    close(fds[1]);
    size_t length = 0;
    for (ssize_t n; length < room - 1 && (n = read(fds[0], report + length, room - 1 - length)) > 0;)
        length += (size_t)n;
    report[length] = 0;
    close(fds[0]);
    int status = 0;
    if (waitpid(pid, &status, 0) != pid) fail("a child was not waited for", 0, 0);
    return status;
}

static int invalid_map_request(unsigned request) {
    switch (request) {
    case 0:
        check_key(EMPTY);
        break;
    case 1:
        wf_cmap_create_entries(16, 3, 1);
        break;
    case 2: {
        wf_key_set set = {0};
        item_at(&set, 0);
        break;
    }
    case 3: {
        wf_cmap_holding hold = {0};
        wf_cmap_hold_slot(&hold, 0);
        break;
    }
    }
    return 0;
}

static void invalid_map_requests_report_the_condition(void) {
    const char *reasons[] = {
        "whitefoot runtime: invalid concurrent map key tag\n",
        "whitefoot runtime: invalid concurrent map entry slot alignment\n",
        "whitefoot runtime: concurrent map key set index is out of bounds\n",
        "whitefoot runtime: concurrent map hold slot index is out of bounds\n",
    };
    for (unsigned request = 0; request < sizeof reasons / sizeof reasons[0]; request++) {
        char report[256];
        int status = child_status(invalid_map_request, request, report, sizeof report);
        if (!WIFSIGNALED(status) || WTERMSIG(status) != SIGABRT)
            fail("an invalid map request did not abort", request, status);
        if (strcmp(report, reasons[request]) != 0) {
            fprintf(stderr, "invalid map request %u reported: %s", request, report);
            fail("an invalid map request did not report its condition", request, status);
        }
    }
}

/* The child of read_hold_write_selection: a statement that only reads holds
 * the map whole, and something asks the runtime to select an entry for
 * write. Reaching the end of the selection means the runtime did it; the
 * statement then ends and the next statement takes the key "a", which
 * waits for ever on the cell the selection left locked, until the alarm.
 * A selection of no key locks none, so that statement then goes through. */
static int read_hold_child(unsigned kind) {
    wf_cmap *map = wf_cmap_create_entries(16, 8, 1);
    wf_cmap_holding hold;
    wf__table_hold_begin(&hold, map);
    wf__table_hold_read(&hold);
    wf__table_hold_whole(&hold);
    test_table_hold_take(&hold);
    if (kind == 0) {
        wf__table_held_entry(map, (const unsigned char *)"a", 1, 1);
    } else {
        wf_key_set set;
        wf__key_set_new(&set, 2);
        if (kind == 1) {
            wf__key_set_insert(&set, (const unsigned char *)"a", 1);
            wf__key_set_insert(&set, (const unsigned char *)"b", 1);
        }
        struct wf_table_selection entries;
        wf__table_held_entries(map, &set, &entries);
    }
    wf__table_hold_release(&hold, 0, 4, 0);
    wf_table_entry entry;
    test_table_entry(map, (const unsigned char *)"a", 1, 0, &entry);
    wf__table_unlock_entry(&entry, 1);
    return 0;
}

/* A request to select an entry for write, by one key (kind 0), by a set of
 * keys (kind 1) or by a set of none (kind 2), while the statement holds the
 * map whole and only reads, stops the program at once with the runtime's
 * internal error, whose reason the runtime writes. It must not lock the
 * entry's cell, which the read-only release never unlocks: a cell left locked
 * stops the next statement on that key far from the fault. The request runs
 * in a child process, whose end the parent reads. */
static void read_hold_write_selection(unsigned kind) {
    char report[512];
    int status = child_status(read_hold_child, kind, report, sizeof report);
    if (!WIFSIGNALED(status) || WTERMSIG(status) != SIGABRT)
        fail("a write selection under a read-only whole hold did not stop the program (kind, signal or exit status + 1000)",
             kind, WIFSIGNALED(status) ? (unsigned)WTERMSIG(status) : 1000u + (unsigned)WEXITSTATUS(status));
    if (strstr(report, "whitefoot runtime: write selection under a read-only whole hold") == NULL)
        fail("the program stopped for another reason than a write selection under a read-only whole hold", kind, strlen(report));
}

/* A statement that holds the map whole and only reads: its reads of present
 * and absent keys and its read selection go on as they did, its release
 * leaves its key free for the next statement, and the same record, begun
 * again as a write hold of the whole map, selects for write one key and a set
 * of none without stopping the program. */
static int read_then_write_child(unsigned unused) {
    (void)unused;
    wf_cmap *map = wf_cmap_create_entries(16, 8, 1);
    wf_table_entry entry;
    uint64_t *seed = test_table_entry(map, (const unsigned char *)"a", 1, 0, &entry);
    seed[0] = 1; seed[1] = 41;
    wf__table_unlock_entry(&entry, 1);
    wf_cmap_holding hold;
    wf__table_hold_begin(&hold, map);
    wf__table_hold_read(&hold);
    wf__table_hold_whole(&hold);
    test_table_hold_take(&hold);
    uint64_t *slot = wf__table_held_entry(map, (const unsigned char *)"a", 1, 0);
    if (slot == NULL || slot[0] != 1 || slot[1] != 41) return 10;
    if (wf__table_held_entry(map, (const unsigned char *)"z", 1, 0) != NULL) return 11;
    wf_key_set set;
    wf__key_set_new(&set, 2);
    wf__key_set_insert(&set, (const unsigned char *)"a", 1);
    slot = wf__table_entries_slot(map, WF_TABLE_READ_FIRST, &set, 0);
    if (slot[0] != 1 || slot[1] != 41) return 12;
    wf__key_set_free(set.store);
    wf__table_hold_release(&hold, 0, 8, 0);
    /* The next statement on the key waits for ever if the read left it locked. */
    uint64_t *again = test_table_entry(map, (const unsigned char *)"a", 1, 0, &entry);
    if (again[1] != 41) return 13;
    wf__table_unlock_entry(&entry, 1);
    wf__table_hold_begin(&hold, map);
    wf__table_hold_whole(&hold);
    test_table_hold_take(&hold);
    slot = wf__table_held_entry(map, (const unsigned char *)"a", 1, 1);
    if (slot[0] != 1 || slot[1] != 41) return 14;
    wf_key_set none;
    wf__key_set_new(&none, 1);
    struct wf_table_selection entries;
    wf__table_held_entries(map, &none, &entries);
    if (entries.base != &hold) return 15;
    wf__key_set_free(none.store);
    slot = wf__table_held_entry(map, (const unsigned char *)"b", 1, 1);
    slot[0] = 1; slot[1] = 7;
    wf__table_hold_release(&hold, 0, 8, 0);
    if (wf__keyed_table_count(map, 0, 8, 0) != 2) return 16;
    return 0;
}

/* A group on one map that merges a target that reads the whole map with one
 * that writes a key is a write hold: the merge keeps the mark only when every
 * target is read-only (`primary->read &= secondary->read`). */
static int merged_read_write_child(unsigned unused) {
    (void)unused;
    void *object = wf__shared_map_new(16, 8, 2);
    wf_cmap *map = *(wf_cmap **)((char *)object + WF_SHARED_STATE_OFFSET);
    wf_cmap_holding first, second;
    wf_atomic_target group[2] = {{object, &first, 0, 0}, {object, &second, 1, 0}};
    wf__table_hold_begin(&first, map);
    wf__table_hold_read(&first);
    wf__table_hold_whole(&first);
    wf__table_hold_begin(&second, map);
    wf__table_hold_key(&second, (const unsigned char *)"k", 1);
    test_group_take(group, 2);
    uint64_t *slot = wf__table_held_entry(map, (const unsigned char *)"k", 1, 1);
    slot[0] = 1; slot[1] = 5;
    wf__atomic_group_release(group, 2, 0, sizeof *slot, 0);
    if (wf_cmap_count_held(map, 0, sizeof *slot, 0) != 1) return 10;
    return 0;
}

/* The same group of two targets that only read the map: its record is a
 * read-only whole hold, and a write selection under it stops the program. */
static int merged_read_read_child(unsigned unused) {
    (void)unused;
    void *object = wf__shared_map_new(16, 8, 2);
    wf_cmap *map = *(wf_cmap **)((char *)object + WF_SHARED_STATE_OFFSET);
    wf_cmap_holding first, second;
    wf_atomic_target group[2] = {{object, &first, 0, 0}, {object, &second, 0, 0}};
    wf__table_hold_begin(&first, map);
    wf__table_hold_read(&first);
    wf__table_hold_whole(&first);
    wf__table_hold_begin(&second, map);
    wf__table_hold_read(&second);
    wf__table_hold_key(&second, (const unsigned char *)"k", 1);
    test_group_take(group, 2);
    wf__table_held_entry(map, (const unsigned char *)"k", 1, 1);
    return 0;
}

/* Refusing a write selection under a read-only whole hold must refuse
 * nothing else: a read-only statement's own reads, its release, a later write
 * hold in the same record, and a merged group that holds a writer all go on
 * and end the child with status 0 [old behaviour, kept]. */
static void read_hold_writes_still_allowed(void) {
    int (*bodies[])(unsigned) = {read_then_write_child, merged_read_write_child};
    for (unsigned i = 0; i < 2; i++) {
        char report[512];
        int status = child_status(bodies[i], i, report, sizeof report);
        if (!WIFEXITED(status) || WEXITSTATUS(status) != 0)
            fail("a read-only hold's neighbours were stopped or did not end (case, exit status or signal + 1000)", i,
                 WIFEXITED(status) ? (unsigned)WEXITSTATUS(status) : 1000u + (unsigned)WTERMSIG(status));
    }
}

/* Two merged read-only targets are one read-only whole hold [merge rule]: the
 * write selection under it stops the program with the runtime's reason. */
static void read_hold_merged_write_selection(void) {
    char report[512];
    int status = child_status(merged_read_read_child, 0, report, sizeof report);
    if (!WIFSIGNALED(status) || WTERMSIG(status) != SIGABRT)
        fail("a write selection under a merged read-only whole hold did not stop the program (signal or exit status + 1000)",
             WIFSIGNALED(status) ? (unsigned)WTERMSIG(status) : 1000u + (unsigned)WEXITSTATUS(status), 0);
    if (strstr(report, "whitefoot runtime: write selection under a read-only whole hold") == NULL)
        fail("the merged read-only group stopped for another reason than the write selection", 0, 0);
}

/* Independent observations of merge, read mode, and stable missing keys. */
static void shared_map_groups(void) {
    void *object = wf__shared_map_new(16, 8, 2);
    wf_cmap *map = *(wf_cmap **)((char *)object + WF_SHARED_STATE_OFFSET);
    wf_cmap_holding first, second;
    wf_atomic_target group[2] = {{object, &first, 0, 0}, {object, &second, 0, 0}};
    for (unsigned present = 0; present < 2; ++present) {
        if (present) {
            wf_table_entry entry;
            uint64_t *slot = test_table_entry(map, (const unsigned char *)"k", 1, 0, &entry);
            slot[0] = 1; slot[1] = 41;
            wf__table_unlock_entry(&entry, 1);
        }
        wf__table_hold_begin(&first, map); wf__table_hold_begin(&second, map);
        wf__table_hold_key(&first, (const unsigned char *)"k", 1);
        wf__table_hold_key(&second, (const unsigned char *)"k", 1);
        wf__table_hold_read(&first); wf__table_hold_read(&second);
        uint64_t allocations_before = atomic_load(&allocations);
        test_group_take(group, 2);
        uint64_t *a = wf__table_hold_slot(&first, 0), *b = wf__table_hold_slot(&second, 0);
        if (a != b || a[0] != present || (present && a[1] != 41))
            fail("merged read targets did not share the expected slot", a == b, a[0]);
        if (atomic_load(&allocations) != allocations_before)
            fail("a read group allocated a missing cell", atomic_load(&allocations), allocations_before);
        if (!present && (a != map->none || map->whole_hold == NULL))
            fail("an absent read group did not stabilize shared None", a != map->none, map->whole_hold == NULL);
        if (present && atomic_load(&map->gate) != 0)
            fail("a present read group took an exclusive whole hold", atomic_load(&map->gate), 0);
        wf__atomic_group_release(group, 2, 0, sizeof *a, 0);
        if (wf_cmap_count_held(map, 0, sizeof *a, 0) != present || wf_cmap_holds_whole(map))
            fail("a merged group retained a hold or an absent cell", wf_cmap_count_held(map, 0, sizeof *a, 0), present);
    }
    wf__keyed_table_drain(map); wf__keyed_table_free(map); test_give(object, WF_SHARED_STATE_OFFSET + sizeof(void *));

    /* Only the first byte is the tag; dirty following bytes must not turn
     * None into Some. A fixed four-byte release read fails the first round.
     * The group is a statement's first, which a map group takes without
     * parking, so its acquire needs no frame and answers 0. */
    object = wf__shared_map_new(4, 1, 2);
    map = *(wf_cmap **)((char *)object + WF_SHARED_STATE_OFFSET);
    group[0].object = object; group[1].object = object;
    for (unsigned present = 0; present < 2; ++present) {
        wf__table_hold_begin(&first, map); wf__table_hold_begin(&second, map);
        wf__table_hold_key(&first, (const unsigned char *)"k", 1);
        wf__table_hold_key(&second, (const unsigned char *)"k", 1);
        group[0].step = group[1].step = TARGET_NEW;
        if (wf__atomic_group_acquire(group, 2, NULL) != 0)
            fail("a first map group parked", present, 0);
        unsigned char *slot = wf__table_hold_slot(&first, 0);
        memset(slot, 0xa5, 4);
        slot[0] = (unsigned char)present;
        wf__atomic_group_release(group, 2, 0, sizeof slot[0], 0);
        if (wf_cmap_count(map) != present || wf_cmap_holds_whole(map))
            fail("a byte-tag group read padding or retained its hold", wf_cmap_count(map), present);
    }
    wf__keyed_table_drain(map); wf__keyed_table_free(map); test_give(object, WF_SHARED_STATE_OFFSET + sizeof(void *));
}

/* The k a counted key's bytes name. */
static uint64_t counted_of(const unsigned char *bytes) {
    uint64_t k = 0;
    for (int i = 0; i < 8; i++)
        k |= (uint64_t)(bytes[4 + i] - '0') << (3 * i);
    return k;
}

/* Whether a scan's key x comes before y [SHARE-1]: by position, then by
 * bytes, a proper prefix first. */
static int scan_before(const unsigned char *x, uint64_t lx, const unsigned char *y, uint64_t ly) {
    uint64_t px = position_of(tag_of(x, lx)), py = position_of(tag_of(y, ly));
    if (px != py)
        return px < py;
    uint64_t shorter = lx < ly ? lx : ly;
    int order = shorter == 0 ? 0 : memcmp(x, y, (size_t)shorter);
    return order != 0 ? order < 0 : lx < ly;
}

/* A scan in steps, each under a whole hold of its own, against a plain
 * reference, while the keys change between steps so that the table grows,
 * shrinks and leaves removed cells: every step's cursor advances or ends
 * the scan, its keys are present, in its position range and in the scan's
 * order, no key comes twice, and every key present for the whole scan
 * comes once. A build that narrows the hashes gives many keys one position
 * and long runs of cells, which wrap at the table's end. */
static void scans_resume(void) {
    enum { KEYS = 700, ROUNDS = 24 };
    static uint8_t present[KEYS], throughout[KEYS], seen[KEYS];
    for (unsigned round = 0; round < ROUNDS; round++) {
        uint64_t state = 101 + round;
        wf_cmap *map = wf_cmap_create_entries(8, 8, 1);
        memset(present, 0, sizeof present);
        memset(seen, 0, sizeof seen);
        for (uint64_t k = 0; k < KEYS; k++)
            if (next(&state) % 3 != 0) {
                put_counted(map, 0, k, k + 1);
                present[k] = 1;
            }
        memcpy(throughout, present, sizeof present);
        /* Rounds alternate between growing and shrinking the map. */
        unsigned grow = round % 2 == 0;
        uint64_t count = 1 + round % 7, cursor = 0, steps = 0;
        for (;;) {
            wf_key_set set;
            wf__key_set_new(&set, 4);
            wf_cmap_holding hold;
            wf__table_hold_begin(&hold, map);
            wf__table_hold_whole(&hold);
            test_table_hold_take(&hold);
            uint64_t step = wf__keyed_table_scan(map, cursor, count, &set, VALUE_TAG);
            wf__table_hold_release(&hold, VALUE_TAG);
            if (step != 0 && step <= cursor)
                fail("a scan step did not advance (cursor, next)", cursor, step);
            const unsigned char *last = NULL;
            uint64_t last_length = 0;
            for (uint64_t i = 0; i < set.len; i++) {
                uint64_t length;
                const unsigned char *key = wf_cmap_key_set_key(&set, i, &length);
                uint64_t k = counted_of(key), position = position_of(tag_of(key, length));
                if (length != 12 || k >= KEYS || !present[k])
                    fail("a scan step inserted a key the map lacks (key, step)", k, steps);
                if (position < cursor || (step != 0 && position >= step))
                    fail("a scan step inserted a key outside its positions (key, step)", k, steps);
                if (last != NULL && !scan_before(last, last_length, key, length))
                    fail("a scan step's keys are out of order (key, step)", k, steps);
                if (++seen[k] > 1)
                    fail("a scan inserted a key twice (key, round)", k, round);
                last = key;
                last_length = length;
            }
            wf__key_set_free(set.store);
            for (unsigned j = 0; j < 24; j++) {
                uint64_t k = next(&state) % KEYS;
                if (present[k] && (grow ? next(&state) % 4 == 0 : next(&state) % 4 != 0)) {
                    put_counted(map, 0, k, 0);
                    present[k] = 0;
                    throughout[k] = 0;
                } else if (!present[k] && (grow || next(&state) % 4 == 0)) {
                    put_counted(map, 0, k, k + 1);
                    present[k] = 1;
                }
            }
            if (++steps > 1000000)
                fail("a scan did not end (round)", round, 0);
            if (step == 0)
                break;
            cursor = step;
        }
        for (uint64_t k = 0; k < KEYS; k++)
            if (throughout[k] && seen[k] != 1)
                fail("a scan missed a key present throughout it (key, round)", k, round);
        wf_cmap_destroy(map);
    }
    wf_cmap_key_set_drop_spare();
}

/* Every allocation peak is sampled at the same take/give and external
 * storage hooks that feed PRE-2; checking only the final reading would miss
 * old/new byte-arena and item-index overlap. These tests are single-threaded. */
static int64_t begin_heap_measure(void) {
    measured_peak = atomic_load(&pool_bytes_out) + atomic_load(&mapped_bytes_out);
    measure_heap = 1;
    return measured_peak;
}

static uint64_t end_heap_measure(int64_t before) {
    measure_heap = 0;
    return (uint64_t)(measured_peak - before);
}

static uint64_t bounded_step(wf_cmap *map, uint64_t cursor, uint64_t count, uint64_t limit,
                             wf_key_set *set, uint32_t *needs) {
    uint64_t retained_before = read_key_set_bytes(set, wf__key_set_bytes);
    int64_t before = begin_heap_measure();
    uint64_t value = wf__keyed_table_scan_within(map, cursor, count, limit, set, needs, VALUE_TAG);
    uint64_t peak = end_heap_measure(before);
    if (peak > limit)
        fail("bounded scan exceeded the PRE-2 heap peak (peak, limit)", peak, limit);
    uint64_t retained_after = read_key_set_bytes(set, wf__key_set_bytes);
    int64_t actual = held_heap() - before;
    if (retained_after < retained_before || actual < 0 || retained_after - retained_before != (uint64_t)actual)
        fail("key_set_bytes disagreed with the heap meter after bounded scan", retained_after - retained_before,
             (uint64_t)actual);
    if ((!*needs && retained_after - retained_before > limit) || (*needs && retained_after != retained_before))
        fail("bounded scan violated its retained-byte postcondition", retained_after - retained_before, limit);
    return value;
}

static void scan_within_one_long_key(void) {
    wf_cmap_key_set_drop_spare();
    wf_cmap *map = wf_cmap_create_entries(8, 8, 1);
    wf_key_set empty;
    wf__key_set_new(&empty, 0);
    uint32_t empty_needs;
    uint64_t empty_next = bounded_step(map, 0, 0, 0, &empty, &empty_needs);
    if (empty_needs || empty_next != 0 || empty.len != 0)
        fail("an empty bounded scan needed bytes or moved to a nonterminal cursor", empty_next, empty.len);
    unsigned char *key = malloc(65536);
    if (key == NULL) abort();
    for (unsigned i = 0; i < 65536; i++) key[i] = (unsigned char)i;
    wf_cmap_user *u = wf_cmap_user_at(map, 0);
    wf_cmap_entry entry;
    uint64_t *slot = test_lock_entry(u, key, 65536, 0, &entry);
    *slot = 1;
    wf_cmap_unlock_entry(u, &entry, 1);
    wf_cmap_holding hold;
    wf__table_hold_begin(&hold, map);
    wf__table_hold_whole(&hold);
    test_table_hold_take(&hold);
    wf_key_set set;
    wf__key_set_new(&set, 0);
    uint32_t needs;
    /* A fresh eight-item store grants 512 bytes; the binary key 65536.
     * This is an independent constant expectation, not the preflight. */
    const uint64_t exact = 512 + 65536;
    uint64_t value = bounded_step(map, 0, 1, 65535, &set, &needs);
    if (!needs || value != exact || set.len != 0 || set.store != NULL)
        fail("one long key did not report its exact Needs without insertion", value, exact);
    const uint64_t without_spare = value;
    value = bounded_step(map, 0, 1, exact - 1, &set, &needs);
    if (!needs || value != exact || set.len != 0)
        fail("one byte below Needs was admitted", value, exact);
    value = bounded_step(map, 0, 1, exact, &set, &needs);
    if (needs || value != 0 || set.len != 1)
        fail("retrying the exact Needs made no progress", value, set.len);
    uint64_t length;
    const unsigned char *copied = wf_cmap_key_set_key(&set, 0, &length);
    if (length != 65536 || memcmp(copied, key, 65536) != 0)
        fail("bounded scan changed a long binary key", length, 65536);
    value = bounded_step(map, 0, 0, 0, &set, &needs);
    if (needs || value != 0 || set.len != 1)
        fail("a duplicate key needed heap growth", value, set.len);
    /* A refusal must remain retryable after an unrelated set takes the
     * thread's spare, which records the spare's granted bytes exactly as a
     * fresh take of them would. */
    wf__key_set_free(set.store);
    wf_cmap_key_set_drop_spare();
    wf_key_set unrelated;
    wf__key_set_new(&unrelated, 1);
    wf__key_set_insert(&unrelated, (const unsigned char *)"k", 1);
    void *small_spare = unrelated.store;
    const uint64_t small_bytes = wf__key_set_bytes(&unrelated);
    wf__key_set_free(unrelated.store);
    wf__key_set_new(&set, 0);
    uint64_t with_spare = bounded_step(map, 0, 1, 0, &set, &needs);
    if (!needs || set.len != 0 || set.store != NULL || wf_key_set_spare != small_spare)
        fail("a bounded refusal changed the destination or spare", with_spare, set.len);
    int64_t before = begin_heap_measure();
    wf__key_set_new(&unrelated, 1);
    uint64_t allocation_peak = end_heap_measure(before);
    if (unrelated.store != small_spare || wf_key_set_spare != NULL || allocation_peak != small_bytes ||
        wf__key_set_bytes(&unrelated) != small_bytes || (uint64_t)(held_heap() - before) != small_bytes)
        fail("taking the spare did not record its granted bytes (peak, bytes)", allocation_peak, small_bytes);
    value = bounded_step(map, 0, 1, with_spare, &set, &needs);
    if (needs || value != 0 || set.len != 1)
        fail("consuming the spare invalidated a bounded scan's Needs", value, with_spare);
    copied = wf_cmap_key_set_key(&set, 0, &length);
    if (length != 65536 || memcmp(copied, key, 65536) != 0)
        fail("retrying after spare consumption changed a key", length, 65536);
    if (with_spare != without_spare)
        fail("bounded scan Needs depended on the thread's spare", with_spare, without_spare);
    wf__key_set_free(unrelated.store);
    wf_cmap_key_set_drop_spare();
    /* Even a spare holding the complete key cannot change admission, and an
     * admitted scan into a storeless set leaves that spare in place. */
    void *full_spare = set.store;
    wf__key_set_free(set.store);
    wf__key_set_new(&set, 0);
    value = bounded_step(map, 0, 1, 0, &set, &needs);
    if (!needs || value != without_spare || set.len != 0 || set.store != NULL || wf_key_set_spare != full_spare)
        fail("a sufficient spare changed bounded scan admission", value, without_spare);
    value = bounded_step(map, 0, 1, value, &set, &needs);
    if (needs || value != 0 || set.len != 1 || set.store == full_spare || wf_key_set_spare != full_spare)
        fail("an admitted bounded scan took the thread's spare", value, set.len);
    wf__key_set_free(set.store);
    wf_cmap_key_set_drop_spare();
    wf__table_hold_release(&hold, VALUE_TAG);
    wf_cmap_destroy(map);
    free(key);
}

/* A retained 60000-byte arena doubles to a 131072-byte grant on these two
 * keys. Fresh insertion instead grants 32768 then 65536 bytes; a scan into a
 * storeless set that took the spare would record its 66048 granted bytes and
 * then that grant, a 197120-byte peak, past the simulated 98816. */
static void scan_within_spare_arena_growth(void) {
    wf_cmap_key_set_drop_spare();
    unsigned char *keys[2] = {malloc(60000), malloc(30001)};
    if (keys[0] == NULL || keys[1] == NULL) abort();
    memset(keys[0], 0, 60000);
    memset(keys[1], 1, 30001);
    uint64_t nonce = 0;
    do {
        memcpy(keys[1] + 30001 - sizeof nonce, &nonce, sizeof nonce);
        nonce++;
    } while (SHARED_HASHES && tag_of(keys[1], 30001) != tag_of(keys[0], 30000));
    wf_cmap *map = wf_cmap_create_entries(8, 8, 1);
    wf_cmap_user *u = wf_cmap_user_at(map, 0);
    const uint64_t lengths[2] = {30000, 30001};
    for (unsigned k = 0; k < 2; k++) {
        wf_cmap_entry entry;
        uint64_t *slot = test_lock_entry(u, keys[k], lengths[k], 0, &entry);
        *slot = 1;
        wf_cmap_unlock_entry(u, &entry, 1);
    }
    wf_cmap_holding hold;
    wf__table_hold_begin(&hold, map);
    wf__table_hold_whole(&hold);
    test_table_hold_take(&hold);
    wf_key_set spare;
    wf__key_set_new(&spare, 1);
    wf__key_set_insert(&spare, keys[0], 60000);
    void *retained = spare.store;
    wf__key_set_free(spare.store);
    wf_key_set set;
    wf__key_set_new(&set, 0);
    uint32_t needs;
    const uint64_t fresh_peak = 512 + 32768 + 65536;
    uint64_t value = bounded_step(map, 0, UINT64_MAX, fresh_peak, &set, &needs);
    if (needs || value != 0 || set.len != 2 || wf_key_set_spare != retained)
        fail("a retained arena changed a fresh bounded scan", value, set.len);
    unsigned first = scan_before(keys[0], lengths[0], keys[1], lengths[1]) ? 0 : 1;
    for (unsigned i = 0; i < 2; i++) {
        unsigned k = i == 0 ? first : 1 - first;
        uint64_t length;
        const unsigned char *copied = wf_cmap_key_set_key(&set, i, &length);
        if (length != lengths[k] || memcmp(copied, keys[k], (size_t)length) != 0)
            fail("a fresh bounded scan changed its keys or order", length, lengths[k]);
    }
    wf__key_set_free(set.store);
    wf_cmap_key_set_drop_spare();
    wf__table_hold_release(&hold, VALUE_TAG);
    wf_cmap_destroy(map);
    free(keys[0]);
    free(keys[1]);
}

/* An existing destination's 60000-byte arena doubles twice on these keys.
 * The independent grant expectations protect the take-before-give peak and
 * retained delta when allocation starts from nonempty storage. Ignoring the
 * destination arena in preflight would admit an insufficient byte limit. */
static void scan_within_existing_arena_growth(void) {
    wf_cmap_key_set_drop_spare();
    unsigned char *keys[2] = {malloc(60000), malloc(30001)};
    if (keys[0] == NULL || keys[1] == NULL) abort();
    memset(keys[0], 0, 60000);
    memset(keys[1], 1, 30001);
    uint64_t nonce = 0;
    do {
        memcpy(keys[1] + 30001 - sizeof nonce, &nonce, sizeof nonce);
        nonce++;
    } while (SHARED_HASHES && tag_of(keys[1], 30001) != tag_of(keys[0], 30000));
    wf_cmap *map = wf_cmap_create_entries(8, 8, 1);
    wf_cmap_user *u = wf_cmap_user_at(map, 0);
    const uint64_t lengths[2] = {30000, 30001};
    for (unsigned k = 0; k < 2; k++) {
        wf_cmap_entry entry;
        uint64_t *slot = test_lock_entry(u, keys[k], lengths[k], 0, &entry);
        *slot = 1;
        wf_cmap_unlock_entry(u, &entry, 1);
    }
    wf_cmap_holding hold;
    wf__table_hold_begin(&hold, map);
    wf__table_hold_whole(&hold);
    test_table_hold_take(&hold);
    wf_key_set set;
    wf__key_set_new(&set, 1);
    wf__key_set_insert(&set, keys[0], 60000);
    const uint64_t initial_bytes = 512 + 65536;
    if (wf__key_set_bytes(&set) != initial_bytes)
        fail("an existing scan destination held unexpected bytes", wf__key_set_bytes(&set), initial_bytes);
    uint32_t needs;
    uint64_t value = bounded_step(map, 0, UINT64_MAX, 0, &set, &needs);
    if (!needs || value == 0 || set.len != 1 || wf__key_set_bytes(&set) != initial_bytes)
        fail("an existing destination refusal changed its storage", value, set.len);
    value = bounded_step(map, 0, UINT64_MAX, 131071, &set, &needs);
    if (!needs || value < 131072 || value > 327680 || set.len != 1 || wf__key_set_bytes(&set) != initial_bytes)
        fail("an existing arena growth was admitted below its first grant", value, set.len);
    /* The first replacement grants 131072 before returning 65536; the
     * second grants 262144 before returning 131072, a 327680-byte peak
     * above entry and a final retained increase of 196608 bytes. */
    const uint64_t peak = 327680, retained = 512 + 262144;
    value = bounded_step(map, 0, UINT64_MAX, peak, &set, &needs);
    if (needs || value != 0 || set.len != 3 || wf__key_set_bytes(&set) != retained ||
        !key_is(&set, 0, (const char *)keys[0], 60000))
        fail("bounded scan lost existing storage or misreported growth", wf__key_set_bytes(&set), retained);
    unsigned first = scan_before(keys[0], lengths[0], keys[1], lengths[1]) ? 0 : 1;
    for (unsigned i = 0; i < 2; i++) {
        unsigned k = i == 0 ? first : 1 - first;
        uint64_t length;
        const unsigned char *copied = wf_cmap_key_set_key(&set, i + 1, &length);
        if (length != lengths[k] || memcmp(copied, keys[k], (size_t)length) != 0)
            fail("an existing bounded scan changed its keys or order", length, lengths[k]);
    }
    wf__key_set_free(set.store);
    wf__table_hold_release(&hold, VALUE_TAG);
    wf_cmap_destroy(map);
    free(keys[0]);
    free(keys[1]);
}

/* A plain array of every inserted byte string is the completeness oracle.
 * Its insertion sort is independent of the runtime's scan sort. Narrowed
 * hash builds deliberately put all forty keys at one position, crossing
 * the inline-sort threshold and forbidding every partial group. */
static void scans_within_resume(void) {
    enum { KEYS = 40, BYTES = 65536 };
    unsigned char (*oracle)[BYTES] = malloc((size_t)KEYS * BYTES);
    if (oracle == NULL) abort();
    unsigned order[KEYS];
    wf_cmap_key_set_drop_spare();
    wf_cmap *map = wf_cmap_create_entries(8, 8, 1);
    wf_cmap_user *u = wf_cmap_user_at(map, 0);
    for (unsigned k = 0; k < KEYS; k++) {
        memset(oracle[k], 0, BYTES);
        oracle[k][0] = (unsigned char)k;
        oracle[k][1] = 255;
        uint64_t nonce = 0;
        do {
            memcpy(oracle[k] + BYTES - sizeof nonce, &nonce, sizeof nonce);
            nonce++;
        } while (SHARED_HASHES && tag_of(oracle[k], BYTES) != tag_of(oracle[0], BYTES));
        wf_cmap_entry entry;
        uint64_t *slot = test_lock_entry(u, oracle[k], BYTES, 0, &entry);
        *slot = k + 1;
        wf_cmap_unlock_entry(u, &entry, 1);
        unsigned j = k;
        while (j != 0 && scan_before(oracle[k], BYTES, oracle[order[j - 1]], BYTES)) {
            order[j] = order[j - 1];
            j--;
        }
        order[j] = k;
    }
    wf_cmap_holding hold;
    wf__table_hold_begin(&hold, map);
    wf__table_hold_whole(&hold);
    test_table_hold_take(&hold);
    const unsigned prefixes[] = {1, 2, 8, 9, 32, 33, KEYS};
    for (unsigned trial = 0; trial < sizeof prefixes / sizeof prefixes[0]; trial++) {
        unsigned prefix = SHARED_HASHES ? KEYS : prefixes[trial];
        /* Measure ordinary insertions of this oracle prefix, with exactly
         * its sort workspace held. This oracle does not use scan_growth. */
        wf_key_set reference;
        wf__key_set_new(&reference, 0);
        int64_t before = begin_heap_measure();
        size_t workspace = prefix > 32 ? (size_t)prefix * sizeof(scanned) : 0;
        void *scratch = workspace ? test_take(workspace) : NULL;
        for (unsigned j = 0; j < prefix; j++)
            wf_cmap_key_set_insert(&reference, oracle[order[j]], BYTES);
        uint64_t limit = end_heap_measure(before);
        if (scratch) test_give(scratch, workspace);
        wf__key_set_free(reference.store);
        wf_cmap_key_set_drop_spare();
        wf_key_set set;
        wf__key_set_new(&set, 0);
        uint32_t needs;
        if (SHARED_HASHES) {
            uint64_t n = bounded_step(map, 0, UINT64_MAX, limit - 1, &set, &needs);
            if (!needs || n != limit || set.len != 0)
                fail("a colliding position was split or Needs was inexact", n, set.len);
        }
        uint64_t cursor = bounded_step(map, 0, UINT64_MAX, limit, &set, &needs);
        if (needs || set.len < prefix)
            fail("a fitting complete prefix was not inserted", set.len, prefix);
        if (!SHARED_HASHES && prefix == 2 && set.len != 2)
            fail("the two-key byte limit admitted a third key", set.len, 2);
        unsigned char seen[KEYS] = {0};
        uint64_t consumed = 0;
        for (unsigned steps = 0;; steps++) {
            for (; consumed < set.len; consumed++) {
                uint64_t length;
                const unsigned char *key = wf_cmap_key_set_key(&set, consumed, &length);
                unsigned k = 0;
                while (k < KEYS && (length != BYTES || memcmp(key, oracle[k], BYTES) != 0)) k++;
                if (k == KEYS || seen[k] || k != order[consumed])
                    fail("bounded scan lost order, duplicated or invented a key", k, consumed);
                seen[k] = 1;
            }
            if (cursor == 0) break;
            if (steps > KEYS) fail("bounded scan failed to terminate", steps, cursor);
            uint64_t old_cursor = cursor;
            uint64_t value = bounded_step(map, cursor, UINT64_MAX, limit, &set, &needs);
            if (needs) {
                uint64_t required = value;
                value = bounded_step(map, cursor, UINT64_MAX, required, &set, &needs);
                if (needs) fail("retrying Needs did not advance", value, required);
            }
            if (value != 0 && value <= old_cursor)
                fail("bounded scan cursor failed to advance", value, old_cursor);
            cursor = value;
        }
        for (unsigned k = 0; k < KEYS; k++)
            if (!seen[k]) fail("bounded scan missed an oracle key", k, trial);
        wf__key_set_free(set.store);
        wf_cmap_key_set_drop_spare();
        if (SHARED_HASHES) break;
    }
    /* A cursor after the final occupied position ends even with zero budget. */
    wf_key_set empty;
    wf__key_set_new(&empty, 0);
    uint32_t needs;
    uint64_t end = bounded_step(map, UINT64_MAX, 0, 0, &empty, &needs);
    if (needs || end != 0 || empty.len != 0)
        fail("a bounded empty tail did not end", end, empty.len);
    wf__table_hold_release(&hold, VALUE_TAG);
    wf_cmap_destroy(map);
    free(oracle);
}

/* A scan reads the map and writes none of it: under a hold whose own
 * entries are locked, some of them None, the map, its cells and the hold
 * are as they were, and the scan inserts exactly the entries a count under
 * the hold counts. */
static void scans_write_nothing(void) {
    wf_cmap *map = wf_cmap_create_entries(8, 8, 1);
    unsigned char bytes[16];
    for (uint64_t k = 0; k < 50; k++)
        put_counted(map, 0, k, k + 1);
    wf_cmap_holding hold;
    wf__table_hold_begin(&hold, map);
    wf__table_hold_whole(&hold);
    test_table_hold_take(&hold);
    for (uint64_t k = 40; k < 60; k++) {
        uint64_t *slot = wf__table_held_entry(map, bytes, counted_key(k, bytes), 1);
        slot[0] = k % 2 == 0 ? 0 : k + 1;
    }
    unsigned char map_before[sizeof *map];
    memcpy(map_before, map, sizeof *map);
    table *index = atomic_load(&map->current);
    size_t cells = (size_t)index->capacity * sizeof(cell);
    void *cells_before = malloc(cells);
    if (cells_before == NULL)
        abort();
    memcpy(cells_before, index->cells, cells);
    unsigned char hold_before[sizeof hold];
    memcpy(hold_before, &hold, sizeof hold);
    wf_key_set set;
    wf__key_set_new(&set, 4);
    uint64_t cursor = 0;
    do
        cursor = wf__keyed_table_scan(map, cursor, 3, &set, VALUE_TAG);
    while (cursor != 0);
    if (memcmp(map_before, map, sizeof *map) != 0 || memcmp(cells_before, index->cells, cells) != 0 ||
        memcmp(hold_before, &hold, sizeof hold) != 0)
        fail("a scan changed the map, its cells or the hold", 0, 0);
    if (set.len != wf__keyed_table_count(map, VALUE_TAG) || set.len != 40 + 10)
        fail("a scan under a hold did not insert the entries it counts (inserted, counted)", set.len,
             wf__keyed_table_count(map, VALUE_TAG));
    free(cells_before);
    wf__key_set_free(set.store);
    wf__table_hold_release(&hold, VALUE_TAG);
    wf_cmap_destroy(map);
    wf_cmap_key_set_drop_spare();
}

/* What clears handed to their release: how many runs, entries and the sum
 * of their values. */
static unsigned cleared_runs;
static uint64_t cleared_entries, cleared_sum;
static wf_cmap *clear_source;

static void release_cleared(void *table) {
    if (atomic_load(&clear_source->gate) != 0 || clear_source->whole_hold != NULL)
        fail("a clear released entries before giving up the source hold", 0, 0);
    uint64_t drained;
    cleared_sum += drain_sum(table, &drained);
    cleared_entries += drained;
    cleared_runs++;
    wf__keyed_table_free(table);
}

/* A move keeps the freed cells only when they are the current table's size:
 * a map that grew keeps no spare of its old size, and one whose size holds
 * steady while keys come and go keeps a spare of its own size for the next
 * move, which it gives up when it grows again. */
static void spares_match_the_current_size(void) {
    wf_cmap *map = wf_cmap_create(1);
    wf_cmap_user *user = wf_cmap_enter(map);
    uint64_t got = 0;
    for (uint64_t k = 0; k < 20000; k++)
        wf_cmap_insert(user, key_of(k), k);
    wf_cmap_get(user, key_of(0), &got);
    table *now = atomic_load(&map->current);
    if (map->spare != NULL && map->spare_capacity != now->capacity)
        fail("a grown map kept a spare of another size (spare, current)", map->spare_capacity, now->capacity);
    uint64_t next = 20000;
    for (; next < 220000 || (map->spare == NULL && next < 420000); next++) {
        wf_cmap_remove(user, key_of(next - 20000));
        wf_cmap_insert(user, key_of(next), next);
        now = atomic_load(&map->current);
        if (map->spare != NULL && map->spare_capacity != now->capacity)
            fail("a steady map kept a spare of another size (spare, current)", map->spare_capacity, now->capacity);
    }
    if (map->spare == NULL)
        fail("a steady map never kept a spare for its next move", now->capacity, 0);
    if (wf_cmap_count(map) != 20000)
        fail("churn lost or gained keys (count)", wf_cmap_count(map), 20000);
    uint64_t steady = map->spare_capacity;
    for (uint64_t k = next; k < next + 60000; k++)
        wf_cmap_insert(user, key_of(k), k);
    wf_cmap_get(user, key_of(next), &got);
    now = atomic_load(&map->current);
    if (now->capacity == steady)
        fail("the map did not grow past its spare's size (capacity)", now->capacity, steady);
    if (map->spare != NULL && map->spare_capacity != now->capacity)
        fail("a regrown map kept its old spare (spare, current)", map->spare_capacity, now->capacity);
    if (wf_cmap_count(map) != 80000)
        fail("growth lost or gained keys (count)", wf_cmap_count(map), 80000);
    wf_cmap_leave(user);
    wf_cmap_destroy(map);
}

/* Two persistent executor users, with no scheduling or later table access
 * to advance reclamation: B's read ends on T, then A's whole statement
 * inserts nine entries, whose release completes T -> U. The first reserve
 * release must collect T itself (header and cells); further calls free
 * nothing. With WF_CMAP_IGNORE_ACTIVITY, both users still pin T and the
 * counted-byte assertion fails, reproducing the old repeated-zero result. */
static void reserves_collect_retired(void) {
    test_driver = 0;
    wf_cmap *map = wf_cmap_create_entries(8, 8, 1);
    wf_cmap_user *a = wf_cmap_user_at(map, 0);
    wf_cmap_user *b = wf_cmap_user_at(map, 1);
    table *old = atomic_load(&map->current);
    uint64_t bytes = test_granted((size_t)old->capacity * sizeof(cell)) + test_granted(sizeof *old);
    wf_cmap_entry entry;
    test_read_entry(b, (const unsigned char *)"absent", 6, &entry);
    wf_cmap_unread_entry(b, &entry);

    wf_cmap_holding hold;
    wf_cmap_hold_begin(&hold, map);
    wf_cmap_hold_whole(&hold);
    test_hold_take(a, &hold);
    for (unsigned char key = 0; key < 9; key++)
        *(uint64_t *)wf_cmap_held_entry(map, &key, 1, 1) = (uint64_t)key + 1;
    test_hold_release(&hold, VALUE_TAG);
    if (atomic_load(&map->current) == old || atomic_load(&map->retired) != old || map->spare != NULL)
        fail("whole statement did not leave its moved table retired", atomic_load(&map->current) == old,
             atomic_load(&map->retired) == old);

    int64_t before = atomic_load(&pool_bytes_out) + atomic_load(&mapped_bytes_out);
    atomic_store(&map->lock, 1);
    uint64_t locked = wf_cmap_release_reserve(map);
    if (locked != 0 || atomic_load(&map->retired) != old ||
        atomic_load(&pool_bytes_out) + atomic_load(&mapped_bytes_out) != before)
        fail("busy reserve release changed retired storage", locked, 0);
    atomic_store(&map->lock, 0);
    uint64_t released = 0;
    for (unsigned attempt = 0; attempt < 3; attempt++) {
        uint64_t freed = wf_cmap_release_reserve(map);
        int64_t after = atomic_load(&pool_bytes_out) + atomic_load(&mapped_bytes_out);
        if (freed != (uint64_t)(before - after))
            fail("retired reserve release disagrees with heap drop", freed, (uint64_t)(before - after));
        released += freed;
        before = after;
        if (attempt != 0 && freed != 0)
            fail("repeated retired reserve release freed more storage", freed, 0);
    }
    if (released != bytes)
        fail("retired reserve release did not collect the exited users' table", released, bytes);
    if (atomic_load(&map->retired) != NULL || map->spare != NULL || wf_cmap_count(map) != 9)
        fail("retired reserve release retained storage or changed entries", wf_cmap_count(map), 9);
    for (unsigned char key = 0; key < 9; key++) {
        const uint64_t *slot = test_read_entry(a, &key, 1, &entry);
        if (*slot != (uint64_t)key + 1)
            fail("retired reserve release lost an entry", *slot, (uint64_t)key + 1);
        wf_cmap_unread_entry(a, &entry);
    }
    wf_cmap_destroy(map);
}

/* A release neither helps a move still under way nor reclaims a completed
 * move while a read still publishes its old table. Once that read exits,
 * the next release collects the table without another map operation. */
static void reserves_keep_active_tables(void) {
    wf_cmap *map = wf_cmap_create_entries(8, 8, 1);
    wf_cmap_user *u = wf_cmap_user_at(map, 0);
    wf_cmap_entry entry;
    test_read_entry(u, (const unsigned char *)"missing", 7, &entry);
    table *old = atomic_load(&map->current);
    uint64_t bytes = test_granted((size_t)old->capacity * sizeof(cell)) + test_granted(sizeof *old);
    start_move(map, old);
    table *next = atomic_load(&old->next);
    if (next == NULL)
        fail("active reserve test did not start a move", 0, 1);
    int64_t before = atomic_load(&pool_bytes_out) + atomic_load(&mapped_bytes_out);
    uint64_t freed = wf_cmap_release_reserve(map);
    if (freed != 0 || atomic_load(&map->current) != old || atomic_load(&old->next) != next)
        fail("reserve release helped an active move", freed, 0);
    finish_move(map, old);
    freed = wf_cmap_release_reserve(map);
    if (freed != 0 || atomic_load(&map->retired) != old ||
        atomic_load(&pool_bytes_out) + atomic_load(&mapped_bytes_out) != before)
        fail("reserve release collected an active reader's table", freed, 0);
    wf_cmap_unread_entry(u, &entry);
    freed = wf_cmap_release_reserve(map);
    int64_t after = atomic_load(&pool_bytes_out) + atomic_load(&mapped_bytes_out);
    if (freed != bytes || freed != (uint64_t)(before - after) || atomic_load(&map->retired) != NULL)
        fail("reserve release did not collect after its reader exited", freed, bytes);
    wf_cmap_destroy(map);
}

/* A miss leaves a publication without a counted cell reader, so a move
 * can finish while the statement can still use the old array. Check the
 * array through retirement, the end of each statement and a same-size
 * move that uses the spare. */
static void reserve_cell_addresses(int mapped, int read_spare) {
    uint64_t hint = mapped ? HUGE_BYTES / (2 * sizeof(cell)) : 1;
    wf_cmap *map = wf_cmap_create_entries(8, 8, hint);
    table *old = atomic_load(&map->current);
    uint64_t capacity = old->capacity;
    cell *cells = old->cells;
    size_t bytes = capacity * sizeof(*cells);
    if ((bytes >= HUGE_BYTES) != mapped)
        fail("reserve address test used the wrong allocator", bytes, mapped);

    wf_cmap_entry reads[2];
    for (unsigned i = 0; i < 2; i++) {
        test_read_entry(wf_cmap_user_at(map, i), (const unsigned char *)"missing", 7, &reads[i]);
        if (reads[i].table != old || reads[i].cell != NULL)
            fail("reserve address test did not publish the old table on a miss", i, 0);
    }
    start_move_for(map, old, capacity / 4);
    finish_move(map, old);
    table *current = atomic_load(&map->current);
    if (current == old || current->capacity != capacity)
        fail("reserve address test did not move to the same size", current->capacity, capacity);

    for (unsigned i = 0; i < 2; i++) {
        reclaim(map);
        if (atomic_load(&map->retired) != old || map->spare != NULL)
            fail("reclaim did not protect the remaining old reader", i, mapped);
#ifdef CHECK_CELL_ADDRESSES
        if (__asan_region_is_poisoned(cells, bytes) != NULL)
            fail("an old reader's cells are poisoned", i, mapped);
#endif
        if (atomic_load(&cells[0].key) != EMPTY)
            fail("an old reader did not see the empty cell", i, mapped);
        wf_cmap_unread_entry(wf_cmap_user_at(map, i), &reads[i]);
    }
    reclaim(map);
    if (atomic_load(&map->retired) != NULL || map->spare != cells || map->spare_capacity != capacity)
        fail("reclaim did not keep the last reader's cells as the spare", capacity, mapped);
    if (read_spare) {
        /* The allocation is still owned by the map. Run this access in
         * its own test process so an ASan report can be checked by name. */
        printf("concurrent-map-test: spare cell read returned %llu\n",
               (unsigned long long)atomic_load(&cells[0].key));
        wf_cmap_destroy(map);
        return;
    }
#ifdef CHECK_CELL_ADDRESSES
    if (!__asan_address_is_poisoned(cells) || !__asan_address_is_poisoned((unsigned char *)cells + bytes - 1))
        fail("reclaimed spare cells are still addressable", bytes, mapped);
#endif

    start_move_for(map, current, capacity / 4);
    finish_move(map, current);
    table *reused = atomic_load(&map->current);
    if (reused == current || reused->cells != cells || map->spare != NULL)
        fail("the second move did not reuse the spare cells", capacity, mapped);
#ifdef CHECK_CELL_ADDRESSES
    if (__asan_region_is_poisoned(cells, bytes) != NULL)
        fail("reused spare cells are still poisoned", bytes, mapped);
#endif
    wf_cmap_user *user = wf_cmap_user_at(map, 0);
    if (test_read_entry(user, (const unsigned char *)"missing", 7, &reads[0]) != map->none ||
        reads[0].table != reused)
        fail("a read after reuse did not use the new current table", capacity, mapped);
    wf_cmap_unread_entry(user, &reads[0]);
    wf_cmap_destroy(map);
}

static void entry_node_addresses(int read_returned) {
    wf_cmap *map = wf_cmap_create_entries(16, 8, 0);
    wf_cmap_user *user = wf_cmap_user_at(map, 0);
    const unsigned char key[] = "entry";
    wf_cmap_entry entry;
    uint64_t *slot = test_lock_entry(user, key, sizeof key - 1, 0, &entry);
    slot[0] = 9;
    wf_cmap_unlock_entry(user, &entry, 1);

    wf_cmap_entry reader;
    const uint64_t *reading = test_read_entry(wf_cmap_user_at(map, 1), key, sizeof key - 1, &reader);
    if (reading != slot || reading[0] != 9)
        fail("live entry reader lost its slot", reading[0], 9);
    wf_cmap_unread_entry(wf_cmap_user_at(map, 1), &reader);

    slot = test_lock_entry(user, key, sizeof key - 1, 0, &entry);
    wf_cmap_unlock_entry(user, &entry, 0);
    if (read_returned) {
        printf("concurrent-map-test: returned entry read %llu\n",
               (unsigned long long)*(volatile uint64_t *)slot);
    } else {
        uint64_t *reused = test_lock_entry(user, key, sizeof key - 1, 0, &entry);
        if (reused != slot || reused[0] != 0 || reused[1] != 0)
            fail("a returned entry slot was not cleared and reused", reused[0], reused[1]);
        wf_cmap_unlock_entry(user, &entry, 0);
    }
    wf_cmap_destroy(map);
}

/* A whole hold protects all retired tables even without a matching user
 * publication. Inject a second nonzero gate value as well: checking only
 * gate == 1 would not implement the gate's closed/nonzero contract. */
static void reserves_keep_whole_tables(void) {
    wf_cmap *map = wf_cmap_create_entries(8, 8, 1);
    wf_cmap_user *u = wf_cmap_user_at(map, 0);
    test_hold(u);
    table *old = atomic_load(&map->current);
    uint64_t bytes = test_granted((size_t)old->capacity * sizeof(cell)) + test_granted(sizeof *old);
    start_move(map, old);
    finish_move(map, old);
    if (atomic_load(&u->in) != 0 || atomic_load(&u->active) != 0)
        fail("whole reserve test unexpectedly published a table or became active", atomic_load(&u->in),
             atomic_load(&u->active));
    int64_t before = atomic_load(&pool_bytes_out) + atomic_load(&mapped_bytes_out);
    for (int closed = 1; closed <= 2; closed++) {
        atomic_store_explicit(&map->gate, closed, memory_order_seq_cst);
        uint64_t freed = wf_cmap_release_reserve(map);
        if (freed != 0 || atomic_load(&map->retired) != old ||
            atomic_load(&pool_bytes_out) + atomic_load(&mapped_bytes_out) != before)
            fail("reserve release collected behind a closed whole gate", freed, (uint64_t)closed);
    }
    wf_cmap_unhold(u);
    uint64_t freed = wf_cmap_release_reserve(map);
    int64_t after = atomic_load(&pool_bytes_out) + atomic_load(&mapped_bytes_out);
    if (freed != bytes || freed != (uint64_t)(before - after) || atomic_load(&map->retired) != NULL)
        fail("reserve release did not collect after the whole gate opened", freed, bytes);
    wf_cmap_destroy(map);
}

/* Word-map users have no keyed activity mark: enter/leave, rather than
 * statement completion, bounds the lifetime of their publication. */
static void reserves_keep_word_tables(void) {
    wf_cmap *map = wf_cmap_create(1);
    wf_cmap_user *u = wf_cmap_enter(map);
    uint64_t value;
    wf_cmap_get(u, key_of(0), &value);
    table *old = atomic_load(&map->current);
    uint64_t bytes = test_granted((size_t)old->capacity * sizeof(cell)) + test_granted(sizeof *old);
    if (atomic_load(&u->in) != (uintptr_t)old || atomic_load(&u->active) != 0)
        fail("word reserve test lacks an inactive publication", atomic_load(&u->in) == (uintptr_t)old,
             atomic_load(&u->active));
    start_move(map, old);
    finish_move(map, old);
    int64_t before = atomic_load(&pool_bytes_out) + atomic_load(&mapped_bytes_out);
    uint64_t freed = wf_cmap_release_reserve(map);
    if (freed != 0 || atomic_load(&map->retired) != old ||
        atomic_load(&pool_bytes_out) + atomic_load(&mapped_bytes_out) != before)
        fail("reserve release collected a word user's published table", freed, 0);
    wf_cmap_leave(u);
    freed = wf_cmap_release_reserve(map);
    int64_t after = atomic_load(&pool_bytes_out) + atomic_load(&mapped_bytes_out);
    if (freed != bytes || freed != (uint64_t)(before - after) || atomic_load(&map->retired) != NULL)
        fail("reserve release did not collect after the word user left", freed, bytes);
    wf_cmap_destroy(map);
}

/* A map's reserve, the cells it keeps for the next move of their size, goes
 * on request: the release answers its bytes and changes no entry, a second
 * answers 0, one made while the map's own lock is held answers 0 and leaves
 * the reserve, and the map moves as before after a release. */
static void reserves_release_on_request(void) {
    wf_cmap *map = wf_cmap_create(1);
    wf_cmap_user *user = wf_cmap_enter(map);
    uint64_t got = 0;
    for (uint64_t k = 0; k < 20000; k++)
        wf_cmap_insert(user, key_of(k), k);
    uint64_t next = 20000;
    for (; map->spare == NULL && next < 420000; next++) {
        wf_cmap_remove(user, key_of(next - 20000));
        wf_cmap_insert(user, key_of(next), next);
    }
    if (map->spare == NULL)
        fail("a steady map never kept a reserve (keys inserted)", next, 0);
    uint64_t bytes = map->spare_capacity * sizeof(cell);
    if (bytes < 2u * 1024u * 1024u) bytes = test_granted((size_t)bytes);
    atomic_store(&map->lock, 1);
    uint64_t locked = wf_cmap_release_reserve(map);
    if (locked != 0 || map->spare == NULL)
        fail("a release while the map's lock was held took the reserve (freed, kept)", locked, map->spare != NULL);
    atomic_store(&map->lock, 0);
    int64_t before = atomic_load(&pool_bytes_out) + atomic_load(&mapped_bytes_out);
    uint64_t freed = wf_cmap_release_reserve(map);
    if (freed != bytes || map->spare != NULL)
        fail("a release did not free the reserve (freed, reserve bytes)", freed, bytes);
    int64_t after = atomic_load(&pool_bytes_out) + atomic_load(&mapped_bytes_out);
    if (freed != (uint64_t)(before - after))
        fail("spare release disagrees with heap drop", freed, (uint64_t)(before - after));
    uint64_t again = wf_cmap_release_reserve(map);
    if (again != 0)
        fail("a second release freed bytes (freed, expected)", again, 0);
    if (wf_cmap_count(map) != 20000)
        fail("a release changed the count (count, expected)", wf_cmap_count(map), 20000);
    if (!wf_cmap_get(user, key_of(next - 1), &got) || got != next - 1)
        fail("a release lost an entry (value, expected)", got, next - 1);
    for (uint64_t end = next + 200000; next < end; next++) {
        wf_cmap_remove(user, key_of(next - 20000));
        wf_cmap_insert(user, key_of(next), next);
    }
    if (wf_cmap_count(map) != 20000)
        fail("churn after a release lost or gained keys (count, expected)", wf_cmap_count(map), 20000);
    wf_cmap_leave(user);
    wf_cmap_destroy(map);
}

static _Atomic int releasing_stop;
static _Atomic uint64_t released_bytes;

static void *release_reserves(void *arg) {
    wf_cmap **maps = (wf_cmap **)arg;
    while (!atomic_load(&releasing_stop)) {
        uint64_t freed = wf_cmap_release_reserve(maps[0]) + wf_cmap_release_reserve(maps[1]);
        atomic_fetch_add(&released_bytes, freed);
    }
    return NULL;
}

/* A release needs no statement, so it can meet a swap, which only needs no
 * statement inside either map: each reserve moves with its map or is
 * released, never both, so destroying both maps frees each array once.
 * The releasing thread is not left to meet a swap by luck of the scheduler:
 * the swaps go on past their 2,000 rounds until a release has freed bytes.
 * Whether a release falls inside a swap is still the scheduler's, which is
 * why reserves_refused_inside_a_swap puts one there; this run is the race
 * itself under ASan and under TSan (map-sanitizers.yml), where a swap without
 * its locks failed it in 5 of 5 runs under each, on both hosted platforms
 * (research/experiments/map-test-overlap). */
static void reserves_release_beside_swaps(void) {
    wf_cmap *maps[2] = {wf_cmap_create(1), wf_cmap_create(1)};
    wf_cmap_user *users[2] = {wf_cmap_enter(maps[0]), wf_cmap_enter(maps[1])};
    uint64_t next[2] = {0, 1000000};
    for (int m = 0; m < 2; m++)
        for (uint64_t k = 0; k < 64; k++, next[m]++)
            wf_cmap_insert(users[m], key_of(next[m]), next[m]);
    atomic_store(&releasing_stop, 0);
    atomic_store(&released_bytes, 0);
    pthread_t releaser;
    pthread_create(&releaser, NULL, release_reserves, maps);
    owed_since since = {0};
    for (unsigned round = 0;
         round < 2000 || owed(&released_bytes, 1, &since, "no release met a reserve beside the swaps (rounds)");
         round++) {
        for (int m = 0; m < 2; m++)
            for (unsigned step = 0; step < 16; step++, next[m]++) {
                wf_cmap_remove(users[m], key_of(next[m] - 64));
                wf_cmap_insert(users[m], key_of(next[m]), next[m]);
            }
        wf_cmap_swap(maps[0], maps[1], VALUE_TAG);
        wf_cmap_swap(maps[0], maps[1], VALUE_TAG);
    }
    atomic_store(&releasing_stop, 1);
    pthread_join(releaser, NULL);
    for (int m = 0; m < 2; m++)
        if (wf_cmap_count(maps[m]) != 64)
            fail("a map lost or gained keys beside releases and swaps (count, expected)", wf_cmap_count(maps[m]), 64);
    for (int m = 0; m < 2; m++) {
        wf_cmap_leave(users[m]);
        wf_cmap_destroy(maps[m]);
    }
}

/* What the release inside the swap freed. */
static uint64_t freed_inside_swap;

static void release_inside_swap(struct wf_cmap *a, struct wf_cmap *b) {
    freed_inside_swap = wf_cmap_release_reserve(a) + wf_cmap_release_reserve(b);
}

/* A release that meets a swap, which holds both maps' locks from before it
 * exchanges anything, is refused, and each reserve is still there after the
 * swap, in the map it moved to. The release is made from inside the swap,
 * on its thread, so the two overlap on every run. Each map is given a spare
 * of its table's size to release; a zero inside the swap then means the
 * release was refused, and a release after it frees what the swap left. */
static void reserves_refused_inside_a_swap(void) {
    wf_cmap *maps[2] = {wf_cmap_create(1), wf_cmap_create(1)};
    for (int m = 0; m < 2; m++) {
        uint64_t capacity = atomic_load(&maps[m]->current)->capacity;
        maps[m]->spare = new_cells(capacity);
        maps[m]->spare_capacity = capacity;
    }
    freed_inside_swap = 0;
    at_swap = release_inside_swap;
    wf_cmap_swap(maps[0], maps[1], VALUE_TAG);
    at_swap = NULL;
    if (freed_inside_swap != 0)
        fail("a release inside a swap freed a reserve (bytes)", freed_inside_swap, 0);
    for (int m = 0; m < 2; m++)
        if (wf_cmap_release_reserve(maps[m]) == 0)
            fail("a swap did not leave a map its reserve (map)", (uint64_t)m, 0);
    for (int m = 0; m < 2; m++)
        wf_cmap_destroy(maps[m]);
}

/* What a swap's hook saw of the two maps it was given: how often it ran,
 * which maps, whether each map's lock was taken, and whether each still had
 * the table it had before the swap. */
static struct {
    unsigned calls;
    struct wf_cmap *a, *b;
    int locked_a, locked_b, whole_a, whole_b;
} swap_seen;
static table *tables_before[2];

static void note_swap(struct wf_cmap *a, struct wf_cmap *b) {
    swap_seen.calls++;
    swap_seen.a = a;
    swap_seen.b = b;
    swap_seen.locked_a = atomic_load(&a->lock) != 0;
    swap_seen.locked_b = atomic_load(&b->lock) != 0;
    swap_seen.whole_a = atomic_load(&a->current) == tables_before[0];
    swap_seen.whole_b = atomic_load(&b->current) == tables_before[1];
}

/* The swap's hook is where the swap's own text puts it: once per swap, with
 * the maps the swap was given, after the swap holds both maps' locks (the
 * one lock of a map swapped with itself) and before it exchanges anything,
 * and the locks are let go again at the end. The text is the comment above
 * wf_cmap_swap and the hook's own comment. */
static void swap_hook_runs_once_under_the_locks(void) {
    wf_cmap *maps[2] = {wf_cmap_create(1), wf_cmap_create(1)};
    wf_cmap_user *user = wf_cmap_enter(maps[0]);
    wf_cmap_insert(user, key_of(1), 1);
    wf_cmap_leave(user);
    for (int pair = 0; pair < 2; pair++) {
        wf_cmap *a = maps[0], *b = pair == 0 ? maps[1] : maps[0];
        memset(&swap_seen, 0, sizeof swap_seen);
        tables_before[0] = atomic_load(&a->current);
        tables_before[1] = atomic_load(&b->current);
        at_swap = note_swap;
        wf_cmap_swap(a, b, VALUE_TAG);
        at_swap = NULL;
        if (swap_seen.calls != 1)
            fail("a swap did not run its hook once (pair, calls)", (uint64_t)pair, swap_seen.calls);
        if (swap_seen.a != a || swap_seen.b != b)
            fail("a swap's hook was not given the swap's maps (pair, calls)", (uint64_t)pair, swap_seen.calls);
        if (!swap_seen.locked_a || !swap_seen.locked_b)
            fail("a swap's hook ran without a map's lock (pair, first map locked)", (uint64_t)pair, (uint64_t)swap_seen.locked_a);
        if (!swap_seen.whole_a || !swap_seen.whole_b)
            fail("a swap's hook ran after the exchange began (pair, first map unchanged)", (uint64_t)pair, (uint64_t)swap_seen.whole_a);
        if (atomic_load(&a->lock) != 0 || atomic_load(&b->lock) != 0)
            fail("a swap did not let its locks go (pair, lock)", (uint64_t)pair, atomic_load(&a->lock));
        if (pair == 0 && (atomic_load(&maps[0]->current) != tables_before[1] || atomic_load(&maps[1]->current) != tables_before[0]))
            fail("a swap with a hook did not exchange the tables (pair, 0)", (uint64_t)pair, 0);
    }
    for (int m = 0; m < 2; m++)
        wf_cmap_destroy(maps[m]);
}

/* A map swapped with itself is locked once, so a release inside that swap
 * is refused too, and the reserve is still there after it. */
static void reserves_refused_inside_a_self_swap(void) {
    wf_cmap *map = wf_cmap_create(1);
    uint64_t capacity = atomic_load(&map->current)->capacity;
    map->spare = new_cells(capacity);
    map->spare_capacity = capacity;
    freed_inside_swap = 0;
    at_swap = release_inside_swap;
    wf_cmap_swap(map, map, VALUE_TAG);
    at_swap = NULL;
    if (freed_inside_swap != 0)
        fail("a release inside a swap of a map with itself freed a reserve (bytes)", freed_inside_swap, 0);
    if (wf_cmap_release_reserve(map) == 0)
        fail("a swap of a map with itself did not leave its reserve (bytes)", 0, 0);
    wf_cmap_destroy(map);
}

/* What the child of owed_is_bounded does: its first wait began `ago` seconds
 * before, on the monotonic clock, and the other thread never acts. It
 * returns 7 if every one of 4096 calls answered that it still owes. */
static int owed_child(unsigned ago) {
    dup2(2, 1);
    _Atomic uint64_t seen = 0;
    owed_since since = {1, {0, 0}};
    clock_gettime(CLOCK_MONOTONIC, &since.start);
    since.start.tv_sec -= (time_t)ago;
    for (unsigned i = 0; i < 4096; i++)
        if (!owed(&seen, 1, &since, "owed test: the other thread never acted"))
            return 3;
    return 7;
}

/* The wait that a thread owes another thread's act (owed): it is over the
 * moment the act is counted, whatever the clock says; it asks again while the
 * act is missing and the wait is younger than 10 s; and once the wait is 10 s
 * old it ends the test with the thread's own message, which a test of the
 * loops cannot show without waiting 10 s. The wait's start is set back in the
 * child instead; the bound is the one the comment above owed gives. */
static void owed_is_bounded(void) {
    _Atomic uint64_t seen = 1;
    owed_since fresh = {0};
    if (owed(&seen, 1, &fresh, "unused") != 0 || fresh.calls != 0)
        fail("a wait for an act already made asked again or started its clock (answer, calls)", fresh.calls, 0);
    seen = 0;
    owed_since waiting = {0};
    for (unsigned i = 0; i < 3000; i++)
        if (owed(&seen, 1, &waiting, "unused") != 1)
            fail("a wait for an act not yet made ended (call)", i, 0);
    if (waiting.start.tv_sec == 0 && waiting.start.tv_nsec == 0)
        fail("a wait for an act did not start its clock (calls)", waiting.calls, 0);
    waiting.start.tv_sec -= 3600;
    waiting.calls = 1023;
    seen = 1;
    if (owed(&seen, 1, &waiting, "unused") != 0)
        fail("a wait for an act made late asked again (answer)", 1, 0);
    char report[512];
    int status = child_status(owed_child, 11, report, sizeof report);
    if (!WIFEXITED(status) || WEXITSTATUS(status) != 1)
        fail("a wait 11 s old for an act did not end the test with exit status 1 (signal or status + 1000)",
             WIFSIGNALED(status) ? (unsigned)WTERMSIG(status) : 1000u + (unsigned)WEXITSTATUS(status), 0);
    if (strstr(report, "owed test: the other thread never acted (0, 1)") == NULL)
        fail("a wait that ended did not give its message with the counts (report length)", strlen(report), 0);
    status = child_status(owed_child, 10, report, sizeof report);
    if (!WIFEXITED(status) || WEXITSTATUS(status) != 1)
        fail("a wait 10 s old for an act did not end the test with exit status 1 (signal or status + 1000)",
             WIFSIGNALED(status) ? (unsigned)WTERMSIG(status) : 1000u + (unsigned)WEXITSTATUS(status), 0);
    status = child_status(owed_child, 5, report, sizeof report);
    if (!WIFEXITED(status) || WEXITSTATUS(status) != 7)
        fail("a wait 5 s old for an act ended or was killed (signal or status + 1000)",
             WIFSIGNALED(status) ? (unsigned)WTERMSIG(status) : 1000u + (unsigned)WEXITSTATUS(status), 0);
}

/* A clear under a whole hold empties the map at once, its own entries
 * included, keeps what the statement writes after it, and hands the old
 * entries to their release only once the hold is given up, leaking no
 * block. */
static void maps_clear(void) {
    wf_cmap_key_set_drop_spare();
    int64_t before = atomic_load(&blocks_out);
    wf_cmap *map = wf_cmap_create_entries(8, 8, 1);
    unsigned char bytes[16];
    for (uint64_t k = 0; k < 100; k++)
        put_counted(map, 0, k, k + 1);
    cleared_runs = 0;
    cleared_entries = 0;
    cleared_sum = 0;
    clear_source = map;
    wf_cmap_holding hold;
    wf__table_hold_begin(&hold, map);
    wf__table_hold_whole(&hold);
    test_table_hold_take(&hold);
    *(uint64_t *)wf__table_held_entry(map, bytes, counted_key(200, bytes), 1) = 7;
    *(uint64_t *)wf__table_held_entry(map, bytes, counted_key(5, bytes), 1) = 0;
    wf__keyed_table_clear(map, VALUE_TAG, release_cleared);
    if (wf__keyed_table_count(map, VALUE_TAG) != 0 || wf__table_held_entry(map, bytes, counted_key(3, bytes), 0) != NULL ||
        wf__table_held_entry(map, bytes, counted_key(200, bytes), 0) != NULL)
        fail("a clear left entries in the map (count)", wf__keyed_table_count(map, VALUE_TAG), 0);
    *(uint64_t *)wf__table_held_entry(map, bytes, counted_key(300, bytes), 1) = 9;
    wf__keyed_table_clear(map, VALUE_TAG, release_cleared);
    *(uint64_t *)wf__table_held_entry(map, bytes, counted_key(400, bytes), 1) = 11;
    if (cleared_runs != 0)
        fail("a clear released entries under the hold (runs)", cleared_runs, 0);
    wf__table_hold_release(&hold, VALUE_TAG);
    if (cleared_runs != 2 || cleared_entries != 101 || cleared_sum != 5050 - 6 + 7 + 9)
        fail("the clears' entries were not released once each (entries, sum)", cleared_entries, cleared_sum);
    if (wf_cmap_count(map) != 1 || counted_value(map, 400) != 11 || counted_value(map, 3) != 0)
        fail("a write after a clear was not kept (count, value)", wf_cmap_count(map), counted_value(map, 400));
    wf_cmap_destroy(map);
    wf_cmap_key_set_drop_spare();
    if (atomic_load(&blocks_out) != before)
        fail("clears leaked blocks (out, before)", atomic_load(&blocks_out), before);
}

/* Empty maps finish at once, and a sparse map fits in a step of its count.
 * Distinct homes in the upper half, before the last cell, keep the old cell
 * budget from reaching any key in either hash build and leave homes after
 * the last key, while a small step still stops at a key. */
static void scans_sparse(void) {
    enum { KEYS = 5 };
    wf_cmap *map = wf_cmap_create_entries(8, 8, 1u << 17);
    wf_cmap_holding hold;
    wf__table_hold_begin(&hold, map);
    wf__table_hold_whole(&hold);
    test_table_hold_take(&hold);
    wf_key_set set;
    wf__key_set_new(&set, 4);
    uint64_t step = wf__keyed_table_scan(map, 0, 10, &set, VALUE_TAG);
    if (step != 0 || set.len != 0)
        fail("an empty sparse map did not finish its scan (next, keys)", step, set.len);
    wf__key_set_free(set.store);
    wf__table_hold_release(&hold, VALUE_TAG);

    table *index = atomic_load(&map->current);
    uint64_t chosen[KEYS], homes[KEYS], added = 0;
    unsigned char bytes[16];
    for (uint64_t k = 0; added < KEYS; k++) {
        uint64_t length = counted_key(k, bytes);
        uint64_t home = start_of(index, tag_of(bytes, length));
        if (home < index->capacity / 2 || home == index->capacity - 1)
            continue;
        uint64_t i = 0;
        while (i < added && homes[i] != home)
            i++;
        if (i != added)
            continue;
        chosen[added] = k;
        homes[added++] = home;
        put_counted(map, 0, k, k + 1);
    }
    wf__table_hold_begin(&hold, map);
    wf__table_hold_whole(&hold);
    test_table_hold_take(&hold);
    wf__key_set_new(&set, 4);
    step = wf__keyed_table_scan(map, 0, KEYS, &set, VALUE_TAG);
    uint64_t seen = 0;
    for (uint64_t i = 0; i < set.len; i++) {
        uint64_t length;
        const unsigned char *key = wf_cmap_key_set_key(&set, i, &length);
        if (length == 12)
            for (uint64_t j = 0; j < KEYS; j++)
                if (counted_of(key) == chosen[j])
                    seen |= 1ull << j;
    }
    if (step != 0 || set.len != KEYS || seen != (1ull << KEYS) - 1)
        fail("a sparse scan did not finish with every key (next, keys)", step, set.len);
    wf__key_set_free(set.store);

    wf__key_set_new(&set, 4);
    step = wf__keyed_table_scan(map, 0, 1, &set, VALUE_TAG);
    if (step == 0 || set.len != 1)
        fail("a sparse scan did not stop at its first key (next, keys)", step, set.len);
    wf__key_set_free(set.store);

    clear_source = map;
    cleared_runs = 0;
    cleared_entries = 0;
    cleared_sum = 0;
    wf__keyed_table_clear(map, VALUE_TAG, release_cleared);
    wf__key_set_new(&set, 4);
    step = wf__keyed_table_scan(map, 0, 10, &set, VALUE_TAG);
    if (step != 0 || set.len != 0)
        fail("a cleared map did not finish its scan (next, keys)", step, set.len);
    wf__key_set_free(set.store);
    wf__table_hold_release(&hold, VALUE_TAG);
    wf_cmap_destroy(map);
    wf_cmap_key_set_drop_spare();
}

/* A hold's keys are the node's bytes from its take on: the statement may
 * change the bytes it named a key by, and a move under the whole hold
 * finds the entry again by the node's. */
static void holds_keep_their_bytes(void) {
    wf_cmap *map = wf_cmap_create_entries(8, 8, 1);
    unsigned char name[16], bytes[16];
    wf_cmap_holding hold;
    wf__table_hold_begin(&hold, map);
    wf__table_hold_whole(&hold);
    wf__table_hold_key(&hold, name, counted_key(1, name));
    test_table_hold_take(&hold);
    *(uint64_t *)wf__table_hold_slot(&hold, 0) = 5;
    counted_key(2, name);
    for (uint64_t k = 10; k < 400; k++)
        *(uint64_t *)wf__table_held_entry(map, bytes, counted_key(k, bytes), 1) = k;
    if (*(uint64_t *)wf__table_hold_slot(&hold, 0) != 5)
        fail("a held entry lost its value across a move", *(uint64_t *)wf__table_hold_slot(&hold, 0), 5);
    wf__table_hold_release(&hold, VALUE_TAG);
    if (counted_value(map, 1) != 5 || counted_value(map, 2) != 0 || wf_cmap_count(map) != 391)
        fail("a held entry is not under its own key after a move (value, count)", counted_value(map, 1),
             wf_cmap_count(map));
    wf_cmap_destroy(map);
}

/* A second driver inserts the very key an absent statement observed, or
 * updates its present payload through the new exclusive-existing path. */
typedef struct {
    wf_cmap *map;
    uint32_t flags;
    _Atomic int done;
    int upgraded;
} present_racer;

static void *present_race(void *argument) {
    present_racer *race = argument;
    test_driver = 1;
    wf_table_entry entry;
    uint64_t *slot = test_table_entry(race->map, (const unsigned char *)"key", 3, race->flags, &entry);
    race->upgraded = entry.inner.upgraded != 0;
    slot[0] = 1;
    slot[1] += 1;
    wf__table_unlock_entry(&entry, 1);
    atomic_store(&race->done, 1);
    return NULL;
}

static void entries_noninserting(void) {
    test_driver = 0;
    wf_cmap *map = wf_cmap_create_entries(16, 8, 0);
    wf_cmap_user *u = wf_cmap_user_at(map, 0);
    wf_table_entry entry;
    uint64_t allocations_before = atomic_load(&allocations);
    int64_t used, live;
    uint64_t *slot = test_table_entry(map, (const unsigned char *)"key", 3, 4, &entry);
    totals(map, &used, &live);
    if (slot != map->none || slot[0] != 0 || entry.inner.cell != NULL || used != 0 || live != 0 ||
        u->chunks != NULL || u->cursor != NULL || u->room != 0 || atomic_load(&allocations) != allocations_before)
        fail("non-inserting miss claimed a cell or allocated a node", (uint64_t)used, (uint64_t)live);
    table *t = atomic_load(&map->current);
    for (uint64_t i = 0; i < t->capacity; i++)
        if (atomic_load(&t->cells[i].key) != EMPTY)
            fail("non-inserting miss changed a cell", i, 0);
    present_racer race = {.map = map, .flags = 0};
    pthread_t thread;
    if (pthread_create(&thread, NULL, present_race, &race) != 0) abort();
    pthread_join(thread, NULL); /* insertion must finish before the miss releases */
    if (slot[0] != 0) fail("insertion changed shared None", slot[0], 0);
    map->watch.count = 1;
    uint64_t wakes = atomic_load(&written_calls);
    wf__table_unlock_entry(&entry, 0);
    if (atomic_load(&written_calls) != wakes)
        fail("non-inserting miss reported a map write", atomic_load(&written_calls), wakes);
    map->watch.count = 0;
    slot = test_table_entry(map, (const unsigned char *)"key", 3, 4, &entry);
    if (slot == map->none || slot[0] != 1 || slot[1] != 1 || entry.inner.cell == NULL ||
        !(atomic_load(&((cell *)entry.inner.cell)->key) & LOCKED))
        fail("non-inserting hit lost insertion or lacks exclusive lock", slot[0], slot[1]);
    slot[1] = 7;
    wf__table_unlock_entry(&entry, 1);
    const uint64_t *read = test_table_entry(map, (const unsigned char *)"key", 3, 1, &entry);
    if (read[1] != 7 || wf_cmap_count(map) != 1)
        fail("non-inserting update was not retained", read[1], wf_cmap_count(map));
    wf__table_unlock_entry(&entry, 1);

    /* Exhausted patience must upgrade, wait for the old holder, then update. */
    slot = test_table_entry(map, (const unsigned char *)"key", 3, 0, &entry);
    patience[1] = 0;
    atomic_store(&closed_seen[1], 0);
    race.flags = 4;
    atomic_store(&race.done, 0);
    if (pthread_create(&thread, NULL, present_race, &race) != 0) abort();
    while (!atomic_load(&closed_seen[1])) sched_yield();
    if (atomic_load(&race.done)) fail("non-inserting writer passed a locked hit", 0, 0);
    wf__table_unlock_entry(&entry, 1);
    pthread_join(thread, NULL);
    if (!race.upgraded) fail("non-inserting writer did not upgrade after impatience", 0, 0);
    set_patience(PATIENCE, PATIENCE);

    /* A miss beside another target holds absence until release. */
    slot = test_table_entry(map, (const unsigned char *)"absent", 6, 6, &entry);
    if (slot != map->none || !entry.inner.upgraded || !wf_cmap_holds_whole(map))
        fail("non-inserting multi-target miss did not stabilize absence", 0, 0);
    race.flags = 0;
    atomic_store(&race.done, 0);
    if (pthread_create(&thread, NULL, present_race, &race) != 0) abort();
    wait_for_queue(map, 2, "a writer never waited for a stable absence hold");
    if (atomic_load(&race.done)) fail("writer passed stable absence hold", 0, 0);
    wf__table_unlock_entry(&entry, 0);
    pthread_join(thread, NULL);
    if (wf_cmap_holds_whole(map)) fail("miss release retained whole hold", 0, 0);

    /* An enclosing whole hold remains owned by its caller, hit or miss. */
    test_hold(u);
    slot = test_table_entry(map, (const unsigned char *)"absent", 6, 6, &entry);
    if (slot != map->none || entry.inner.upgraded || entry.inner.marked != NULL)
        fail("held miss acquired another whole hold", 0, 0);
    wf__table_unlock_entry(&entry, 0);
    slot = test_table_entry(map, (const unsigned char *)"key", 3, 4, &entry);
    if (slot[1] != 9) fail("racing payload updates were lost", slot[1], 9);
    wf__table_unlock_entry(&entry, 1);
    if (!wf_cmap_holds_whole(map)) fail("entry release gave away enclosing whole hold", 0, 0);
    wf_cmap_unhold(u);
    wf_cmap_destroy(map);
}

/* PRE-2's requests outside the host pool: the exact mapping threshold,
 * live nodes rather than chunk capacity, reuse, and drain after the value
 * is released. Script moves to isolate a freed other-size table and
 * replaced and reused spare arrays without a second large insertion
 * workload. */
static void heap_accounting(void) {
    const int64_t mib = 1024 * 1024;
    int64_t before = atomic_load(&mapped_bytes_out);
    int64_t blocks_before = atomic_load(&blocks_out);
    wf_cmap *map = wf_cmap_create_entries(8, 8, 65536);
    wf_cmap_user *u = wf_cmap_user_at(map, 0);
    if (atomic_load(&mapped_bytes_out) != before + 2 * mib)
        fail("host cells are not counted by their requested bytes", atomic_load(&mapped_bytes_out) - before, 2 * mib);
    unsigned char key[3] = {1, 2, 3};
    for (unsigned round = 0; round < 2; round++) {
        wf_cmap_entry entry;
        uint64_t *slot = test_lock_entry(u, key, sizeof key, 0, &entry);
        *slot = 11;
        wf_cmap_unlock_entry(u, &entry, 1);
        if (atomic_load(&mapped_bytes_out) != before + 2 * mib + 32)
            fail("new or reused node counted chunk reserves", atomic_load(&mapped_bytes_out) - before, 2 * mib + 32);
        slot = test_lock_entry(u, key, sizeof key, 0, &entry);
        *slot = 0;
        wf_cmap_unlock_entry(u, &entry, 0);
        if (atomic_load(&mapped_bytes_out) != before + 2 * mib)
            fail("a free-list node is still counted", atomic_load(&mapped_bytes_out) - before, 2 * mib);
    }
    wf_cmap_entry entry;
    uint64_t *small = test_lock_entry(u, key, sizeof key, 0, &entry);
    *small = 11;
    wf_cmap_unlock_entry(u, &entry, 1);
    unsigned char long_key[600] = {0};
    uint64_t *large = test_lock_entry(u, long_key, sizeof long_key, 0, &entry);
    *large = 99;
    wf_cmap_unlock_entry(u, &entry, 1);
    if (atomic_load(&mapped_bytes_out) != before + 2 * mib + 32)
        fail("a pool node was also counted outside the pool", atomic_load(&mapped_bytes_out) - before, 2 * mib + 32);

    /* These direct move steps form one entry statement: unlike word-map
     * enter/leave users, an entry user's idle publication does not pin. */
    wf_cmap_user *marked;
    uint32_t stage = 0;
    if (enter_keyed(u, &marked, &stage, NULL))
        fail("a statement did not enter a map nothing holds", stage, 0);
    table *old = use_current(u);
    start_move_for(map, old, 65536);
    finish_move(map, old);
    reclaim(map);
    if (atomic_load(&mapped_bytes_out) != before + 6 * mib + 32 || map->spare != NULL)
        fail("a pinned retired table lost its accounting", atomic_load(&mapped_bytes_out) - before, 6 * mib + 32);
    /* The released 2 MiB table is not the current size, so it is freed
     * rather than kept as a spare; the same-size moves below keep one. */
    use_current(u);
    if (atomic_load(&mapped_bytes_out) != before + 4 * mib + 32 || map->spare != NULL)
        fail("a grown map's other-size table stayed counted (bytes, expected)", atomic_load(&mapped_bytes_out) - before, 4 * mib + 32);
    for (unsigned round = 0; round < 2; round++) {
        old = use_current(u);
        start_move_for(map, old, 65536);
        finish_move(map, old);
        use_current(u);
        if (atomic_load(&mapped_bytes_out) != before + 8 * mib + 32)
            fail("replacing or reusing a spare miscounted its request", atomic_load(&mapped_bytes_out) - before, 8 * mib + 32);
    }
    leave_keyed(map, marked);
    int64_t live_blocks = atomic_load(&blocks_out);
    for (uint64_t *slot; (slot = wf_cmap_drain(map)) != NULL;) {
        if (slot == small && atomic_load(&mapped_bytes_out) != before + 8 * mib + 32)
            fail("a draining node stopped counting before its value was released", atomic_load(&mapped_bytes_out) - before, 8 * mib + 32);
    }
    if (atomic_load(&mapped_bytes_out) != before + 8 * mib || atomic_load(&blocks_out) != live_blocks - 1)
        fail("draining did not release small and pool nodes once", atomic_load(&mapped_bytes_out) - before, 8 * mib);
    wf_cmap_destroy(map);
    if (atomic_load(&mapped_bytes_out) != before || atomic_load(&blocks_out) != blocks_before)
        fail("destroy leaked map storage", atomic_load(&mapped_bytes_out), before);

    /* Native slots with no owned payload need no caller-side drain. */
    map = wf_cmap_create_entries(8, 8, 1);
    u = wf_cmap_user_at(map, 0);
    small = test_lock_entry(u, key, sizeof key, 0, &entry);
    *small = 11;
    wf_cmap_unlock_entry(u, &entry, 1);
    large = test_lock_entry(u, long_key, sizeof long_key, 0, &entry);
    *large = 99;
    wf_cmap_unlock_entry(u, &entry, 1);
    wf_cmap_destroy(map);
    if (atomic_load(&mapped_bytes_out) != before || atomic_load(&blocks_out) != blocks_before)
        fail("direct destroy leaked small or pool nodes", atomic_load(&mapped_bytes_out), before);
}

/* Exclusive writes (wf_cmap_own_entry), on a map no statement holds or on one
 * held whole. A slot here is a 32-bit tag, 0 for None, and a value. */
enum { OWN_ALL = WF_CMAP_OWN_PASSED | WF_CMAP_OWN_UNKEPT };

static uint64_t *own(wf_cmap *map, uint64_t k, uint32_t access) {
    unsigned char bytes[16];
    return wf__map_own_entry(map, bytes, counted_key(k, bytes), access);
}

static uint64_t *own_read(wf_cmap *map, uint64_t k) {
    unsigned char bytes[16];
    return wf__table_held_entry(map, bytes, counted_key(k, bytes), 0);
}

static uint64_t own_count(wf_cmap *map) { return wf__keyed_table_count(map, 0, 4, 0); }

static void own_hold(wf_cmap_holding *hold, wf_cmap *map) {
    wf__table_hold_begin(hold, map);
    wf__table_hold_whole(hold);
    test_table_hold_take(hold);
}

static uint64_t own_nodes(wf_cmap *map) {
    int64_t used, live;
    totals(map, &used, &live);
    return (uint64_t)live;
}

/* References stay where they are while other keys are written and removed
 * and the index grows many times, one to an entry that is None meanwhile
 * included, and the count and scans see only what is Some. */
static void own_references_stay(int held) {
    wf_cmap *map = wf__map_new(16, 8, 1, 0, 4, 0);
    wf_cmap_holding hold;
    if (held) own_hold(&hold, map);
    uint64_t *kept = own(map, 1000000, WF_CMAP_OWN_KEEP | OWN_ALL);
    uint64_t *emptied = own(map, 1000001, WF_CMAP_OWN_KEEP | WF_CMAP_OWN_PASSED);
    kept[0] = 1;
    kept[1] = 5;
    emptied[0] = 1;
    /* The same entry through a passing access, which must not free it. */
    uint64_t *again = own(map, 1000001, WF_CMAP_OWN_PASSED);
    if (again != emptied) fail("one key had two exclusive slots", 0, 0);
    again[0] = 0;
    for (uint64_t k = 0; k < 5000; k++) {
        uint64_t *slot = own(map, k, WF_CMAP_OWN_PASSED);
        slot[0] = 1;
        slot[1] = k;
        if (k % 2 == 1) own(map, k, WF_CMAP_OWN_PASSED)[0] = 0;
    }
    if (kept[0] != 1 || kept[1] != 5 || own_read(map, 1000000) != kept || own_read(map, 1000001) != emptied)
        fail("an exclusive write moved a referenced entry", kept[0], kept[1]);
    if (own_count(map) != 2501)
        fail("a count under kept references was wrong", own_count(map), 2501);
    wf_key_set set;
    wf_cmap_key_set_new(&set, 0);
    if (wf__keyed_table_scan(map, 0, UINT64_MAX, &set, 0, 4, 0) != 0 || set.len != 2501)
        fail("a scan did not pass over exclusive None entries", set.len, 2501);
    wf_cmap_key_set_release(&set);
    emptied[0] = 1;
    emptied[1] = 6;
    (void)own(map, 0, OWN_ALL);
    if (own_count(map) != 2502 || own_read(map, 1000001)[1] != 6)
        fail("an entry filled again through its reference was lost", own_count(map), 2502);
    if (held) {
        uint64_t calls = atomic_load(&written_calls);
        map->watch.count = 1;
        wf__table_hold_release_written(&hold, 0, 4, 0);
        map->watch.count = 0;
        if (atomic_load(&written_calls) != calls + 1)
            fail("a whole hold's exclusive writes woke no guard", atomic_load(&written_calls), calls + 1);
    } else {
        wf__map_settle(map);
    }
    if (own_nodes(map) != 2502 || wf_cmap_count(map) != 2502)
        fail("a settled map kept a None entry", own_nodes(map), 2502);
    wf__keyed_table_free(map);
}

/* Narrowed hashes make every probe long, so that build writes fewer keys. */
#define OWN_KEYS (SHARED_HASHES ? 2000u : 20000u)

/* Distinct keys inserted and removed keep a bounded number of nodes and
 * bytes. */
static void own_churn(int held) {
    wf_cmap *map = wf__map_new(16, 8, 1, 0, 4, 0);
    wf_cmap_holding hold;
    if (held) own_hold(&hold, map);
    int64_t before = atomic_load(&pool_bytes_out) + atomic_load(&mapped_bytes_out);
    for (uint64_t k = 0; k < OWN_KEYS; k++) {
        own(map, k, OWN_ALL)[0] = 1;
        own(map, k, OWN_ALL)[0] = 0;
        if (own_nodes(map) > 2)
            fail("insert and remove churn kept nodes", own_nodes(map), k);
    }
    int64_t after = atomic_load(&pool_bytes_out) + atomic_load(&mapped_bytes_out);
    if (after - before > 65536)
        fail("insert and remove churn kept bytes", (uint64_t)(after - before), 65536);
    if (held) wf__table_hold_release(&hold, 0, 4, 0);
    wf__keyed_table_free(map);
}

/* A write looks at a bounded number of cells and listed nodes however many
 * keys were written before it. */
static void own_steps_are_bounded(int held) {
    wf_cmap *map = wf__map_new(16, 8, 1, 0, 4, 0);
    wf_cmap_holding hold;
    if (held) own_hold(&hold, map);
    own_steps = 0;
    for (uint64_t k = 0; k < OWN_KEYS; k++) {
        uint64_t *slot = own(map, k, OWN_ALL);
        slot[0] = 1;
        slot[1] = k;
    }
    if (!SHARED_HASHES && own_steps > OWN_KEYS * 16u)
        fail("exclusive writes looked through earlier keys", own_steps, OWN_KEYS * 16u);
    if (own_count(map) != OWN_KEYS)
        fail("exclusive writes lost keys", own_count(map), OWN_KEYS);
    if (held) wf__table_hold_release(&hold, 0, 4, 0);
    wf__keyed_table_free(map);
}

/* A set's keys each have an entry from the selection on, and stay until no
 * reference is kept. */
static void own_key_sets(void) {
    wf_cmap *map = wf__map_new(16, 8, 1, 0, 4, 0);
    wf_key_set set;
    wf_cmap_key_set_new(&set, 0);
    unsigned char bytes[16];
    for (uint64_t k = 0; k < 300; k++)
        wf_cmap_key_set_insert(&set, bytes, counted_key(k, bytes));
    wf__map_own_entries(map, &set, WF_CMAP_OWN_KEEP | OWN_ALL);
    for (uint64_t k = 0; k < 300; k += 3)
        *(uint32_t *)wf__table_entries_slot(map, WF_TABLE_READ_FIRST, &set, k) = 1;
    if (own_count(map) != 100 || own_nodes(map) != 300)
        fail("a selected set's entries were miscounted", own_count(map), own_nodes(map));
    own(map, 1000, OWN_ALL)[0] = 1;
    if (own_count(map) != 101 || own_nodes(map) != 101)
        fail("an ended selection kept None entries", own_count(map), own_nodes(map));
    wf_cmap_key_set_release(&set);
    wf__keyed_table_free(map);
}

/* After an exclusive hold's release keyed statements find the entries it
 * left and none of the None ones, and a swap inside the hold settles each
 * map once. */
static void own_hold_leaves_no_none(void) {
    wf_cmap *map = wf__map_new(16, 8, 1, 0, 4, 0);
    wf_cmap *other = wf__map_new(16, 8, 1, 0, 4, 0);
    wf_cmap_holding hold;
    own(other, 7, OWN_ALL)[0] = 1;
    (void)own(other, 8, OWN_ALL);
    own_hold(&hold, map);
    own(map, 1, OWN_ALL)[0] = 1;
    (void)own(map, 2, WF_CMAP_OWN_KEEP | OWN_ALL);
    wf__keyed_table_swap(map, other, 0, 4, 0);
    if (own_nodes(map) != 1 || own_nodes(other) != 1 || own_read(map, 7) == NULL || own_read(other, 1) == NULL)
        fail("a swap carried None entries or lost others", own_nodes(map), own_nodes(other));
    (void)own(map, 3, OWN_ALL);
    wf__table_hold_release(&hold, 0, 4, 0);
    if (own_nodes(map) != 1)
        fail("a whole hold left a None entry", own_nodes(map), 1);
    unsigned char bytes[16];
    wf_table_entry entry;
    uint64_t *slot = test_table_entry(map, bytes, counted_key(3, bytes), 0, &entry);
    if (slot[0] != 0) fail("a keyed statement found an emptied entry's value", slot[0], 0);
    slot[0] = 1;
    wf__table_unlock_entry(&entry, 1);
    if (wf_cmap_count(map) != 2)
        fail("a keyed statement after an exclusive hold miscounted", wf_cmap_count(map), 2);
    wf__keyed_table_free(map);
    wf__keyed_table_free(other);
}

/* A clear outside a statement releases at once; the clears of a statement
 * release after it, whichever maps they emptied. */
static void own_clears(void) {
    wf_cmap *map = wf__map_new(8, 8, 1, 0, 4, 0);
    wf_cmap *other = wf__map_new(8, 8, 1, 0, 4, 0);
    cleared_runs = 0;
    cleared_entries = 0;
    cleared_sum = 0;
    clear_source = map;
    *own(map, 1, OWN_ALL) = 3;
    wf__map_clear(map, release_cleared);
    if (cleared_runs != 1 || cleared_sum != 3 || own_count(map) != 0)
        fail("a clear outside a statement was not released at once", cleared_runs, cleared_sum);
    void *cleared;
    wf__statement_begin(&cleared);
    *own(map, 1, OWN_ALL) = 4;
    (void)own(map, 2, OWN_ALL);
    wf__map_clear(map, release_cleared);
    *own(other, 1, OWN_ALL) = 5;
    wf__map_clear(other, release_cleared);
    if (cleared_runs != 1)
        fail("a statement's clear was released inside it", cleared_runs, 1);
    wf__statement_end(&cleared);
    if (cleared_runs != 3 || cleared_sum != 12 || cleared_entries != 3)
        fail("a statement's clears were not released once each", cleared_entries, cleared_sum);
    wf__keyed_table_free(map);
    wf__keyed_table_free(other);
}

static void exclusive_writes(void) {
    wf_cmap_key_set_drop_spare();
    int64_t before = atomic_load(&blocks_out);
    for (int held = 0; held < 2; held++) {
        own_references_stay(held);
        own_churn(held);
        own_steps_are_bounded(held);
    }
    own_key_sets();
    own_hold_leaves_no_none();
    own_clears();
    wf_cmap_key_set_drop_spare();
    if (atomic_load(&blocks_out) != before)
        fail("exclusive writes leaked blocks", atomic_load(&blocks_out), before);
}

/* Moves left unfinished: a statement whose release starts a move, while
 * another statement holds a cell of the table or reads one of its entries,
 * ends without waiting for it, and once that statement has ended too, the
 * next to reach the map finds every key once, whatever it is. */
enum { PART_KEPT, PART_REMOVED, PART_READ, PARTS };
enum { NEXT_HOLD, NEXT_SCAN, NEXT_SCAN_WITHIN, NEXT_WRITES, NEXT_SWAP, NEXT_DRAIN, NEXTS };

typedef struct {
    wf_cmap *map;
    uint64_t keys; /* the keys from 1 on, one less than this many */
} started_move;

/* Adds keys until a release starts a move. The thread that waits for this
 * one holds the cell, so a release that waited for it would never end. */
static void *start_a_move(void *arg) {
    started_move *m = arg;
    test_driver = 1;
    wf_cmap_user *user = wf_cmap_user_at(m->map, 1);
    unsigned char bytes[16];
    table *first = atomic_load(&m->map->current);
    for (; atomic_load(&first->next) == NULL; m->keys++) {
        wf_cmap_entry entry;
        uint64_t *slot = test_lock_entry(user, bytes, counted_key(m->keys, bytes), 0, &entry);
        slot[0] = 1;
        slot[1] = m->keys + 10;
        wf_cmap_unlock_entry(user, &entry, 1);
    }
    return NULL;
}

/* Every key below `keys` has the value it was given, but key 0 is absent
 * when it was removed, and the map counts those present. */
static void finds_each(wf_cmap *map, uint64_t keys, int removed, uint64_t which) {
    unsigned char bytes[16];
    wf_cmap_user *user = wf_cmap_user_at(map, 0);
    for (uint64_t k = 0; k < keys; k++) {
        wf_cmap_entry entry;
        const uint64_t *slot = test_read_entry(user, bytes, counted_key(k, bytes), &entry);
        int gone = removed && k == 0;
        if (slot[0] != (uint64_t)!gone || (!gone && slot[1] != k + 10))
            fail("a move left unfinished lost a key (case, key)", which, k);
        wf_cmap_unread_entry(user, &entry);
    }
    if (own_count(map) != keys - (uint64_t)(removed != 0))
        fail("a move left unfinished miscounted (case, count)", which, own_count(map));
}

static void move_left_unfinished(int part, int then) {
    uint64_t which = (uint64_t)(part * 10 + then);
    int removed = part == PART_REMOVED;
    test_driver = 0;
    wf_cmap_key_set_drop_spare();
    int64_t blocks = atomic_load(&blocks_out), pool = atomic_load(&pool_bytes_out),
            mapped = atomic_load(&mapped_bytes_out);
    started_move m = {.map = wf__map_new(16, 8, 1, 0, 4, 0), .keys = 1};
    wf_cmap *map = m.map;
    wf_cmap_user *user = wf_cmap_user_at(map, 0);
    unsigned char bytes[16];
    uint64_t length = counted_key(0, bytes);
    wf_cmap_entry entry;
    uint64_t *slot = test_lock_entry(user, bytes, length, 0, &entry);
    slot[0] = 1;
    slot[1] = 10;
    if (part == PART_READ) {
        wf_cmap_unlock_entry(user, &entry, 1);
        (void)test_read_entry(user, bytes, length, &entry);
    }
    table *first = atomic_load(&map->current);
    pthread_t thread;
    pthread_create(&thread, NULL, start_a_move, &m);
    pthread_join(thread, NULL);
    if (atomic_load(&map->current) != first || atomic_load(&map->listed) == NULL)
        fail("a release did not leave the block of a held cell (case, moved)", which,
             atomic_load(&map->current) != first);
    if (part == PART_READ)
        wf_cmap_unread_entry(user, &entry);
    else
        wf_cmap_unlock_entry(user, &entry, part == PART_KEPT);
    uint64_t live = m.keys - (uint64_t)removed;
    if (then == NEXT_HOLD) {
        test_hold(user);
        if (atomic_load(&map->current) == first || atomic_load(&map->listed) != NULL)
            fail("a hold of the whole map did not finish the move left to it (case)", which, 0);
        wf_cmap_unhold(user);
    } else if (then == NEXT_SCAN || then == NEXT_SCAN_WITHIN) {
        wf_key_set set;
        wf__key_set_new(&set, 0);
        uint64_t cursor = 0;
        uint32_t needs = 0;
        do
            cursor = then == NEXT_SCAN
                         ? wf__keyed_table_scan(map, cursor, 3, &set, 0, 4, 0)
                         : wf__keyed_table_scan_within(map, cursor, 3, UINT64_MAX, &set, &needs, 0, 4, 0);
        while (cursor != 0 && needs == 0);
        if (set.len != live || needs != 0)
            fail("a scan of a map with a move left unfinished missed a key (case, keys)", which, set.len);
        if (atomic_load(&map->current) != first)
            fail("a scan finished a move (case)", which, 0);
        wf__key_set_free(set.store);
        wf_cmap_key_set_drop_spare();
    } else if (then == NEXT_WRITES) {
        for (uint64_t more = m.keys + 200; m.keys < more; m.keys++) {
            slot = own(map, m.keys, OWN_ALL);
            slot[0] = 1;
            slot[1] = m.keys + 10;
        }
    } else if (then == NEXT_SWAP) {
        wf_cmap *other = wf__map_new(16, 8, 1, 0, 4, 0);
        own(other, 7, OWN_ALL)[0] = 1;
        wf__keyed_table_swap(other, map, 0, 4, 0);
        if (own_count(map) != 1)
            fail("a swap with a move left unfinished lost the other map's key (case, count)", which, own_count(map));
        wf__keyed_table_free(map);
        map = other;
    } else {
        uint64_t drained = 0;
        while (wf__keyed_table_drain(map) != NULL)
            drained++;
        if (drained != live)
            fail("a drain of a map with a move left unfinished missed a key (case, keys)", which, drained);
    }
    if (then != NEXT_DRAIN)
        finds_each(map, m.keys, removed, which);
    wf__keyed_table_free(map);
    if (atomic_load(&blocks_out) != blocks || atomic_load(&pool_bytes_out) != pool ||
        atomic_load(&mapped_bytes_out) != mapped)
        fail("a map with a move left unfinished leaked memory (case, blocks)", which,
             (uint64_t)(atomic_load(&blocks_out) - blocks));
}

static void moves_left_unfinished(void) {
    for (int part = 0; part < PARTS; part++)
        for (int then = 0; then < NEXTS; then++)
            move_left_unfinished(part, then);
}

/* A statement's first take lets its driver's other contexts run when asked
 * to: it suspends once, with nothing of the map marked, and then goes on; a
 * take that is not the first never does. */
static void first_takes_pass(void) {
    test_driver = 0;
    wf_cmap *map = wf_cmap_create_entries(16, 8, 0);
    wf_cmap_user *user = wf_cmap_user_at(map, 0);
    wf_table_entry entry;
    entry.inner.stage = 0;
    ask_to_pass();
    if (wf__table_lock_entry(map, (const unsigned char *)"k", 1, WF_TABLE_FIRST, &entry, NULL) != NULL ||
        self.pass != 0 || atomic_load(&user->active) != 0)
        fail("a first take of an entry did not let other contexts run (marked)", (uint64_t)atomic_load(&user->active), 0);
    if (wf__table_lock_entry(map, (const unsigned char *)"k", 1, WF_TABLE_FIRST, &entry, NULL) == NULL)
        fail("a first take of an entry suspended again", 0, 0);
    wf__table_unlock_entry(&entry, 1);
    ask_to_pass();
    (void)test_table_entry(map, (const unsigned char *)"k", 1, 0, &entry);
    if (self.pass != 1)
        fail("a later take of an entry let other contexts run", 0, 0);
    wf__table_unlock_entry(&entry, 1);
    wf_cmap_holding hold;
    wf__table_hold_begin(&hold, map);
    wf__table_hold_whole(&hold);
    if (wf__table_hold_take(&hold, WF_TABLE_FIRST, NULL) != 1 || self.pass != 0 || atomic_load(&map->gate) != 0)
        fail("a first take of a map did not let other contexts run (gate)", (uint64_t)atomic_load(&map->gate), 0);
    if (wf__table_hold_take(&hold, WF_TABLE_FIRST, NULL) != 0)
        fail("a first take of a map suspended again", 0, 0);
    wf__table_hold_release(&hold, 0, 4, 0);
    wf_cmap_destroy(map);
}

/* Statements that change threads. MOVERS contexts share the worker threads,
 * and a worker takes any context that can go on for one step: a statement's
 * next call of its take, a step inside its block, or its release. So a
 * statement enters the map as one thread's user, stays suspended with what it
 * holds while that thread runs other statements on the same map, and ends on
 * another thread, beside moves, whole holds, clears and reserve releases.
 *
 * The reference is [SHARE-2]: a statement has the parts it names to itself,
 * or beside others that only read them, and finds in them what the last one
 * left. [WAIT-2] adds that while blocks end, every statement takes effect: if
 * no context can go on and some are not done, a wake was lost or statements
 * wait for each other. One worker makes the run the same on every host, and a
 * call that waits on its thread for a suspended statement never returns. */
enum { MOVERS = 12, MOVING_KEYS = 40, MOVING_SET = 4, MOVING_USERS = 4 };
enum { WRITE_ENTRY, READ_ENTRY, UPDATE_ENTRY, WRITE_SET, READ_SET, WRITE_WHOLE, READ_WHOLE, MOVING_KINDS };
enum { MOVER_IDLE, MOVER_TAKING, MOVER_INSIDE };

typedef struct {
    test_context context;
    _Atomic int busy; /* a worker runs it, and alone reads the rest */
    int phase, kind;
    unsigned left, steps, began_on;
    uint64_t random;
    uint64_t keys[MOVING_SET];
    unsigned count;
    unsigned char bytes[MOVING_SET][16];
    uint64_t *slots[MOVING_SET];
    int stays, holds_part;
    wf_table_entry entry;
    wf_cmap_holding hold;
    wf_key_set set;
} mover;

static mover movers[MOVERS];
static wf_cmap *moving_map;
static unsigned moving_workers;
/* Guards the movers' phases, the reference and the counts below it. */
static pthread_mutex_t moving_lock = PTHREAD_MUTEX_INITIALIZER;
static unsigned movers_running;
static int key_present[MOVING_KEYS], key_writer[MOVING_KEYS], key_readers[MOVING_KEYS];
static uint64_t key_value[MOVING_KEYS];
/* How often each case the test is for came up. */
static uint64_t seen_suspended, seen_moved_threads, seen_listed, seen_beside;

static void free_moving_clear(void *table) {
    while (wf__keyed_table_drain(table) != NULL) {
    }
    wf__keyed_table_free(table);
}

static void slot_agrees(const uint64_t *slot, uint64_t k, const char *what) {
    if (slot[0] != (uint64_t)key_present[k] || (key_present[k] && slot[1] != key_value[k]))
        fail(what, k, slot[1]);
}

/* The reference's hold of key k by a statement that writes it or not. */
static void refer_take(uint64_t k, int writes) {
    if (key_writer[k] || (writes && key_readers[k] != 0))
        fail("two statements held one key at once (key, readers)", k, (uint64_t)key_readers[k]);
    if (writes)
        key_writer[k] = 1;
    else
        key_readers[k]++;
}

static void refer_give(uint64_t k, int writes) {
    if (writes)
        key_writer[k] = 0;
    else
        key_readers[k]--;
}

static int whole_kind(const mover *m) { return m->kind == WRITE_WHOLE || m->kind == READ_WHOLE; }
static int entry_kind(const mover *m) { return m->kind <= UPDATE_ENTRY; }
static int writing_kind(const mover *m) {
    return m->kind == WRITE_ENTRY || m->kind == UPDATE_ENTRY || m->kind == WRITE_SET || m->kind == WRITE_WHOLE;
}

static void mover_begin(mover *m) {
    uint64_t choice = next(&m->random) % 16;
    m->kind = choice < 5 ? WRITE_ENTRY : choice < 7 ? READ_ENTRY : choice < 9 ? UPDATE_ENTRY
            : choice < 12 ? WRITE_SET : choice < 14 ? READ_SET : choice < 15 ? WRITE_WHOLE : READ_WHOLE;
    m->stays = (int)(next(&m->random) & 1);
    m->steps = (unsigned)(next(&m->random) % 12);
    m->count = 0;
    unsigned want = entry_kind(m) ? 1 : whole_kind(m) ? 0 : 1 + (unsigned)(next(&m->random) % MOVING_SET);
    while (m->count < want) {
        uint64_t k = next(&m->random) % MOVING_KEYS;
        unsigned at = 0;
        while (at < m->count && m->keys[at] != k)
            at++;
        if (at == m->count)
            m->keys[m->count++] = k;
    }
    for (unsigned i = 0; i < m->count; i++)
        (void)counted_key(m->keys[i], m->bytes[i]);
    m->entry.inner.stage = 0;
    if (!entry_kind(m)) {
        wf__table_hold_begin(&m->hold, moving_map);
        if (!writing_kind(m))
            wf__table_hold_read(&m->hold);
        if (whole_kind(m)) {
            wf__table_hold_whole(&m->hold);
        } else {
            wf__key_set_new(&m->set, m->count);
            for (unsigned i = 0; i < m->count; i++)
                (void)wf__key_set_insert(&m->set, m->bytes[i], 12);
            (void)wf__table_hold_keys(&m->hold, &m->set);
        }
    }
}

/* Asks for the statement's part once; 1 when it has it. */
static int mover_take(mover *m) {
    if (!entry_kind(m)) {
        if (wf__table_hold_take(&m->hold, 0, NULL))
            return 0;
        for (unsigned i = 0; i < m->count; i++)
            m->slots[i] = wf__table_hold_slot(&m->hold, i);
        return 1;
    }
    uint32_t flags = m->kind == WRITE_ENTRY ? 0 : m->kind == READ_ENTRY ? WF_TABLE_READS : WF_TABLE_PRESENT_ONLY;
    if (m->kind != WRITE_ENTRY && m->stays)
        flags |= WF_TABLE_STAYS_ABSENT;
    m->slots[0] = wf__table_lock_entry(moving_map, m->bytes[0], 12, flags, &m->entry, NULL);
    return m->slots[0] != NULL;
}

static void whole_agrees(void) {
    uint64_t present = 0;
    for (uint64_t k = 0; k < MOVING_KEYS; k++) {
        static const uint64_t none[2];
        const uint64_t *slot = own_read(moving_map, k);
        slot_agrees(slot != NULL ? slot : none, k, "a whole hold did not find what the last statement left (key, value)");
        present += (uint64_t)key_present[k];
    }
    if (own_count(moving_map) != present)
        fail("a whole hold miscounted the map (count, keys)", own_count(moving_map), present);
}

static void mover_taken(mover *m) {
    if (whole_kind(m)) {
        for (uint64_t k = 0; k < MOVING_KEYS; k++)
            refer_take(k, writing_kind(m));
        whole_agrees();
        return;
    }
    /* A key an entry statement did not find is held only where the statement
     * asked that it stay absent. */
    m->holds_part = !entry_kind(m) || m->entry.inner.cell != NULL || m->stays;
    if (!m->holds_part) {
        if (m->slots[0][0] != 0 || (moving_workers == 1 && key_present[m->keys[0]]))
            fail("a statement did not find a present key (key, tag)", m->keys[0], m->slots[0][0]);
        return;
    }
    int writes = writing_kind(m) && !(m->kind == UPDATE_ENTRY && m->entry.inner.cell == NULL);
    for (unsigned i = 0; i < m->count; i++) {
        refer_take(m->keys[i], writes);
        slot_agrees(m->slots[i], m->keys[i], "a statement did not find what the last one left (key, value)");
    }
}

static void write_slot(mover *m, uint64_t *slot, uint64_t k, int present) {
    slot[0] = (uint64_t)present;
    slot[1] = present ? next(&m->random) : 0;
    key_present[k] = present;
    key_value[k] = slot[1];
}

/* Ends the statement's block, under the lock of the reference: what it holds
 * is as it found it, and a writer leaves something new. */
static void mover_block_ends(mover *m) {
    if (whole_kind(m)) {
        whole_agrees();
        if (m->kind == WRITE_WHOLE) {
            if (next(&m->random) % 4 == 0) {
                wf__keyed_table_clear(moving_map, 0, 4, 0, free_moving_clear);
                memset(key_present, 0, sizeof key_present);
            }
            for (int i = 0; i < 6; i++) {
                unsigned char bytes[16];
                uint64_t k = next(&m->random) % MOVING_KEYS;
                uint64_t length = counted_key(k, bytes);
                write_slot(m, wf__table_held_entry(moving_map, bytes, length, 1), k, (next(&m->random) & 3) != 0);
            }
            whole_agrees();
        }
        for (uint64_t k = 0; k < MOVING_KEYS; k++)
            refer_give(k, writing_kind(m));
        return;
    }
    if (!m->holds_part)
        return;
    int writes = writing_kind(m) && !(m->kind == UPDATE_ENTRY && m->entry.inner.cell == NULL);
    for (unsigned i = 0; i < m->count; i++) {
        slot_agrees(m->slots[i], m->keys[i], "a held entry changed under its statement (key, value)");
        if (writes)
            write_slot(m, m->slots[i], m->keys[i], m->kind == UPDATE_ENTRY || next(&m->random) % 5 < 3);
        refer_give(m->keys[i], writes);
    }
}

static void mover_release(mover *m) {
    if (entry_kind(m)) {
        wf__table_unlock_entry(&m->entry, m->kind != READ_ENTRY && m->entry.inner.cell != NULL && m->slots[0][0] != 0);
        return;
    }
    if (writing_kind(m))
        wf__table_hold_release_written(&m->hold, 0, 4, 0);
    else
        wf__table_hold_release(&m->hold, 0, 4, 0);
    if (!whole_kind(m))
        wf__key_set_free(m->set.store);
}

/* One step of a context, on the running thread. */
static void mover_step(mover *m) {
    if (moving_workers == 1)
        test_driver = (unsigned)(next(&m->random) % MOVING_USERS);
    if (next(&m->random) % 16 == 0)
        (void)wf_cmap_release_reserve(moving_map);
    if (m->phase == MOVER_IDLE) {
        mover_begin(m);
        m->phase = MOVER_TAKING;
    }
    if (m->phase == MOVER_TAKING) {
        int taken = mover_take(m);
        pthread_mutex_lock(&moving_lock);
        seen_listed += atomic_load(&moving_map->listed) != NULL;
        if (taken) {
            mover_taken(m);
            m->began_on = test_driver;
            m->phase = MOVER_INSIDE;
        } else {
            seen_suspended++;
        }
        pthread_mutex_unlock(&moving_lock);
        return;
    }
    if (m->steps != 0) {
        m->steps--;
        return;
    }
    pthread_mutex_lock(&moving_lock);
    mover_block_ends(m);
    if (m->began_on != test_driver) {
        seen_moved_threads++;
        /* The thread it began on has let another statement in since. */
        seen_beside += atomic_load(&moving_map->users[m->began_on].active) > 1;
    }
    pthread_mutex_unlock(&moving_lock);
    mover_release(m);
    m->phase = MOVER_IDLE;
    m->left--;
}

/* Whether the context has a next step to take now. */
static int mover_can_go(mover *m) {
    const test_context *c = &m->context;
    if (m->phase == MOVER_IDLE)
        return m->left != 0;
    if (c->parked)
        return atomic_load(&c->woken);
    if (c->queued_in != NULL) {
        test_lock *l = c->queued_in;
        return atomic_load(&l->serving) == c->ticket && (!c->queued_write || atomic_load(&l->readers) == 0);
    }
    return 1;
}

static void *run_movers(void *arg) {
    unsigned worker = (unsigned)(uintptr_t)arg;
    uint64_t random = 77 + worker;
    test_driver = worker;
    for (;;) {
        pthread_mutex_lock(&moving_lock);
        mover *m = NULL;
        unsigned undone = 0;
        uint64_t from = next(&random);
        for (unsigned i = 0; i < MOVERS; i++) {
            mover *candidate = &movers[(from + i) % MOVERS];
            undone += candidate->busy || candidate->phase != MOVER_IDLE || candidate->left != 0;
            if (m == NULL && !candidate->busy && mover_can_go(candidate))
                m = candidate;
        }
        if (m == NULL && undone != 0 && movers_running == 0)
            fail("no statement can go on, and some have not taken effect (statements)", undone, 0);
        if (m != NULL) {
            m->busy = 1;
            movers_running++;
        }
        pthread_mutex_unlock(&moving_lock);
        if (undone == 0)
            break;
        if (m == NULL) {
            sched_yield();
            continue;
        }
        running_context = &m->context;
        mover_step(m);
        running_context = NULL;
        pthread_mutex_lock(&moving_lock);
        m->busy = 0;
        movers_running--;
        pthread_mutex_unlock(&moving_lock);
    }
    wf_cmap_key_set_drop_spare();
    return NULL;
}

static void move_statements(unsigned workers, uint64_t patient, uint64_t seed) {
    wf_cmap_key_set_drop_spare();
    int64_t blocks = atomic_load(&blocks_out), mapped = atomic_load(&mapped_bytes_out);
    moving_map = wf__map_new(16, 8, 1, 0, 4, 0);
    moving_workers = workers;
    memset(key_present, 0, sizeof key_present);
    memset(movers, 0, sizeof movers);
    set_patience(patient, patient);
    move_patience = patient;
    for (unsigned i = 0; i < MOVERS; i++) {
        movers[i].left = 250;
        movers[i].random = mix64(seed * 1000 + i + 1);
    }
    pthread_t threads[MOVING_USERS];
    for (unsigned i = 0; i < workers; i++)
        pthread_create(&threads[i], NULL, run_movers, (void *)(uintptr_t)i);
    for (unsigned i = 0; i < workers; i++)
        pthread_join(threads[i], NULL);
    set_patience(PATIENCE, PATIENCE);
    move_patience = PATIENCE;
    test_driver = 0;
    if (atomic_load(&moving_map->gate) != 0 || lock_queue(moving_map) != 0)
        fail("statements that ended left the map held (gate, queue)", (uint64_t)atomic_load(&moving_map->gate),
             lock_queue(moving_map));
    for (unsigned i = 0; i < WF_CMAP_MAX_USERS; i++)
        if (atomic_load(&moving_map->users[i].active) != 0)
            fail("a statement that ended is still counted inside the map (user, count)", i,
                 (uint64_t)atomic_load(&moving_map->users[i].active));
    whole_agrees();
    wf__keyed_table_free(moving_map);
    if (atomic_load(&blocks_out) != blocks || atomic_load(&mapped_bytes_out) != mapped)
        fail("statements that changed threads leaked memory (blocks, bytes)",
             (uint64_t)(atomic_load(&blocks_out) - blocks), (uint64_t)(atomic_load(&mapped_bytes_out) - mapped));
}

static void statements_change_threads(void) {
    seen_suspended = seen_moved_threads = seen_listed = seen_beside = 0;
    for (uint64_t seed = 1; seed <= 6; seed++)
        move_statements(1, seed % 2 == 0 ? 0 : 300, seed);
    if (seen_suspended == 0 || seen_moved_threads == 0 || seen_listed == 0 || seen_beside == 0)
        fail("no statement met what this test is for (suspended, unfinished moves)", seen_suspended, seen_listed);
    for (uint64_t seed = 1; seed <= 4; seed++)
        move_statements(MOVING_USERS, seed % 2 == 0 ? 0 : 300, seed);
}

int main(int argc, char **argv) {
    /* Writers that wait on each other in a cycle fail the test here rather
     * than at the gate's limit. */
    alarm(120);
    set_patience(PATIENCE, PATIENCE);
    if (argc == 2 && strcmp(argv[1], "invalid-map-requests") == 0) {
        invalid_map_requests_report_the_condition();
        puts("concurrent-map-test: internal error diagnostics passed");
        return 0;
    }
    if (argc == 2 && strcmp(argv[1], "read-returned-entry") == 0) {
        entry_node_addresses(1);
        return 0;
    }
    if (argc == 3 && strcmp(argv[1], "present-update-move") == 0 &&
        (strcmp(argv[2], "before-lock") == 0 || strcmp(argv[2], "after-found") == 0)) {
        present_update_follows_move(strcmp(argv[2], "after-found") == 0);
        printf("concurrent-map-test: present update move %s passed\n", argv[2]);
        return 0;
    }
    if (argc == 2 && strcmp(argv[1], "key-set-bytes") == 0) {
        key_set_retained_bytes(wf__key_set_bytes);
        puts("concurrent-map-test: retained-byte checks passed");
        return 0;
    }
    if (argc == 2 && strcmp(argv[1], "key-set-bytes-omit-store-growth") == 0) {
        key_set_retained_bytes(key_set_bytes_omit_store_growth);
        return 0;
    }
    if (argc == 2 && strcmp(argv[1], "reserve-retired") == 0) {
        reserves_collect_retired();
        puts("concurrent-map-test: retired reserve checks passed");
        return 0;
    }
    if (argc == 3 && (strcmp(argv[1], "reserve-cell-addresses") == 0 ||
                      strcmp(argv[1], "read-spare-cell") == 0) &&
        (strcmp(argv[2], "pool") == 0 || strcmp(argv[2], "mapped") == 0)) {
        reserve_cell_addresses(strcmp(argv[2], "mapped") == 0, strcmp(argv[1], "read-spare-cell") == 0);
        puts("concurrent-map-test: reserve address checks passed");
        return 0;
    }
    if (argc == 2 && strcmp(argv[1], "release-beside-swaps") == 0) {
        reserves_release_beside_swaps();
        puts("concurrent-map-test: release beside swaps checks passed");
        return 0;
    }
    if (argc == 2 && strcmp(argv[1], "release-inside-swap") == 0) {
        reserves_refused_inside_a_swap();
        puts("concurrent-map-test: release inside swap checks passed");
        return 0;
    }
    if (argc == 2 && strcmp(argv[1], "release-inside-self-swap") == 0) {
        reserves_refused_inside_a_self_swap();
        puts("concurrent-map-test: release inside self swap checks passed");
        return 0;
    }
    if (argc == 2 && strcmp(argv[1], "swap-hook") == 0) {
        swap_hook_runs_once_under_the_locks();
        puts("concurrent-map-test: swap hook checks passed");
        return 0;
    }
    if (argc == 2 && strcmp(argv[1], "owed-bound") == 0) {
        owed_is_bounded();
        puts("concurrent-map-test: owed bound checks passed");
        return 0;
    }
    if (argc == 3 && strcmp(argv[1], "read-hold-write") == 0) {
        read_hold_write_selection((unsigned)atoi(argv[2]));
        printf("concurrent-map-test: read-hold write selection %s passed\n", argv[2]);
        return 0;
    }
    if (argc == 2 && strcmp(argv[1], "selection") == 0) {
        tables_held_selection();
        tables_read_selection();
        read_hold_writes_still_allowed();
        read_hold_merged_write_selection();
        read_hold_write_selection(0);
        read_hold_write_selection(1);
        read_hold_write_selection(2);
        shared_map_groups();
        if (atomic_load(&mapped_bytes_out) != 0)
            fail("selection checks leaked counted map storage", atomic_load(&mapped_bytes_out), 0);
        puts("concurrent-map-test: selection checks passed");
        return 0;
    }
    if (argc == 2 && strcmp(argv[1], "own-churn") == 0) {
        own_churn(0);
        puts("concurrent-map-test: exclusive churn checks passed");
        return 0;
    }
    if (argc == 2 && strcmp(argv[1], "own-steps") == 0) {
        own_steps_are_bounded(0);
        puts("concurrent-map-test: exclusive step checks passed");
        return 0;
    }
    if (argc == 2 && strcmp(argv[1], "hot-key") == 0) {
        entries_bounded();
        puts("concurrent-map-test: hot key checks passed");
        return 0;
    }
    if (argc == 2 && strcmp(argv[1], "unfinished-moves") == 0) {
        moves_left_unfinished();
        puts("concurrent-map-test: unfinished move checks passed");
        return 0;
    }
    if (argc == 2 && strcmp(argv[1], "changing-threads") == 0) {
        statements_change_threads();
        printf("concurrent-map-test: statements that change threads passed (%llu suspensions, %llu ended elsewhere, "
               "%llu beside others of their user, %llu looks at an unfinished move)\n",
               (unsigned long long)seen_suspended, (unsigned long long)seen_moved_threads,
               (unsigned long long)seen_beside, (unsigned long long)seen_listed);
        return 0;
    }
    if (argc != 1) return 2;
    invalid_map_requests_report_the_condition();
    entry_node_addresses(0);
    entries_noninserting();
    if (ENTRY_TESTS) {
        present_update_follows_move(0);
        present_update_follows_move(1);
        heap_accounting();
        entries_huge_capacity();
        entries_sequential();
        claim_ahead();
        claim_behind(1);
        claim_behind(0);
        settle_pending();
        claim_yields();
        claim_impatient();
        retries_count(LOST_EMPTY_CLAIM);
        retries_count(CLAIM_MOVED);
        retries_count(LOST_REMOVED_CLAIM);
        retries_count(LOST_LOCK);
        entries_misses();
        entries_churn(0, PATIENCE);
        entries_churn(1, PATIENCE);
        entries_churn(1, 0);
        entries_held(0, PATIENCE);
        entries_held(1, 0);
        reads_follow_moves();
        reads_block_moves();
        bounded_waits_keep_their_thread();
        readers_are_bounded();
        entries_shared_reads(0);
        entries_shared_reads(1);
        key_sets();
        key_set_retained_bytes(wf__key_set_bytes);
        key_set_spare_metering();
        holds_sequential();
        holds_sort_a_set();
        holds_positions();
        holds_follow_moves();
        locks_follow_moves();
        locks_read_no_freed_node();
        holds_give_back_counted();
        holds_in_one_order();
        holds_whole();
        holds_wait_out_moves();
        maps_swap();
        maps_clear();
        exclusive_writes();
        moves_left_unfinished();
        statements_change_threads();
        first_takes_pass();
        scan_within_one_long_key();
        scan_within_spare_arena_growth();
        scan_within_existing_arena_growth();
        scans_within_resume();
        scans_resume();
        scans_sparse();
        scans_write_nothing();
        holds_keep_their_bytes();
        tables_wake_writers();
        tables_held_selection();
        tables_read_selection();
        read_hold_writes_still_allowed();
        read_hold_merged_write_selection();
        read_hold_write_selection(0);
        read_hold_write_selection(1);
        read_hold_write_selection(2);
        shared_map_groups();
        holds_move_amounts(0, PATIENCE);
        holds_move_amounts(1, PATIENCE);
        holds_move_amounts(1, 0);
        /* Holds of keys that share a hash can wait for each other, which
         * only patience that runs out ends. */
        if (!SHARED_HASHES) {
            holds_move_amounts(0, UINT64_MAX);
            holds_move_amounts(1, UINT64_MAX);
        }
        holds_across_maps();
    }
    if (ENTRY_TESTS && WORD_TESTS) {
        entries_bounded();
        holds_wait_behind_the_door();
        holds_in_turn();
    }
    if (WORD_TESTS) {
        checker_self_test();
        claim_given_back();
        sequential();
        concurrent(0);
        concurrent(1);
        histories(20);
    }
    reserves_keep_active_tables();
    if (ENTRY_TESTS && WORD_TESTS) {
        reserve_cell_addresses(0, 0);
        reserve_cell_addresses(1, 0);
    }
    reserves_keep_whole_tables();
    reserves_keep_word_tables();
    reserves_collect_retired();
    reserves_release_on_request();
    reserves_release_beside_swaps();
    reserves_refused_inside_a_swap();
    reserves_refused_inside_a_self_swap();
    swap_hook_runs_once_under_the_locks();
    owed_is_bounded();
    spares_match_the_current_size();
    if (atomic_load(&mapped_bytes_out) != 0)
        fail("map checks leaked counted map storage", atomic_load(&mapped_bytes_out), 0);
    printf("concurrent-map-test: all checks passed\n");
    return 0;
}
