/* The runtime's concurrent map under GenMC: the production source
 * (concurrent_map.c) with this file as its host, a table of four cells and
 * keys of eight bytes. Each CASE is one small client, whose every execution
 * under the memory model GenMC visits. A race on the plain word `inside_k`
 * and the slots, a failed assertion or a use of freed memory is a violation.
 * A wait that nothing ends is not: it only leaves the execution blocked.
 * run.sh holds the cases, their flags and what each must give. */
#include <assert.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <genmc.h>

/* A spinning thread waits for another thread's write: the execution in which
 * its read returned that write covers it, so a wait ends the execution. */
#if defined(HASTY) || CASE == 13
/* One wait, of at most 16 pauses, uses up a statement's patience, so it holds
 * the whole map, or a mover's, so it lists its block. */
static _Thread_local int patient;
#ifdef HASTY
#define WF_CMAP_PATIENCE(u) (patient = 16, 0ull)
#endif
#define WF_CMAP_MOVE_PATIENCE (patient = 16, 0ull)
#define __builtin_ia32_pause() __VERIFIER_assume(patient-- > 0)
#else
#define __builtin_ia32_pause() __VERIFIER_assume(0)
#endif

/* A weak compare-and-swap's spurious failure only repeats its read. */
#undef atomic_compare_exchange_weak
#define atomic_compare_exchange_weak atomic_compare_exchange_strong
#undef atomic_compare_exchange_weak_explicit
#define atomic_compare_exchange_weak_explicit atomic_compare_exchange_strong_explicit

#include "concurrent_map.h"
#undef WF_CMAP_MAX_USERS
#define WF_CMAP_MAX_USERS (CASE == 2 || CASE == 12 || CASE == 13 ? 3 : 2)
/* A hold registers itself for the last statement to leave at once. */
#define WF_CMAP_DRAIN_ROUNDS 0u
#include "concurrent_map_layout.h"
#undef MIN_CELLS
#define MIN_CELLS 4ull
#undef ENTRY_CHUNK
#define ENTRY_CHUNK ((size_t)1024)

static _Alignas(64) uint64_t map_storage[(sizeof(struct wf_cmap) + 64) / 8 + 1];

/* Read through a variable: GenMC's passes refuse a global's address in the
 * condition of a wait. */
static void *map_memory = map_storage;

static void *model_take(size_t bytes) { return bytes >= sizeof(struct wf_cmap) ? map_memory : malloc(bytes); }
static void model_give(void *p, size_t bytes) {
    if (bytes < sizeof(struct wf_cmap))
        free(p);
}
static inline void model_zero(void *p, size_t bytes) {
    if (bytes >= sizeof(struct wf_cmap))
        return; /* static storage is zero already */
    for (size_t i = 0; i < bytes / 8; i++)
        ((uint64_t *)p)[i] = 0;
}
static inline void model_copy(void *to, const void *from, size_t bytes) {
    for (size_t i = 0; i < bytes / 8; i++)
        ((uint64_t *)to)[i] = ((const uint64_t *)from)[i];
}
static inline int model_differ(const void *a, const void *b, size_t bytes) {
    for (size_t i = 0; i < bytes / 8; i++)
        if (((const uint64_t *)a)[i] != ((const uint64_t *)b)[i])
            return 1;
    return 0;
}
#undef memset
#undef memcpy
#undef memcmp
#define memset(p, v, n) model_zero((p), (n))
#define memcpy(a, b, n) model_copy((a), (b), (n))
#define memcmp(a, b, n) model_differ((a), (b), (n))
#define mmap(a, n, p, f, d, o) malloc(n)
#define munmap(p, n) free(p)
#define madvise(p, n, a) 0

#define WF_CMAP_TAKE(bytes) model_take(bytes)
#define WF_CMAP_GIVE(block, bytes) model_give((block), (bytes))
#define WF_CMAP_YIELD() ((void)0)
#define WF_CMAP_EXHAUSTED() abort()
#define WF_CMAP_HEAP_CHANGE(delta) ((void)(delta))
#define WF_CMAP_REFUSED(reason) abort()

/* The host's waits. A statement that parks ends its thread and leaves the
 * rest of the thread's statements to main, which runs them once every thread
 * has ended and asserts first that the wake came: a lost wake is then a
 * failed assertion. The map's lock only spins, a wait like any other here:
 * its queue is shared.c's subject. So once a hold has parked, a statement
 * that needs the lock ends the execution. */
typedef struct agent {
    int user;       /* the user its statements enter the map as */
    int at, count;  /* the statements it has done, and all of them */
    int does[3];
    int inside;     /* a take of the present statement has begun */
    _Atomic int woken;
    wf_cmap_entry entry, other;
    wf_cmap_holding hold;
    uint32_t stage;
} agent;
static _Thread_local agent *self;
enum { MODEL_WRITER = -1 };
static int model_lock_take(void *lock, uint32_t write) {
    _Atomic int *word = lock;
    int holders = atomic_load_explicit(word, memory_order_relaxed);
    __VERIFIER_assume(write ? holders == 0 : holders != MODEL_WRITER);
    int took = atomic_compare_exchange_strong_explicit(word, &holders, write ? MODEL_WRITER : holders + 1,
                                                       memory_order_acquire, memory_order_relaxed);
    __VERIFIER_assume(took);
    return 0;
}
static void model_lock_give(void *lock, uint32_t write) {
    _Atomic int *word = lock;
    if (write)
        atomic_store_explicit(word, 0, memory_order_release);
    else
        atomic_fetch_sub_explicit(word, 1, memory_order_release);
}
#define WF_CMAP_SELF() ((void *)self)
#define WF_CMAP_LOCK_TAKE(lock, write, frame) model_lock_take((lock), (write))
#define WF_CMAP_LOCK_GIVE(lock, write) model_lock_give((lock), (write))
#define WF_CMAP_PARK(frame) ((void *)self)
#define WF_CMAP_UNPARK() ((void)0)
#define WF_CMAP_RESUMED() ((void)0)
#define WF_CMAP_WAKE(name) atomic_store_explicit(&((agent *)(name))->woken, 1, memory_order_release)
#include "concurrent_map.c"

static wf_cmap *map;
/* Keys the case picks at start: K and L start at one cell, or have one hash
 * when the build narrows it. */
static uint64_t K, G, H;
static int inside_k;
#ifdef CELLS_ONLY /* no plain word: a fault shows as the key's cells at the end */
#define ENTER_K() ((void)0)
#define LEAVE_K() ((void)0)
#else
#define ENTER_K() (assert(inside_k == 0), (void)(inside_k = 1))
#define LEAVE_K() ((void)(inside_k = 0))
#endif

static uint64_t start_in(uint64_t key) {
    return position_of(tag_of((const unsigned char *)&key, 8)) >> 62;
}

/* The statements, each of which answers 1 when it has parked, and goes on
 * from there when it is called again. */
enum {
    INSERT_K, REMOVE_K, INSERT_G, REMOVE_G, INSERT_H, WHOLE, READ_K, UPDATE_K, BOTH_KG, BOTH_GK,
    TAKE_K, GIVE_K, /* one statement on K in two parts, suspended between them */
    TAKE_G, GIVE_G
};

static wf_cmap_user *user_of(const agent *a) { return &map->users[a->user]; }

static int take_key(agent *a, wf_cmap_entry *entry, const uint64_t *key, int excludes) {
    uint64_t *slot = wf_cmap_lock_entry(user_of(a), (const unsigned char *)key, 8, 0, entry, NULL);
    if (slot == NULL)
        return 1;
    if (excludes)
        ENTER_K();
    *slot += 1;
    return 0;
}
static void give_key(agent *a, wf_cmap_entry *entry, int present, int excludes) {
    if (excludes)
        LEAVE_K();
    wf_cmap_unlock_entry(user_of(a), entry, present);
}
static int statement(agent *a, const uint64_t *key, int present) {
    if (take_key(a, &a->entry, key, key == &K))
        return 1;
    give_key(a, &a->entry, present, key == &K);
    return 0;
}
static int whole(agent *a) {
    if (wf_cmap_hold(user_of(a), &a->stage, NULL))
        return 1;
    assert(inside_k == 0);
    wf_cmap_unhold(user_of(a));
    return 0;
}
static int read_k(agent *a) {
    const uint64_t *slot = wf_cmap_read_entry(user_of(a), (const unsigned char *)&K, 8, 0, 0, &a->entry, NULL);
    if (slot == NULL)
        return 1;
    assert(*slot <= 2);
    wf_cmap_unread_entry(user_of(a), &a->entry);
    return 0;
}

/* A statement that writes only through a present entry's payload: it claims
 * nothing for an absent key and has no slot of its own to write then. */
#ifndef STABLE
#define STABLE 0 /* whether an absent key must stay absent until it ends */
#endif
static int update_k(agent *a) {
    uint64_t *slot = wf_cmap_lock_present_entry(user_of(a), (const unsigned char *)&K, 8, 0, STABLE, &a->entry, NULL);
    if (slot == NULL)
        return 1;
    int found = a->entry.cell != NULL;
    if (found) {
        assert(inside_k == 0);
        inside_k = 1;
        *slot += 1;
        inside_k = 0;
    }
    wf_cmap_unlock_entry(user_of(a), &a->entry, found);
    return 0;
}

/* A statement that holds two keys at once, added in the given order. */
static int both(agent *a, const uint64_t *first, const uint64_t *second) {
    if (!a->inside) {
        wf_cmap_hold_begin(&a->hold, map);
        wf_cmap_hold_key(&a->hold, (const unsigned char *)first, 8);
        wf_cmap_hold_key(&a->hold, (const unsigned char *)second, 8);
        a->inside = 1;
    }
    if (wf_cmap_hold_take(user_of(a), &a->hold, NULL))
        return 1;
    a->inside = 0;
    ENTER_K();
    *(uint64_t *)wf_cmap_hold_slot(&a->hold, 0) += 1;
    *(uint64_t *)wf_cmap_hold_slot(&a->hold, 1) += 1;
    LEAVE_K();
    wf_cmap_hold_release(user_of(a), &a->hold, 0, 8, 0);
    return 0;
}

/* The statements of the case. GenMC inlines every call of a statement and
 * steps through its locals, so a case holds the code of no other. */
#define DOES(what) (1u << (what))
#if CASE == 1 || CASE == 2
enum { CASE_DOES = DOES(INSERT_G) | DOES(INSERT_K) | DOES(REMOVE_G) };
#elif CASE == 3
enum { CASE_DOES = DOES(INSERT_K) | DOES(REMOVE_K) };
#elif CASE == 4 || CASE == 14
enum { CASE_DOES = DOES(INSERT_K) | DOES(WHOLE) };
#elif CASE == 5
enum { CASE_DOES = DOES(INSERT_K) | DOES(REMOVE_K) | DOES(READ_K) };
#elif CASE == 6
enum { CASE_DOES = DOES(INSERT_G) | DOES(INSERT_K) };
#elif CASE == 7
enum { CASE_DOES = DOES(BOTH_KG) | DOES(BOTH_GK) };
#elif CASE == 8
enum { CASE_DOES = DOES(BOTH_KG) | DOES(INSERT_K) };
#elif CASE == 9
enum { CASE_DOES = DOES(INSERT_G) | DOES(INSERT_K) | DOES(INSERT_H) };
#elif CASE == 10
enum { CASE_DOES = DOES(INSERT_K) | DOES(UPDATE_K) };
#elif CASE == 11
enum { CASE_DOES = DOES(INSERT_K) | DOES(REMOVE_K) | DOES(UPDATE_K) };
#elif CASE == 12
enum { CASE_DOES = DOES(TAKE_K) | DOES(INSERT_G) | DOES(GIVE_K) | DOES(WHOLE) };
#elif CASE == 13
enum { CASE_DOES = DOES(INSERT_H) | DOES(TAKE_G) | DOES(INSERT_K) | DOES(GIVE_G) | DOES(WHOLE) };
#endif

static int perform(agent *a, int what) {
#define STATEMENT(name, ...) if ((CASE_DOES & DOES(name)) != 0 && what == name) { __VA_ARGS__; }
    STATEMENT(INSERT_K, return statement(a, &K, 1))
    STATEMENT(REMOVE_K, return statement(a, &K, 0))
    STATEMENT(INSERT_G, return statement(a, &G, 1))
    STATEMENT(REMOVE_G, return statement(a, &G, 0))
    STATEMENT(INSERT_H, return statement(a, &H, 1))
    STATEMENT(WHOLE, return whole(a))
    STATEMENT(READ_K, return read_k(a))
    STATEMENT(UPDATE_K, return update_k(a))
    STATEMENT(BOTH_KG, return both(a, &K, &G))
    STATEMENT(BOTH_GK, return both(a, &G, &K))
    STATEMENT(TAKE_K, return take_key(a, &a->other, &K, 1))
    STATEMENT(TAKE_G, return take_key(a, &a->other, &G, 0))
    /* The rest of a suspended statement runs on another thread, as the last
     * user. */
    STATEMENT(GIVE_K, a->user = WF_CMAP_MAX_USERS - 1; give_key(a, &a->other, 1, 1); return 0)
    STATEMENT(GIVE_G, a->user = WF_CMAP_MAX_USERS - 1; give_key(a, &a->other, 1, 0); return 0)
    assert(0 && "a statement the case does not list");
    return 0;
}

static void *work(void *arg) {
    agent *a = arg;
    self = a;
    for (; a->at < a->count; a->at++)
        if (perform(a, a->does[a->at]))
            return NULL;
    return NULL;
}

static agent agents[4];
/* Appends a statement to agent i's, which enter the map as user i, main's
 * as user 0. */
enum { MAIN = 3 };
static void does(int i, int what) {
    agents[i].user = i == MAIN ? 0 : i;
    agents[i].does[agents[i].count++] = what;
}
/* Main's own statement, with no other under way. */
static void now(int what) {
    agents[MAIN].at = agents[MAIN].count = 0;
    does(MAIN, what);
    work(&agents[MAIN]);
    assert(agents[MAIN].at == 1);
}
/* Runs the first n agents at once and then what a parked one left. */
static void together(int n) {
    pthread_t threads[3];
    for (int i = 0; i < n; i++)
        pthread_create(&threads[i], NULL, work, &agents[i]);
    for (int i = 0; i < n; i++)
        pthread_join(threads[i], NULL);
    for (int i = 0; i < n; i++) {
        agent *a = &agents[i];
        if (a->at == a->count)
            continue;
        assert(atomic_load(&a->woken));
        work(a);
        assert(a->at == a->count);
    }
}

/* The key's cells and its slot's value once every statement has ended. */
static int cells_of(uint64_t key, uint64_t *value) {
    table *t = atomic_load(&map->current);
    int n = 0;
    for (uint64_t i = 0; i < t->capacity; i++) {
        uint64_t k = atomic_load(&t->cells[i].key);
        assert(!(k & (LOCKED | PENDING)));
        if (k == EMPTY || k == REMOVED)
            continue;
        node *found = node_at(&t->cells[i]);
        if (*(uint64_t *)(void *)found->bytes == key) {
            n++;
            *value = *(uint64_t *)slot_of(map, found);
        }
    }
    return n;
}

int main(void) {
    map = wf_cmap_create_entries(8, 8, 1);
    for (int i = 0; i < WF_CMAP_MAX_USERS; i++)
        wf_cmap_user_at(map, (unsigned)i);
    K = 1;
    G = 2;
    while (start_in(G) != start_in(K))
        G++;
    uint64_t value = 0;
#if CASE == 1 /* the first protocol's second cell: K beside a removal of G */
    now(INSERT_G);
    does(0, INSERT_K);
    does(1, REMOVE_G);
    does(1, INSERT_K);
    together(2);
    assert(cells_of(K, &value) == 1);
    assert(value == 2);
#elif CASE == 2 /* the same with the removal on a thread of its own */
    now(INSERT_G);
    does(0, INSERT_K);
    does(1, INSERT_K);
    does(2, REMOVE_G);
    together(3);
    assert(cells_of(K, &value) == 1);
    assert(value == 2);
#elif CASE == 3 /* a key present and absent in turn */
    does(0, INSERT_K);
    does(1, REMOVE_K);
    together(2);
    assert(cells_of(K, &value) <= 1);
#elif CASE == 4 /* a hold of the whole map beside a statement */
    does(0, INSERT_K);
    does(1, WHOLE);
    together(2);
    assert(cells_of(K, &value) == 1);
    assert(value == 1);
#elif CASE == 5 /* a reader beside a writer that removes */
    now(INSERT_K);
    does(0, REMOVE_K);
    does(1, READ_K);
    together(2);
    assert(cells_of(K, &value) == 0);
#elif CASE == 6 /* the third claim starts a move */
    now(INSERT_G);
    G += 1;
    now(INSERT_G);
    does(0, INSERT_K);
    does(1, INSERT_K);
    together(2);
    assert(cells_of(K, &value) == 1);
    assert(value == 2);
#elif CASE == 7 || CASE == 8 /* two keys at once, beside the same or one key */
    does(0, BOTH_KG);
    does(1, CASE == 7 ? BOTH_GK : INSERT_K);
    together(2);
    assert(cells_of(K, &value) == 1);
    assert(value == 2);
    assert(cells_of(G, &value) == 1);
    assert(value == (CASE == 7 ? 2 : 1));
#elif CASE == 9 /* a claim beside the move another key's claim starts */
    now(INSERT_G);
    G += 1;
    now(INSERT_G);
    H = G + 1;
    does(0, INSERT_K);
    does(1, INSERT_H);
    together(2);
    assert(cells_of(K, &value) == 1);
    assert(value == 1);
    assert(cells_of(H, &value) == 1);
    assert(value == 1);
#elif CASE == 10 /* a payload-only statement beside the key's claim */
    does(0, INSERT_K);
    does(1, UPDATE_K);
    together(2);
    assert(cells_of(K, &value) == 1);
    assert(value == 1 || value == 2);
#elif CASE == 11 /* a payload-only statement beside the key's removal */
    now(INSERT_K);
    does(0, REMOVE_K);
    does(1, UPDATE_K);
    together(2);
    assert(cells_of(K, &value) == 0);
#elif CASE == 12
    /* A statement suspended with K, another of its user on G, and the first
     * ended as another user, beside a hold of the whole map. */
    does(0, TAKE_K);
    does(0, INSERT_G);
    does(0, GIVE_K);
    does(1, WHOLE);
    together(2);
    assert(cells_of(K, &value) == 1);
    assert(value == 1);
    assert(cells_of(G, &value) == 1);
    assert(value == 1);
#elif CASE == 13
    /* The third claim's release starts a move while a suspended statement
     * holds G: the release lists the block from G's cell on, or waits for
     * the cell, and the next whole hold finishes the move. */
    H = G + 1;
    now(INSERT_H);
    now(TAKE_G);
    agents[1].other = agents[MAIN].other;
    does(0, INSERT_K);
    does(1, GIVE_G);
    together(2);
    now(WHOLE);
    assert(atomic_load(&map->listed) == NULL);
    assert(cells_of(K, &value) == 1);
    assert(value == 1);
    assert(cells_of(G, &value) == 1);
    assert(value == 1);
    assert(cells_of(H, &value) == 1);
    assert(value == 1);
#elif CASE == 14 /* a statement that meets a hold, before the next hold */
    does(0, INSERT_K);
    does(1, WHOLE);
    does(1, WHOLE);
    together(2);
    assert(cells_of(K, &value) == 1);
    assert(value == 1);
#else
#error "no such CASE"
#endif
    return 0;
}
