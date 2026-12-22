/* The runtime's concurrent map under GenMC: the production source
 * (concurrent_map.c) with this file as its host, a table of four cells and
 * keys of eight bytes. Each CASE is one small client, whose every execution
 * under the memory model GenMC visits. A race on the plain words `inside`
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
#ifdef HASTY /* one wait, of 16 pauses, uses up a statement's patience, so it holds the whole map */
static _Thread_local int patient;
#define WF_CMAP_PATIENCE(u) (patient = 16, 0ull)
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
#define WF_CMAP_MAX_USERS (CASE == 2 ? 3 : 2)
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
#include "concurrent_map.c"

static wf_cmap *map;
/* Keys the case picks at start: K and L start at one cell, or have one hash
 * when the build narrows it. */
static uint64_t K, G, H;
static int inside_k;
#ifdef CELLS_ONLY /* no plain word: a fault shows as the key's cells at the end */
#define INSIDE NULL
#else
#define INSIDE (&inside_k)
#endif

static uint64_t start_in(uint64_t key) {
    return position_of(tag_of((const unsigned char *)&key, 8)) >> 62;
}

static void statement(int user, const uint64_t *key, int present, int *inside) {
    wf_cmap_user *u = &map->users[user];
    wf_cmap_entry e;
    uint64_t *slot = wf_cmap_lock_entry(u, (const unsigned char *)key, 8, 0, &e);
    if (inside != NULL) {
        assert(*inside == 0);
        *inside = 1;
    }
    *slot += 1;
    if (inside != NULL)
        *inside = 0;
    wf_cmap_unlock_entry(u, &e, 0, present);
}

static void *insert_k(void *arg) { statement((int)(intptr_t)arg, &K, 1, INSIDE); return NULL; }
static void *toggle_k(void *arg) { statement((int)(intptr_t)arg, &K, 0, INSIDE); return NULL; }
static void *insert_h(void *arg) { statement((int)(intptr_t)arg, &H, 1, NULL); return NULL; }
static void *remove_g(void *arg) { statement((int)(intptr_t)arg, &G, 0, NULL); return NULL; }
static void *remove_g_insert_k(void *arg) {
    statement((int)(intptr_t)arg, &G, 0, NULL);
    statement((int)(intptr_t)arg, &K, 1, INSIDE);
    return NULL;
}
static int seen_whole;
static void *whole(void *arg) {
    wf_cmap_user *u = &map->users[(int)(intptr_t)arg];
    wf_cmap_hold(u);
    assert(inside_k == 0);
    seen_whole = 1;
    wf_cmap_unhold(u);
    return NULL;
}
static void *read_k(void *arg) {
    wf_cmap_user *u = &map->users[(int)(intptr_t)arg];
    wf_cmap_entry e;
    const uint64_t *slot = wf_cmap_read_entry(u, (const unsigned char *)&K, 8, 0, &e);
    assert(*slot <= 2);
    wf_cmap_unread_entry(u, &e, 0);
    return NULL;
}

/* A statement that writes only through a present entry's payload: it claims
 * nothing for an absent key and has no slot of its own to write then. */
#ifndef STABLE
#define STABLE 0 /* whether an absent key must stay absent until it ends */
#endif
static void *update_k(void *arg) {
    wf_cmap_user *u = &map->users[(int)(intptr_t)arg];
    wf_cmap_entry e;
    uint64_t *slot = wf_cmap_lock_present_entry(u, (const unsigned char *)&K, 8, 0, STABLE, &e);
    int found = e.cell != NULL;
    if (found) {
        assert(inside_k == 0);
        inside_k = 1;
        *slot += 1;
        inside_k = 0;
    }
    wf_cmap_unlock_entry(u, &e, 0, found);
    return NULL;
}

/* A statement that holds two keys at once, added in the given order. */
static void both(int user, const uint64_t *first, const uint64_t *second) {
    wf_cmap_user *u = &map->users[user];
    wf_cmap_holding hold;
    wf_cmap_hold_begin(&hold, map);
    wf_cmap_hold_key(&hold, (const unsigned char *)first, 8);
    wf_cmap_hold_key(&hold, (const unsigned char *)second, 8);
    wf_cmap_hold_take(u, &hold);
    if (INSIDE != NULL) {
        assert(inside_k == 0);
        inside_k = 1;
    }
    *(uint64_t *)wf_cmap_hold_slot(&hold, 0) += 1;
    *(uint64_t *)wf_cmap_hold_slot(&hold, 1) += 1;
    if (INSIDE != NULL)
        inside_k = 0;
    wf_cmap_hold_release(&hold, 0, 8, 0);
}
static void *both_kg(void *arg) { both((int)(intptr_t)arg, &K, &G); return NULL; }
static void *both_gk(void *arg) { both((int)(intptr_t)arg, &G, &K); return NULL; }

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
    pthread_t a, b;
    map = wf_cmap_create_entries(8, 8, 1);
    for (int i = 0; i < WF_CMAP_MAX_USERS; i++)
        wf_cmap_user_at(map, (unsigned)i);
    K = 1;
    G = 2;
    while (start_in(G) != start_in(K))
        G++;
    uint64_t value = 0;
#if CASE == 1 /* the first protocol's second cell: K beside a removal of G */
    statement(0, &G, 1, NULL);
    pthread_create(&a, NULL, insert_k, (void *)0);
    pthread_create(&b, NULL, remove_g_insert_k, (void *)1);
    pthread_join(a, NULL);
    pthread_join(b, NULL);
    assert(cells_of(K, &value) == 1);
    assert(value == 2);
#elif CASE == 2 /* the same with the removal on a thread of its own */
    pthread_t c;
    statement(0, &G, 1, NULL);
    pthread_create(&a, NULL, insert_k, (void *)0);
    pthread_create(&b, NULL, insert_k, (void *)1);
    pthread_create(&c, NULL, remove_g, (void *)2);
    pthread_join(a, NULL);
    pthread_join(b, NULL);
    pthread_join(c, NULL);
    assert(cells_of(K, &value) == 1);
    assert(value == 2);
#elif CASE == 3 /* a key present and absent in turn */
    pthread_create(&a, NULL, insert_k, (void *)0);
    pthread_create(&b, NULL, toggle_k, (void *)1);
    pthread_join(a, NULL);
    pthread_join(b, NULL);
    assert(cells_of(K, &value) <= 1);
#elif CASE == 4 /* a hold of the whole map beside a statement */
    pthread_create(&a, NULL, insert_k, (void *)0);
    pthread_create(&b, NULL, whole, (void *)1);
    pthread_join(a, NULL);
    pthread_join(b, NULL);
    assert(cells_of(K, &value) == 1);
    assert(value == 1);
#elif CASE == 5 /* a reader beside a writer that removes */
    statement(0, &K, 1, NULL);
    pthread_create(&a, NULL, toggle_k, (void *)0);
    pthread_create(&b, NULL, read_k, (void *)1);
    pthread_join(a, NULL);
    pthread_join(b, NULL);
    assert(cells_of(K, &value) == 0);
#elif CASE == 6 /* the third claim starts a move */
    statement(0, &G, 1, NULL);
    G += 1;
    statement(0, &G, 1, NULL);
    pthread_create(&a, NULL, insert_k, (void *)0);
    pthread_create(&b, NULL, insert_k, (void *)1);
    pthread_join(a, NULL);
    pthread_join(b, NULL);
    assert(cells_of(K, &value) == 1);
    assert(value == 2);
#elif CASE == 7 || CASE == 8 /* two keys at once, beside the same or one key */
    pthread_create(&a, NULL, both_kg, (void *)0);
    pthread_create(&b, NULL, CASE == 7 ? both_gk : insert_k, (void *)1);
    pthread_join(a, NULL);
    pthread_join(b, NULL);
    assert(cells_of(K, &value) == 1);
    assert(value == 2);
    assert(cells_of(G, &value) == 1);
    assert(value == (CASE == 7 ? 2 : 1));
#elif CASE == 9 /* a claim beside the move another key's claim starts */
    statement(0, &G, 1, NULL);
    G += 1;
    statement(0, &G, 1, NULL);
    H = G + 1;
    pthread_create(&a, NULL, insert_k, (void *)0);
    pthread_create(&b, NULL, insert_h, (void *)1);
    pthread_join(a, NULL);
    pthread_join(b, NULL);
    assert(cells_of(K, &value) == 1);
    assert(value == 1);
    assert(cells_of(H, &value) == 1);
    assert(value == 1);
#elif CASE == 10 /* a payload-only statement beside the key's claim */
    pthread_create(&a, NULL, insert_k, (void *)0);
    pthread_create(&b, NULL, update_k, (void *)1);
    pthread_join(a, NULL);
    pthread_join(b, NULL);
    assert(cells_of(K, &value) == 1);
    assert(value == 1 || value == 2);
#elif CASE == 11 /* a payload-only statement beside the key's removal */
    statement(0, &K, 1, NULL);
    pthread_create(&a, NULL, toggle_k, (void *)0);
    pthread_create(&b, NULL, update_k, (void *)1);
    pthread_join(a, NULL);
    pthread_join(b, NULL);
    assert(cells_of(K, &value) == 0);
#else
#error "no such CASE"
#endif
    return 0;
}
