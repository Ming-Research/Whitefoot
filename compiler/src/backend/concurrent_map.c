/* The runtime's concurrent map (concurrent_map.h). Its design and the
 * measurements behind it are in research/investigations/concurrent-map/
 * DESIGN.md, "The index".
 *
 * Open addressing with linear probing over 16-byte cells, a key word and a
 * value, so that most operations touch one cache line. The key word's top
 * bit locks the cell, and in a map of entries the next marks a claim not yet
 * settled; zero is an empty cell and KEY_MASK a removed one, so keys lie in
 * [1, 2^62 - 2].
 *
 * A writer locks its key's cell by compare-and-swap, runs once and stores
 * the key back: changes to a key are exclusive. A reader takes no lock: it
 * waits while the cell is locked, since a claimed cell has no value yet, and
 * then reads the value. A cell never holds another key and its value is
 * written by one store, so the value read is one the key held during the
 * read; an entry larger than a word will need a version. A removed key
 * leaves its cell marked removed until the table is moved, so a probe never
 * stops early, and a probe that has seen every cell stops there.
 *
 * A table is moved, to a larger one or to one of its own size that drops
 * removed cells, once half its cells are used: one writer makes the next
 * table, and writers that meet the move copy blocks of cells into it and
 * then retry there. A writer checks for a move after it locks its cell and
 * gives the cell back unchanged when one has begun, and a mover publishes
 * the move before it reads a cell and waits while the cell is locked, all
 * sequentially consistent: either the mover sees the writer's lock, or the
 * writer sees the move. So a mover only reads the cells, and readers go on
 * reading cells no writer changes again. Each user publishes the table it works in, as
 * growt's handles do, and a moved table is freed once no user is in it; the
 * cells of the last one freed are kept for the next move to that size, so a
 * map whose size holds steady moves between warm tables.
 *
 * model/map.c checks every execution of the claims, holds, reads and moves in
 * small clients under the C11 memory model (model/run.sh); whether a wait
 * ends, swaps, scans and the reserve's release are outside them.
 *
 * Built with WF_CMAP_LOCKED_READ, a read of a word locks its cell like a
 * writer; it is kept for measurement beside the lock-free read.
 *
 * The file that includes this one supplies the host: WF_CMAP_TAKE(bytes) and
 * WF_CMAP_GIVE(block, bytes) for small blocks aligned to 16 bytes, which the
 * runtime takes from its own pool and never from the program's allocator
 * [STOR-8]; WF_CMAP_YIELD() to give up the processor;
 * WF_CMAP_EXHAUSTED() when memory is short; and WF_CMAP_HEAP_CHANGE(delta)
 * for the live requested bytes outside that pool [PRE-2]. Cell arrays of
 * 2 MiB or more and the chunks entries are carved from are mapped from the
 * host here. For maps of entries it supplies the waits of a statement, which
 * suspend it with what it holds: WF_CMAP_SELF(), a name of the running
 * statement, never NULL while one runs; WF_CMAP_LOCK_TAKE(lock, write,
 * frame) and WF_CMAP_LOCK_GIVE(lock, write) on the map's lock of
 * WF_CMAP_LOCK_BYTES, where a take answers 0 once it has the lock and 1 when
 * the statement is to suspend and to call again, and waiters are granted the
 * lock in the order they asked; WF_CMAP_PARK(frame), which arms the
 * statement's suspension and answers a name for WF_CMAP_WAKE(name) to end it
 * by, WF_CMAP_UNPARK(), which takes that back while no one can have the
 * name, and WF_CMAP_RESUMED(), called first after such a suspension. It may
 * also supply WF_CMAP_HOST_FIELDS, members of its own
 * placed in every map,
 * WF_CMAP_CURRENT_USER(map), the user the calling thread holds, whose
 * spare memory a hold's keys then reuse, and WF_CMAP_SPARE_KEYS(), a
 * `void *` place only the calling thread uses, where the memory of the last
 * key set it freed is kept for its next one, its release and its reuse
 * recorded through WF_CMAP_HEAP_CHANGE as a give and a take would be.
 * WF_CMAP_REFUSED(reason) is the runtime's internal error for a request no
 * accepted program makes; it does not return. Without the includer's, it
 * writes the reason to the standard error stream and aborts: a bare abort
 * leaves nothing to tell it from the others, and on Windows ends the
 * process through the fast-fail path with no message at all.
 */
#if !defined(WF_CMAP_TAKE) || !defined(WF_CMAP_GIVE) || !defined(WF_CMAP_YIELD) || !defined(WF_CMAP_EXHAUSTED)
#error "the includer supplies WF_CMAP_TAKE, WF_CMAP_GIVE, WF_CMAP_YIELD and WF_CMAP_EXHAUSTED"
#endif
#ifndef WF_CMAP_HEAP_CHANGE
#error "the includer supplies WF_CMAP_HEAP_CHANGE for storage outside its pool"
#endif
#if !defined(WF_CMAP_SELF) || !defined(WF_CMAP_LOCK_TAKE) || !defined(WF_CMAP_LOCK_GIVE) || \
    !defined(WF_CMAP_PARK) || !defined(WF_CMAP_UNPARK) || !defined(WF_CMAP_RESUMED) || !defined(WF_CMAP_WAKE)
#error "the includer supplies the waits of a map of entries"
#endif
#ifndef WF_CMAP_CURRENT_USER
#define WF_CMAP_CURRENT_USER(map) ((wf_cmap_user *)NULL)
#endif
/* The size the includer's pool grants a request of `bytes`, which its heap
 * reading counts [PRE-2]; the request itself when it grants exactly. */
#ifndef WF_CMAP_GRANTED
#define WF_CMAP_GRANTED(bytes) (bytes)
#endif

#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#if defined(_WIN32)
#include <windows.h>
#else
#include <sys/mman.h>
#endif

#include "concurrent_map.h"
#include <assert.h>
/* The reason of the refusal of a write selection under a read-only hold. */
#define WF_CMAP_WRITE_UNDER_READ "write selection under a read-only whole hold"
#ifndef WF_CMAP_REFUSED
#define WF_CMAP_REFUSED(reason) wf_cmap_refuse(reason)
#endif
static _Noreturn void wf_cmap_refuse(const char *reason) {
    (void)fprintf(stderr, "whitefoot runtime: %s\n", reason);
    (void)fflush(stderr);
    abort();
}

/* The map's test drives interleavings through these points: a writer that
 * is about to claim an empty or removed cell for an entry's key, and one
 * about to lock a cell of its key's hash. */
#ifndef WF_CMAP_BEFORE_CLAIM
#define WF_CMAP_BEFORE_CLAIM(t, index) ((void)0)
#endif
#ifndef WF_CMAP_BEFORE_LOCK
#define WF_CMAP_BEFORE_LOCK(c) ((void)0)
#endif
/* And a reader that has found its entry, before it looks for a move. */
#ifndef WF_CMAP_READ_FOUND
#define WF_CMAP_READ_FOUND(t) ((void)0)
#endif
/* And a statement over the whole map that has closed the gate to keyed
 * statements. */
#ifndef WF_CMAP_HOLD_CLOSED
#define WF_CMAP_HOLD_CLOSED(u) ((void)0)
#endif
/* A test's own count of what a statement really waited: STARTED where its
 * patience begins, PAUSED for the pauses made and for each retry, GAVE_UP
 * where it has waited past its patience. */
#ifndef WF_CMAP_STARTED
#define WF_CMAP_STARTED(u) ((void)0)
#endif
#ifndef WF_CMAP_PAUSED
#define WF_CMAP_PAUSED(pauses) ((void)0)
#endif
#ifndef WF_CMAP_GAVE_UP
#define WF_CMAP_GAVE_UP(u) ((void)0)
#endif
/* And a writer about to help a move out of one of map's tables to its end. */
#ifndef WF_CMAP_FINISHING
#define WF_CMAP_FINISHING(map) ((void)0)
#endif
/* And a swap of two maps' entries that holds both maps' locks, before it
 * exchanges anything. */
#ifndef WF_CMAP_SWAPPING
#define WF_CMAP_SWAPPING(a, b) ((void)0)
#endif

/* The pauses a keyed statement waits for cells, with each retry it makes
 * counted as one, over every probe and table it tries, past which it asks
 * for the whole map instead, where it parks (wf_cmap_lock_entry): 0.77 ms on
 * the measuring host, far past a statement's usual wait, so that the hold is
 * a bound and not a path the map takes under ordinary contention. The map's
 * test sets it per user. A mover waits as long over the cells of one block
 * of a map of entries before it leaves the rest of the block to a whole
 * hold (move_block). Neither wait yields the processor (wait_for_cell). */
#define PATIENCE (1ull << 16)
#ifndef WF_CMAP_PATIENCE
#define WF_CMAP_PATIENCE(u) PATIENCE
#endif
#ifndef WF_CMAP_MOVE_PATIENCE
#define WF_CMAP_MOVE_PATIENCE PATIENCE
#endif

/* And each cell or listed node an exclusive write looks at, which the test
 * counts. */
#ifndef WF_CMAP_OWN_STEP
#define WF_CMAP_OWN_STEP() ((void)0)
#endif

#include "concurrent_map_layout.h"

static inline void pause_once(void) {
#if defined(__x86_64__) || defined(__i386__)
    __builtin_ia32_pause();
#elif defined(__aarch64__)
    __asm__ volatile("yield");
#endif
}

/* Waits a little longer each round, then yields the processor. Answers the
 * pauses it waited. For a wait on a step of a running thread, which no
 * patience bounds: a yield lasts as long as the host likes. */
static inline unsigned back_off(unsigned *round) {
    unsigned spins = *round < 6 ? 1u << *round : 64u;
    for (unsigned i = 0; i < spins; i++)
        pause_once();
    if (++*round > 64) {
        WF_CMAP_YIELD();
        *round = 6;
    }
    return spins;
}

/* The wait that keeps the processor, which every wait that patience bounds
 * makes, so that a bound counted in pauses bounds how long its thread waits.
 * A writer that finds its key's cell locked waits 16 pauses, then twice as
 * long each time up to 1024, about 0.2 to 12 microseconds on the measuring
 * host and as long as a sleep and wake by the system: the holder then makes
 * many changes in a row rather than handing the cell's line to a waiter on
 * each. Answers the pauses it waited. A writer of a word's key can be
 * overtaken without bound; a keyed statement that has waited its patience
 * asks for the whole map instead (wf_cmap_lock_entry). */
static inline unsigned wait_for_cell(unsigned *round) {
    unsigned shift = *round < 6 ? *round + 4 : 10;
    for (unsigned i = 0; i < (1u << shift); i++)
        pause_once();
    if (*round < 6)
        ++*round;
    return 1u << shift;
}

/* One multiplication by the 64-bit golden ratio: cheap, and it spreads keys
 * over the high bits the starting cell is taken from. The product is the
 * key's position [SHARE-1]: odd multiplication is a bijection of 64-bit
 * words, so distinct keys have distinct positions, and a key's starting
 * cell is its position's top bits in a table of every size, which is what
 * lets a scan resume across moves (wf_cmap_scan). */
static inline uint64_t position_of(uint64_t key) { return key * 0x9E3779B97F4A7C15ull; }
static inline uint64_t start_of(const table *t, uint64_t key) { return position_of(key) >> t->shift; }

static inline void check_key(uint64_t key) {
    if (__builtin_expect(key == EMPTY || key >= REMOVED, 0))
        wf_cmap_refuse("invalid concurrent map key tag");
}

/* A cell array the map keeps as its spare is owned by the map yet used by no
 * table, so AddressSanitizer sees a live allocation and reports a stale
 * reader of it never. Under AddressSanitizer the spare is poisoned while it
 * is kept and unpoisoned when a table takes it or it is freed. Retired
 * tables a user may still read are not poisoned, and the pool's returned
 * blocks are the pool's to poison: its free list writes them, and another
 * allocation may take one. The two prototypes are the sanitizer header's,
 * which a packaged toolchain need not carry. */
#if defined(__SANITIZE_ADDRESS__)
#define CMAP_ADDRESS_CHECKS 1
#elif defined(__has_feature)
#if __has_feature(address_sanitizer)
#define CMAP_ADDRESS_CHECKS 1
#endif
#endif
#ifdef CMAP_ADDRESS_CHECKS
void __asan_poison_memory_region(void const volatile *addr, size_t size);
void __asan_unpoison_memory_region(void const volatile *addr, size_t size);
#define CMAP_POISON(p, bytes) __asan_poison_memory_region((p), (bytes))
#define CMAP_UNPOISON(p, bytes) __asan_unpoison_memory_region((p), (bytes))
#else
#define CMAP_POISON(p, bytes) ((void)(p), (void)(bytes))
#define CMAP_UNPOISON(p, bytes) ((void)(p), (void)(bytes))
#endif

/* A returned small entry keeps its free-list link in the first ASan shadow
 * granule. The rest is no longer reachable by any entry reader. */
#define FREE_ENTRY_LINK_BYTES 8u
_Static_assert(sizeof(free_entry) <= FREE_ENTRY_LINK_BYTES, "entry free-list link fits its granule");
_Static_assert(ENTRY_GRAIN % FREE_ENTRY_LINK_BYTES == 0, "entry nodes start on a shadow boundary");

/* Host memory, zeroed, in a run of whole pages: aligned to and advised into
 * huge pages when it is 2 MiB or more, since a random probe in a large table
 * otherwise pays a page walk on most accesses. */
static void *host_map(size_t bytes) {
#if defined(_WIN32)
    return VirtualAlloc(NULL, bytes, MEM_RESERVE | MEM_COMMIT, PAGE_READWRITE);
#else
    if (bytes < HUGE_BYTES) {
        void *p = mmap(NULL, bytes, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        return p == MAP_FAILED ? NULL : p;
    }
    char *raw = mmap(NULL, bytes + HUGE_BYTES, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (raw == MAP_FAILED)
        return NULL;
    char *start = (char *)(((uintptr_t)raw + HUGE_BYTES - 1) & ~(uintptr_t)(HUGE_BYTES - 1));
    if (start > raw)
        munmap(raw, (size_t)(start - raw));
    munmap(start + bytes, (size_t)(raw + HUGE_BYTES - start));
#if defined(MADV_HUGEPAGE) && !defined(WF_CMAP_NO_HUGE)
    madvise(start, bytes, MADV_HUGEPAGE);
#endif
    return start;
#endif
}

static void host_unmap(void *p, size_t bytes) {
#if defined(_WIN32)
    (void)bytes;
    VirtualFree(p, 0, MEM_RELEASE);
#else
    munmap(p, bytes);
#endif
}

static void *take(size_t bytes) {
    void *p = WF_CMAP_TAKE(bytes);
    if (p == NULL)
        WF_CMAP_EXHAUSTED();
    return p;
}

/* Cell arrays of 2 MiB or more come from the host, so that their pages
 * arrive zeroed when first touched, by whichever mover touches them, instead
 * of being cleared up front by one thread; smaller ones from the pool. */
static cell *new_cells(uint64_t count) {
    size_t bytes = count * sizeof(cell);
    if (bytes < HUGE_BYTES) {
        cell *c = take(bytes);
        memset(c, 0, bytes);
        return c;
    }
    cell *c = host_map(bytes);
    if (c == NULL)
        WF_CMAP_EXHAUSTED();
    WF_CMAP_HEAP_CHANGE((int64_t)bytes);
    return c;
}

static void free_cells(cell *c, uint64_t count) {
    size_t bytes = count * sizeof(cell);
    /* A kept spare is poisoned; the pool writes a returned block, and an
     * unmapped range must not keep its shadow for the next mapping there. */
    CMAP_UNPOISON(c, bytes);
    if (bytes < HUGE_BYTES)
        WF_CMAP_GIVE(c, bytes);
    else {
        WF_CMAP_HEAP_CHANGE(-(int64_t)bytes);
        host_unmap(c, bytes);
    }
}

static void lock_map(wf_cmap *map) {
    unsigned round = 0;
    while (atomic_exchange_explicit(&map->lock, 1, memory_order_acquire))
        back_off(&round);
}

static void unlock_map(wf_cmap *map) { atomic_store_explicit(&map->lock, 0, memory_order_release); }

/* A table of at least capacity cells, a power of two, on the map's spare
 * cells when they are that size. */
static table *new_table(wf_cmap *map, uint64_t capacity) {
    table *t = take(sizeof *t);
    memset(t, 0, sizeof *t);
    unsigned bits = 0;
    while ((1ull << bits) < capacity)
        bits++;
    t->capacity = 1ull << bits;
    t->mask = t->capacity - 1;
    t->shift = 64 - bits;
    cell *spare = NULL;
    if (map != NULL) {
        lock_map(map);
        if (map->spare != NULL && map->spare_capacity == t->capacity) {
            spare = map->spare;
            map->spare = NULL;
        }
        unlock_map(map);
    }
    if (spare != NULL) {
        CMAP_UNPOISON(spare, t->capacity * sizeof(cell));
        memset(spare, 0, t->capacity * sizeof(cell));
        t->cells = spare;
    } else {
        t->cells = new_cells(t->capacity);
    }
    return t;
}

static void free_table(table *t) {
    free_cells(t->cells, t->capacity);
    WF_CMAP_GIVE(t, sizeof *t);
}

static void count(wf_cmap_user *u, int64_t used, int64_t live) {
    atomic_store_explicit(&u->used, atomic_load_explicit(&u->used, memory_order_relaxed) + used,
                          memory_order_relaxed);
    atomic_store_explicit(&u->live, atomic_load_explicit(&u->live, memory_order_relaxed) + live,
                          memory_order_relaxed);
}

static void totals(wf_cmap *map, int64_t *used, int64_t *live) {
    int64_t u = atomic_load_explicit(&map->folded_used, memory_order_relaxed);
    int64_t l = atomic_load_explicit(&map->folded_live, memory_order_relaxed);
    int n = atomic_load_explicit(&map->users_seen, memory_order_acquire);
    for (int i = 0; i < n; i++) {
        u += atomic_load_explicit(&map->users[i].used, memory_order_relaxed);
        l += atomic_load_explicit(&map->users[i].live, memory_order_relaxed);
    }
    *used = u;
    *live = l;
}

/* Detaches unprotected retired tables, newest first, under map->lock.
 * Entry users keep their publication between statements, so a matching
 * publication protects a table only while the user is active. Read the
 * publication before active: a different publication follows the user's
 * last access to this table, and the publication/recheck handshake makes
 * a user publishing it after this scan observe its retirement.
 *
 * `active` counts the statements that entered as the user, one of which may
 * be suspended or have resumed on another thread. A cell such a statement
 * holds keeps its table current (move_block), so no statement holds a part
 * of a table detached here, and an unlock on another thread publishes the
 * table as its own user before it frees the cell (pin_table).
 *
 * For a matching publication, let A be the keyed user's SC active increment,
 * C its SC current-table read (use_current's fast path or switch_table's
 * recheck), R the SC store that replaces this table as current, and S this
 * scan's SC active load. A user able to access the old table has A<C<R<S.
 * Thus S cannot read the inactive value preceding A: it sees an active
 * value, or the zero a later SC decrement left after the last table access
 * and the statement's part of any move. Reusing a cached publication therefore
 * needs the SC current read even when no new publication store is needed.
 * If S sees inactivity and the next statement's A follows S, R<S<A<C:
 * that statement's SC current read cannot return the retired table.
 *
 * A whole hold has no active mark. Snapshot the gate once, SC: if closed,
 * retain every retired table. Every retirement considered here precedes
 * that snapshot under map->lock. A hold closing the gate afterward can
 * only begin with the newer current table; a hold the snapshot misses
 * because it already reopened the gate has finished its table accesses.
 * Reads under outer ownership or shared-state exclusion, including scans,
 * may take no map gate or user publication: that exclusion keeps their
 * current table stable, and this scan detaches only retired tables.
 * Word-map users have no statement activity protocol: their matching
 * publications always protect until switch_table or wf_cmap_leave, using
 * the original SC publication/current-recheck handshake alone. slot_size
 * is immutable after construction, zero for word maps and nonzero for
 * entry maps, so this distinction needs no separate atomic flag. */
static table *detach_retired_locked(wf_cmap *map) {
    if (atomic_load_explicit(&map->gate, memory_order_seq_cst) != 0)
        return NULL;
    int n = atomic_load_explicit(&map->users_seen, memory_order_seq_cst);
    table *kept = NULL, **tail = &kept;
    table *ready = NULL, **ready_tail = &ready;
    for (table *r = atomic_load_explicit(&map->retired, memory_order_relaxed), *older; r != NULL; r = older) {
        older = r->older;
        int in_use = 0;
        for (int i = 0; i < n && !in_use; i++) {
            wf_cmap_user *u = &map->users[i];
            if (atomic_load_explicit(&u->in, memory_order_seq_cst) != (uintptr_t)r)
                continue;
#ifdef WF_CMAP_IGNORE_ACTIVITY
            /* The negative reserve test restores the idle executor pin. */
            in_use = 1;
#else
            in_use = map->slot_size == 0 || atomic_load_explicit(&u->active, memory_order_seq_cst) != 0;
#endif
        }
        if (in_use) {
            *tail = r;
            tail = &r->older;
        } else {
            *ready_tail = r;
            ready_tail = &r->older;
        }
    }
    *tail = NULL;
    *ready_tail = NULL;
    atomic_store_explicit(&map->retired, kept, memory_order_relaxed);
    return ready;
}

/* Frees the detached tables, keeping the cells of the newest when they
 * are the current table's size: a map whose size holds steady moves to a
 * table of the same size, which those cells then serve. Other sizes would
 * only serve a move back, so they are freed instead of held idle.
 * The current table read can change under the scan; a spare kept or freed
 * on a stale size costs one allocation or one idle array, never a wrong
 * table. */
static void free_detached_locked(wf_cmap *map, table *detached) {
    uint64_t size = atomic_load_explicit(&map->current, memory_order_acquire)->capacity;
    if (map->spare != NULL && map->spare_capacity != size) {
        free_cells(map->spare, map->spare_capacity);
        map->spare = NULL;
    }
    int spared = 0;
    for (table *r = detached, *older; r != NULL; r = older) {
        older = r->older;
        if (spared || r->capacity != size) {
            free_table(r);
        } else {
            if (map->spare != NULL)
                free_cells(map->spare, map->spare_capacity);
            /* Still a live allocation owned by this map, just as a small
             * spare remains a granted pool block: count until free_cells.
             * Reusing it neither allocates nor releases storage [PRE-2]. */
            map->spare = r->cells;
            map->spare_capacity = r->capacity;
            CMAP_POISON(r->cells, r->capacity * sizeof(cell));
            WF_CMAP_GIVE(r, sizeof *r);
            spared = 1;
        }
    }
}

static void reclaim(wf_cmap *map) {
    if (atomic_load_explicit(&map->lock, memory_order_relaxed) ||
        atomic_exchange_explicit(&map->lock, 1, memory_order_acquire))
        return;
    free_detached_locked(map, detach_retired_locked(map));
    unlock_map(map);
}

/* The current table, published as the one user u is in. */
static table *switch_table(wf_cmap_user *u) {
    wf_cmap *map = u->map;
    table *t = atomic_load_explicit(&map->current, memory_order_acquire);
    for (;;) {
        atomic_store_explicit(&u->in, (uintptr_t)t, memory_order_seq_cst);
        table *now = atomic_load_explicit(&map->current, memory_order_seq_cst);
        if (now == t)
            break;
        t = now;
    }
    if (atomic_load_explicit(&map->retired, memory_order_relaxed) != NULL)
        reclaim(map);
    return t;
}

static inline table *use_current(wf_cmap_user *u) {
    table *t = atomic_load_explicit(&u->map->current, memory_order_seq_cst);
    if (__builtin_expect(atomic_load_explicit(&u->in, memory_order_relaxed) == (uintptr_t)t, 1))
        return t;
    return switch_table(u);
}

/* Places a key moved from an older table. Only movers write a table that is
 * not yet current and no two move the same key, but two may reach one empty
 * cell, so a mover claims the cell before it writes the value. */
static void place(table *t, uint64_t key, uint64_t value) {
    for (uint64_t i = start_of(t, key);; i = (i + 1) & t->mask) {
        uint64_t expected = EMPTY;
        if (atomic_compare_exchange_strong_explicit(&t->cells[i].key, &expected, key | LOCKED,
                                                    memory_order_relaxed, memory_order_relaxed)) {
            atomic_store_explicit(&t->cells[i].value, value, memory_order_relaxed);
            atomic_store_explicit(&t->cells[i].key, key, memory_order_relaxed);
            return;
        }
    }
}

/* Leaves the rest of a block, from the cell at `index` on, to the next
 * statement that has the map to itself (finish_listed). */
static void list_block(wf_cmap *map, uint64_t block, uint64_t index) {
    listed_block *b = take(sizeof *b);
    b->block = block;
    b->index = index;
    b->next = atomic_load_explicit(&map->listed, memory_order_relaxed);
    while (!atomic_compare_exchange_weak_explicit(&map->listed, &b->next, b, memory_order_release,
                                                  memory_order_relaxed)) {
    }
}

/* Copies one block of t's keys, from the cell at index i on, into t's
 * successor, waiting out the writers that hold a cell; a writer that locks a
 * cell after this read sees the move and leaves the cell as it was. A
 * statement that holds a cell of a map of entries may compute or be
 * suspended for as long as it likes, so past a bounded wait, which keeps the
 * mover's processor (wait_for_cell), the mover lists the rest of the block and
 * answers 0; t then stays the current table, whose cells name every entry,
 * until the list is done. Answers 1 with the block copied to its end. */
static int move_block(wf_cmap *map, table *t, table *nt, uint64_t block, uint64_t i) {
    uint64_t end = (block + 1) * BLOCK < t->capacity ? (block + 1) * BLOCK : t->capacity;
    uint64_t waited = 0;
    for (; i < end; i++) {
        cell *c = &t->cells[i];
        uint64_t k = atomic_load_explicit(&c->key, memory_order_seq_cst);
        unsigned round = 0;
        while (k & LOCKED) {
            if (map->slot_size != 0 && waited > WF_CMAP_MOVE_PATIENCE) {
                list_block(map, block, i);
                return 0;
            }
            waited += wait_for_cell(&round);
            k = atomic_load_explicit(&c->key, memory_order_seq_cst);
        }
        if (k == EMPTY || k == REMOVED)
            continue;
        uint64_t value = atomic_load_explicit(&c->value, memory_order_seq_cst);
        if (map->slot_size != 0) {
            /* A reader that counted itself before this read finds the move
             * and leaves; one under way reads until it ends. */
            round = 0;
            while (value >> READER_SHIFT) {
                if (waited > WF_CMAP_MOVE_PATIENCE) {
                    list_block(map, block, i);
                    return 0;
                }
                waited += wait_for_cell(&round);
                value = atomic_load_explicit(&c->value, memory_order_seq_cst);
            }
        }
        place(nt, k, value);
    }
    return 1;
}

/* Counts a block of t moved; the mover of the last makes the successor
 * current and retires t. */
static void block_moved(wf_cmap *map, table *t, table *nt) {
    uint64_t blocks = (t->capacity + BLOCK - 1) / BLOCK;
    if (atomic_fetch_add_explicit(&t->moved, 1, memory_order_acq_rel) + 1 != blocks)
        return;
    /* Writers wait for the move, so the counts are settled: the new
     * table's used cells are its live keys. */
    int64_t used, live;
    totals(map, &used, &live);
    nt->base = used - live;
    atomic_store_explicit(&map->current, nt, memory_order_seq_cst);
    lock_map(map);
    t->older = atomic_load_explicit(&map->retired, memory_order_relaxed);
    atomic_store_explicit(&map->retired, t, memory_order_relaxed);
    unlock_map(map);
}

/* Moves blocks of t until none is left to claim. */
static void help(wf_cmap *map, table *t) {
    table *nt = atomic_load_explicit(&t->next, memory_order_acquire);
    uint64_t blocks = (t->capacity + BLOCK - 1) / BLOCK;
    for (;;) {
        uint64_t block = atomic_fetch_add_explicit(&t->claimed, 1, memory_order_relaxed);
        if (block >= blocks)
            return;
        if (move_block(map, t, nt, block, block * BLOCK))
            block_moved(map, t, nt);
    }
}

/* Helps the move out of t and waits until its successor is current: 1 then,
 * and 0 when a part of a block is listed, which only a statement that has
 * the map to itself finishes. The caller holds no cell of t. Other movers
 * run, so the wait is for their steps alone. */
static int finish_move(wf_cmap *map, table *t) {
    WF_CMAP_FINISHING(map);
    help(map, t);
    unsigned round = 0;
    while (atomic_load_explicit(&map->current, memory_order_acquire) == t) {
        if (atomic_load_explicit(&map->listed, memory_order_acquire) != NULL)
            return 0;
        back_off(&round);
    }
    return 1;
}

/* Finishes a move that a statement began and left unfinished, for a caller
 * that has the map to itself: no cell is locked or read, so every listed
 * block moves to its end. */
static void finish_listed(wf_cmap *map) {
    table *t = atomic_load_explicit(&map->current, memory_order_relaxed);
    table *nt = atomic_load_explicit(&t->next, memory_order_acquire);
    if (__builtin_expect(nt == NULL, 1))
        return;
    help(map, t);
    for (listed_block *b = atomic_exchange_explicit(&map->listed, NULL, memory_order_acquire), *next; b != NULL;
         b = next) {
        next = b->next;
        uint64_t block = b->block, index = b->index;
        WF_CMAP_GIVE(b, sizeof *b);
        if (move_block(map, t, nt, block, index))
            block_moved(map, t, nt);
    }
}

/* Cells for keys: the fewest, a power of two, that hold them in at most
 * num/den of the cells. */
static uint64_t cells_for(uint64_t keys, uint64_t num, uint64_t den) {
    uint64_t capacity = MIN_CELLS;
    while (capacity * num < keys * den)
        capacity <<= 1;
    return capacity;
}

/* Makes t's successor, unless another writer is making it: cells that hold
 * the live keys and `extra` more in at most three eighths of them, so that
 * at least an eighth more can be claimed before it moves in turn, and at
 * least half t's size. */
static void start_move_for(wf_cmap *map, table *t, uint64_t extra) {
    int idle = 0;
    if (atomic_load_explicit(&t->starting, memory_order_relaxed) != 0 ||
        !atomic_compare_exchange_strong_explicit(&t->starting, &idle, 1, memory_order_relaxed,
                                                 memory_order_relaxed))
        return;
    int64_t used, live;
    totals(map, &used, &live);
    uint64_t capacity = cells_for((live > 0 ? (uint64_t)live : 0) + extra, 3, 8);
    if (capacity < t->capacity / 2)
        capacity = t->capacity / 2 > MIN_CELLS ? t->capacity / 2 : MIN_CELLS;
    table *nt = new_table(map, capacity);
    atomic_store_explicit(&t->next, nt, memory_order_seq_cst);
}

static void start_move(wf_cmap *map, table *t) { start_move_for(map, t, 0); }

/* What a probe answers. SHARED: a hold's probe met a cell the hold has
 * locked itself, which only two of its keys of one hash make it do. */
enum { FOUND, CLAIMED, ABSENT, FULL, REUSED, IMPATIENT, MOVED, SHARED };

/* Locks key's cell in t, or with claim set locks an empty cell for it; FULL
 * when a claim found no empty cell in the whole table. */
static int acquire(table *t, uint64_t key, int claim, cell **out) {
    uint64_t i = start_of(t, key);
    uint64_t left = t->capacity;
    unsigned round = 0;
    for (;;) {
        cell *c = &t->cells[i];
        uint64_t k = atomic_load_explicit(&c->key, memory_order_acquire);
        uint64_t bare = k & ~LOCKED;
        if (bare == key) {
            if (k & LOCKED) {
                wait_for_cell(&round);
                continue;
            }
            if (atomic_compare_exchange_weak_explicit(&c->key, &k, k | LOCKED, memory_order_seq_cst,
                                                      memory_order_relaxed)) {
                *out = c;
                return FOUND;
            }
            continue;
        }
        if (bare == EMPTY) {
            if (!claim)
                return ABSENT;
            if (atomic_compare_exchange_weak_explicit(&c->key, &k, key | LOCKED, memory_order_seq_cst,
                                                      memory_order_relaxed)) {
                *out = c;
                return CLAIMED;
            }
            continue;
        }
        if (--left == 0)
            return claim ? FULL : ABSENT;
        i = (i + 1) & t->mask;
    }
}

/* After acquire answered r for c: 1 when no move out of t has begun, so the
 * cell is the writer's; otherwise 0, with the cell given back unchanged, a
 * claimed one as removed, since another writer may have probed past it to a
 * later cell. */
static int keep_cell(table *t, cell *c, int r, uint64_t key) {
    if (atomic_load_explicit(&t->next, memory_order_seq_cst) == NULL)
        return 1;
    atomic_store_explicit(&c->key, r == FOUND ? key : REMOVED, memory_order_release);
    return 0;
}

/* Locks key's cell in the current table, helping any move it meets. */
static int lock_key(wf_cmap_user *u, uint64_t key, int claim, cell **out, table **in) {
    for (;;) {
        table *t = use_current(u);
        if (atomic_load_explicit(&t->next, memory_order_acquire) == NULL) {
            int r = acquire(t, key, claim, out);
            if (r == ABSENT) {
                *in = t;
                return r;
            }
            if (r == FOUND || r == CLAIMED) {
                if (keep_cell(t, *out, r, key)) {
                    *in = t;
                    return r;
                }
            } else {
                start_move(u->map, t);
                unsigned round = 0;
                while (atomic_load_explicit(&t->next, memory_order_acquire) == NULL)
                    back_off(&round);
            }
        }
        /* A map of words lists no block. */
        (void)finish_move(u->map, t);
    }
}

static inline void unlock(cell *c, uint64_t key) { atomic_store_explicit(&c->key, key, memory_order_release); }

/* Entries: a map created by wf_cmap_create_entries keeps byte-string keys in
 * nodes, each the key's length and bytes and then a slot of the map's slot
 * size, its address stored in the value word of the key's cell. A cell's key
 * word holds the key's hash in place of the key, and a probe compares a key's
 * bytes only once it has locked a cell of the same hash, so a node is freed
 * under its cell's lock and no probe reads a freed node. Every operation on
 * an entry locks its cell, reading or writing. A key found absent claims the
 * first removed cell its probe passed, or else the empty cell that ended it,
 * and settles the claim against other claims of its hash (settle_claim). */


static uint64_t slot_offset(const wf_cmap *map, uint64_t length) {
    uint64_t at = sizeof(node) + length;
    return (at + map->slot_align - 1) / map->slot_align * map->slot_align;
}

static uint64_t node_bytes(const wf_cmap *map, uint64_t length) {
    uint64_t bytes = slot_offset(map, length) + map->slot_size;
    return (bytes + ENTRY_GRAIN - 1) / ENTRY_GRAIN * ENTRY_GRAIN;
}

static void *slot_of(const wf_cmap *map, node *n) { return (char *)n + slot_offset(map, n->length); }

/* The node a cell of entries names, its readers' count left out. */
static inline node *node_at(cell *c) {
    return (node *)(uintptr_t)(atomic_load_explicit(&c->value, memory_order_relaxed) & ADDRESS_MASK);
}

/* Names n in a locked cell, keeping the count of readers, which one that
 * counted itself before seeing the lock takes back. */
static inline void name_node(cell *c, node *n) {
    atomic_fetch_and_explicit(&c->value, ~ADDRESS_MASK, memory_order_relaxed);
    atomic_fetch_or_explicit(&c->value, (uint64_t)(uintptr_t)n, memory_order_relaxed);
}

/* One try of a keyed statement for its entries, as the running thread's
 * user u: the hold whose cells it locks, which a probe of one of its keys
 * may meet, NULL for a single entry; and the pauses it has waited and may
 * wait before it asks for the whole map. */
typedef struct attempt {
    wf_cmap_user *u;
    const wf_cmap_holding *own;
    uint64_t waited;
    uint64_t patience;
} attempt;

/* Counts pauses waited, or a retry as one pause, against the attempt's
 * patience: 1 once the statement has waited past it. */
static inline int impatient(attempt *a, uint64_t pauses) {
    a->waited += pauses;
    WF_CMAP_PAUSED(pauses != 0);
    if (a->waited <= a->patience)
        return 0;
    WF_CMAP_GAVE_UP(a->u);
    return 1;
}

/* A keyed statement's wait for a locked cell, counted against its patience
 * where the caller then asks impatient(). */
static inline void wait_on_cell(attempt *a, unsigned *round) {
    unsigned pauses = wait_for_cell(round);
    a->waited += pauses;
    WF_CMAP_PAUSED(pauses);
}

/* Waits until no reader of a cell its caller has locked is under way: none
 * begins once the lock is set, but one under way may compute or be suspended
 * for as long as it likes, so the wait counts against the attempt's
 * patience. Answers 1 with no reader left, and 0 past the patience. */
static int wait_for_readers(attempt *a, cell *c) {
    unsigned round = 0;
    while (atomic_load_explicit(&c->value, memory_order_seq_cst) >> READER_SHIFT) {
        unsigned pauses = wait_for_cell(&round);
        WF_CMAP_PAUSED(pauses);
        if (impatient(a, pauses))
            return 0;
    }
    return 1;
}

static node *node_memory(wf_cmap_user *u, uint64_t bytes) {
    if (bytes > ENTRY_LARGEST)
        return take(bytes);
    unsigned k = (unsigned)(bytes / ENTRY_GRAIN) - 1;
    free_entry *f = u->free[k];
    if (f != NULL) {
        u->free[k] = f->next;
        CMAP_UNPOISON(f, bytes);
        WF_CMAP_HEAP_CHANGE((int64_t)bytes);
        return (node *)(void *)f;
    }
    if (u->room < bytes) {
        chunk *c = host_map(ENTRY_CHUNK);
        if (c == NULL)
            WF_CMAP_EXHAUSTED();
        c->older = u->chunks;
        u->chunks = c;
        u->cursor = (char *)c + ENTRY_GRAIN;
        u->room = ENTRY_CHUNK - ENTRY_GRAIN;
    }
    node *n = (node *)(void *)u->cursor;
    u->cursor += bytes;
    u->room -= bytes;
    if ((uint64_t)(uintptr_t)n >> READER_SHIFT)
        wf_cmap_refuse("concurrent map node address exceeds the cell encoding");
    /* The node request is live; the rest of the chunk is an allocator
     * reserve. Larger nodes are already counted by the host pool [PRE-2]. */
    WF_CMAP_HEAP_CHANGE((int64_t)bytes);
    return n;
}

/* A node in no list, in memory of `bytes`, which holds anything: writing the
 * length alone would read the list bits beside it. */
static node *new_node(wf_cmap_user *u, uint64_t bytes) {
    node *n = node_memory(u, bytes);
    n->head = 0;
    return n;
}

static void free_node(wf_cmap_user *u, node *n, uint64_t bytes) {
    if (bytes > ENTRY_LARGEST) {
        WF_CMAP_GIVE(n, bytes);
        return;
    }
    WF_CMAP_HEAP_CHANGE(-(int64_t)bytes);
    unsigned k = (unsigned)(bytes / ENTRY_GRAIN) - 1;
    free_entry *f = (free_entry *)(void *)n;
    f->next = u->free[k];
    CMAP_POISON((char *)f + FREE_ENTRY_LINK_BYTES, bytes - FREE_ENTRY_LINK_BYTES);
    u->free[k] = f;
}

/* A key's hash: eight bytes at a time, each mixed in by a multiplication,
 * then a finalizing mix, seeded with the length. */
static uint64_t hash_bytes(const unsigned char *p, uint64_t n) {
    uint64_t h = 0x243F6A8885A308D3ull ^ (n * 0x9E3779B97F4A7C15ull);
    while (n >= 8) {
        uint64_t w;
        memcpy(&w, p, 8);
        h = (h ^ w) * 0xBF58476D1CE4E5B9ull;
        h ^= h >> 31;
        p += 8;
        n -= 8;
    }
    if (n != 0) {
        uint64_t w = 0;
        memcpy(&w, p, (size_t)n);
        h = (h ^ w) * 0x94D049BB133111EBull;
        h ^= h >> 29;
    }
    h ^= h >> 32;
    h *= 0xD6E8FEB86659FD93ull;
    h ^= h >> 32;
    return h;
}

/* The hash a key's cell holds: within the key range, so never empty or
 * removed. A test narrows it with WF_CMAP_TAG_MASK so that keys share
 * hashes and only their bytes tell them apart. */
#ifndef WF_CMAP_TAG_MASK
#define WF_CMAP_TAG_MASK KEY_MASK
#endif
static uint64_t tag_of(const unsigned char *key, uint64_t length) {
    uint64_t tag = hash_bytes(key, length) & KEY_MASK & WF_CMAP_TAG_MASK;
    if (tag == EMPTY)
        return 1;
    if (tag == REMOVED)
        return REMOVED - 1;
    return tag;
}

/* Whether a key's bytes are a node's. A key of no bytes may have no address. */
static inline int same_key(const node *n, const unsigned char *key, uint64_t length) {
    return n->length == length && (length == 0 || memcmp(n->bytes, key, (size_t)length) == 0);
}

/* Whether hold has locked c. */
static int holds_cell(const wf_cmap_holding *hold, const cell *c) {
    const wf_cmap_held *keys = hold->keys != NULL ? hold->keys : hold->inline_keys;
    for (uint64_t i = 0; i < hold->count; i++)
        if (keys[i].cell == c)
            return 1;
    return 0;
}

/* Locks c, a cell of t, when it holds key, whose hash is tag: 1 and the cell
 * locked when it does, 0 with the cell as it was when it holds another key
 * of that hash, -1 when its key word changed or it waited, counted against
 * the patience, and must be read again, -2 with the cell as it was when a
 * move out of t has begun, and -3 when it is a cell the attempt's hold has
 * locked itself, which it would wait for in vain.
 *
 * The node is read only once the cell is locked and no move has begun: a
 * move that ended before the lock was taken has copied the cell, and a
 * statement in the next table may since have removed the key and freed the
 * node this cell still names. A move that begins after this look waits for
 * the lock, as after keep_cell's. */
static int try_entry(attempt *a, table *t, cell *c, uint64_t k, const unsigned char *key,
                     uint64_t length, unsigned *round) {
    if (k & LOCKED) {
        if (a->own != NULL && holds_cell(a->own, c))
            return -3;
        wait_on_cell(a, round);
        return -1;
    }
    WF_CMAP_BEFORE_LOCK(c);
    if (!atomic_compare_exchange_weak_explicit(&c->key, &k, k | LOCKED, memory_order_seq_cst,
                                               memory_order_relaxed)) {
        a->waited += 1;
        WF_CMAP_PAUSED(1);
        return -1;
    }
    if (atomic_load_explicit(&t->next, memory_order_seq_cst) != NULL) {
        unlock(c, k);
        return -2;
    }
    if (!wait_for_readers(a, c)) {
        unlock(c, k);
        return -1;
    }
    if (same_key(node_at(c), key, length))
        return 1;
    unlock(c, k);
    *round = 0;
    return 0;
}

/* What settle_claim answers besides FOUND. */
enum { SETTLED = 16, YIELDED };

/* After claiming the cell at index at for key, whose hash is tag, starting
 * at start and marked pending: reads every other cell from start to the next
 * empty cell for a cell of the same hash. A settled one is locked, waiting
 * for its holder, and when it holds key the claimed cell goes back as removed
 * and the answer is FOUND with that cell locked. A pending one, another claim
 * not yet settled, is waited out when it lies after the claimed cell and wins
 * when it lies before it: the claimed cell goes back as removed and the answer
 * is YIELDED. Otherwise the claim settles and the answer is SETTLED. A wait
 * that exhausts the patience gives the claimed cell back as removed too, and
 * the answer is IMPATIENT; a move out of the table met at a cell of the
 * hash does the same, and the answer is MOVED, and so does a cell of the
 * hash that the attempt's hold has locked itself, and the answer is SHARED.
 *
 * Two writers of one key that each claim a cell both mark it and then read
 * the other's cell, all sequentially consistent, and every cell before a
 * claimed one stays non-empty, so at least one of them sees the other's
 * claim: the one behind wins if both see the other pending, the one that
 * settled first otherwise, and a key never holds two cells. A writer waits
 * on a pending claim only after its own, and a settled cell's holder runs a
 * statement that takes no further cell of this map, so writers never wait in
 * a cycle. */
static int settle_claim(attempt *a, table *t, uint64_t start, uint64_t at, uint64_t tag,
                        const unsigned char *key, uint64_t length, cell **out) {
    cell *claimed = &t->cells[at];
    uint64_t own = (at - start) & t->mask;
    uint64_t i = start;
    uint64_t left = t->capacity;
    unsigned round = 0;
    while (left > 0) {
        cell *c = &t->cells[i];
        if (c != claimed) {
            uint64_t k = atomic_load_explicit(&c->key, memory_order_seq_cst);
            uint64_t bare = k & ~(LOCKED | PENDING);
            if (bare == EMPTY)
                break;
            if (bare == tag) {
                int r = -1;
                if (k & PENDING) {
                    if (((i - start) & t->mask) < own) {
                        atomic_store_explicit(&claimed->key, REMOVED, memory_order_release);
                        return YIELDED;
                    }
                    wait_on_cell(a, &round);
                } else {
                    r = try_entry(a, t, c, k, key, length, &round);
                    if (r > 0) {
                        atomic_store_explicit(&claimed->key, REMOVED, memory_order_release);
                        *out = c;
                        return FOUND;
                    }
                    if (r == -2) {
                        atomic_store_explicit(&claimed->key, REMOVED, memory_order_release);
                        return MOVED;
                    }
                    if (r == -3) {
                        atomic_store_explicit(&claimed->key, REMOVED, memory_order_release);
                        return SHARED;
                    }
                }
                if (r < 0) {
                    if (impatient(a, 0)) {
                        atomic_store_explicit(&claimed->key, REMOVED, memory_order_release);
                        return IMPATIENT;
                    }
                    continue;
                }
            }
        }
        left--;
        i = (i + 1) & t->mask;
    }
    atomic_store_explicit(&claimed->key, tag | LOCKED, memory_order_release);
    *out = claimed;
    return SETTLED;
}

/* Locks the cell of key, whose hash is tag, in t, or claims one for it: the
 * first removed cell the probe passed, so that a key that is missed again and
 * again keeps reusing one cell instead of leaving a removed cell each time in
 * front of the next probe, or else the empty cell that ended the probe; FULL
 * when the whole table holds neither, IMPATIENT, holding no cell, when
 * its waits and retries exhaust the patience, MOVED, holding no cell,
 * when a move out of t has begun, and SHARED, holding no cell, when it meets
 * a cell the attempt's hold has locked itself. A claimed empty cell given back as
 * removed is counted as used, since it stays taken until the table moves. */
static int acquire_entry(attempt *a, table *t, uint64_t tag, const unsigned char *key, uint64_t length,
                         cell **out) {
    uint64_t start = start_of(t, tag);
    for (;;) {
        uint64_t i = start;
        uint64_t left = t->capacity;
        unsigned round = 0;
        uint64_t at = 0;
        int spared = 0;
        int claimed = 0;
        int from_empty = 0;
        while (!claimed) {
            cell *c = &t->cells[i];
            uint64_t k = atomic_load_explicit(&c->key, memory_order_acquire);
            uint64_t bare = k & ~(LOCKED | PENDING);
            if (bare == tag) {
                int r = try_entry(a, t, c, k, key, length, &round);
                if (r == -2)
                    return MOVED;
                if (r == -3)
                    return SHARED;
                if (r < 0) {
                    if (impatient(a, 0))
                        return IMPATIENT;
                    continue;
                }
                if (r > 0) {
                    *out = c;
                    return FOUND;
                }
            } else if (bare == EMPTY && !spared) {
                WF_CMAP_BEFORE_CLAIM(t, i);
                if (!atomic_compare_exchange_weak_explicit(&c->key, &k, tag | LOCKED | PENDING,
                                                           memory_order_seq_cst, memory_order_relaxed)) {
                    if (impatient(a, 1))
                        return IMPATIENT;
                    continue;
                }
                at = i;
                claimed = 1;
                from_empty = 1;
                break;
            } else if (k == REMOVED && !spared) {
                at = i;
                spared = 1;
            }
            if (bare != EMPTY && --left > 0) {
                i = (i + 1) & t->mask;
                continue;
            }
            if (!spared)
                return FULL;
            WF_CMAP_BEFORE_CLAIM(t, at);
            uint64_t removed = REMOVED;
            if (!atomic_compare_exchange_strong_explicit(&t->cells[at].key, &removed, tag | LOCKED | PENDING,
                                                         memory_order_seq_cst, memory_order_relaxed))
                break;
            claimed = 1;
        }
        if (claimed) {
            int r = settle_claim(a, t, start, at, tag, key, length, out);
            if (r == SETTLED)
                return from_empty ? CLAIMED : REUSED;
            if (from_empty)
                count(a->u, 1, 0);
            if (r == FOUND || r == IMPATIENT || r == MOVED || r == SHARED)
                return r;
        }
        /* A lost claim or one that gave way: the probe starts again. */
        if (impatient(a, 1))
            return IMPATIENT;
    }
}

/* Locks key's cell in the current table, or claims one, helping any move it
 * meets, as lock_key does for a word's key; IMPATIENT, holding no cell, when
 * the patience runs out or the move needs the whole map. */
static int lock_entry(attempt *a, uint64_t tag, const unsigned char *key, uint64_t length, cell **out,
                      table **in) {
    for (;;) {
        table *t = use_current(a->u);
        if (atomic_load_explicit(&t->next, memory_order_acquire) == NULL) {
            int r = acquire_entry(a, t, tag, key, length, out);
            if (r == IMPATIENT)
                return r;
            if (r == FOUND || r == CLAIMED || r == REUSED) {
                if (keep_cell(t, *out, r, tag)) {
                    *in = t;
                    return r;
                }
            } else if (r == FULL) {
                start_move(a->u->map, t);
                unsigned round = 0;
                while (atomic_load_explicit(&t->next, memory_order_acquire) == NULL)
                    back_off(&round);
            }
        }
        if (!finish_move(a->u->map, t) || impatient(a, 1))
            return IMPATIENT;
    }
}

/* How far a statement's take of a part of a map has come, kept in its record
 * across a suspension: not begun, or trying as a keyed statement; at the
 * door, waiting for a whole hold to end; waiting for the map's lock, to hold
 * the map whole; and holding the lock with the gate closed, waiting for the
 * keyed statements inside to leave. A finished take is at the first again. */
enum { TAKE_KEYED, TAKE_DOOR, TAKE_LOCK, TAKE_DRAIN };

/* Whether no keyed statement is inside the map. */
static int drained(wf_cmap *map) {
    int n = atomic_load_explicit(&map->users_seen, memory_order_seq_cst);
    for (int i = 0; i < n; i++)
        if (atomic_load_explicit(&map->users[i].active, memory_order_seq_cst) != 0)
            return 0;
    return 1;
}

/* A keyed statement has left while the gate was closed: the last to leave
 * wakes the hold that waits for them. The hold publishes its name and then
 * reads the marks, and a statement takes back its mark and then reads the
 * name, all sequentially consistent, so of the last one to leave and the
 * hold at least one sees the other; the exchange gives the name to one. */
static __attribute__((noinline)) void wake_drained(wf_cmap *map) {
    if (atomic_load_explicit(&map->draining, memory_order_seq_cst) == NULL || !drained(map))
        return;
    void *name = atomic_exchange_explicit(&map->draining, NULL, memory_order_seq_cst);
    if (name != NULL)
        WF_CMAP_WAKE(name);
}

static inline void mark_active(wf_cmap_user *u) {
    atomic_fetch_add_explicit(&u->active, 1, memory_order_seq_cst);
}

/* Ends one mark of u, on whichever thread its statement now runs. */
static inline void leave_keyed(wf_cmap *map, wf_cmap_user *u) {
    atomic_fetch_sub_explicit(&u->active, 1, memory_order_seq_cst);
    if (__builtin_expect(atomic_load_explicit(&map->gate, memory_order_seq_cst) != 0, 0))
        wake_drained(map);
}

/* Marks a keyed statement inside the map as one of u, or answers 0 when a
 * statement holds the whole map. The mark and the hold's gate are each
 * written and then the other read, all sequentially consistent: either the
 * hold sees the mark and waits for the statement, or the statement sees the
 * gate and leaves. */
static inline int enter_open(wf_cmap_user *u) {
    mark_active(u);
    if (__builtin_expect(atomic_load_explicit(&u->map->gate, memory_order_seq_cst) == 0, 1))
        return 1;
    leave_keyed(u->map, u);
    return 0;
}

/* Marks a keyed statement inside the map as one of u, once no statement
 * holds the whole map, and names u in *marked; or answers 1 when the
 * statement is to suspend. One that finds the gate closed waits for the
 * map's lock beside the holds: the lock's turn lets it in, with the gate
 * open and before the next hold can close it, so holds one after another do
 * not keep it out. */
static inline int enter_keyed(wf_cmap_user *u, wf_cmap_user **marked, uint32_t *stage, void *frame) {
    wf_cmap *map = u->map;
    if (__builtin_expect(*stage == TAKE_KEYED, 1)) {
        if (enter_open(u)) {
            *marked = u;
            return 0;
        }
        *stage = TAKE_DOOR;
    }
    if (WF_CMAP_LOCK_TAKE(map->hold_lock, 0, frame))
        return 1;
    mark_active(u);
    assert(atomic_load_explicit(&map->gate, memory_order_relaxed) == 0);
    WF_CMAP_LOCK_GIVE(map->hold_lock, 0);
    *marked = u;
    *stage = TAKE_KEYED;
    return 0;
}

/* A statement may end on another thread than the one it entered on, whose
 * user may since have entered other tables. Publishes the table whose cells
 * it holds as u's, the running thread's, so that the table outlives the
 * unlock; answers whether u was marked for it. */
static int pin_table(wf_cmap_user *u, const wf_cmap_user *marked) {
    if (marked == NULL || marked == u)
        return 0;
    mark_active(u);
    (void)use_current(u);
    return 1;
}

/* The bytes of a map's `None` slot, whole grains, so the block the pool
 * gives is aligned for any slot the map admits. */
static uint64_t none_bytes(uint64_t slot_size) {
    return slot_size == 0 ? ENTRY_GRAIN : (slot_size + ENTRY_GRAIN - 1) / ENTRY_GRAIN * ENTRY_GRAIN;
}

wf_cmap *wf_cmap_create_entries(uint64_t slot_size, uint64_t slot_align, uint64_t capacity) {
    /* The target refuses a program whose map's slot needs more alignment
     * before emission, so this stops only a caller that breaks the
     * contract. */
    if (slot_align == 0 || slot_align > ENTRY_GRAIN || (slot_align & (slot_align - 1)) != 0)
        wf_cmap_refuse("invalid concurrent map entry slot alignment");
    wf_cmap *map = wf_cmap_create(capacity);
    map->slot_size = slot_size;
    map->slot_align = slot_align;
    map->none = take(none_bytes(slot_size));
    memset(map->none, 0, (size_t)none_bytes(slot_size));
    return map;
}

wf_cmap_user *wf_cmap_user_at(wf_cmap *map, unsigned index) {
    wf_cmap_user *u = &map->users[index];
    if (atomic_load_explicit(&u->busy, memory_order_relaxed) == 0) {
        atomic_store(&u->busy, 1);
        int n = atomic_load(&map->users_seen);
        while (n < (int)index + 1 && !atomic_compare_exchange_weak(&map->users_seen, &n, (int)index + 1)) {
        }
    }
    return u;
}

/* Records the entry that lock_entry's answer r found or claimed in c, and
 * answers its slot's address. */
static inline void *take_cell(wf_cmap_user *u, const unsigned char *key, uint64_t length, wf_cmap_entry *entry,
                              int r, cell *c, table *t) {
    wf_cmap *map = u->map;
    node *n;
    if (r == FOUND) {
        n = node_at(c);
    } else {
        n = new_node(u, node_bytes(map, length));
        n->length = length;
        if (length != 0)
            memcpy(n->bytes, key, (size_t)length);
        memset(slot_of(map, n), 0, (size_t)map->slot_size);
        name_node(c, n);
        /* A reused removed cell was counted when it was first claimed. */
        if (r == CLAIMED)
            count(u, 1, 0);
    }
    entry->cell = c;
    entry->table = t;
    entry->fresh = r != FOUND;
    return slot_of(map, n);
}

/* A keyed statement gives up its try: it leaves the map, and its record says
 * to ask for the whole map next. */
static void give_up_entry(wf_cmap_user *u, wf_cmap_entry *entry) {
    entry->marked = NULL;
    entry->stage = TAKE_LOCK;
    leave_keyed(u->map, u);
}

/* A keyed statement waits for its entry while other statements hold it. Once
 * it has waited and retried past its patience, it gives back what it
 * claimed, leaves the map and holds it whole, as a statement over the map
 * does, and then locks its entry, which nothing else holds by then. Its hold
 * waits in the map's lock, whose waiters are granted it in the order they
 * asked, and, after it closes the gate, for the keyed statements already
 * inside. So the statement takes effect [WAIT-2], and every wait past the
 * patience suspends it. A held statement waits for nothing, since its map's
 * holder excludes every other statement. */
static __attribute__((noinline)) void *lock_entry_waiting(wf_cmap_user *u, const unsigned char *key,
                                                          uint64_t length, int held, wf_cmap_entry *entry,
                                                          void *frame) {
    uint64_t tag = tag_of(key, length);
    cell *c;
    table *t;
    int whole = entry->stage > TAKE_DOOR;
    if (!whole) {
        entry->upgraded = 0;
        entry->reads = 0;
        entry->marked = NULL;
        if (!held && enter_keyed(u, &entry->marked, &entry->stage, frame))
            return NULL;
        WF_CMAP_STARTED(u);
    }
    for (;;) {
        if (whole) {
            if (wf_cmap_hold(u, &entry->stage, frame))
                return NULL;
            entry->upgraded = 1;
        }
        attempt a = {u, NULL, 0, held || whole ? UINT64_MAX : WF_CMAP_PATIENCE(u)};
        int r = lock_entry(&a, tag, key, length, &c, &t);
        if (whole || held || r != IMPATIENT)
            return take_cell(u, key, length, entry, r, c, t);
        give_up_entry(u, entry);
        whole = 1;
    }
}

/* The ordinary way is apart from the ways that wait for the whole map: every
 * statement on one key goes through here, and what the others keep across
 * their calls would cost it. */
void *wf_cmap_lock_entry(wf_cmap_user *u, const unsigned char *key, uint64_t length, int held,
                         wf_cmap_entry *entry, void *frame) {
    if (__builtin_expect(held || entry->stage != TAKE_KEYED, 0))
        return lock_entry_waiting(u, key, length, held, entry, frame);
    if (!enter_open(u)) {
        entry->stage = TAKE_DOOR;
        return lock_entry_waiting(u, key, length, held, entry, frame);
    }
    entry->upgraded = 0;
    entry->reads = 0;
    entry->marked = u;
    cell *c;
    table *t;
    WF_CMAP_STARTED(u);
    attempt a = {u, NULL, 0, WF_CMAP_PATIENCE(u)};
    int r = lock_entry(&a, tag_of(key, length), key, length, &c, &t);
    if (__builtin_expect(r == IMPATIENT, 0)) {
        give_up_entry(u, entry);
        return lock_entry_waiting(u, key, length, held, entry, frame);
    }
    return take_cell(u, key, length, entry, r, c, t);
}

/* Ends a keyed statement's stay in the map, or the hold it took instead. */
static inline void end_entry(wf_cmap_user *u, wf_cmap_entry *entry) {
    if (entry->upgraded)
        wf_cmap_unhold(u);
    else if (entry->marked != NULL)
        leave_keyed(u->map, entry->marked);
}

void wf_cmap_unlock_entry(wf_cmap_user *u, wf_cmap_entry *entry, int present) {
    wf_cmap *map = u->map;
    cell *c = entry->cell;
    table *t = entry->table;
    if (c == NULL) {
        /* The checker proved that this statement cannot replace None. */
        assert(!present);
        end_entry(u, entry);
        return;
    }
    int own = entry->marked == u;
    int pinned = !own && pin_table(u, entry->marked);
    /* Counted before the unlock: a mover waiting for this cell sums the
     * counts once it has the cell, into the next table's base. */
    count(u, 0, (int64_t)(present != 0) - (int64_t)(entry->fresh == 0));
    if (present) {
        unlock(c, atomic_load_explicit(&c->key, memory_order_relaxed) & ~LOCKED);
    } else {
        node *n = node_at(c);
        free_node(u, n, node_bytes(map, n->length));
        unlock(c, REMOVED);
    }
    /* A claim may cross the threshold, as an insert's may. The statement
     * helps the move it starts before it leaves the map, but waits for no
     * cell another statement holds past its bound: what is left of the move
     * is finished by the next hold of the whole map (finish_listed). */
    if (entry->fresh &&
        (t->capacity <= (1ull << 16) || (atomic_load_explicit(&u->used, memory_order_relaxed) & 31) == 0)) {
        int64_t used, live;
        totals(map, &used, &live);
        if (used - t->base > (int64_t)(t->capacity / 2)) {
            start_move(map, t);
            if (atomic_load_explicit(&t->next, memory_order_acquire) != NULL)
                (void)finish_move(map, t);
        }
    }
    if (__builtin_expect(own, 1)) {
        leave_keyed(map, u);
        return;
    }
    if (pinned)
        leave_keyed(map, u);
    end_entry(u, entry);
}

/* Finds key, whose hash is tag, without claiming an absent entry: FOUND
 * with a reader counted on *out, or its cell locked when exclusive, ABSENT,
 * or IMPATIENT once its waits and retries exhaust the patience. A reader
 * counts itself and then reads the key word again, and a writer locks the
 * key word and then waits for the count to fall to zero, all sequentially
 * consistent, so either the reader sees the lock and leaves or the writer
 * waits for it. A pending claim of the same hash is passed over: its writer
 * has not begun, and a cell of the key it would find lies further on. MOVED,
 * with no reader counted, when a move out of t had begun once the reader
 * was counted: the cell's node may be freed through the next table, so it
 * is read only when no move had, and a move that begins later waits for the
 * count. */
static int read_in(attempt *a, table *t, uint64_t tag, const unsigned char *key, uint64_t length,
                   cell **out, int exclusive) {
    uint64_t i = start_of(t, tag);
    uint64_t left = t->capacity;
    unsigned round = 0;
    while (left > 0) {
        cell *c = &t->cells[i];
        uint64_t k = atomic_load_explicit(&c->key, memory_order_seq_cst);
        uint64_t bare = k & ~(LOCKED | PENDING);
        if (bare == EMPTY)
            return ABSENT;
        if (bare == tag && (k & PENDING) == 0) {
            if (exclusive) {
                int r = try_entry(a, t, c, k, key, length, &round);
                if (r == -2)
                    return MOVED;
                if (r < 0) {
                    if (impatient(a, 0))
                        return IMPATIENT;
                    continue;
                }
                if (r > 0) {
                    *out = c;
                    return FOUND;
                }
                left--;
                i = (i + 1) & t->mask;
                continue;
            }
            if (k & LOCKED) {
                wait_on_cell(a, &round);
                if (impatient(a, 0))
                    return IMPATIENT;
                continue;
            }
            if (__builtin_expect((atomic_fetch_add_explicit(&c->value, READER_ONE, memory_order_seq_cst)
                                  & READERS_FULL) != 0, 0)) {
                /* Suspended readers are as many as the program has contexts. */
                atomic_fetch_sub_explicit(&c->value, READER_ONE, memory_order_release);
                wait_on_cell(a, &round);
                if (impatient(a, 0))
                    return IMPATIENT;
                continue;
            }
            if (atomic_load_explicit(&c->key, memory_order_seq_cst) != k) {
                atomic_fetch_sub_explicit(&c->value, READER_ONE, memory_order_release);
                if (impatient(a, 1))
                    return IMPATIENT;
                continue;
            }
            if (atomic_load_explicit(&t->next, memory_order_seq_cst) != NULL) {
                atomic_fetch_sub_explicit(&c->value, READER_ONE, memory_order_release);
                return MOVED;
            }
            if (same_key(node_at(c), key, length)) {
                *out = c;
                return FOUND;
            }
            atomic_fetch_sub_explicit(&c->value, READER_ONE, memory_order_release);
            round = 0;
        }
        left--;
        i = (i + 1) & t->mask;
    }
    return ABSENT;
}

/* Reads key's entry in the current table, helping any move it meets: an
 * answer stands only if no move began before it was given, since a writer
 * may change the key in the next table once a move has begun. */
static int read_entry(attempt *a, uint64_t tag, const unsigned char *key, uint64_t length, cell **out,
                      table **in, int exclusive) {
    for (;;) {
        table *t = use_current(a->u);
        if (atomic_load_explicit(&t->next, memory_order_acquire) == NULL) {
            int r = read_in(a, t, tag, key, length, out, exclusive);
            if (r == IMPATIENT)
                return r;
            if (r == FOUND)
                WF_CMAP_READ_FOUND(t);
            if (r != MOVED && atomic_load_explicit(&t->next, memory_order_seq_cst) == NULL) {
                *in = t;
                return r;
            }
            if (r == FOUND) {
                if (exclusive)
                    unlock(*out, tag);
                else
                    atomic_fetch_sub_explicit(&(*out)->value, READER_ONE, memory_order_release);
            }
        }
        if (!finish_move(a->u->map, t) || impatient(a, 1))
            return IMPATIENT;
    }
}

/* Records what read_entry's answer r found, and answers its slot's address
 * or the map's None. */
static inline void *take_existing(wf_cmap_user *u, wf_cmap_entry *entry, int r, cell *c, table *t) {
    entry->cell = r == FOUND ? c : NULL;
    entry->table = t;
    entry->fresh = 0;
    return r == FOUND ? slot_of(u->map, node_at(c)) : u->map->none;
}

/* Both kinds of existing-entry access share retries and stable-absence
 * upgrade. An exclusive hit uses exactly the writer's cell lock. They wait
 * for the whole map as lock_entry_waiting does. */
static __attribute__((noinline)) void *access_entry_waiting(wf_cmap_user *u, const unsigned char *key,
                                                            uint64_t length, int held, wf_cmap_entry *entry,
                                                            int exclusive, int stable_absence, void *frame) {
    uint64_t tag = tag_of(key, length);
    cell *c = NULL;
    table *t;
    int whole = entry->stage > TAKE_DOOR;
    if (!whole) {
        entry->upgraded = 0;
        entry->reads = !exclusive;
        entry->marked = NULL;
        if (!held && enter_keyed(u, &entry->marked, &entry->stage, frame))
            return NULL;
        WF_CMAP_STARTED(u);
    }
    for (;;) {
        if (whole) {
            if (wf_cmap_hold(u, &entry->stage, frame))
                return NULL;
            entry->upgraded = 1;
        }
        attempt a = {u, NULL, 0, held || whole ? UINT64_MAX : WF_CMAP_PATIENCE(u)};
        int r = read_entry(&a, tag, key, length, &c, &t, exclusive);
        if (whole || held || (r != IMPATIENT && (r != ABSENT || !stable_absence)))
            return take_existing(u, entry, r, c, t);
        give_up_entry(u, entry);
        whole = 1;
    }
}

/* The ordinary way, apart from the ways that wait, as in wf_cmap_lock_entry. */
static inline void *access_existing_entry(wf_cmap_user *u, const unsigned char *key, uint64_t length, int held,
                                          wf_cmap_entry *entry, int exclusive, int stable_absence,
                                          void *frame) {
    if (__builtin_expect(held || entry->stage != TAKE_KEYED, 0))
        return access_entry_waiting(u, key, length, held, entry, exclusive, stable_absence, frame);
    if (!enter_open(u)) {
        entry->stage = TAKE_DOOR;
        return access_entry_waiting(u, key, length, held, entry, exclusive, stable_absence, frame);
    }
    entry->upgraded = 0;
    entry->reads = !exclusive;
    entry->marked = u;
    cell *c = NULL;
    table *t;
    WF_CMAP_STARTED(u);
    attempt a = {u, NULL, 0, WF_CMAP_PATIENCE(u)};
    int r = read_entry(&a, tag_of(key, length), key, length, &c, &t, exclusive);
    if (__builtin_expect(r == IMPATIENT || (r == ABSENT && stable_absence), 0)) {
        give_up_entry(u, entry);
        return access_entry_waiting(u, key, length, held, entry, exclusive, stable_absence, frame);
    }
    return take_existing(u, entry, r, c, t);
}

const void *wf_cmap_read_entry(wf_cmap_user *u, const unsigned char *key, uint64_t length, int held,
                               int stable_absence, wf_cmap_entry *entry, void *frame) {
    return access_existing_entry(u, key, length, held, entry, 0, stable_absence, frame);
}

void *wf_cmap_lock_present_entry(wf_cmap_user *u, const unsigned char *key, uint64_t length, int held,
                                 int stable_absence, wf_cmap_entry *entry, void *frame) {
    return access_existing_entry(u, key, length, held, entry, 1, stable_absence, frame);
}

void wf_cmap_unread_entry(wf_cmap_user *u, wf_cmap_entry *entry) {
    if (entry->cell != NULL)
        atomic_fetch_sub_explicit(&((cell *)entry->cell)->value, READER_ONE, memory_order_release);
    if (__builtin_expect(entry->marked == u, 1))
        leave_keyed(u->map, u);
    else
        end_entry(u, entry);
}

/* Rounds a hold waits for the statements inside the map before it parks. */
#ifndef WF_CMAP_DRAIN_ROUNDS
#define WF_CMAP_DRAIN_ROUNDS 64u
#endif

/* Waits, with the gate closed, until no keyed statement is inside the map,
 * or answers 1 when the hold is to suspend. A statement that meets the
 * closed gate marks itself for a moment, which may only delay the answer. */
static int drain(wf_cmap *map, void *frame) {
    for (unsigned round = 0; round < WF_CMAP_DRAIN_ROUNDS;) {
        if (drained(map))
            return 0;
        (void)back_off(&round);
    }
    void *name = WF_CMAP_PARK(frame);
    atomic_store_explicit(&map->draining, name, memory_order_seq_cst);
    if (!drained(map) || atomic_exchange_explicit(&map->draining, NULL, memory_order_seq_cst) == NULL)
        return 1;
    WF_CMAP_UNPARK();
    return 0;
}

/* Statements over the whole map hold the map's lock for writing, which
 * grants it in the order they asked, so that one that holds the map again
 * and again keeps neither another nor a keyed statement out [WAIT-2]. With
 * the lock a statement closes the gate, waits out the keyed statements
 * inside, and finishes any move one of them left. */
int wf_cmap_hold(wf_cmap_user *u, uint32_t *stage, void *frame) {
    wf_cmap *map = u->map;
    if (*stage == TAKE_DRAIN) {
        WF_CMAP_RESUMED();
    } else {
        *stage = TAKE_LOCK;
        if (WF_CMAP_LOCK_TAKE(map->hold_lock, 1, frame))
            return 1;
        *stage = TAKE_DRAIN;
        atomic_store_explicit(&map->gate, 1, memory_order_seq_cst);
        WF_CMAP_HOLD_CLOSED(u);
    }
    if (drain(map, frame))
        return 1;
    *stage = TAKE_KEYED;
    atomic_store_explicit(&map->holder, WF_CMAP_SELF(), memory_order_relaxed);
    finish_listed(map);
    return 0;
}

void wf_cmap_unhold(wf_cmap_user *u) {
    wf_cmap *map = u->map;
    atomic_store_explicit(&map->holder, NULL, memory_order_relaxed);
    atomic_store_explicit(&map->gate, 0, memory_order_seq_cst);
    WF_CMAP_LOCK_GIVE(map->hold_lock, 1);
}

int wf_cmap_holds_whole(const wf_cmap *map) {
    void *holder = atomic_load_explicit(&map->holder, memory_order_relaxed);
    return holder != NULL && holder == WF_CMAP_SELF();
}

/* Key sets: an array of items in the order their keys were first inserted,
 * each naming its key's bytes in an arena of the set's own and carrying the
 * key's tag, and an index of 2 * room slots after the items, each 0 or one
 * more than an item's index, probed from the tag, so that inserting a key
 * finds an earlier insertion of it without comparing keys in order and
 * never moves an item. The order a hold locks entries in is the hold's own
 * (order_hold), not the set's. */
typedef struct {
    uint64_t offset;
    uint64_t length;
    uint64_t tag;
} key_item;

typedef struct {
    uint64_t room;
    /* The items in use, so that a spare's index is cleared slot by slot. */
    uint64_t count;
    uint64_t bytes_used;
    uint64_t bytes_room;
    unsigned char *bytes;
    key_item items[];
} key_store;

/* The most keys a set's first store has room for, whatever its capacity
 * asks: a capacity only sizes the first store, which grows by doubling, so
 * a hint past this asks for this many. */
#define KEY_SET_FIRST_LIMIT (1ull << 16)
/* The least keys a store grows to, and bytes an arena does. */
#define KEY_SET_MIN_ROOM 8ull
#define KEY_SET_MIN_BYTES 64ull
/* The largest store, and arena, a thread keeps as its spare: a set of up to
 * 1,024 keys whose bytes fit in 64 KiB. Of two stores it may keep, it keeps
 * the one with room for more keys, so a small set freed between large ones
 * does not leave every large one taking memory again, unless that one holds
 * fewer granted bytes (wf_cmap_key_set_free_store). */
#define KEY_SET_SPARE_ROOM 1024ull
#define KEY_SET_SPARE_BYTES (64ull * 1024)

/* Byte order, a proper prefix first. A key of no bytes may have no
 * address. */
static int compare_keys(const unsigned char *a, uint64_t a_length, const unsigned char *b, uint64_t b_length) {
    uint64_t shorter = a_length < b_length ? a_length : b_length;
    int order = shorter == 0 ? 0 : memcmp(a, b, (size_t)shorter);
    if (order != 0)
        return order;
    return a_length < b_length ? -1 : a_length > b_length ? 1 : 0;
}

/* The index after a store's items: 2 * room slots of 32 bits. */
static uint32_t *store_index(const key_store *s) { return (uint32_t *)(void *)&s->items[s->room]; }

static size_t store_bytes(uint64_t room) {
    if (room > (SIZE_MAX - sizeof(key_store)) / (sizeof(key_item) + 2 * sizeof(uint32_t)) || room > UINT32_MAX / 2)
        WF_CMAP_EXHAUSTED();
    return sizeof(key_store) + (size_t)room * (sizeof(key_item) + 2 * sizeof(uint32_t));
}

/* A store's room is a power of two, so that its index's mask is room * 2 - 1. */
static uint64_t store_room(uint64_t keys) {
    uint64_t room = KEY_SET_MIN_ROOM;
    while (room < keys)
        room *= 2;
    return room;
}

static key_store *new_store(uint64_t room) {
    key_store *s = take(store_bytes(room));
    s->room = room;
    s->count = 0;
    s->bytes_used = 0;
    s->bytes_room = 0;
    s->bytes = NULL;
    memset(store_index(s), 0, (size_t)room * 2 * sizeof(uint32_t));
    return s;
}

/* The pool-granted bytes of a store and its arena, which the heap reading
 * counts while the set holds them [PRE-2]. */
static uint64_t store_granted(const key_store *s) {
    uint64_t bytes = (uint64_t)WF_CMAP_GRANTED(store_bytes(s->room));
    if (s->bytes != NULL) {
        uint64_t arena = (uint64_t)WF_CMAP_GRANTED(s->bytes_room);
        if (arena > UINT64_MAX - bytes)
            WF_CMAP_EXHAUSTED();
        bytes += arena;
    }
    return bytes;
}

/* A set's first store, with room for `room` keys: the calling thread's
 * spare, with the arena it kept, when it has one that large. A statement
 * naming keys builds a set each time it runs, and the pool the stores come
 * from keeps its free lists behind one lock every driver takes, so `MSET`'s
 * set on several drivers spent more time there than in its statement; with
 * the spare, a thread that has built one such set takes no memory for the
 * next. A kept spare is released memory the heap reading does not count
 * [PRE-2], so taking it records its granted bytes as a fresh take of them
 * would; holding memory already, it cannot meet the exhaustion a fresh
 * take may. */
static key_store *first_store(uint64_t room) {
#ifdef WF_CMAP_SPARE_KEYS
    key_store *spare = WF_CMAP_SPARE_KEYS();
    if (spare != NULL && spare->room >= room) {
        WF_CMAP_SPARE_KEYS() = NULL;
        WF_CMAP_HEAP_CHANGE((int64_t)store_granted(spare));
        /* Clears only the slots the last set used, so that a small set
         * reusing a large spare does not pay for its whole index. A slot is
         * found by its exact value, past slots already cleared. */
        uint32_t *slots = store_index(spare);
        uint64_t mask = spare->room * 2 - 1;
        for (uint64_t k = 0; k < spare->count; k++)
            for (uint64_t i = spare->items[k].tag & mask;; i = (i + 1) & mask)
                if (slots[i] == (uint32_t)(k + 1)) {
                    slots[i] = 0;
                    break;
                }
        spare->count = 0;
        spare->bytes_used = 0;
        return spare;
    }
#endif
    return new_store(room);
}

/* An item's bytes; a key of no bytes has those of no arena. */
static const unsigned char *item_bytes(const key_store *s, const key_item *item) {
    static const unsigned char no_bytes[1] = {0};
    return item->length == 0 ? no_bytes : s->bytes + item->offset;
}

/* Puts item index at the first free slot of its tag's probe. */
static void index_item(key_store *s, uint64_t index) {
    uint32_t *slots = store_index(s);
    uint64_t mask = s->room * 2 - 1;
    for (uint64_t i = s->items[index].tag & mask;; i = (i + 1) & mask)
        if (slots[i] == 0) {
            slots[i] = (uint32_t)(index + 1);
            return;
        }
}

/* Shared by insertion and its allocation-free scan preflight. */
static uint64_t byte_room_for(uint64_t used, uint64_t room, uint64_t length) {
    if (length > UINT64_MAX - used)
        WF_CMAP_EXHAUSTED();
    uint64_t need = used + length;
    if (room > need / 2) {
        if (room > UINT64_MAX / 2)
            WF_CMAP_EXHAUSTED();
        room *= 2;
    } else {
        room = need;
    }
    return room < KEY_SET_MIN_BYTES ? KEY_SET_MIN_BYTES : room;
}

/* Makes room for one more key and length more bytes. */
static key_store *room_for(wf_key_set *set, uint64_t length) {
    key_store *s = set->store;
    if (s == NULL) {
        s = first_store(KEY_SET_MIN_ROOM);
        set->store = s;
    } else if (set->len == s->room) {
        key_store *grown = new_store(s->room * 2);
        grown->bytes_used = s->bytes_used;
        grown->bytes_room = s->bytes_room;
        grown->bytes = s->bytes;
        memcpy(grown->items, s->items, (size_t)set->len * sizeof(key_item));
        grown->count = set->len;
        for (uint64_t i = 0; i < set->len; i++)
            index_item(grown, i);
        WF_CMAP_GIVE(s, store_bytes(s->room));
        s = grown;
        set->store = s;
    }
    if (length > s->bytes_room - s->bytes_used) {
        uint64_t room = byte_room_for(s->bytes_used, s->bytes_room, length);
        unsigned char *bytes = take((size_t)room);
        if (s->bytes_used != 0)
            memcpy(bytes, s->bytes, (size_t)s->bytes_used);
        if (s->bytes != NULL)
            WF_CMAP_GIVE(s->bytes, (size_t)s->bytes_room);
        s->bytes = bytes;
        s->bytes_room = room;
    }
    return s;
}

void wf_cmap_key_set_new(wf_key_set *set, uint64_t capacity) {
    set->len = 0;
    set->store = capacity == 0 ? NULL
                               : first_store(store_room(capacity < KEY_SET_FIRST_LIMIT ? capacity : KEY_SET_FIRST_LIMIT));
}

uint64_t wf_cmap_key_set_bytes(const wf_key_set *set) {
    const key_store *s = set->store;
    return s == NULL ? 0 : store_granted(s);
}

/* An existing index, or UINT64_MAX. A bounded scan uses the same lookup
 * before it changes the set; map keys themselves are already distinct. */
static uint64_t key_set_find(const wf_key_set *set, const unsigned char *key, uint64_t length, uint64_t tag) {
    const key_store *s = set->store;
    if (s != NULL) {
        const uint32_t *slots = store_index(s);
        uint64_t mask = s->room * 2 - 1;
        for (uint64_t i = tag & mask; slots[i] != 0; i = (i + 1) & mask) {
            const key_item *item = &s->items[slots[i] - 1];
            if (item->tag == tag && compare_keys(item_bytes(s, item), item->length, key, length) == 0)
                return slots[i] - 1u;
        }
    }
    return UINT64_MAX;
}

uint64_t wf_cmap_key_set_insert(wf_key_set *set, const unsigned char *key, uint64_t length) {
    uint64_t tag = tag_of(key, length);
    uint64_t found = key_set_find(set, key, length, tag);
    if (found != UINT64_MAX)
        return found;
    key_store *s;
    s = room_for(set, length);
    uint64_t index = set->len;
    if (length != 0)
        memcpy(s->bytes + s->bytes_used, key, (size_t)length);
    s->items[index].offset = s->bytes_used;
    s->items[index].length = length;
    s->items[index].tag = tag;
    s->bytes_used += length;
    set->len = index + 1;
    s->count = index + 1;
    index_item(s, index);
    return index;
}

/* The item at index. An index past the set's keys is one the compiler's own
 * checks admitted, which no program can cause, so the program stops. */
static const key_item *item_at(const wf_key_set *set, uint64_t index) {
    if (index >= set->len)
        wf_cmap_refuse("concurrent map key set index is out of bounds");
    return &((const key_store *)set->store)->items[index];
}


const unsigned char *wf_cmap_key_set_key(const wf_key_set *set, uint64_t index, uint64_t *length) {
    const key_item *item = item_at(set, index);
    *length = item->length;
    return item_bytes(set->store, item);
}

static void give_store(key_store *s) {
    if (s->bytes != NULL)
        WF_CMAP_GIVE(s->bytes, (size_t)s->bytes_room);
    WF_CMAP_GIVE(s, store_bytes(s->room));
}

/* A freed store no larger than a spare may be becomes the calling thread's
 * spare when it has none, or when the one it has room for fewer keys and
 * holds no more granted bytes, which is given back instead (first_store).
 * Keeping it records its granted bytes as released, exactly as giving them
 * back would; the replaced spare, already recorded so, is given back with
 * its bytes recorded again first, in the one change that also records the
 * kept store's release, so a reading taken meanwhile, seeing either step
 * alone, stays within this release's own decrease. */
void wf_cmap_key_set_free_store(void *store) {
    key_store *s = store;
    if (s == NULL)
        return;
#ifdef WF_CMAP_SPARE_KEYS
    if (s->room <= KEY_SET_SPARE_ROOM && s->bytes_room <= KEY_SET_SPARE_BYTES) {
        key_store *spare = WF_CMAP_SPARE_KEYS();
        uint64_t kept = store_granted(s);
        uint64_t replaced = spare == NULL ? 0 : store_granted(spare);
        if (spare == NULL || (spare->room < s->room && replaced <= kept)) {
            WF_CMAP_SPARE_KEYS() = s;
            WF_CMAP_HEAP_CHANGE((int64_t)replaced - (int64_t)kept);
            if (spare != NULL)
                give_store(spare);
            return;
        }
    }
#endif
    give_store(s);
}

/* Gives back the calling thread's spare store, if it keeps one. The spare
 * is not in the heap reading, so its bytes are recorded again before the
 * pool's give removes them, leaving the reading where it was. */
void wf_cmap_key_set_drop_spare(void) {
#ifdef WF_CMAP_SPARE_KEYS
    key_store *spare = WF_CMAP_SPARE_KEYS();
    WF_CMAP_SPARE_KEYS() = NULL;
    if (spare != NULL) {
        WF_CMAP_HEAP_CHANGE((int64_t)store_granted(spare));
        give_store(spare);
    }
#endif
}

void wf_cmap_key_set_release(wf_key_set *set) {
    wf_cmap_key_set_free_store(set->store);
    set->len = 0;
    set->store = NULL;
}

/* Holds of several entries: a statement whose keys are values when it
 * begins holds their entries and no others, so statements on other keys go
 * on beside it. A hold's keys are locked in increasing order of their tags,
 * then of their bytes, a proper prefix first, the same order in every
 * table, so
 * a statement waits for a key's entry only while it holds entries of keys
 * before it: holds never wait for each other in a cycle, and a keyed
 * statement holds one entry and waits for none [WAIT-2]. A probe locks every
 * cell of its key's hash to compare the bytes, so a hold's probe may meet a
 * cell the hold has locked itself, which two of its keys of one hash make it
 * do; it then holds the whole map instead, and a wait caused by another
 * statement's key of the same hash ends with the hold's patience, which
 * holds the whole map too. A hold lives in its statement's frame, so one
 * statement may hold entries of several maps, and of several header
 * bindings, at once. A hold asked to hold the whole map holds it from the
 * start, and its keys' entries under it. */

/* How a hold's added keys stand. */
enum { KEYS_INCREASING, KEYS_NONDECREASING, KEYS_SHUFFLED };

/* The most keys whose memory a user keeps for its next hold, so that a hold
 * of many keys once does not keep its memory for the map's life. */
#define SPARE_KEYS_LIMIT 4096ull

static wf_cmap_held *held_keys(wf_cmap_holding *hold) { return hold->keys != NULL ? hold->keys : hold->inline_keys; }

/* The key that is rank-th in the hold's lock order. */
static inline wf_cmap_held *ranked(wf_cmap_held *keys, uint64_t rank) { return &keys[keys[rank].rank]; }

/* A hold's lock order: by tag, the key's 62-bit hash, then by bytes in
 * lexicographic order, a proper prefix first, so that ordering compares
 * integers and reads key bytes only for keys of one tag. */
static int held_order(const wf_cmap_held *a, const wf_cmap_held *b) {
    if (a->tag != b->tag)
        return a->tag < b->tag ? -1 : 1;
    return compare_keys(a->key, a->length, b->key, b->length);
}

/* Memory for at least *room keys, *room set to what it holds: u's spare
 * when it is large enough, else the pool. Only the thread holding u touches
 * u's spare. */
static wf_cmap_held *take_keys(wf_cmap_user *u, uint64_t *room) {
    if (u != NULL && u->spare_keys != NULL && u->spare_room >= *room) {
        wf_cmap_held *keys = u->spare_keys;
        *room = u->spare_room;
        u->spare_keys = NULL;
        u->spare_room = 0;
        return keys;
    }
    if (*room > SIZE_MAX / sizeof(wf_cmap_held))
        WF_CMAP_EXHAUSTED();
    return take((size_t)*room * sizeof(wf_cmap_held));
}

/* Gives memory of room keys back: as u's spare when it is larger than u's
 * spare and within the limit, else to the pool. */
static void give_keys(wf_cmap_user *u, wf_cmap_held *keys, uint64_t room) {
    if (u != NULL && room > u->spare_room && room <= SPARE_KEYS_LIMIT) {
        if (u->spare_keys != NULL)
            WF_CMAP_GIVE(u->spare_keys, (size_t)u->spare_room * sizeof(wf_cmap_held));
        u->spare_keys = keys;
        u->spare_room = room;
        return;
    }
    WF_CMAP_GIVE(keys, (size_t)room * sizeof(wf_cmap_held));
}

/* Room for more keys after those added, in the host's memory once the
 * hold's own is full. */
static wf_cmap_held *reserve_keys(wf_cmap_holding *hold, uint64_t more) {
    wf_cmap_held *keys = held_keys(hold);
    if (more > UINT64_MAX - hold->count)
        WF_CMAP_EXHAUSTED();
    uint64_t need = hold->count + more;
    if (need <= hold->room)
        return keys;
    uint64_t room = hold->room > need / 2 ? hold->room * 2 : need;
    wf_cmap_user *u = WF_CMAP_CURRENT_USER(hold->map);
    wf_cmap_held *grown = take_keys(u, &room);
    if (hold->count != 0)
        memcpy(grown, keys, (size_t)hold->count * sizeof *keys);
    if (hold->keys != NULL)
        give_keys(u, hold->keys, hold->room);
    hold->keys = grown;
    hold->room = room;
    return grown;
}

void wf_cmap_hold_begin(wf_cmap_holding *hold, wf_cmap *map) {
    hold->map = map;
    hold->user = NULL;
    hold->stage = TAKE_KEYED;
    hold->keys = NULL;
    hold->count = 0;
    hold->room = WF_CMAP_HOLD_INLINE;
    hold->table = NULL;
    hold->generation = 0;
    hold->order = KEYS_INCREASING;
    hold->wants = 0;
    hold->whole = 0;
    hold->held = 0;
    hold->primary = NULL;
    hold->first = 0;
    hold->read = 0;
}

void wf_cmap_hold_whole(wf_cmap_holding *hold) { hold->wants = 1; }

/* Notes where a key added after last stands. */
static void note_order(wf_cmap_holding *hold, const wf_cmap_held *last, const wf_cmap_held *next) {
    if (hold->order == KEYS_SHUFFLED)
        return;
    int order = held_order(last, next);
    if (order > 0)
        hold->order = KEYS_SHUFFLED;
    else if (order == 0)
        hold->order = KEYS_NONDECREASING;
}

static void set_held(wf_cmap_held *e, const unsigned char *key, uint64_t length, uint64_t tag) {
    e->key = key;
    e->length = length;
    e->tag = tag;
    e->cell = NULL;
    e->slot = NULL;
    e->rank = 0;
    e->fresh = 0;
    e->leads = 0;
}

uint64_t wf_cmap_hold_key(wf_cmap_holding *hold, const unsigned char *key, uint64_t length) {
    wf_cmap_held *keys = reserve_keys(hold, 1);
    uint64_t position = hold->count;
    set_held(&keys[position], key, length, tag_of(key, length));
    if (position != 0)
        note_order(hold, &keys[position - 1], &keys[position]);
    hold->count = position + 1;
    return position;
}

void *wf_cmap_held_entry(wf_cmap *map, const unsigned char *key, uint64_t length, int write);

uint64_t wf_cmap_hold_keys(wf_cmap_holding *hold, const wf_key_set *set) {
    uint64_t first = hold->count;
    if (hold->whole && hold->user != NULL) {
        /* Also for a set with no key, which selects no cell to lock. */
        if (hold->read)
            WF_CMAP_REFUSED(WF_CMAP_WRITE_UNDER_READ);
        const key_store *s = set->store;
        /* Reserve all positions before selecting slots: repeated keys still
         * occupy the set's own index order in the entries reference. */
        wf_cmap_held *aliases = reserve_keys(hold, set->len);
        for (uint64_t i = 0; i < set->len; i++)
            set_held(&aliases[first + i], NULL, 0, 0);
        hold->count += set->len;
        for (uint64_t i = 0; i < set->len; i++) {
            const key_item *item = &s->items[i];
            void *slot = wf_cmap_held_entry(hold->map, item_bytes(s, item), item->length, 1);
            wf_cmap_held *keys = held_keys(hold);
            keys[first + i].slot = slot;
        }
        return first;
    }
    if (set->len == 0)
        return first;
    wf_cmap_held *keys = reserve_keys(hold, set->len);
    const key_store *s = set->store;
    for (uint64_t i = 0; i < set->len; i++) {
        const key_item *item = &s->items[i];
        set_held(&keys[first + i], item_bytes(s, item), item->length, item->tag);
        if (first + i != 0)
            note_order(hold, &keys[first + i - 1], &keys[first + i]);
    }
    hold->count = first + set->len;
    return first;
}

/* Heap sort of the ranks in the hold's lock order, in place. */
static void sift_ranks(wf_cmap_held *keys, uint64_t root, uint64_t end) {
    for (;;) {
        uint64_t child = 2 * root + 1;
        if (child >= end)
            return;
        if (child + 1 < end && held_order(ranked(keys, child), ranked(keys, child + 1)) < 0)
            child++;
        if (held_order(ranked(keys, root), ranked(keys, child)) >= 0)
            return;
        uint64_t swap = keys[root].rank;
        keys[root].rank = keys[child].rank;
        keys[child].rank = swap;
        root = child;
    }
}

/* The most keys a hold orders by insertion rather than by the heap. */
#define HOLD_INSERTION_SORT 32u

/* Ranks the added keys in the hold's lock order, without memory of its own,
 * and marks the first of each run of equal keys, which locks the run's
 * entry; answers how many lead. Keys added in that order are ranked as they
 * stand. */
static uint64_t order_hold(wf_cmap_holding *hold) {
    wf_cmap_held *keys = held_keys(hold);
    uint64_t added = hold->count;
    for (uint64_t i = 0; i < added; i++) {
        keys[i].rank = i;
        keys[i].cell = NULL;
        keys[i].slot = NULL;
        keys[i].fresh = 0;
        keys[i].leads = 1;
    }
    if (hold->order == KEYS_INCREASING)
        return added;
    if (hold->order == KEYS_SHUFFLED && added <= HOLD_INSERTION_SORT) {
        /* A statement's few keys: insertion into the ranks, comparing tags
         * first, costs less than the heap's sifts. */
        for (uint64_t i = 1; i < added; i++) {
            uint64_t moving = keys[i].rank;
            uint64_t j = i;
            while (j > 0 && held_order(&keys[moving], &keys[keys[j - 1].rank]) < 0) {
                keys[j].rank = keys[j - 1].rank;
                j--;
            }
            keys[j].rank = moving;
        }
    } else if (hold->order == KEYS_SHUFFLED) {
        for (uint64_t i = added / 2; i-- > 0;)
            sift_ranks(keys, i, added);
        for (uint64_t end = added; end-- > 1;) {
            uint64_t swap = keys[0].rank;
            keys[0].rank = keys[end].rank;
            keys[end].rank = swap;
            sift_ranks(keys, 0, end);
        }
    }
    uint64_t leaders = 0;
    for (uint64_t i = 0; i < added; i++) {
        wf_cmap_held *e = ranked(keys, i);
        e->leads = i == 0 || held_order(ranked(keys, i - 1), e) != 0;
        leaders += e->leads;
    }
    return leaders;
}

/* Gives back every cell the hold has locked: a found one as it was, a
 * claimed one as removed, counted as used when `counted` and it was claimed
 * from an empty cell, since it stays taken until the table moves. */
static void give_back(wf_cmap_user *u, wf_cmap_holding *hold, int counted) {
    wf_cmap_held *keys = held_keys(hold);
    for (uint64_t i = 0; i < hold->count; i++) {
        wf_cmap_held *e = &keys[i];
        cell *c = e->cell;
        if (c == NULL)
            continue;
        if (e->fresh == 0) {
            unlock(c, atomic_load_explicit(&c->key, memory_order_relaxed) & ~LOCKED);
        } else {
            /* Counted before the unlock, as an unlocked entry is. */
            if (counted && e->fresh == CLAIMED)
                count(u, 1, 0);
            unlock(c, REMOVED);
        }
        e->cell = NULL;
    }
}

/* Names a node for each entry created for the hold and sets every key's
 * slot, a repeated key's to its leader's. */
static void fill_slots(wf_cmap_user *u, wf_cmap_holding *hold) {
    wf_cmap *map = u->map;
    wf_cmap_held *keys = held_keys(hold);
    void *slot = NULL;
    for (uint64_t i = 0; i < hold->count; i++) {
        wf_cmap_held *e = ranked(keys, i);
        if (e->leads) {
            node *n;
            if (e->fresh == 0) {
                n = node_at(e->cell);
            } else {
                n = new_node(u, node_bytes(map, e->length));
                n->length = e->length;
                if (e->length != 0)
                    memcpy(n->bytes, e->key, (size_t)e->length);
                memset(slot_of(map, n), 0, (size_t)map->slot_size);
                name_node(e->cell, n);
                /* A reused removed cell was counted when it was first
                 * claimed. */
                if (e->fresh == CLAIMED)
                    count(u, 1, 0);
            }
            /* From here the key's bytes are the node's: the caller's may
             * change once the hold is taken, and a move under a whole hold
             * finds the entry again by them (wf_cmap_held_entry). */
            e->key = n->bytes;
            slot = slot_of(map, n);
        }
        e->slot = slot;
    }
}

/* Locks every leading key of an ordered hold in the current table: 1 with
 * all of them locked and every slot set, or 0, holding no cell, once the
 * waits and retries exhaust the patience, the table has no cell left for
 * one of them, or a probe meets a cell the hold has locked itself. A move
 * met on the way cannot be helped while cells are held, since a mover waits
 * for every locked cell, so the cells go back first and the hold is locked
 * again in the next table. */
static int lock_set(attempt *a, wf_cmap_holding *hold) {
    wf_cmap *map = a->u->map;
    wf_cmap_held *keys = held_keys(hold);
    for (;;) {
        table *t = use_current(a->u);
        uint64_t i = 0;
        if (atomic_load_explicit(&t->next, memory_order_acquire) == NULL) {
            for (; i < hold->count; i++) {
                wf_cmap_held *e = ranked(keys, i);
                if (!e->leads)
                    continue;
                uint64_t tag = e->tag;
                cell *c;
                int r = acquire_entry(a, t, tag, e->key, e->length, &c);
                if (r == IMPATIENT || r == FULL || r == SHARED) {
                    /* A move sizes the next table for the live keys, which
                     * may be no more room than this one had for the hold's
                     * new keys; under the whole map the hold grows the table
                     * for them (lock_whole). */
                    give_back(a->u, hold, 1);
                    return 0;
                }
                /* A move met inside the probe, which holds no cell for this
                 * key, or met after it, which gives the cell back. */
                if (r == MOVED || !keep_cell(t, c, r, tag)) {
                    give_back(a->u, hold, 0);
                    break;
                }
                e->cell = c;
                e->fresh = r == FOUND ? 0 : (uint32_t)r;
            }
            if (i == hold->count) {
                fill_slots(a->u, hold);
                hold->table = t;
                return 1;
            }
        }
        if (!finish_move(map, t) || impatient(a, 1))
            return 0;
    }
}

/* Locks key's cell in t, whose hash is tag, or claims one, for a hold that
 * holds the whole map: no other statement then holds a cell of the current
 * table, so a locked cell of the key's hash is one of the hold's own,
 * holding another key, passed over without waiting, and no other claim can
 * race, so an absent key claims the first removed cell its probe passed, or
 * else the empty cell that ended it, at once. FULL when the table holds
 * neither, and MOVED, holding no cell, when a move out of t had begun before
 * a found cell's node was read. */
static int acquire_whole(const wf_cmap_holding *hold, table *t, uint64_t tag, const unsigned char *key,
                         uint64_t length, cell **out) {
    for (;;) {
        uint64_t i = start_of(t, tag);
        uint64_t left = t->capacity;
        uint64_t at = 0;
        int spared = 0;
        unsigned round = 0;
        for (;;) {
            cell *c = &t->cells[i];
            uint64_t k = atomic_load_explicit(&c->key, memory_order_acquire);
            uint64_t bare = k & ~(LOCKED | PENDING);
            if (bare == tag) {
                if (k & LOCKED) {
                    /* Under the whole map a cell is locked only by the hold
                     * itself; one that is not the hold's is waited out
                     * rather than compared. */
                    if (!holds_cell(hold, c)) {
                        back_off(&round);
                        continue;
                    }
                } else {
                    if (!atomic_compare_exchange_weak_explicit(&c->key, &k, k | LOCKED, memory_order_seq_cst,
                                                               memory_order_relaxed))
                        continue;
                    if (atomic_load_explicit(&t->next, memory_order_seq_cst) != NULL) {
                        unlock(c, k);
                        return MOVED;
                    }
                    /* The statements that read left before the hold began. */
                    assert(atomic_load_explicit(&c->value, memory_order_relaxed) >> READER_SHIFT == 0);
                    if (same_key(node_at(c), key, length)) {
                        *out = c;
                        return FOUND;
                    }
                    unlock(c, k);
                }
            } else if (bare == EMPTY) {
                break;
            } else if (k == REMOVED && !spared) {
                at = i;
                spared = 1;
            }
            if (--left == 0) {
                if (!spared)
                    return FULL;
                break;
            }
            i = (i + 1) & t->mask;
        }
        uint64_t target = spared ? at : i;
        uint64_t expected = spared ? REMOVED : EMPTY;
        if (atomic_compare_exchange_strong_explicit(&t->cells[target].key, &expected, tag | LOCKED,
                                                    memory_order_seq_cst, memory_order_relaxed)) {
            *out = &t->cells[target];
            return spared ? REUSED : CLAIMED;
        }
    }
}

/* Locks every leading key of an ordered hold under the whole map, first
 * growing the table when it lacks room for all of them, since a move sizes
 * the next table for the live keys only; a hold under the whole map waits
 * for no other statement, so it needs no patience. */
static void lock_whole(wf_cmap_user *u, wf_cmap_holding *hold, uint64_t leaders) {
    wf_cmap *map = u->map;
    wf_cmap_held *keys = held_keys(hold);
    for (;;) {
        table *t = use_current(u);
        if (atomic_load_explicit(&t->next, memory_order_acquire) == NULL) {
            int64_t used, live;
            totals(map, &used, &live);
            int full = used - t->base + (int64_t)leaders > (int64_t)(t->capacity / 2);
            uint64_t i = 0;
            for (; !full && i < hold->count; i++) {
                wf_cmap_held *e = ranked(keys, i);
                if (!e->leads)
                    continue;
                uint64_t tag = e->tag;
                cell *c;
                int r = acquire_whole(hold, t, tag, e->key, e->length, &c);
                if (r == FULL) {
                    give_back(u, hold, 1);
                    full = 1;
                    break;
                }
                if (r == MOVED || !keep_cell(t, c, r, tag)) {
                    give_back(u, hold, 0);
                    break;
                }
                e->cell = c;
                e->fresh = r == FOUND ? 0 : (uint32_t)r;
            }
            if (!full && i == hold->count) {
                fill_slots(u, hold);
                hold->table = t;
                return;
            }
            if (full) {
                start_move_for(map, t, leaders);
                unsigned round = 0;
                while (atomic_load_explicit(&t->next, memory_order_acquire) == NULL)
                    back_off(&round);
            }
        }
        (void)finish_move(map, t);
    }
}

/* Read a sorted set without inventing absent cells. Missing keys require
 * the whole hold so their absence remains stable beside the other keys. */
static void unread_set(wf_cmap_holding *hold) {
    wf_cmap_held *keys = held_keys(hold);
    for (uint64_t i = 0; i < hold->count; ++i) {
        if (keys[i].leads && keys[i].cell != NULL)
            atomic_fetch_sub_explicit(&((cell *)keys[i].cell)->value, READER_ONE, memory_order_release);
        keys[i].cell = NULL;
    }
}

static int read_set(attempt *a, wf_cmap_holding *hold) {
    wf_cmap_held *keys = held_keys(hold);
    for (;;) {
        table *t = use_current(a->u);
        if (atomic_load_explicit(&t->next, memory_order_acquire) == NULL) {
            uint64_t i = 0;
            wf_cmap_held *leader = NULL;
            for (; i < hold->count; ++i) {
                wf_cmap_held *e = ranked(keys, i);
                if (!e->leads) { e->slot = leader->slot; continue; }
                cell *c = NULL;
                int r = read_in(a, t, e->tag, e->key, e->length, &c, 0);
                if (r == FOUND) { e->cell = c; e->slot = slot_of(a->u->map, node_at(c)); leader = e; }
                if (r == ABSENT || r == IMPATIENT) { unread_set(hold); return 0; }
                if (r == MOVED) break;
            }
            if (i == hold->count && atomic_load_explicit(&t->next, memory_order_seq_cst) == NULL) {
                hold->table = t;
                return 1;
            }
            unread_set(hold);
        }
        if (!finish_move(a->u->map, t) || impatient(a, 1))
            return 0;
    }
}

static void read_whole(wf_cmap_holding *hold) {
    wf_cmap_held *keys = held_keys(hold);
    for (uint64_t i = 0; i < hold->count; ++i) {
        void *slot = wf_cmap_held_entry(hold->map, keys[i].key, keys[i].length, 0);
        keys[i].cell = NULL;
        keys[i].slot = slot != NULL ? slot : hold->map->none;
    }
}

/* As a single entry's take does: the added keys as a keyed statement first,
 * and the whole map when it was asked for or the patience ran out. The keys
 * are ordered again on each call, since none is locked across a
 * suspension. */
int wf_cmap_hold_take(wf_cmap_user *u, wf_cmap_holding *hold, void *frame) {
    wf_cmap *map = u->map;
    uint64_t leaders = order_hold(hold);
    int whole = hold->wants != 0;
    hold->whole = 0;
    hold->held = (uint8_t)wf_cmap_holds_whole(map);
    hold->table = NULL;
    if (!hold->held) {
        if (hold->stage >= TAKE_LOCK) {
            whole = 1;
        } else if (!whole && hold->count != 0) {
            if (enter_keyed(u, &hold->user, &hold->stage, frame))
                return 1;
            WF_CMAP_STARTED(u);
            attempt a = {u, hold, 0, WF_CMAP_PATIENCE(u)};
            if (hold->read ? read_set(&a, hold) : lock_set(&a, hold)) {
                /* Read once the hold keeps every other statement from
                 * swapping the map's entries (wf_cmap_swap). */
                hold->generation = map->generation;
                return 0;
            }
            hold->user = NULL;
            hold->stage = TAKE_LOCK;
            leave_keyed(map, u);
            whole = 1;
        }
        if (whole) {
            if (wf_cmap_hold(u, &hold->stage, frame))
                return 1;
            hold->whole = 1;
        }
    }
    hold->user = u;
    if (hold->held || hold->whole) {
        if (hold->read)
            read_whole(hold);
        else if (hold->count != 0)
            lock_whole(u, hold, leaders);
        hold->generation = map->generation;
    }
    if (hold->whole)
        map->whole_hold = hold;
    return 0;
}

/* A position past the keys added is one the compiler's own counting gave,
 * which no program can cause, so the program stops. */
void *wf_cmap_hold_slot(const wf_cmap_holding *hold, uint64_t position) {
    const wf_cmap_held *keys = hold->keys != NULL ? hold->keys : hold->inline_keys;
    if (position >= hold->count)
        wf_cmap_refuse("concurrent map hold slot index is out of bounds");
    return keys[position].slot;
}

/* Whether a slot holds `Some`: its tag, the tag_width bytes at tag_offset,
 * differs from none_tag. A width other than 1, 2, 4 or 8 is one no compiled
 * program passes, so the program stops. */
static int slot_present(const void *slot, uint64_t tag_offset, uint32_t tag_width, uint64_t none_tag) {
    const unsigned char *at = (const unsigned char *)slot + tag_offset;
    uint64_t tag;
    switch (tag_width) {
    case 1: {
        uint8_t narrow;
        memcpy(&narrow, at, sizeof narrow);
        tag = narrow;
        break;
    }
    case 2: {
        uint16_t narrow;
        memcpy(&narrow, at, sizeof narrow);
        tag = narrow;
        break;
    }
    case 4: {
        uint32_t narrow;
        memcpy(&narrow, at, sizeof narrow);
        tag = narrow;
        break;
    }
    case 8:
        memcpy(&tag, at, sizeof tag);
        break;
    default:
        wf_cmap_refuse("invalid concurrent map entry tag width");
    }
    return tag != none_tag;
}

/* Exclusive writes: entries of a map no other context reaches while they
 * run, a local, a part of one, a map under its object's lock or inside a
 * locked entry, or one the running statement holds whole. They find and make
 * entries in the index at once, with no cell locked and nothing recorded for
 * a later release, so an entry whose slot stays or becomes None is removed
 * later: each node a write selects is listed until a write that may
 * reclaim it finds it, when a None one is removed and any other leaves the
 * list. The count of a map with listed nodes leaves out the None ones, and a
 * scan passes them over by their tags. Nodes stay where they are while the
 * index moves.
 *
 * They run as the map's first user, whose counts and free nodes no other
 * statement touches meanwhile. A release of the map's reserve
 * (wf_cmap_release_reserve) may run beside them only while the map is held
 * whole, whose closed gate keeps it from every retired table. */
enum { UNLISTED, PASSING, KEPT };

static void list_node(node_list *list, node *n) {
    if (list->count == list->room) {
        uint64_t room = list->room == 0 ? 8 : list->room * 2;
        node **grown = take((size_t)room * sizeof *grown);
        if (list->count != 0)
            memcpy(grown, list->nodes, (size_t)list->count * sizeof *grown);
        if (list->nodes != NULL)
            WF_CMAP_GIVE(list->nodes, (size_t)list->room * sizeof *grown);
        list->nodes = grown;
        list->room = room;
    }
    list->nodes[list->count++] = n;
}

static void free_list(node_list *list) {
    if (list->nodes != NULL)
        WF_CMAP_GIVE(list->nodes, (size_t)list->room * sizeof *list->nodes);
    memset(list, 0, sizeof *list);
}

static int node_present(const wf_cmap *map, node *n) {
    return slot_present(slot_of(map, n), map->tag_offset, map->tag_width, map->none_tag);
}

/* Removes a node of an exclusively reached map from the index and frees it. */
static void remove_node(wf_cmap_user *u, node *n) {
    wf_cmap *map = u->map;
    table *t = atomic_load_explicit(&map->current, memory_order_relaxed);
    uint64_t at = start_of(t, tag_of(n->bytes, n->length));
    while (atomic_load_explicit(&t->cells[at].key, memory_order_relaxed) == REMOVED || node_at(&t->cells[at]) != n) {
        WF_CMAP_OWN_STEP();
        at = (at + 1) & t->mask;
    }
    free_node(u, n, node_bytes(map, n->length));
    unlock(&t->cells[at], REMOVED);
    count(u, 0, -1);
}

/* Empties one list. A node a longer-lived reference selected after a passing
 * access listed it stands in both and is the kept list's. */
static void settle_list(wf_cmap_user *u, node_list *list, unsigned kind) {
    for (uint64_t i = 0; i < list->count; i++) {
        node *n = list->nodes[i];
        WF_CMAP_OWN_STEP();
        if (n->listed != kind)
            continue;
        if (node_present(u->map, n))
            n->listed = UNLISTED;
        else
            remove_node(u, n);
    }
    list->count = 0;
}

/* The passing list goes first: a node of both is freed with the kept one. */
static void settle_own(wf_cmap *map) {
    if (map->passing.count == 0 && map->kept.count == 0)
        return;
    wf_cmap_user *u = wf_cmap_user_at(map, 0);
    settle_list(u, &map->passing, PASSING);
    settle_list(u, &map->kept, KEPT);
}

void wf_cmap_settle(wf_cmap *map) {
    settle_own(map);
}

/* Finds key's cell in an exclusively reached table: FOUND, or REUSED or
 * CLAIMED with the cell an absent key takes, or FULL. */
static int find_own(table *t, uint64_t tag, const unsigned char *key, uint64_t length, cell **out) {
    cell *spared = NULL;
    uint64_t at = start_of(t, tag);
    for (uint64_t left = t->capacity; left != 0; left--) {
        WF_CMAP_OWN_STEP();
        cell *c = &t->cells[at];
        uint64_t k = atomic_load_explicit(&c->key, memory_order_relaxed);
        if (k == EMPTY) {
            *out = spared != NULL ? spared : c;
            return spared != NULL ? REUSED : CLAIMED;
        }
        if (k == tag && same_key(node_at(c), key, length)) {
            *out = c;
            return FOUND;
        }
        if (k == REMOVED && spared == NULL)
            spared = c;
        at = (at + 1) & t->mask;
    }
    *out = spared;
    return spared != NULL ? REUSED : FULL;
}

/* Moves the map to a table with room for `extra` more keys, and frees the
 * one it leaves: no other user is inside the map, though a closed gate would
 * keep the table until the hold ends, and a statement may move the map any
 * number of times. */
static void move_own(wf_cmap_user *u, uint64_t extra) {
    table *t = use_current(u);
    start_move_for(u->map, t, extra);
    (void)finish_move(u->map, t);
    (void)use_current(u);
    lock_map(u->map);
    table *left = atomic_load_explicit(&u->map->retired, memory_order_relaxed);
    atomic_store_explicit(&u->map->retired, NULL, memory_order_relaxed);
    free_detached_locked(u->map, left);
    unlock_map(u->map);
}

static void begin_own(wf_cmap *map, uint32_t access) {
    wf_cmap_holding *hold = map->whole_hold;
    if (map->tag_width == 0)
        wf_cmap_refuse("owned concurrent map write requires an entry tag layout");
    if (hold != NULL && hold->read)
        WF_CMAP_REFUSED(WF_CMAP_WRITE_UNDER_READ);
    /* A map may become its caller's alone with a move its last statements
     * left unfinished: a write goes to the one table every entry is in. */
    finish_listed(map);
#ifdef WF_CMAP_OWN_RETAINS
    /* The negative tests keep a record of every write and look through them
     * on each, as a whole hold's own records do. */
    for (uint64_t i = 0; i < map->passing.count + map->kept.count; i++)
        WF_CMAP_OWN_STEP();
    return;
#endif
    if ((access & WF_CMAP_OWN_PASSED) == 0)
        return;
    if ((access & WF_CMAP_OWN_UNKEPT) != 0)
        settle_own(map);
    else if (map->passing.count != 0)
        settle_list(wf_cmap_user_at(map, 0), &map->passing, PASSING);
}

static void *select_own(wf_cmap *map, const unsigned char *key, uint64_t length, uint32_t access) {
    wf_cmap_user *u = wf_cmap_user_at(map, 0);
    uint64_t tag = tag_of(key, length);
    table *t = atomic_load_explicit(&map->current, memory_order_relaxed);
    cell *c;
    int r = find_own(t, tag, key, length, &c);
    if (r == FULL) {
        move_own(u, 1);
        t = atomic_load_explicit(&map->current, memory_order_relaxed);
        r = find_own(t, tag, key, length, &c);
    }
    node *n;
    if (r == FOUND) {
        n = node_at(c);
    } else {
        n = new_node(u, node_bytes(map, length));
        n->length = length;
        if (length != 0)
            memcpy(n->bytes, key, (size_t)length);
        memset(slot_of(map, n), 0, (size_t)map->slot_size);
        name_node(c, n);
        unlock(c, tag);
        count(u, r == CLAIMED, 1);
        if (r == CLAIMED &&
            (t->capacity <= (1ull << 16) || (atomic_load_explicit(&u->used, memory_order_relaxed) & 31) == 0)) {
            int64_t used, live;
            totals(map, &used, &live);
            if (used - t->base > (int64_t)(t->capacity / 2))
                move_own(u, 0);
        }
    }
    if ((access & WF_CMAP_OWN_KEEP) != 0) {
        if (n->listed != KEPT) {
            n->listed = KEPT;
            list_node(&map->kept, n);
        }
    } else if (n->listed == UNLISTED) {
        n->listed = PASSING;
        list_node(&map->passing, n);
    }
    return slot_of(map, n);
}

void *wf_cmap_own_entry(wf_cmap *map, const unsigned char *key, uint64_t length, uint32_t access) {
    begin_own(map, access);
    return select_own(map, key, length, access);
}

void wf_cmap_own_entries(wf_cmap *map, const wf_key_set *set, uint32_t access) {
    begin_own(map, access);
    for (uint64_t i = 0; i < set->len; i++) {
        uint64_t length;
        const unsigned char *key = wf_cmap_key_set_key(set, i, &length);
        (void)select_own(map, key, length, access);
    }
}

wf_cmap *wf_cmap_take_contents(wf_cmap *map) {
    wf_cmap *taken = wf_cmap_create_entries(map->slot_size, map->slot_align, 1);
    wf_cmap_set_tag(taken, map->tag_offset, map->tag_width, map->none_tag);
    wf_cmap_swap(map, taken, map->tag_offset, map->tag_width, map->none_tag);
    return taken;
}

void wf_cmap_set_tag(wf_cmap *map, uint64_t tag_offset, uint32_t tag_width, uint64_t none_tag) {
    map->tag_offset = tag_offset;
    map->tag_width = tag_width;
    map->none_tag = none_tag;
}

/* Settles a taken hold's entries: each kept when its slot's tag says it holds
 * a value, else removed with its slot, and unlocked, counted as it now
 * stands. Answers whether one was created for the hold. */
static int settle_entries(wf_cmap_user *u, wf_cmap_holding *hold, uint64_t tag_offset, uint32_t tag_width,
                          uint64_t none_tag) {
    wf_cmap *map = u->map;
    wf_cmap_held *keys = held_keys(hold);
    int fresh = 0;
    for (uint64_t i = 0; i < hold->count; i++) {
        wf_cmap_held *e = &keys[i];
        if (!e->leads || e->cell == NULL)
            continue;
        cell *c = e->cell;
        int present = slot_present(e->slot, tag_offset, tag_width, none_tag);
        /* Counted before the unlock: a mover waiting for this cell sums the
         * counts once it has the cell, into the next table's base. */
        count(u, 0, (int64_t)present - (int64_t)(e->fresh == 0));
        if (present) {
            unlock(c, atomic_load_explicit(&c->key, memory_order_relaxed) & ~LOCKED);
        } else {
            node *n = node_at(c);
            free_node(u, n, node_bytes(map, n->length));
            unlock(c, REMOVED);
        }
        fresh |= e->fresh != 0;
        e->cell = NULL;
    }
    return fresh;
}

/* The enclosing ownership or shared outer hold keeps this index stable.
 * Reads touch neither the table nor a hold, even if local writes retained one.
 * Only writes claim cells and change the exclusive whole hold's descriptors. */
void *wf_cmap_held_entry(wf_cmap *map, const unsigned char *key, uint64_t length, int write) {
    if (!write) {
        /* Several readers may share an outer entry containing this table.
         * No user publication, hold update or allocation occurs here. */
        table *t = atomic_load_explicit(&map->current, memory_order_relaxed);
        uint64_t tag = tag_of(key, length), at = start_of(t, tag), left = t->capacity;
        while (left-- != 0) {
            cell *c = &t->cells[at];
            uint64_t k = atomic_load_explicit(&c->key, memory_order_relaxed);
            uint64_t bare = k & ~(LOCKED | PENDING);
            if (bare == EMPTY) break;
            if (bare == tag && same_key(node_at(c), key, length)) return slot_of(map, node_at(c));
            at = (at + 1) & t->mask;
        }
        return NULL;
    }
    wf_cmap_holding *hold = map->whole_hold;
    if (hold == NULL)
        wf_cmap_refuse("concurrent map write selection requires a whole hold");
    /* A read-only hold's release never unlocks a cell this would lock. */
    if (hold->read)
        WF_CMAP_REFUSED(WF_CMAP_WRITE_UNDER_READ);
    wf_cmap_user *u = hold->user;
    uint64_t tag = tag_of(key, length);
    table *t = use_current(u);
    wf_cmap_held *keys = held_keys(hold);
    for (uint64_t i = 0; i < hold->count; i++) {
        wf_cmap_held *e = &keys[i];
        if (e->cell != NULL && e->tag == tag && same_key(node_at(e->cell), key, length))
            return e->slot;
    }
    cell *c;
    int r;
    for (;;) {
        r = acquire_whole(hold, t, tag, key, length, &c);
        if (r != FULL && r != MOVED) break;
        /* Keep every held node, including None slots, stable while the
         * index moves. Count each physical node before unlocking it; the
         * hold's logical count still subtracts its None slots. */
        keys = held_keys(hold);
        uint64_t saved = hold->count;
        for (uint64_t i = 0; i < saved; i++) {
            wf_cmap_held *e = &keys[i];
            if (e->cell == NULL) continue;
            if (e->fresh != 0) count(u, 0, 1);
            e->fresh = 0;
            unlock(e->cell, atomic_load_explicit(&((cell *)e->cell)->key, memory_order_relaxed) & ~LOCKED);
            e->cell = NULL;
        }
        start_move_for(map, t, 1);
        (void)finish_move(map, t);
        t = use_current(u);
        for (uint64_t i = 0; i < saved; i++) {
            wf_cmap_held *e = &keys[i];
            if (!e->leads) continue;
            cell *previous;
            int found = acquire_whole(hold, t, e->tag, e->key, e->length, &previous);
            if (found != FOUND)
                wf_cmap_refuse("concurrent map whole hold lost a previously selected entry");
            e->cell = previous;
        }
    }
    node *n;
    if (r == FOUND) n = node_at(c);
    else {
        n = new_node(u, node_bytes(map, length));
        n->length = length;
        if (length != 0) memcpy(n->bytes, key, (size_t)length);
        memset(slot_of(map, n), 0, (size_t)map->slot_size);
        name_node(c, n);
        if (r == CLAIMED) count(u, 1, 0);
    }
    keys = reserve_keys(hold, 1);
    wf_cmap_held *e = &keys[hold->count++];
    set_held(e, n->bytes, length, tag);
    e->cell = c;
    e->slot = slot_of(map, n);
    e->fresh = r == FOUND ? 0 : (uint32_t)r;
    e->leads = 1;
    hold->table = t;
    hold->generation = map->generation;
    return e->slot;
}

void wf_cmap_hold_release(wf_cmap_user *u, wf_cmap_holding *hold, uint64_t tag_offset, uint32_t tag_width,
                          uint64_t none_tag) {
    wf_cmap *map = hold->map;
    /* The user a hold of entries alone entered the map as. */
    wf_cmap_user *marked = hold->whole || hold->held || hold->count == 0 ? NULL : hold->user;
    if (hold->user != NULL && hold->read) {
        if (!hold->held && !hold->whole) unread_set(hold);
        if (hold->whole) {
            if (map->whole_hold == hold) map->whole_hold = NULL;
            wf_cmap_unhold(u);
        } else if (marked != NULL) {
            leave_keyed(map, marked);
        }
    } else if (hold->user != NULL) {
        int pinned = pin_table(u, marked);
        /* Swapped since the take, the hold's entries were settled by the
         * swap and went with the other map; they are not this map's to keep
         * or count. */
        int swapped = (hold->whole || hold->held || hold->count != 0) && hold->generation != map->generation;
        int fresh = 0;
        table *t = hold->table;
        if (hold->count != 0 && !swapped)
            fresh = settle_entries(u, hold, tag_offset, tag_width, none_tag);
        /* A claim may cross the threshold, as an insert's may
         * (wf_cmap_unlock_entry). */
        if (fresh &&
            (t->capacity <= (1ull << 16) || (atomic_load_explicit(&u->used, memory_order_relaxed) & 31) == 0)) {
            int64_t used, live;
            totals(map, &used, &live);
            if (used - t->base > (int64_t)(t->capacity / 2)) {
                start_move(map, t);
                if (atomic_load_explicit(&t->next, memory_order_acquire) != NULL)
                    (void)finish_move(map, t);
            }
        }
        if (hold->whole) {
            /* Exclusive writes under this hold: their None entries go before
             * a keyed statement can find one. */
            settle_own(map);
            if (map->whole_hold == hold)
                map->whole_hold = NULL;
            wf_cmap_unhold(u);
        }
        if (pinned)
            leave_keyed(map, u);
        if (marked != NULL)
            leave_keyed(map, marked);
    }
    if (hold->keys != NULL)
        give_keys(u, hold->keys, hold->room);
    wf_cmap_hold_begin(hold, map);
}

/* Swaps: what follows a map's entries, exchanged by wf_cmap_swap, and what
 * stays with the map, its identity: the gate and the lock of whole holds,
 * the users with their marks, and the host's own members. */

/* Moves every user's counts and entry memory into the map itself, where
 * they go with the entries; called with no statement inside the map, so
 * each user also leaves the table it published. A user's free entries stay
 * in chunks that go with the entries, unused until those chunks are
 * unmapped. */
static void fold_users(wf_cmap *map) {
    int n = atomic_load_explicit(&map->users_seen, memory_order_acquire);
    for (int i = 0; i < n; i++) {
        wf_cmap_user *u = &map->users[i];
        atomic_fetch_add_explicit(&map->folded_used, atomic_load_explicit(&u->used, memory_order_relaxed),
                                  memory_order_relaxed);
        atomic_fetch_add_explicit(&map->folded_live, atomic_load_explicit(&u->live, memory_order_relaxed),
                                  memory_order_relaxed);
        atomic_store_explicit(&u->used, 0, memory_order_relaxed);
        atomic_store_explicit(&u->live, 0, memory_order_relaxed);
        for (chunk *c = u->chunks, *older; c != NULL; c = older) {
            older = c->older;
            c->older = map->chunks;
            map->chunks = c;
        }
        u->chunks = NULL;
        u->cursor = NULL;
        u->room = 0;
        memset(u->free, 0, sizeof u->free);
        /* Release: the whole holder running this read u's active at zero,
         * which follows u's last table access, so a reserve scan that reads
         * this zero and skips u's activity still frees after that access. */
        atomic_store_explicit(&u->in, (uintptr_t)0, memory_order_release);
    }
}

#define SWAP_FIELD(type, field)                                                                                        \
    do {                                                                                                               \
        type swap_held = a->field;                                                                                     \
        a->field = b->field;                                                                                           \
        b->field = swap_held;                                                                                          \
    } while (0)

/* Settles the entries of the hold that holds map whole, so they are unlocked
 * and counted in map before its entries move: the hold's statement uses none
 * of them after a swap, which writes the table they lie in [REF-2]. */
static void settle_whole_hold(wf_cmap *map, uint64_t tag_offset, uint32_t tag_width, uint64_t none_tag) {
    wf_cmap_holding *hold = map->whole_hold;
    if (hold == NULL || hold->user == NULL || hold->count == 0)
        return;
    settle_entries(hold->user, hold, tag_offset, tag_width, none_tag);
    hold->count = 0;
}

/* Two maps of one slot layout exchange their entries, their counts, their
 * tables and the memory their entries live in, while each keeps its
 * identity, so a statement that reached either map before goes on reaching
 * the same one. No other statement may be inside either map: the caller
 * holds a whole, or holds neither map's handle in common with anyone. The
 * entries of a hold of either map taken whole before are settled first,
 * reading each slot's tag as a hold's release does; such a hold learns of
 * the swap from the map's generation. */
void wf_cmap_swap(wf_cmap *a, wf_cmap *b, uint64_t tag_offset, uint32_t tag_width, uint64_t none_tag) {
    if (a->slot_size != b->slot_size || a->slot_align != b->slot_align)
        wf_cmap_refuse("concurrent map swap requires matching entry slot layouts");
    /* A map no statement reaches may still have a move under way, whose
     * tables and list would not follow its entries. */
    finish_listed(a);
    finish_listed(b);
    settle_whole_hold(a, tag_offset, tag_width, none_tag);
    settle_whole_hold(b, tag_offset, tag_width, none_tag);
    settle_own(a);
    settle_own(b);
    fold_users(a);
    fold_users(b);
    /* No statement is inside either map, but a release of a reserve
     * (wf_cmap_release_reserve) needs no statement: it takes the map's own
     * lock, which the exchange below holds on both maps, lower address
     * first, so that a reserve moves with its map or is released, never
     * both. A map swapped with itself is locked once. */
    wf_cmap *first = (uintptr_t)a < (uintptr_t)b ? a : b;
    lock_map(first);
    if (b != a)
        lock_map(first == a ? b : a);
    WF_CMAP_SWAPPING(a, b);
    table *current = atomic_load_explicit(&a->current, memory_order_relaxed);
    atomic_store_explicit(&a->current, atomic_load_explicit(&b->current, memory_order_relaxed),
                          memory_order_relaxed);
    atomic_store_explicit(&b->current, current, memory_order_relaxed);
    table *retired = atomic_load_explicit(&a->retired, memory_order_relaxed);
    atomic_store_explicit(&a->retired, atomic_load_explicit(&b->retired, memory_order_relaxed),
                          memory_order_relaxed);
    atomic_store_explicit(&b->retired, retired, memory_order_relaxed);
    int64_t folded = atomic_load_explicit(&a->folded_used, memory_order_relaxed);
    atomic_store_explicit(&a->folded_used, atomic_load_explicit(&b->folded_used, memory_order_relaxed),
                          memory_order_relaxed);
    atomic_store_explicit(&b->folded_used, folded, memory_order_relaxed);
    folded = atomic_load_explicit(&a->folded_live, memory_order_relaxed);
    atomic_store_explicit(&a->folded_live, atomic_load_explicit(&b->folded_live, memory_order_relaxed),
                          memory_order_relaxed);
    atomic_store_explicit(&b->folded_live, folded, memory_order_relaxed);
    SWAP_FIELD(cell *, spare);
    SWAP_FIELD(uint64_t, spare_capacity);
    SWAP_FIELD(chunk *, chunks);
    SWAP_FIELD(uint64_t, drained);
    SWAP_FIELD(void *, pending);
    SWAP_FIELD(uint64_t, pending_bytes);
    a->generation += 1;
    b->generation += 1;
    unlock_map(a);
    if (b != a)
        unlock_map(b);
    /* Published before either map is handed to another statement. */
    atomic_thread_fence(memory_order_seq_cst);
}

#undef SWAP_FIELD

/* The count under the hold that holds the map whole, if any: each of its
 * entries counted as it stands now, read by its slot's tag, rather than as
 * it stood at the take, which is all the users' counts know before the
 * release. */
uint64_t wf_cmap_count_held(wf_cmap *map, uint64_t tag_offset, uint32_t tag_width, uint64_t none_tag) {
    int64_t used, live;
    totals(map, &used, &live);
    wf_cmap_holding *hold = map->whole_hold;
    if (hold != NULL && hold->user != NULL) {
        wf_cmap_held *keys = held_keys(hold);
        for (uint64_t i = 0; i < hold->count; i++) {
            wf_cmap_held *e = &keys[i];
            if (!e->leads || e->cell == NULL)
                continue;
            live += (int64_t)slot_present(e->slot, tag_offset, tag_width, none_tag) - (int64_t)(e->fresh == 0);
        }
    }
    /* A listed node counts from its making. */
    for (uint64_t i = 0; i < map->passing.count; i++)
        live -= map->passing.nodes[i]->listed == PASSING && !node_present(map, map->passing.nodes[i]);
    for (uint64_t i = 0; i < map->kept.count; i++)
        live -= !node_present(map, map->kept.nodes[i]);
    return live > 0 ? (uint64_t)live : 0;
}

/* A key a scan keeps: its position and its node. */
typedef struct {
    uint64_t position;
    const node *n;
} scanned;

/* The order a scan inserts keys in [SHARE-1]: by position, then by bytes,
 * a proper prefix first. */
static int scanned_before(const scanned *a, const scanned *b) {
    if (a->position != b->position)
        return a->position < b->position;
    uint64_t la = a->n->length, lb = b->n->length;
    uint64_t shorter = la < lb ? la : lb;
    int order = shorter == 0 ? 0 : memcmp(a->n->bytes, b->n->bytes, (size_t)shorter);
    return order != 0 ? order < 0 : la < lb;
}

/* Sorts in place, without memory of its own; a step keeps few keys. */
static void sift_scanned(scanned *keys, uint64_t root, uint64_t count) {
    for (;;) {
        uint64_t child = 2 * root + 1;
        if (child >= count)
            return;
        if (child + 1 < count && scanned_before(&keys[child], &keys[child + 1]))
            child++;
        if (!scanned_before(&keys[root], &keys[child]))
            return;
        scanned held = keys[root];
        keys[root] = keys[child];
        keys[child] = held;
        root = child;
    }
}

static void sort_scanned(scanned *keys, uint64_t count) {
    for (uint64_t i = count / 2; i-- != 0;)
        sift_scanned(keys, i, count);
    for (uint64_t end = count; end > 1; end--) {
        scanned held = keys[0];
        keys[0] = keys[end - 1];
        keys[end - 1] = held;
        sift_scanned(keys, 0, end - 1);
    }
}

/* Keys a scan keeps in its own frame before it takes memory from the host. */
#define SCAN_INLINE 32

uint64_t wf_cmap_scan(wf_cmap *map, uint64_t cursor, uint64_t count, wf_key_set *set, uint64_t tag_offset,
                      uint32_t tag_width, uint64_t none_tag) {
    if (map->slot_size == 0)
        wf_cmap_refuse("concurrent map scan requires an entry slot layout");
    /* The current table names every entry once, also while a move that a
     * statement left unfinished waits for a write of the map: a scan only
     * reads, beside other readers, so it finishes none. */
    table *t = atomic_load_explicit(&map->current, memory_order_acquire);
    uint64_t live = wf_cmap_count_held(map, tag_offset, tag_width, none_tag);
    if (live == 0)
        return 0;
    uint64_t first = cursor >> t->shift;
    /* The step's homes are [first, end): a cell is read for each until
     * about `count` keys, or count * 10 * capacity / live cells, have been
     * passed, so sparse tables get a proportionally larger cell budget.
     * When want >= live, the cell budget is the capacity and the homes run
     * to the table's end without the key bound ending the walk.
     * A zero count means ten; rounding cells per key up and capping before
     * multiplying keeps the budget within the capacity without overflow. */
    uint64_t want = count != 0 ? count : 10;
    uint64_t cells = t->capacity / live + (t->capacity % live != 0);
    cells = want >= live || want > t->capacity / 10 / cells ? t->capacity : want * 10 * cells;
    uint64_t end = first, passed = 0;
    while (end < t->capacity) {
        uint64_t k = atomic_load_explicit(&t->cells[end].key, memory_order_relaxed) & KEY_MASK;
        end++;
        if (want < live && k != EMPTY && k != REMOVED && ++passed >= want)
            break;
        if (end - first >= cells)
            break;
    }
    /* The last home's position bound: past every position when the step
     * reaches the table's end. */
    int last = end == t->capacity;
    uint64_t bound = last ? 0 : end << t->shift;
    scanned inline_keys[SCAN_INLINE];
    scanned *keys = inline_keys;
    uint64_t kept = 0, room = SCAN_INLINE;
    /* A key lies at its home or after it, before the first empty cell
     * after it, wrapping at the table's end; removed cells end no run. So
     * the cells from the first home to the first empty cell at or past the
     * last home hold every key of the step's homes, and a full table is
     * read once. */
    for (uint64_t step = 0; step < t->capacity; step++) {
        cell *c = &t->cells[(first + step) & t->mask];
        uint64_t k = atomic_load_explicit(&c->key, memory_order_relaxed) & KEY_MASK;
        if (k == EMPTY) {
            if (first + step + 1 >= end)
                break;
            continue;
        }
        if (k == REMOVED)
            continue;
        uint64_t position = position_of(k);
        if (position < cursor || (!last && position >= bound))
            continue;
        const node *n = node_at(c);
        if (!slot_present(slot_of(map, (node *)n), tag_offset, tag_width, none_tag))
            continue;
        if (kept == room) {
            scanned *grown = take((size_t)(2 * room) * sizeof(scanned));
            memcpy(grown, keys, (size_t)kept * sizeof(scanned));
            if (keys != inline_keys)
                WF_CMAP_GIVE(keys, (size_t)room * sizeof(scanned));
            keys = grown;
            room *= 2;
        }
        keys[kept].position = position;
        keys[kept].n = n;
        kept++;
    }
    sort_scanned(keys, kept);
    for (uint64_t i = 0; i < kept; i++)
        wf_cmap_key_set_insert(set, keys[i].n->bytes, keys[i].n->length);
    if (keys != inline_keys)
        WF_CMAP_GIVE(keys, (size_t)room * sizeof(scanned));
    return bound;
}

/* A read-only walk in scan order, with no heap storage. Each home's probe
 * run contains all its keys. Selection within that run orders positions
 * and colliding byte strings before predicting arena growth. No map, hold,
 * spare or destination state is changed by this walk. */
typedef struct {
    uint64_t home;
    int has_previous;
    scanned previous;
} scan_walk;

static int scan_walk_next(wf_cmap *map, table *t, uint64_t cursor, scan_walk *walk,
                          uint64_t tag_offset, uint32_t tag_width, uint64_t none_tag, scanned *out) {
    while (walk->home < t->capacity) {
        int found = 0;
        scanned best = {0, NULL};
        for (uint64_t step = 0; step < t->capacity; step++) {
            cell *c = &t->cells[(walk->home + step) & t->mask];
            uint64_t k = atomic_load_explicit(&c->key, memory_order_relaxed) & KEY_MASK;
            if (k == EMPTY)
                break;
            if (k == REMOVED)
                continue;
            uint64_t position = position_of(k);
            if ((position >> t->shift) != walk->home || position < cursor)
                continue;
            const node *n = node_at(c);
            if (!slot_present(slot_of(map, (node *)n), tag_offset, tag_width, none_tag))
                continue;
            scanned candidate = {position, n};
            if (walk->has_previous && !scanned_before(&walk->previous, &candidate))
                continue;
            if (!found || scanned_before(&candidate, &best)) {
                best = candidate;
                found = 1;
            }
        }
        if (found) {
            walk->previous = best;
            walk->has_previous = 1;
            *out = best;
            return 1;
        }
        walk->home++;
        walk->has_previous = 0;
    }
    return 0;
}

typedef struct {
    uint64_t len, room, bytes_used, bytes_room;
    uint64_t growth, peak;
} scan_growth;

static uint64_t scan_sum(uint64_t a, uint64_t b) {
    if (b > UINT64_MAX - a)
        WF_CMAP_EXHAUSTED();
    return a + b;
}

static void scan_take(scan_growth *g, uint64_t bytes) {
    g->growth = scan_sum(g->growth, (uint64_t)WF_CMAP_GRANTED(bytes));
    if (g->growth > g->peak)
        g->peak = g->growth;
}

/* Simulates room_for's take-before-give sequence with fresh allocations,
 * independent of the calling thread's spare. */
static void scan_insert_growth(scan_growth *g, const wf_key_set *set, const node *n) {
    if (key_set_find(set, n->bytes, n->length, tag_of(n->bytes, n->length)) != UINT64_MAX)
        return;
    if (g->room == 0) {
        g->room = KEY_SET_MIN_ROOM;
        scan_take(g, store_bytes(g->room));
    } else if (g->len == g->room) {
        scan_take(g, store_bytes(g->room * 2));
        g->growth -= (uint64_t)WF_CMAP_GRANTED(store_bytes(g->room));
        g->room *= 2;
    }
    if (n->length > g->bytes_room - g->bytes_used) {
        uint64_t room = byte_room_for(g->bytes_used, g->bytes_room, n->length);
        scan_take(g, room);
        if (g->bytes_room != 0)
            g->growth -= (uint64_t)WF_CMAP_GRANTED(g->bytes_room);
        g->bytes_room = room;
    }
    g->bytes_used += n->length;
    g->len++;
}

static size_t scan_buffer_bytes(uint64_t keys) {
    if (keys <= SCAN_INLINE)
        return 0;
    if (keys > SIZE_MAX / sizeof(scanned))
        WF_CMAP_EXHAUSTED();
    return (size_t)keys * sizeof(scanned);
}

/* Returns the payload and writes the ScanStep tag (Next = 0, Needs = 1).
 * count selects a candidate prefix ending after a whole position; within
 * it, take the largest prefix that fits. The first occupied position is
 * always considered, even beyond empty homes. No refusal allocates. */
uint64_t wf_cmap_scan_within(wf_cmap *map, uint64_t cursor, uint64_t count, uint64_t limit,
                             wf_key_set *set, uint32_t *needs, uint64_t tag_offset,
                             uint32_t tag_width, uint64_t none_tag) {
    if (map->slot_size == 0)
        wf_cmap_refuse("bounded concurrent map scan requires an entry slot layout");
    table *t = atomic_load_explicit(&map->current, memory_order_acquire);
    *needs = 0;
    if (wf_cmap_count_held(map, tag_offset, tag_width, none_tag) == 0)
        return 0;
    const key_store *store = set->store;
    scan_growth growth = {set->len, store ? store->room : 0,
                          store ? store->bytes_used : 0, store ? store->bytes_room : 0, 0, 0};
    scan_walk walk = {cursor >> t->shift, 0, {0, NULL}};
    scanned next;
    int found = scan_walk_next(map, t, cursor, &walk, tag_offset, tag_width, none_tag, &next);
    uint64_t kept = 0, bound = 0, want = count ? count : 10;
    while (found) {
        uint64_t position = next.position, candidate = kept;
        scan_growth proposed = growth;
        do {
            scan_insert_growth(&proposed, set, next.n);
            candidate++;
            found = scan_walk_next(map, t, cursor, &walk, tag_offset, tag_width, none_tag, &next);
        } while (found && next.position == position);
        size_t buffer = scan_buffer_bytes(candidate);
        uint64_t peak = scan_sum(proposed.peak, buffer ? (uint64_t)WF_CMAP_GRANTED(buffer) : 0);
        if (peak > limit) {
            if (kept == 0) {
                *needs = 1;
                return peak;
            }
            bound = position;
            break;
        }
        growth = proposed;
        kept = candidate;
        bound = found ? next.position : 0;
        if (kept >= want)
            break;
    }
    /* Allocate once, after admission, avoiding old/new sort-buffer overlap.
     * The same map hold keeps this second walk's keys and slots unchanged. */
    scanned inline_keys[SCAN_INLINE];
    size_t buffer = scan_buffer_bytes(kept);
    scanned *keys = buffer ? take(buffer) : inline_keys;
    uint64_t used = 0, first = cursor >> t->shift;
    uint64_t end = bound ? (bound >> t->shift) + 1 : t->capacity;
    for (uint64_t i = 0; i < t->capacity && kept != 0; i++) {
        cell *c = &t->cells[(first + i) & t->mask];
        uint64_t k = atomic_load_explicit(&c->key, memory_order_relaxed) & KEY_MASK;
        if (k == EMPTY) {
            if (first + i + 1 >= end)
                break;
            continue;
        }
        if (k == REMOVED)
            continue;
        uint64_t position = position_of(k);
        if (position < cursor || (bound != 0 && position >= bound))
            continue;
        const node *n = node_at(c);
        if (!slot_present(slot_of(map, (node *)n), tag_offset, tag_width, none_tag))
            continue;
        if (used == kept)
            wf_cmap_refuse("bounded concurrent map scan retained more keys than counted");
        keys[used++] = (scanned){position, n};
    }
    if (used != kept)
        wf_cmap_refuse("bounded concurrent map scan retained fewer keys than counted");
    sort_scanned(keys, kept);
    /* Taking the spare would record its granted bytes, and its larger arena
     * can double to a larger grant than the fresh simulation predicts. Start
     * a storeless destination fresh so insertion follows the simulated
     * store/arena take-before-give sequence exactly; the one sort buffer
     * stays held throughout and sorting allocates none. */
    if (set->store == NULL && kept != 0)
        set->store = new_store(KEY_SET_MIN_ROOM);
    for (uint64_t i = 0; i < kept; i++)
        wf_cmap_key_set_insert(set, keys[i].n->bytes, keys[i].n->length);
    if (buffer)
        WF_CMAP_GIVE(keys, buffer);
    return bound;
}

void wf_cmap_clear(wf_cmap *map, uint64_t tag_offset, uint32_t tag_width, uint64_t none_tag,
                   void (*release)(void *)) {
    if (map->slot_size == 0)
        wf_cmap_refuse("concurrent map clear requires an entry slot layout");
    if (map->whole_hold == NULL)
        wf_cmap_refuse("concurrent map clear requires a whole hold");
    wf_cmap *cleared = wf_cmap_create_entries(map->slot_size, map->slot_align, 0);
    wf_cmap_swap(map, cleared, tag_offset, tag_width, none_tag);
    cleared->cleared_release = release;
    cleared->cleared_next = map->cleared;
    map->cleared = cleared;
}

wf_cmap *wf_cmap_take_cleared(wf_cmap *map) {
    wf_cmap *cleared = map->cleared;
    map->cleared = NULL;
    return cleared;
}

void wf_cmap_release_cleared(wf_cmap *cleared) {
    while (cleared != NULL) {
        wf_cmap *next = cleared->cleared_next;
        cleared->cleared_release(cleared);
        cleared = next;
    }
}

/* The bytes a cell array counts for in the heap reading [PRE-2]: a pool
 * block's granted size, or the requested bytes of a host mapping. */
static uint64_t cells_counted(uint64_t count) {
    uint64_t bytes = count * sizeof(cell);
    return bytes < HUGE_BYTES ? (uint64_t)WF_CMAP_GRANTED(bytes) : bytes;
}

/* Collect the spare and retired tables no user still protects. Detaching
 * under the short lock leaves these allocations to this call alone, even
 * beside a mover, reclaim or swap. Free after unlocking and count every
 * allocation as the heap reading does. A busy lock answers zero at once;
 * this neither takes the whole-map gate nor waits for users or a move. */
uint64_t wf_cmap_release_reserve(wf_cmap *map) {
    if (atomic_load_explicit(&map->lock, memory_order_relaxed) ||
        atomic_exchange_explicit(&map->lock, 1, memory_order_acquire))
        return 0;
    cell *cells = map->spare;
    uint64_t capacity = map->spare_capacity;
    map->spare = NULL;
    table *retired = detach_retired_locked(map);
    unlock_map(map);
    uint64_t counted = 0;
    if (cells != NULL) {
        counted = cells_counted(capacity);
        free_cells(cells, capacity);
    }
    for (table *r = retired, *older; r != NULL; r = older) {
        older = r->older;
        counted += cells_counted(r->capacity) + (uint64_t)WF_CMAP_GRANTED(sizeof *r);
        free_table(r);
    }
    return counted;
}

uint64_t wf_cmap_count(wf_cmap *map) {
    int64_t used, live;
    totals(map, &used, &live);
    return live > 0 ? (uint64_t)live : 0;
}

void *wf_cmap_drain(wf_cmap *map) {
    if (map->pending != NULL) {
        if (map->pending_bytes > ENTRY_LARGEST)
            WF_CMAP_GIVE(map->pending, map->pending_bytes);
        else
            WF_CMAP_HEAP_CHANGE(-(int64_t)map->pending_bytes);
        map->pending = NULL;
    }
    table *t = atomic_load_explicit(&map->current, memory_order_acquire);
    while (map->drained < t->capacity) {
        cell *c = &t->cells[map->drained++];
        uint64_t k = atomic_load_explicit(&c->key, memory_order_relaxed);
        if (k == EMPTY || k == REMOVED)
            continue;
        node *n = node_at(c);
        atomic_store_explicit(&c->key, REMOVED, memory_order_relaxed);
        /* Keep counting the node while the caller releases its value.
         * Small nodes then become unused chunk storage, large ones return
         * to the pool; neither remains live until chunk unmapping. */
        map->pending = n;
        map->pending_bytes = node_bytes(map, n->length);
        return slot_of(map, n);
    }
    return NULL;
}

wf_cmap *wf_cmap_create(uint64_t capacity) {
    char *raw = take(sizeof(wf_cmap) + 64);
    wf_cmap *map = (wf_cmap *)(((uintptr_t)raw + 63) & ~(uintptr_t)63);
    memset(map, 0, sizeof *map);
    map->raw = raw;
    for (int i = 0; i < WF_CMAP_MAX_USERS; i++) {
        map->users[i].map = map;
        map->users[i].index = (unsigned)i;
    }
    /* Half full when it holds capacity keys, as dense as a table gets
     * before it moves, since reads cost less in a smaller table. The capacity
     * only sizes the first table, which a map outgrows by moving, so a hint
     * past CAPACITY_LIMIT keys asks for that many: a larger one would have
     * the cell count's bytes overflow. */
    if (capacity > CAPACITY_LIMIT)
        capacity = CAPACITY_LIMIT;
    table *t = new_table(NULL, capacity ? cells_for(capacity, 1, 2) : DEFAULT_CELLS);
    atomic_store(&map->current, t);
    return map;
}

void wf_cmap_destroy(wf_cmap *map) {
    /* Emitted drops have drained every value. Native callers may destroy
     * slots with no owned payload directly; release their nodes too. */
    if (map->slot_size != 0)
        while (wf_cmap_drain(map) != NULL) {
        }
    table *t = atomic_load(&map->current);
    /* The parts of a move no statement finished. */
    table *pending = atomic_load(&t->next);
    if (pending)
        free_table(pending);
    for (listed_block *b = atomic_load(&map->listed), *next; b != NULL; b = next) {
        next = b->next;
        WF_CMAP_GIVE(b, sizeof *b);
    }
    free_table(t);
    for (table *r = atomic_load(&map->retired); r;) {
        table *older = r->older;
        free_table(r);
        r = older;
    }
    if (map->spare)
        free_cells(map->spare, map->spare_capacity);
    for (chunk *c = map->chunks; c;) {
        chunk *older = c->older;
        CMAP_UNPOISON(c, ENTRY_CHUNK);
        host_unmap(c, ENTRY_CHUNK);
        c = older;
    }
    for (int i = 0; i < WF_CMAP_MAX_USERS; i++) {
        wf_cmap_user *u = &map->users[i];
        for (chunk *c = u->chunks; c;) {
            chunk *older = c->older;
            CMAP_UNPOISON(c, ENTRY_CHUNK);
            host_unmap(c, ENTRY_CHUNK);
            c = older;
        }
        if (u->spare_keys != NULL)
            WF_CMAP_GIVE(u->spare_keys, (size_t)u->spare_room * sizeof(wf_cmap_held));
    }
    free_list(&map->passing);
    free_list(&map->kept);
    if (map->none)
        WF_CMAP_GIVE(map->none, none_bytes(map->slot_size));
    WF_CMAP_GIVE(map->raw, sizeof(wf_cmap) + 64);
}

wf_cmap_user *wf_cmap_enter(wf_cmap *map) {
    for (int i = 0; i < WF_CMAP_MAX_USERS; i++) {
        int idle = 0;
        if (atomic_compare_exchange_strong(&map->users[i].busy, &idle, 1)) {
            int n = atomic_load(&map->users_seen);
            while (n < i + 1 && !atomic_compare_exchange_weak(&map->users_seen, &n, i + 1)) {
            }
            return &map->users[i];
        }
    }
    return NULL;
}

void wf_cmap_leave(wf_cmap_user *u) {
    wf_cmap *map = u->map;
    atomic_fetch_add_explicit(&map->folded_used, atomic_load_explicit(&u->used, memory_order_relaxed),
                              memory_order_relaxed);
    atomic_fetch_add_explicit(&map->folded_live, atomic_load_explicit(&u->live, memory_order_relaxed),
                              memory_order_relaxed);
    atomic_store_explicit(&u->used, 0, memory_order_relaxed);
    atomic_store_explicit(&u->live, 0, memory_order_relaxed);
    atomic_store_explicit(&u->in, (uintptr_t)0, memory_order_release);
    atomic_store(&u->busy, 0);
}

int wf_cmap_get(wf_cmap_user *u, uint64_t key, uint64_t *value) {
#ifdef WF_CMAP_LOCKED_READ
    cell *c;
    table *t;
    if (lock_key(u, key, 0, &c, &t) == ABSENT)
        return 0;
    *value = atomic_load_explicit(&c->value, memory_order_relaxed);
    unlock(c, key);
    return 1;
#else
    table *t = use_current(u);
    uint64_t i = start_of(t, key);
    uint64_t left = t->capacity;
    for (;;) {
        cell *c = &t->cells[i];
        uint64_t k = atomic_load_explicit(&c->key, memory_order_acquire);
        uint64_t bare = k & ~LOCKED;
        if (__builtin_expect(bare == key, 1)) {
            if (__builtin_expect(k & LOCKED, 0)) {
                pause_once();
                continue;
            }
            *value = atomic_load_explicit(&c->value, memory_order_relaxed);
            return 1;
        }
        if (bare == EMPTY || --left == 0)
            return 0;
        i = (i + 1) & t->mask;
    }
#endif
}

int wf_cmap_insert(wf_cmap_user *u, uint64_t key, uint64_t value) {
    check_key(key);
    cell *c;
    table *t;
    int r = lock_key(u, key, 1, &c, &t);
    atomic_store_explicit(&c->value, value, memory_order_relaxed);
    unlock(c, key);
    if (r == FOUND)
        return 0;
    count(u, 1, 1);
    /* A claim may cross the threshold: half the cells used. Small tables
     * check every claim, so that racing claims seldom fill one. */
    if (t->capacity <= (1ull << 16) || (atomic_load_explicit(&u->used, memory_order_relaxed) & 31) == 0) {
        int64_t used, live;
        totals(u->map, &used, &live);
        if (used - t->base > (int64_t)(t->capacity / 2)) {
            start_move(u->map, t);
            if (atomic_load_explicit(&t->next, memory_order_acquire) != NULL)
                (void)finish_move(u->map, t);
        }
    }
    return 1;
}

int wf_cmap_remove(wf_cmap_user *u, uint64_t key) {
    cell *c;
    table *t;
    if (lock_key(u, key, 0, &c, &t) == ABSENT)
        return 0;
    unlock(c, REMOVED);
    count(u, 0, -1);
    return 1;
}

int wf_cmap_update(wf_cmap_user *u, uint64_t key, void (*edit)(uint64_t *value, void *env), void *env) {
    cell *c;
    table *t;
    if (lock_key(u, key, 0, &c, &t) == ABSENT)
        return 0;
    uint64_t value = atomic_load_explicit(&c->value, memory_order_relaxed);
    edit(&value, env);
    atomic_store_explicit(&c->value, value, memory_order_relaxed);
    unlock(c, key);
    return 1;
}
