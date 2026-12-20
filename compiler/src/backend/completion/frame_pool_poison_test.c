/* Exercise the native pool and arena used by waiting functions. Each fault
 * check runs in a separate process so its first report ends only that case.
 * Under AddressSanitizer every probe runs; the address-mark probes need that
 * sanitizer's interface, so a ThreadSanitizer build runs the accounting,
 * corner and thread probes only. */
#include "bridge.c"
#include <assert.h>
#include <pthread.h>
#ifdef WF_POOL_ADDRESS_CHECKS
#include <sanitizer/asan_interface.h>
#endif

static size_t chunk_bytes(const wf_context_chunk *chunk) {
    return WF_CONTEXT_CHUNK_HEADER + chunk->capacity;
}

static void check_heap(size_t expected, const char *step) {
    uint64_t actual = wf__heap_in_use();
    if (actual != expected) {
        fprintf(stderr, "frame pool: %s: expected %zu bytes, read %llu\n",
            step, expected, (unsigned long long)actual);
        exit(1);
    }
}

static void check_accounting(void) {
    size_t before = (size_t)wf__heap_in_use();
    size_t granted;
    void *live = wf_pool_take(64u, &granted);
    /* A positive baseline exposes an extra subtraction during cleanup. */
    size_t baseline = before + granted;
    wf_context context = {0};
    void *first = wf_context_allocate(&context, 16u);
    size_t base = baseline + chunk_bytes(context.arena);
    check_heap(base, "first frame");

    void *frame = wf_context_allocate(&context, 4096u);
    size_t active = base + chunk_bytes(context.arena);
    check_heap(active, "secondary frame");
    wf_context_release(&context, frame);
    check_heap(base, "parked spare");
    void *reused = wf_context_allocate(&context, 4096u);
    assert(reused == frame);
    check_heap(active, "reused spare");

    void *large = wf_context_allocate(&context, 32768u);
    size_t large_bytes = chunk_bytes(context.arena);
    check_heap(active + large_bytes, "third frame");
    wf_context_release(&context, large);
    check_heap(active, "larger spare");
    wf_context_release(&context, frame);
    check_heap(base, "replaced spare");

    large = wf_context_allocate(&context, 32768u);
    check_heap(base + large_bytes, "discarded undersized spare");
    wf_context_release(&context, large);
    wf_context_release(&context, first);
    wf_context_release_arena(&context);
    check_heap(baseline, "destroyed arena with spare");
    wf_pool_give(live, granted);
    check_heap(before, "returned independent block");
}

#ifdef WF_POOL_ADDRESS_CHECKS
static void check_shadow(void) {
    size_t granted;
    unsigned char *block = wf_pool_take(64u, &granted);
    wf_pool_give(block, granted);
    int next_poisoned = 1;
    for (size_t i = 0; i < sizeof(((wf_pool_block *)0)->next); ++i) {
        next_poisoned &= __asan_address_is_poisoned(block + i);
    }

    wf_context context = {0};
    volatile unsigned char *first = wf_context_allocate(&context, 16u);
    volatile unsigned char *last = wf_context_allocate(&context, 16u);
    assert(last == first + 16u);
    wf_context_release(&context, (void *)last);
    int frame_poisoned = 1;
    for (size_t i = 0; i < 16u; ++i) {
        frame_poisoned &= __asan_address_is_poisoned((void *)(last + i));
    }
    first[15] = 1u;
    volatile unsigned char *reused = wf_context_allocate(&context, 16u);
    assert(reused == last);
    reused[0] = first[15];
    reused[15] = reused[0];
    wf_context_release(&context, (void *)reused);
    wf_context_release(&context, (void *)first);
    wf_context_release_arena(&context);
    if (!next_poisoned || !frame_poisoned) {
        fprintf(stderr, "frame pool: free-list field poisoned: %d; released frame poisoned: %d\n",
            next_poisoned, frame_poisoned);
        exit(1);
    }
}
#endif

/* Frames larger than the pool's largest class sit in host mappings of their
 * own. Park one as the spare, reuse it for a small frame, drop it for a
 * larger one, and repeat so a mapping address can come back: every step must
 * read an exact heap total and leave every frame byte writable. */
static void check_corners(void) {
    size_t before = (size_t)wf__heap_in_use();
    size_t granted;
    void *live = wf_pool_take(64u, &granted);
    size_t baseline = before + granted;
    wf_context context = {0};
    unsigned char *first = wf_context_allocate(&context, 16u);
    size_t base = baseline + chunk_bytes(context.arena);
    check_heap(base, "first frame");

    /* A frame that exactly fills what is left of the first chunk. */
    size_t room = context.arena->capacity - context.arena->used;
    unsigned char *exact = wf_context_allocate(&context, room);
    assert(context.arena->previous == NULL);
    memset(exact, 0x5a, room);
    check_heap(base, "exact fit stays in its chunk");
    wf_context_release(&context, exact);
    assert(context.spare == NULL);
    check_heap(base, "exact fit released");

    for (unsigned round = 0; round < 6u; ++round) {
        size_t bytes = WF_POOL_LARGEST + ((size_t)1u << 20) * (1u + round % 3u);
        unsigned char *big = wf_context_allocate(&context, bytes);
        size_t big_bytes = chunk_bytes(context.arena);
        assert(big_bytes > WF_POOL_LARGEST);
        memset(big, (int)(round + 1u), bytes);
        check_heap(base + big_bytes, "large frame");
        wf_context_release(&context, big);
        check_heap(base, "large spare parked");

        unsigned char *small = wf_context_allocate(&context, 8192u);
        assert(small == big);
        check_heap(base + big_bytes, "large spare reused by a small frame");
        memset(small, 0x11, 8192u);
        wf_context_release(&context, small);
        check_heap(base, "large spare parked again");

        assert(context.spare != NULL);
        bytes = context.spare->capacity + ((size_t)1u << 20);
        big = wf_context_allocate(&context, bytes);
        size_t bigger_bytes = chunk_bytes(context.arena);
        assert(bigger_bytes > big_bytes);
        memset(big, (int)(round + 2u), bytes);
        check_heap(base + bigger_bytes, "larger frame replaces the large spare");
        wf_context_release(&context, big);
        check_heap(base, "larger spare parked");
        /* Ends the round with the spare; the next round's large frame
         * discards it, or reuses it when it is big enough. */
    }
    wf_context_release(&context, first);
    wf_context_release_arena(&context);
    check_heap(baseline, "destroyed arena with a large spare");
    wf_pool_give(live, granted);
    check_heap(before, "returned independent block");
}

#define PEERS 4u
#define FRAMES 40u
#define ROUNDS 4u

typedef struct {
    wf_context context;
    unsigned char *frames[FRAMES];
    size_t sizes[FRAMES];
} frame_slot;
static frame_slot slots[PEERS];

typedef struct {
    pthread_mutex_t lock;
    pthread_cond_t turn;
    unsigned arrived;
    unsigned generation;
} meeting;
static meeting gate = {PTHREAD_MUTEX_INITIALIZER, PTHREAD_COND_INITIALIZER, 0u, 0u};

/* All peers and the checking thread arrive before any leaves. */
static void meet(void) {
    pthread_mutex_lock(&gate.lock);
    unsigned generation = gate.generation;
    gate.arrived += 1u;
    if (gate.arrived == PEERS + 1u) {
        gate.arrived = 0u;
        gate.generation += 1u;
        pthread_cond_broadcast(&gate.turn);
    } else {
        while (generation == gate.generation) {
            pthread_cond_wait(&gate.turn, &gate.lock);
        }
    }
    pthread_mutex_unlock(&gate.lock);
}

static unsigned char pattern(unsigned slot, unsigned round, unsigned frame) {
    return (unsigned char)(slot * 31u + round * 7u + frame + 1u);
}

static void fill_slot(unsigned slot, unsigned round) {
    frame_slot *target = &slots[slot];
    for (unsigned i = 0; i < FRAMES; ++i) {
        target->sizes[i] = 600u + 16u * (i % 7u);
        target->frames[i] = wf_context_allocate(&target->context, target->sizes[i]);
        memset(target->frames[i], pattern(slot, round, i), target->sizes[i]);
    }
}

static void unwind_slot(unsigned slot, unsigned round) {
    frame_slot *target = &slots[slot];
    for (unsigned i = FRAMES; i-- > 0u;) {
        for (size_t at = 0; at < target->sizes[i]; ++at) {
            if (target->frames[i][at] != pattern(slot, round, i)) {
                fprintf(stderr, "frame pool: slot %u frame %u byte %zu overwritten\n", slot, i, at);
                exit(1);
            }
        }
        wf_context_release(&target->context, target->frames[i]);
    }
}

static void *peer(void *argument) {
    unsigned self = (unsigned)(uintptr_t)argument;
    for (unsigned round = 0; round < ROUNDS; ++round) {
        /* Each context is filled by one thread, unwound by the next, filled
         * again in the following round by a third, and released at the end
         * by the thread that last filled it, so no deduction lands in the
         * counter that holds its grant and a spare is reused by a thread
         * other than the one that parked it. */
        fill_slot((self + 2u * round) % PEERS, round);
        meet();
        meet();
        unwind_slot((self + 2u * round + 1u) % PEERS, round);
        meet();
        meet();
    }
    wf_context_release_arena(&slots[(self + 2u) % PEERS].context);
    meet();
    meet();
    return NULL;
}

static size_t active_bytes(void) {
    size_t total = 0;
    for (unsigned slot = 0; slot < PEERS; ++slot) {
        for (const wf_context_chunk *chunk = slots[slot].context.arena; chunk != NULL; chunk = chunk->previous) {
            total += chunk_bytes(chunk);
        }
    }
    return total;
}

/* Four threads each fill, unwind and finally release contexts that another
 * thread filled, in lockstep rounds, while a fifth reads the exact heap
 * total between steps: a deduction or a grant that lands twice or not at all
 * on any thread shows as a wrong sum, and a poison mark left behind or a
 * free-list link touched outside the pool lock shows as an address report. */
static void check_threads(void) {
    size_t before = (size_t)wf__heap_in_use();
    size_t granted;
    void *live = wf_pool_take(64u, &granted);
    size_t baseline = before + granted;
    pthread_t peers[PEERS];
    for (unsigned i = 0; i < PEERS; ++i) {
        if (pthread_create(&peers[i], NULL, peer, (void *)(uintptr_t)i) != 0) {
            exit(2);
        }
    }
    for (unsigned round = 0; round < ROUNDS; ++round) {
        meet();
        check_heap(baseline + active_bytes(), "all contexts filled");
        meet();
        meet();
        for (unsigned slot = 0; slot < PEERS; ++slot) {
            if (slots[slot].context.arena->previous != NULL || slots[slot].context.spare == NULL) {
                fprintf(stderr, "frame pool: slot %u did not unwind to its first chunk with a spare\n", slot);
                exit(1);
            }
        }
        check_heap(baseline + active_bytes(), "all contexts unwound, spares parked");
        meet();
    }
    meet();
    check_heap(baseline, "all arenas released");
    meet();
    for (unsigned i = 0; i < PEERS; ++i) {
        pthread_join(peers[i], NULL);
    }
    wf_pool_give(live, granted);
    check_heap(before, "returned independent block");
}

int main(int argc, char **argv) {
    if (argc != 2) {
        return 2;
    }
    if (strcmp(argv[1], "accounting") == 0) {
        check_accounting();
        return 0;
    }
    if (strcmp(argv[1], "corners") == 0) {
        check_corners();
        return 0;
    }
    if (strcmp(argv[1], "threads") == 0) {
        check_threads();
        return 0;
    }
#ifdef WF_POOL_ADDRESS_CHECKS
    size_t granted;
    if (strcmp(argv[1], "shadow") == 0) {
        check_shadow();
        return 0;
    }
    if (strcmp(argv[1], "frame-padding") == 0) {
        /* A frame is exactly the bytes asked for, not the 16-byte rounding. */
        wf_context padded = {0};
        volatile unsigned char *frame = wf_context_allocate(&padded, 20u);
        frame[19] = 1u;
        return frame[20]; /* frame-padding */
    }
    volatile unsigned char *block = wf_pool_take(64u, &granted);
    block[granted - 1u] = 1u;
    if (strcmp(argv[1], "uncarved") == 0) {
        volatile unsigned char *unallocated = wf_pool_cursor;
        *unallocated = 1u; /* uncarved */
        return 0;
    }
    wf_pool_give((void *)block, granted);
    if (strcmp(argv[1], "returned") == 0) {
        return block[granted - 1u]; /* returned */
    }
    block = wf_pool_take(64u, &granted);
    block[granted - 1u] = 0u;
    wf_pool_give((void *)block, granted);

    wf_context context = {0};
    unsigned char *first = wf_context_allocate(&context, 16u);
    volatile unsigned char *frame = wf_context_allocate(&context, 4096u);
    frame[4095] = 1u;
    if (strcmp(argv[1], "arena-tail") == 0) {
        return frame[4096]; /* arena-tail */
    }
    wf_context_release(&context, (void *)frame);
    if (strcmp(argv[1], "arena-spare") == 0) {
        return frame[4095]; /* arena-spare */
    }
    if (strcmp(argv[1], "live") != 0) {
        return 2;
    }
    frame = wf_context_allocate(&context, 4096u);
    frame[4095] = 0u;
    wf_context_release(&context, (void *)frame);
    wf_context_release(&context, first);
    wf_context_release_arena(&context);
    return 0;
#else
    return 2;
#endif
}
