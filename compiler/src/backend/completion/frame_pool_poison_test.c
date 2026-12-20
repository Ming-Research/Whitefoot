/* Exercise the native pool and arena used by waiting functions. Each fault
 * check runs in a separate process so its first report ends only that case. */
#include "bridge.c"
#include <assert.h>
#include <sanitizer/asan_interface.h>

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

int main(int argc, char **argv) {
    size_t granted;
    if (argc != 2) {
        return 2;
    }
    if (strcmp(argv[1], "accounting") == 0) {
        check_accounting();
        return 0;
    }
    if (strcmp(argv[1], "shadow") == 0) {
        check_shadow();
        return 0;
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
}
