/* Exercise the native pool and arena used by waiting functions. Each fault
 * check runs in a separate process so its first report ends only that case. */
#include "bridge.c"

int main(int argc, char **argv) {
    size_t granted;
    if (argc != 2) {
        return 2;
    }
    volatile unsigned char *block = wf_pool_take(64u, &granted);
    block[granted - 1u] = 1u;
    if (strcmp(argv[1], "uncarved") == 0) {
        volatile unsigned char *unallocated = wf_pool_cursor;
        *unallocated = 1u;
        return 0;
    }
    wf_pool_give((void *)block, granted);
    if (strcmp(argv[1], "returned") == 0) {
        return block[granted - 1u];
    }
    block = wf_pool_take(64u, &granted);
    block[granted - 1u] = 0u;
    wf_pool_give((void *)block, granted);

    wf_context context = {0};
    unsigned char *first = wf_context_allocate(&context, 16u);
    volatile unsigned char *frame = wf_context_allocate(&context, 4096u);
    frame[4095] = 1u;
    if (strcmp(argv[1], "arena-tail") == 0) {
        return frame[4096];
    }
    wf_context_release(&context, (void *)frame);
    if (strcmp(argv[1], "arena-spare") == 0) {
        return frame[4095];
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
