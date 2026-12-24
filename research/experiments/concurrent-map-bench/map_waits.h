/* Serves concurrent-map-bench's two programs that compile the runtime's map
 * (native/wf_index.c, entry_reads.c): the waits the map asks of its includer.
 * No statement measured here has to suspend: a map of words never does, and
 * one key's readers and writers wait in place under the patience below. A
 * statement that would have to suspend after all stops the program, since
 * nothing here could resume it. */
#ifndef CONCURRENT_MAP_BENCH_WAITS_H
#define CONCURRENT_MAP_BENCH_WAITS_H

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

_Noreturn static inline void bench_would_suspend(void) {
    fputs("concurrent-map-bench: a map statement would have to suspend\n", stderr);
    abort();
}

static _Thread_local char bench_statement; /* its address names the thread */

/* Pauses before a statement gives its key up for the whole map: never, in a
 * run of seconds, even where the host preempts the key's holder. */
#define WF_CMAP_PATIENCE(user) ((void)(user), 1ull << 40)
#define WF_CMAP_SELF() ((void *)&bench_statement)
#define WF_CMAP_LOCK_TAKE(lock, write, frame) ((void)(lock), (void)(write), (void)(frame), bench_would_suspend(), 1)
#define WF_CMAP_LOCK_GIVE(lock, write) ((void)(lock), (void)(write), bench_would_suspend())
#define WF_CMAP_PARK(frame) ((void)(frame), bench_would_suspend(), (void *)NULL)
#define WF_CMAP_UNPARK() bench_would_suspend()
#define WF_CMAP_RESUMED() bench_would_suspend()
#define WF_CMAP_WAKE(name) ((void)(name), bench_would_suspend())

#endif
