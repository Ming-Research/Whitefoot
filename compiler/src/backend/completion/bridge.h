#ifndef WHITEFOOT_COMPLETION_BRIDGE_H
#define WHITEFOOT_COMPLETION_BRIDGE_H

#include <stdint.h>

#if defined(__cplusplus)
extern "C" {
#endif

/* Invocation stop source; initialization alone is safe for native callers. */
struct wf_completion_record;
int wf__stop_initialize(void);
#if !defined(_WIN32)
/* One launcher invocation: prepare on the floor-attached original thread
 * before creating the entry or any other thread, then receive on that same
 * thread. The entry calls entry_returned after its body, before being joined.
 * Without this loop, opening a listener returns ENOTSUP. */
int wf__stop_prepare(void);
void wf__stop_receive(void);
void wf__stop_entry_returned(void);
#endif
/* begin holds the lifecycle lock on success; finish releases it, starting
 * interception only if the ordinary library acquired a factory credit. */
int wf__stop_listen_begin(void);
int wf__stop_listen_finish(int has_credit);
int wf__stop_close(void);
/* Host observers publish in this lock's acquisition order; 0 interrupt, 1 termination. */
void wf__stop_observe(unsigned kind);
void wf__stop_next(struct wf_completion_record *record);
void wf__stop_cancel(struct wf_completion_record *record);
void wf__completion_stop_next_submit(void *record);
void wf__completion_stop_close_submit(void *record);

/* Every submit fills the record the caller supplies and answers nothing: the
 * runtime either accepted the operation or executed it itself and published
 * its completion into the record, and either way the operation is the
 * runtime's and will be joined
 * (`research/investigations/io-model/PARK-ON-MISS.md` §7, "Every submit path
 * ends in a published record" -- "never with a 0 the caller must interpret").
 * The ordinary linked body always joins the supplied record; engine selection
 * is private to this implementation and returns no alternate-call verdict.
 * A `NULL` record, or an argument this ABI cannot mean, is a contract violation
 * and terminates;
 * an argument the host itself would refuse is an ordinary failed outcome and
 * is published as one, which is why a `pread` offset above `INT64_MAX`
 * completes with `EINVAL` rather than terminating. */
void wf__completion_file_read_submit(
    int descriptor,
    void *buffer,
    uint64_t count,
    void *record
);

void wf__completion_file_pread_submit(
    int descriptor,
    void *buffer,
    uint64_t count,
    uint64_t file_offset,
    void *record
);

void wf__completion_file_write_submit(
    int descriptor,
    const void *buffer,
    uint64_t count,
    void *record
);

void wf__completion_file_open_at_submit(
    int directory,
    const char *path,
    int flags,
    unsigned mode,
    unsigned has_mode,
    unsigned expected_kind,
#if defined(_WIN32)
    unsigned descriptor_class,
#endif
    void *record
);

void wf__completion_file_close_submit(
    int descriptor,
    void *record
);
/* A runtime-owned child completion runs on the closed helper adapter. */
int wf__completion_snapshot_finish_submit(void *owner, uint32_t abort_requested,
                                         void *record);

/* One write at the end of a file opened for appending, which waits on the
 * host's storage and never on another party, so it is a kind of its own
 * rather than an unpositioned stream write. */
void wf__completion_file_append_submit(
    int descriptor,
    const void *buffer,
    uint64_t count,
    void *record
);

/* Sources and watches retain an ordinary shared unit; the pending call
 * borrows a live watch through its finish. */
void *wf__cancel_new(void);
void *wf__cancel_never(void);
/* A retained never state maps to the no-watch host-wait sentinel. */
void *wf__cancel_wait_state(void *state);
void wf__cancel_fire_held(void *source);
/* Start returns 3: retry context_wait on resume until it acquires the unit. */
int wf__shared_start(void *object, void *operation);
/* Non-null fireable states only; pending watched submissions return 2,
 * completed ones 1, matching an ordinary host start. */
int wf__completion_socket_accept_watched_submit(int listener, void *cancel, void *record);
int wf__completion_socket_receive_watched_submit(int descriptor, void *buffer,
                                                uint64_t count, void *cancel, void *record);

int wf__completion_file_read_watched_submit(int descriptor, void *buffer, uint64_t count,
                                             void *cancel, void *record);
int wf__completion_file_write_watched_submit(int descriptor, const void *buffer, uint64_t count,
                                              void *cancel, void *record);
int wf__completion_socket_connect_watched_submit(uint64_t low, uint64_t high, uint32_t tag,
                                                  void *cancel, void *record);
int wf__completion_socket_send_watched_submit(int descriptor, const void *buffer, uint64_t count,
                                               void *cancel, void *record);
int wf__completion_sleep_watched_submit(uint64_t deadline, void *cancel, void *record);
int wf__completion_stop_next_watched_submit(void *cancel, void *record);

/* Hands every byte written to the file before it to the host's durability
 * mechanism [PRE-2]. */
void wf__completion_file_sync_submit(
    int descriptor,
    void *record
);

/* Namespace changes use component bytes owned by the pending call. */
void wf__completion_file_rename_submit(int directory, const void *from,
                                       const void *to, void *record);
void wf__completion_file_move_submit(int from_directory, const void *from,
                                     int to_directory, const void *to, void *record);
void wf__completion_file_remove_submit(int directory, const void *path, void *record);
void wf__completion_directory_sync_submit(int directory, void *record);
void wf__completion_directory_write_open_submit(int directory, const void *path, void *record);

/* Sets the file's byte length [PRE-2], leaving appends at its new end. */
void wf__completion_file_truncate_submit(
    int descriptor,
    uint64_t length,
    void *record
);

/* A record no host operation completes: the driver whose context waits on
 * it completes it once the monotonic clock has reached `deadline`
 * (`sleep_until` [PRE-2]). */
void wf__completion_sleep_submit(
    uint64_t deadline,
    void *record
);

/* Bounds the wait for the next record this thread submits by a reading of
 * the monotonic clock, zero for none.  A body calls it just before the
 * submit, which takes it into the record, so the routing can keep an
 * operation with a deadline off the thread that must end it; once the clock
 * reaches the deadline the driver ends the wait by cancelling the operation
 * through its route, and the operation completes with its own outcome or
 * with a cancellation, which `wf__completion_deadline_passed` then
 * reports. */
void wf__completion_next_deadline(uint64_t deadline);

/* Whether the record's deadline ended its operation: the driver cancelled
 * it and it transferred nothing. */
int wf__completion_deadline_passed(const void *record);
/* The supplied watch ended the operation, with nothing transferred. */
int wf__completion_cancelled(const void *record);

/* The monotonic clock the deadlines are readings of. */
uint64_t wf__completion_monotonic_ns(void);

/* The platform's directory-enumeration facility through the same native
 * progress normalization as file operations --
 * `__getdirentries64` on Darwin, `getdents64` on Linux.  EINTR and readiness
 * refusal never cross this ABI as writer-visible errors.  `position` is the
 * base-position cell Darwin's facility requires; Linux keeps the whole cursor
 * in the descriptor and leaves the cell untouched.  The native record the
 * batch holds differs by platform and is decoded by the ordinary linked
 * library, not here; the engine reads only the records' names, to read again
 * within the operation a batch that held only `.` and `..` [PRE-2]. */
void wf__completion_directory_next_submit(
    int descriptor,
    void *buffer,
    uint64_t count,
    int64_t *position,
    void *record
);

/* The six TCP submits (ordinary native library).
 *
 * A listen and a connect name one address and no descriptor, because each
 * creates its own socket from the address's family; the address arrives as
 * the three scalars an emitted `SocketAddress` value is (`contract.h`,
 * `wf_socket_address`), so nothing here reads a layout the emitted module
 * holds a pointer into.  A receive and a send are one descriptor, one buffer
 * and one count, exactly as a stream read and a write are.  A half-close
 * names the direction it releases; the runtime keeps the pair's own count and
 * closes the target's object on the second of the two. */
void wf__completion_socket_listen_submit(
    uint64_t address_low,
    uint64_t address_high,
    uint32_t port_and_family,
    void *record
);

void wf__completion_socket_accept_submit(
    int listener,
    void *record
);

void wf__completion_socket_connect_submit(
    uint64_t address_low,
    uint64_t address_high,
    uint32_t port_and_family,
    void *record
);

void wf__completion_socket_receive_submit(
    int descriptor,
    void *buffer,
    uint64_t count,
    void *record
);

void wf__completion_socket_send_submit(
    int descriptor,
    const void *buffer,
    uint64_t count,
    void *record
);

void wf__completion_socket_shutdown_submit(
    int descriptor,
    unsigned direction,
    void *record
);

/* The local endpoint of one connected or listening socket (`local_address`
 * and `listener_address` [PRE-2]), as the three scalars an emitted
 * `SocketAddress` value is.  It is a query the host answers at once, so it
 * takes no record and makes its one host call on the calling thread,
 * whichever route the socket's transfers use.
 * Returns 0 with the three scalars written, or the host's own nonzero
 * refusal code with all three zero. */
int wf__completion_socket_local_address(
    int descriptor,
    uint64_t *address_low,
    uint64_t *address_high,
    uint32_t *port_and_family
);

/* A shutdown's joined value is zero for the first half and one for the
 * descriptor-close attempt on its last half. Its error code independently
 * reports the close outcome. The ordinary linked close uses that private
 * result to return one descriptor credit to its explicit factory argument. */

void wf__completion_file_open_join(
    const void *record,
    int64_t *value,
    int *error_code,
    unsigned *open_outcome
);

/* The accept's own join: the accepted descriptor, the host's refusal, and the
 * three scalars of the peer's address.  Every other TCP kind is joined
 * through `wf__completion_file_join`, because none of them publishes anything
 * beyond the two the file join already carries. */
void wf__completion_socket_accept_join(
    const void *record,
    int64_t *value,
    int *error_code,
    uint64_t *peer_low,
    uint64_t *peer_high,
    uint32_t *peer_tag
);

/* Every join runs the scheduler core's one rule over the record (design §2):
 * read it if it is DONE, park this stack and continue on another if a stack is
 * free or READY, and otherwise wait in place with nothing running above the
 * join, making target progress until the record is DONE or there is nothing
 * left to do but sleep (§2's fourth line, I/O arm; §6 step 4).  A thread that
 * is not on a pool stack has no stack to park and takes that last arm
 * directly. */
void wf__completion_file_join(
    const void *record,
    int64_t *value,
    int *error_code
);

uint64_t wf__completion_file_submissions(void);
uint64_t wf__completion_file_fallback_submissions(void);
uint64_t wf__completion_file_helper_executions(void);
uint64_t wf__completion_target_helper_count(void);
uint64_t wf__completion_target_helper_executions(void);
/* Records completed: one per submission, whichever engine finished it. */
uint64_t wf__completion_publications(void);
/* Operations the engine executed inside the submitting call itself, because
 * the operation had no kernel completion form, no host work at all, or the
 * adapter measured that submitting it could only add a queue crossing to a
 * host call this thread was about to make (design §7.1, primitive 7).  It is
 * a throughput fact and never an outcome: the record is published either way. */
uint64_t wf__completion_inline_executions(void);
/* Operations the platform's kernel completion ring carried: io_uring on
 * Linux, the completion port on Windows, and none on a target with neither.
 * One name, because a link has one ring. */
uint64_t wf__completion_native_ring_submissions(void);
/* Calls that carried staged submissions to the kernel, where the ring defers
 * its doorbell.  `io_uring` does, so this is far below the submission count and
 * the distance between them is what deferring bought; a ring that carries each
 * request inside the call that issues it answers zero. */
uint64_t wf__completion_native_ring_submission_enters(void);

/* Observational counters for the shared host wait. Announcements can be
 * cancelled by an epoch change before sleeping; signals count host wake
 * requests, not threads awakened. Reads do not initialize the wait runtime
 * and are individually atomic, not a simultaneous snapshot. */
uint64_t wf__completion_wait_announcements(void);
uint64_t wf__completion_wait_signals(void);

/* Whether a submitted record has not completed yet: what a waiting host
 * operation's start answers, so the frame that called it waits only for an
 * operation that is still pending. */
int wf__completion_pending(const void *record);

/* ------------------------------------------------------ waiting contexts */

/* The execution's driver count, fixed before the entry receives Inputs.
 * Establishes root-ring availability without starting a helper or executor;
 * later lazy context startup must start exactly this many driver roles. */
uint64_t wf__context_driver_count(void);

/* Contexts [WAIT-2], each a chain of resumable frames
 * (design/compiler/waiting-contexts.md).  The emitted code of a
 * waiting function allocates its frame with `wf__context_frame_allocate` and
 * releases it with `wf__context_frame_release`, last in, first out, from the
 * context that runs it. */
void *wf__context_frame_allocate(uint64_t bytes);
void wf__context_frame_release(void *frame);

/* The block a context keeps for its one pending host operation: a completion
 * record first, then whatever the operation's linked body keeps until its
 * finish reads the record.  The linked bodies check that their layout fits. */
#if defined(_WIN32)
#define WF_CONTEXT_OPERATION_BYTES 704u
#elif defined(__APPLE__)
#define WF_CONTEXT_OPERATION_BYTES 1216u
#else
#define WF_CONTEXT_OPERATION_BYTES 448u
#endif
#define WF_CONTEXT_OPERATION_ALIGN 16u
void *wf__context_operation(void);

/* Called by a frame whose host operation `operation` did not complete in its
 * start: returns zero when the record is complete after all, and otherwise
 * parks the running context on it, to resume `frame` once it completes, and
 * returns nonzero, after which the frame suspends. A record complete after
 * all counts as a wait that did not suspend, and may yield the context
 * instead [WAIT-2]. */
int wf__context_wait(void *operation, void *frame);

/* [WAIT-2] a host operation its start answered: answers 1 when the running
 * context yields, because the runtime asked its run to or moved its driver
 * to another thread, and its frame suspends, and 0 when it continues. */
int wf__context_pass(void *frame);
/* What each statement on a map reads of the thread that runs it, in one
 * thread-local record it reaches without a call: the service word of the
 * driver whose role the thread departed with, NULL before a first departure,
 * what the word was then, and the number of the physical executor. */
typedef struct wf_run_state {
    const uint64_t *word;
    uint64_t departed;
    unsigned executor;
} wf_run_state;
extern _Thread_local wf_run_state wf__run_state;
/* Whether the word has moved since, without which wf__context_pass answers
 * 0: a wait's ordinary path then makes no call. */
static inline int wf__run_word_moved(void) {
    const uint64_t *word = wf__run_state.word;
    return word != (const uint64_t *)0 && __atomic_load_n(word, __ATOMIC_RELAXED) != wf__run_state.departed;
}

/* [WAIT-3] a context start: `wf__context_prepare` makes the context and
 * returns an argument block of `bytes` from its arena, and
 * `wf__context_launch` calls `start` on that block, in the new context, to
 * make its outermost frame, and makes it ready.  `group` is the two words
 * the starting activation keeps: its unfinished contexts and its waiter. */
void *wf__context_prepare(uint64_t bytes);
void wf__context_launch(uint64_t *group, void *arguments, void *(*start)(void *arguments));
/* Returns zero when every context the group's activation started has
 * finished, and otherwise records the running context as the group's waiter,
 * to resume `frame`, and returns nonzero, after which the frame suspends.
 * `site` is a static string describing the wait after "context <id> ";
 * it and any source positions it contains must outlive the program. */
int wf__context_join_wait(uint64_t *group, void *frame, const char *site);

/* Shared objects [SHARE-1]: a header the runtime keeps, then the object's
 * state at WF_SHARED_STATE_OFFSET, which the emitted code stores, reads and
 * drops.  `wf__shared_new` returns an object with one handle and room for
 * `state_bytes` of state; `wf__shared_share` adds a handle; and
 * `wf__shared_release` removes one, returning nonzero when it was the last,
 * after which the emitted code drops the state and calls `wf__shared_free`. */
#define WF_SHARED_STATE_OFFSET 64u
/* Frozen handles point directly at aligned, immutable value storage. The
 * header contains only a count and the allocator extent, with no object lock.
 * The last acq_rel release precedes the emitted value release and free. */
void *wf__frozen_new(uint64_t value_bytes);
void wf__frozen_share(void *value);
int wf__frozen_release(void *value);
void wf__frozen_free(void *value);

void *wf__shared_new(uint64_t state_bytes);
void wf__shared_share(void *object);
int wf__shared_release(void *object);
void wf__shared_free(void *object);

/* [PRE-1, SHARE-3] An opaque decision cell retains the ordinary shared
 * header's handle count; its private state is not an atomic-statement unit.
 * Share/release/free use the shared-handle functions above. Reading and each
 * claim have their own sequentially consistent effect point, without taking
 * a shared hold, registering a guard watch, or waiting for another context. */
enum { WF_DECISION_OPEN = 0, WF_DECISION_WRITTEN = 1, WF_DECISION_KILLED = 2 };
void *wf__decision_cell_new(void);
uint32_t wf__decision_cell_read(void *cell);
uint32_t wf__claim_written(void *cell);
uint32_t wf__claim_killed(void *cell);

/* An atomic statement [SHARE-2, SHARE-3]: `wf__shared_acquire` returns zero
 * when the running context now holds the object, for writing when `write` is
 * nonzero and for reading otherwise, and nonzero when it waits, after which
 * the frame suspends and resumes holding it.  `wf__shared_unlock` ends the
 * hold of a statement that may have written the object, which wakes the
 * object's watches; `wf__shared_unlock_unwritten` ends the hold of one whose
 * block writes nothing through it, which wakes none.  `write` is the hold's
 * kind in both, as the acquire asked for it.  `wf__shared_watch`, called
 * holding the object after a guard read false, ends the hold and waits until
 * a statement that writes the object ends, leaving it in a state where
 * `test` (a `wf_wake_test` or `wf_wake_callback` below, or NULL for none) may hold: it returns
 * zero when one has ended since it registered the wait, and otherwise
 * nonzero, after which the frame suspends; either way the statement then
 * acquires the object again and re-reads its guard. */
int wf__shared_acquire(void *object, uint32_t write, void *frame);
void wf__shared_unlock(void *object, uint32_t write);
void wf__shared_unlock_unwritten(void *object, uint32_t write);
int wf__shared_watch(void *object, uint32_t write, void *frame, const void *test,
                     const char *site);
/* The acquire of a statement that already holds a map's entries or an
 * earlier object, answering as `wf__shared_acquire` does. The statement
 * keeps its place among those that wait for the object, and is handed it
 * while it is suspended, so the call its resumed frame makes answers zero.
 * `wf__shared_try_take` never waits: it answers whether it took the
 * object. */
int wf__shared_take(void *object, uint32_t write, void *frame);
int wf__shared_try_take(void *object, uint32_t write);

/* The host of a map's locks and waits (keyed_table.c). A lock is WF_LOCK_SIZE
 * bytes, all zero when free, held by one writer or by readers; its take
 * answers and queues as `wf__shared_take` does. `wf__hold_park` arms the
 * suspension of `frame` and answers the name `wf__hold_wake` makes its
 * context ready by; the caller then publishes that name and suspends, or
 * takes the parking back with `wf__hold_unpark` if no one has the name.
 * `wf__hold_resumed` begins the call a woken frame makes.
 * `wf__running_context` names the running context, NULL outside one. */
#define WF_LOCK_SIZE 64u
#define WF_LOCK_ALIGN 8u
int wf__lock_take(void *lock, uint32_t write, void *frame);
void wf__lock_give(void *lock, uint32_t write);
void *wf__hold_park(void *frame);
void wf__hold_unpark(void);
void wf__hold_resumed(void);
void wf__hold_wake(void *context);
void *wf__running_context(void);
/* The moments the shared-object runtime's test observes, which it defines
 * this function to see (shared_object_test.c): an unlock hands a parked
 * context the object, the context resumes holding it and has taken the
 * object's lock, and an unlock wakes a parked context to try again. */
enum { WF_SHARED_HANDED = 1, WF_SHARED_RESUMED, WF_SHARED_WOKEN };
void wf__shared_seen(unsigned moment);

/* Keyed tables and key sets [SHARE-1, SHARE-2], defined in keyed_table.c
 * over the runtime's concurrent map.  A table value is one pointer, and a
 * key set a `wf_key_set` (concurrent_map.h): its count of keys, then its
 * memory, 16 bytes aligned to 8.  An atomic statement reserves in its frame
 * a `wf_table_entry` for a table it names one key of, and a hold for one it
 * names several keys of, or takes whole; each stays in the frame from its
 * take to its release, so one statement may hold entries of several
 * bindings and several tables at once.  A key, or a key set, a hold is
 * given stays as it is until the hold is taken. */
#define WF_TABLE_ENTRY_SIZE 40u
#define WF_TABLE_ENTRY_ALIGN 8u
#define WF_TABLE_HOLD_SIZE 304u
#define WF_TABLE_HOLD_ALIGN 8u
/* The first position of entries selected to be read, which no hold reaches. */
#define WF_TABLE_READ_FIRST 18446744073709551615u
struct wf_key_set;
struct wf_table_entry;
void wf__key_set_new(struct wf_key_set *out, uint64_t capacity);
uint64_t wf__key_set_bytes(const struct wf_key_set *set);
uint64_t wf__key_set_insert(struct wf_key_set *set, const unsigned char *key, uint64_t length);
/* Returns all a source set's grants to the heap, without retaining a spare,
 * taking the set's `store` alone, NULL for none, as emitted code holds a set
 * in two registers. */
void wf__key_set_free(void *store);
/* The length of the set's key at `index`, below its count, after copying as
 * many of its first bytes as `room` allows to `out`. */
uint64_t wf__key_set_read_key(const struct wf_key_set *set, uint64_t index, unsigned char *out, uint64_t room);

/* A table of `Option<V>` slots of `slot_size` bytes aligned to `slot_align`,
 * at most 16, sized for `capacity` entries; its count of `Some` entries,
 * exact while the caller holds it whole or no one else reaches it, a hold's
 * own entries counted as they stood at its take; after its last use, each
 * live slot in turn, removed, whose value the caller drops before asking
 * again, then NULL; and its release.  `wf__keyed_table_swap` exchanges the
 * entries of `a` and `b`, with their count and memory, while each keeps its
 * identity, which a statement that read either pointer before goes on
 * using: no other statement may be inside either table, so the caller holds
 * `a` whole or shares neither, and the entries of a hold of `a` taken whole
 * before the swap are settled first, each slot's tag read as
 * `wf__table_hold_release` reads it, and go with the other table.
 * `wf__keyed_table_scan` is one step of a scan [SHARE-1] by a statement
 * holding or reading the table whole: it inserts into `set` the present
 * keys whose positions lie from `cursor` to its answer, 0 for the last
 * position, and writes nothing of the table. Its `scan_within` counterpart
 * bounds peak heap growth by limit and returns the ScanStep payload with
 * its tag in *needs (Next = 0, Needs = 1). `wf__keyed_table_clear`
 * empties a table its caller's hold holds whole; the entries go to a table
 * of their own, which `release`, the table's drop helper, drains and frees
 * when that hold is given up (`wf__table_hold_release`). */
void *wf__shared_map_new(uint64_t slot_size, uint64_t slot_align, uint64_t capacity);
uint64_t wf__keyed_table_count(void *table, uint64_t tag_offset, uint32_t tag_width, uint64_t none_tag);
uint64_t *wf__keyed_table_drain(void *table);
void wf__keyed_table_free(void *table);
void wf__keyed_table_swap(void *a, void *b, uint64_t tag_offset, uint32_t tag_width, uint64_t none_tag);
uint64_t wf__keyed_table_scan_within(void *table, uint64_t cursor, uint64_t count, uint64_t limit,
                                    struct wf_key_set *set, uint32_t *needs, uint64_t tag_offset,
                                    uint32_t tag_width, uint64_t none_tag);

uint64_t wf__keyed_table_scan(void *table, uint64_t cursor, uint64_t count, struct wf_key_set *set,
                              uint64_t tag_offset, uint32_t tag_width, uint64_t none_tag);
void wf__keyed_table_clear(void *table, uint64_t tag_offset, uint32_t tag_width, uint64_t none_tag,
                           void (*release)(void *));
/* Releases spare cells and retired tables protected by neither an active
 * user's publication nor the whole-map gate, returning their counted heap
 * bytes including table headers, or 0 when nothing is reclaimable or the
 * short lock is busy. It changes no entry, waits for no holder, helps no
 * move, and needs no hold [SHARE-1]. */
uint64_t wf__keyed_table_release_reserve(void *table);

/* Maps as ordinary values. A map is one pointer to a table that knows where
 * a slot's tag lies and which value is None. The `own` operations write a
 * table no other context reaches meanwhile, or one the caller's statement
 * holds whole for writing (concurrent_map.h, wf_cmap_own_entry, which says
 * what `access` holds); `wf__map_own_entries` makes the entries of a set's
 * keys, each then found by `wf__table_entries_slot` at WF_TABLE_READ_FIRST.
 * `wf__map_settle` removes the entries such writes left None, before
 * statements may reach the table; `wf__map_take_contents` answers a new
 * table with the table's entries and leaves it empty in its place.
 * `wf__map_clear` empties a table: `release`, its drop helper, runs on the
 * table that takes the old entries, at once, or when the running statement
 * ends if it is between `wf__statement_begin`, once it holds a unit of its
 * object, and `wf__statement_end`, once it has given up every one. The
 * statement keeps `cleared`, one pointer, in its frame between the two. */
void *wf__map_new(uint64_t slot_size, uint64_t slot_align, uint64_t capacity, uint64_t tag_offset,
                  uint32_t tag_width, uint64_t none_tag);
void *wf__map_own_entry(void *table, const unsigned char *key, uint64_t length, uint32_t access);
void wf__map_own_entries(void *table, const struct wf_key_set *set, uint32_t access);
void wf__map_settle(void *table);
void *wf__map_take_contents(void *table);
void wf__map_clear(void *table, void (*release)(void *));
void wf__statement_begin(void **cleared);
void wf__statement_end(void **cleared);

/* What a statement's take of a map's parts asks besides its record, in the
 * `flags` of `wf__table_lock_entry` and `wf__table_hold_take`: to read the
 * entry beside other readers, to keep an absent key absent until the unlock,
 * to lock a present key only, and that the statement holds nothing yet. */
enum {
    WF_TABLE_READS = 1,
    WF_TABLE_STAYS_ABSENT = 2,
    WF_TABLE_PRESENT_ONLY = 4,
    WF_TABLE_FIRST = 8
};

/* One key: locks the entry as `flags` say and returns its `Option<V>` slot,
 * filled with zeros, `None`, when the entry was absent, or answers NULL when
 * the statement waits, after which the frame suspends and calls again with
 * the same record. The record's first 32-bit word is zero before the first
 * call. The unlock keeps the entry when `present`. The
 * unlock wakes the table's watches unless it held no cell; a statement that
 * writes nothing through the entry, as one whose guard alone reads it, uses
 * the unwritten one, which wakes none. */
void *wf__table_lock_entry(
    void *table,
    const unsigned char *key,
    uint64_t length,
    uint32_t flags,
    struct wf_table_entry *entry,
    void *frame
);
void wf__table_unlock_entry(struct wf_table_entry *entry, uint32_t present);
void wf__table_unlock_entry_unwritten(struct wf_table_entry *entry, uint32_t present);

/* Several keys, or the whole table: begin, ask for the whole table or add
 * keys, each answering its position (a set's key i at the answer plus i),
 * take, reach each key's slot by its position, repeated keys sharing one,
 * and release, which keeps each entry whose slot's tag, the `tag_width`
 * bytes (1, 2, 4 or 8) at `tag_offset`, differs from `none_tag` and removes
 * the rest, then reopens a table held whole.  The take locks the keys in
 * the runtime's order, by tag and then bytes, without repeats, or holds the
 * whole table, which
 * waits out every statement holding its entries and keeps new ones out
 * until the release.  A released hold is empty; one begun and never taken
 * is released too, which gives back its memory. */
int wf__atomic_group_take(void *record, uint64_t count, void *frame);
/* The same take for a statement's first group, which holds nothing yet: it
 * acquires the group's first object as `wf__shared_acquire` does. Both
 * answer zero once the statement holds every target, and nonzero when it
 * waits, holding the targets it has already taken; the frame then suspends
 * and calls again with the same record. */
int wf__atomic_group_acquire(void *record, uint64_t count, void *frame);
/* Each group has one entry layout; object-only groups consume no metadata.
 * A record's target is its object, its table hold or null, a 32-bit
 * flag saying whether the statement may write that object or map, and a
 * 32-bit word that is zero before the take and says how far it has come; the
 * release gives up an object no target may write as
 * `wf__shared_unlock_unwritten` does, and a map as `wf__table_hold_release`
 * does. */
void wf__atomic_group_release(void *record, uint64_t count, uint64_t tag_offset,
                              uint32_t tag_width, uint64_t none_tag);
void wf__table_hold_read(void *hold);
void *wf__table_held_entry(void *table, const unsigned char *key, uint64_t length, uint32_t write);
/* The entries a set's keys name in a map the caller's statement holds whole,
 * selected to be written: puts each at a position of the map's hold, and
 * writes the hold and the position of the set's first key to `out`. A
 * selection to read calls nothing: it is the table and WF_TABLE_READ_FIRST. */
struct wf_table_selection {
    void *base;
    uint64_t first;
};
void wf__table_held_entries(void *table, const struct wf_key_set *set, struct wf_table_selection *out);
/* The entry of the key at `index`, below the set's count, of the entries
 * selected at `first` of `base`: a hold's slot, or, for a selection to read,
 * the table's, the shared `None` when it has no such key. */
void *wf__table_entries_slot(void *base, uint64_t first, const struct wf_key_set *set, uint64_t index);
void wf__table_hold_begin(void *hold, void *table);
void wf__table_hold_whole(void *hold);
uint64_t wf__table_hold_key(void *hold, const unsigned char *key, uint64_t length);
uint64_t wf__table_hold_keys(void *hold, const struct wf_key_set *set);
/* Answers zero once the hold is taken and nonzero when the statement waits,
 * after which the frame suspends and calls again. `flags` is WF_TABLE_FIRST
 * or zero. */
int wf__table_hold_take(void *hold, uint32_t flags, void *frame);
void *wf__table_hold_slot(void *hold, uint64_t position);
/* Gives up a hold and wakes no watch: its statement wrote nothing. */
void wf__table_hold_release(void *hold, uint64_t tag_offset, uint32_t tag_width, uint64_t none_tag);
/* The same for a statement that may have written the table: it wakes the
 * table's watches. */
void wf__table_hold_release_written(void *hold, uint64_t tag_offset, uint32_t tag_width, uint64_t none_tag);

/* A guard that reads a table [SHARE-2, SHARE-3]: after it reads false, its
 * statement begins a watch reserved in its frame, registers it on each unit
 * the guard read while still holding that unit, the object's other fields
 * or a table's entries, releases every unit, and parks.  The park answers 0
 * when a statement that wrote a registered unit has ended since the
 * registration, and the statement takes its units again at once; otherwise
 * the context parks, the frame suspends, and once such a statement ends
 * the context resumes and the statement takes its units again.  Either way
 * the watch is then registered nowhere.  A release that follows the
 * statement's own false guard writes nothing and wakes no one.  The test
 * `wf__watch_object` and `wf__shared_watch` take stays in the statement's
 * frame, unchanged, until the watch is registered nowhere. */
#define WF_WATCH_SIZE 248u
#define WF_WATCH_ALIGN 8u
void wf__watch_begin(void *watch);
void wf__watch_object(void *watch, void *object, const void *test);
void wf__watch_table(void *watch, void *table);
/* `site` has the static lifetime and text contract of context_join_wait. */
int wf__watch_park(void *watch, void *frame, const char *site);

/* What keyed_table.c takes from this runtime for guards: the list of
 * watches registered on a table, which it keeps in the table, whose count
 * a statement that wrote the table reads once as it ends, waking the list
 * through `wf__watch_written` only when the count is nonzero; and
 * `wf__watch_unit`, which registers a watch on such a list.  The moments
 * the runtime's tests observe, which they define `wf__watch_seen` to see: a
 * statement that wrote a watched unit wakes its watches, and a park answers
 * at once for a wake that came first; READY observes each detached watch,
 * including a notification preceding its park. */
struct wf_watch_link;
typedef struct wf_watch_list {
    uint32_t count;
    struct wf_watch_link *links;
} wf_watch_list;
void wf__watch_unit(void *watch, wf_watch_list *list);
void wf__watch_written(wf_watch_list *list);
enum { WF_WATCH_WRITTEN = 1, WF_WATCH_EARLY, WF_WATCH_READY, WF_WATCH_TESTED };
void wf__watch_seen(unsigned moment);

/* A wake test [SHARE-3]: a condition over one object's state that the
 * watching statement's guard implies, so a statement that leaves the object
 * in a state where the test is false need not wake the watch.  `program` is
 * the test's first `length` codes in postfix order: code i in 1..4 is the
 * value of atom i - 1, WF_WAKE_AND and WF_WAKE_OR combine the two values
 * before them, and the one value left is the test's; length 0 is a test
 * that always holds.  An atom compares the scalar of `width` bytes (1, 2, 4
 * or 8) at `offset` in the state, read as signed under WF_WAKE_SIGNED and
 * as its low bit alone under WF_WAKE_BIT, with the scalar of the same form
 * at `other` under WF_WAKE_FIELD and otherwise with `value`, which holds
 * the operand extended to 64 bits as the scalar is.  Unused bytes are zero,
 * so two waiters' tests of one condition are equal byte for byte through
 * their last used atom. */
#define WF_WAKE_ATOMS 4u
#define WF_WAKE_PROGRAM 7u
#define WF_WAKE_TEST_SIZE 104u
enum { WF_WAKE_AND = 8, WF_WAKE_OR = 9 };
enum { WF_WAKE_EQUAL, WF_WAKE_NOT_EQUAL, WF_WAKE_LESS, WF_WAKE_LESS_EQUAL,
       WF_WAKE_GREATER, WF_WAKE_GREATER_EQUAL };
enum { WF_WAKE_SIGNED = 1, WF_WAKE_BIT = 2, WF_WAKE_FIELD = 4 };
typedef struct wf_wake_atom {
    uint32_t offset;
    uint32_t other;
    uint64_t value;
    uint8_t width;
    uint8_t flags;
    uint8_t comparison;
    uint8_t unused[5];
} wf_wake_atom;
typedef struct wf_wake_test {
    uint8_t length;
    uint8_t program[WF_WAKE_PROGRAM];
    wf_wake_atom atoms[WF_WAKE_ATOMS];
} wf_wake_test;

/* A generated full-guard filter. The first byte tags this 24-byte descriptor
 * rather than an atom program. The callback reads the held target state and
 * immutable captures only: it never re-enters the runtime, waits, locks or
 * allocates. Descriptor and capture block live in the waiting frame and stay
 * unchanged until its watch is detached. Distinct descriptors are not grouped,
 * even when they have the same callback and captures. */
#define WF_WAKE_CALLBACK 255u
#define WF_WAKE_CALLBACK_SIZE 24u
typedef int (*wf_wake_evaluate)(const void *target_state, const void *captured_block);
typedef struct wf_wake_callback {
    uint8_t tag;
    uint8_t reserved[7];
    wf_wake_evaluate evaluate;
    const void *captures;
} wf_wake_callback;

/* Diagnostic guard counters, off unless a build defines WF_GUARD_COUNTERS
 * to 1; a build without them compiles no counter code. */
#ifndef WF_GUARD_COUNTERS
#define WF_GUARD_COUNTERS 0
#endif
#if WF_GUARD_COUNTERS
/* Diagnostic callers mark once before the retry label of their next ordinary
 * wf__shared_acquire. Marks 1,65,... per context sample real monotonic elapsed
 * time from first acquire entry through successful acquisition, including
 * spins, parks, resumption and cooperative passes. Never marks shared_take
 * or native cancellation acquisition; a pending mark cannot be marked again.
 * The caller supplies the meaning (the guard probe marks return statements);
 * the runtime does not inspect the object or the source program. */
void wf__guard_measure_next_acquire(void);
#endif
/* The per-watch READY observer is native-test-only, including builds without
 * LTO. Production and diagnostic counter builds add no test-observer call. */
#ifndef WF_GUARD_TEST_HOOKS
#define WF_GUARD_TEST_HOOKS 0
#endif
/* Tests may replace the guard-age clock; production reads the platform's
 * monotonic clock only for registration and object notification sweeps. */
uint64_t wf__guard_clock_ns(void);
/* The handoff monitor's clock, which a test may replace. */
uint64_t wf__monitor_clock_ns(void);

/* Emitted heap storage uses the optional heap.c unit; accounting and reads
 * are always available without allocator references. Resident observation
 * returns 1 with bytes written, or 0 when the host cannot report it. */
extern const unsigned char wf__empty_window[64];
void *wf__heap_take(uint64_t bytes);
void *wf__heap_retake(void *block, uint64_t old_bytes, uint64_t new_bytes);
void wf__heap_give(void *block, uint64_t bytes);
void wf__heap_change(int64_t change);
uint64_t wf__heap_in_use(void);
int wf__resident_bytes(uint64_t *bytes);

/* What the runtime's concurrent maps take from this runtime: the number of
 * the physical executor running the caller, below WF_CMAP_MAX_USERS, which numbers a
 * map's users; blocks from the context pool, never from the program's
 * allocator [STOR-8]; a yield of the processor; and the end a frame no
 * memory can hold brings. */
static inline unsigned wf__driver_index(void) { return wf__run_state.executor; }
void *wf__runtime_take(uint64_t bytes);
void wf__runtime_give(void *block, uint64_t bytes);
/* The size the pool grants a request of `bytes`, as the heap reading counts
 * a live block of that request [PRE-2]. */
uint64_t wf__runtime_granted(uint64_t bytes);
void wf__runtime_yield(void);
_Noreturn void wf__runtime_exhausted(void);

/* The root context runs the entry: `wf__context_root_begin` makes it the
 * running context, the launcher calls the entry's ramp, and
 * `wf__context_root_run` drives every context until that frame finishes,
 * then releases it. */
void wf__context_root_begin(void);
void wf__context_root_run(void *frame);

#if defined(__cplusplus)
}
#endif

#endif
