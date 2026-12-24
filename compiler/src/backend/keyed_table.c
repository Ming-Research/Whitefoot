/* Shared maps and key sets [SHARE-1], the entries an atomic statement names
 * in its header [SHARE-2, SHARE-3], and the guards that read them, over the
 * runtime's concurrent map (concurrent_map.c), which this unit compiles in
 * with the completion runtime as its host (completion/bridge.h declares
 * this unit's functions).
 *
 * A map state is one pointer inside a reference-counted shared object.
 * The object owns the map and releases it with its last handle. Each physical executor is one user of
 * every table, retaining its identity when its logical driver is reassigned.
 * A statement may suspend while it holds entries and end on another thread:
 * its record names the user it entered a table as, and each call here acts
 * as the running thread's. Everything a
 * statement holds lives in what its compiled code reserves in its frame: a
 * wf_table_entry for one key, a hold for several keys or the whole table,
 * and a watch for a guard. So one statement may hold entries of several
 * targets and several maps at once, and this unit keeps nothing per
 * thread for a statement; it keeps each thread's spare key set memory, which
 * no statement holds.
 */
#if defined(__linux__) && !defined(_GNU_SOURCE)
#define _GNU_SOURCE
#endif

#include <stdint.h>

#include "completion/bridge.h"
#include "sched/core.h"

#ifndef WF_CMAP_TAKE
#define WF_CMAP_TAKE(bytes) wf__runtime_take(bytes)
#define WF_CMAP_GIVE(block, bytes) wf__runtime_give((block), (bytes))
#define WF_CMAP_YIELD() wf__runtime_yield()
#define WF_CMAP_EXHAUSTED() wf__runtime_exhausted()
#define WF_CMAP_GRANTED(bytes) wf__runtime_granted(bytes)
#endif
#ifndef WF_CMAP_HEAP_CHANGE
#define WF_CMAP_HEAP_CHANGE(delta) wf__heap_change(delta)
#endif
/* The waits of a statement on a map: the completion runtime suspends its
 * context, which keeps what it holds. */
#define WF_CMAP_SELF() wf__running_context()
#define WF_CMAP_LOCK_TAKE(lock, write, frame) wf__lock_take((lock), (write), (frame))
#define WF_CMAP_LOCK_GIVE(lock, write) wf__lock_give((lock), (write))
#define WF_CMAP_PARK(frame) wf__hold_park(frame)
#define WF_CMAP_UNPARK() wf__hold_unpark()
#define WF_CMAP_RESUMED() wf__hold_resumed()
#define WF_CMAP_WAKE(name) wf__hold_wake(name)
/* A table keeps the watches of the guards that read it. */
#define WF_CMAP_HOST_FIELDS wf_watch_list watch;
/* The calling thread's user of a map, whose spare memory a hold's keys
 * reuse. */
#define WF_CMAP_CURRENT_USER(map) wf_cmap_user_at((map), wf__driver_index())
/* The calling thread's spare key set memory. A thread of its own, not a
 * driver's number: the key set's functions are pure, so a compute worker may
 * build a set too, and every thread that is no driver counts as driver 0. */
static _Thread_local void *wf_key_set_spare;
#define WF_CMAP_SPARE_KEYS() (wf_key_set_spare)
#include "concurrent_map.c"


/* What a statement on one key keeps in its frame: the entry's unlock, whose
 * first word says how far the take has come, the table, and whether the
 * statement only reads the entry. */
typedef struct wf_table_entry {
    wf_cmap_entry inner;
    wf_cmap *map;
} wf_table_entry;

_Static_assert(sizeof(wf_table_entry) == WF_TABLE_ENTRY_SIZE, "WF_TABLE_ENTRY_SIZE is an entry's size");
_Static_assert(_Alignof(wf_table_entry) == WF_TABLE_ENTRY_ALIGN, "WF_TABLE_ENTRY_ALIGN is an entry's alignment");
_Static_assert(offsetof(wf_table_entry, inner.stage) == 0, "a zero first word begins a take");
_Static_assert(WF_LOCK_SIZE <= WF_CMAP_LOCK_BYTES, "a map has room for its lock");
_Static_assert(sizeof(wf_cmap_holding) == WF_TABLE_HOLD_SIZE, "WF_TABLE_HOLD_SIZE is a hold's size");
_Static_assert(_Alignof(wf_cmap_holding) == WF_TABLE_HOLD_ALIGN, "WF_TABLE_HOLD_ALIGN is a hold's alignment");
_Static_assert(sizeof(wf_key_set) == 16 && _Alignof(wf_key_set) == 8, "a key set is its count and its memory");

/* A statement that may have written the table ends: the table's watches are
 * woken when it has any, which costs a statement that finds none one load of
 * a word only a guard's registration and wake write. */
static inline void table_written(wf_cmap *map) {
    if (__builtin_expect(__atomic_load_n(&map->watch.count, __ATOMIC_RELAXED) != 0u, 0))
        wf__watch_written(&map->watch);
}

void wf__key_set_new(wf_key_set *out, uint64_t capacity) { wf_cmap_key_set_new(out, capacity); }

uint64_t wf__key_set_bytes(const wf_key_set *set) { return wf_cmap_key_set_bytes(set); }

uint64_t wf__key_set_insert(wf_key_set *set, const unsigned char *key, uint64_t length) {
    return wf_cmap_key_set_insert(set, key, length);
}

void wf__key_set_free(void *store) { wf_cmap_key_set_free_store(store); }

/* [SHARE-1] the key at index, below the set's count: copies as many of its
 * first bytes as out has room for and answers its length. */
uint64_t wf__key_set_read_key(const wf_key_set *set, uint64_t index, unsigned char *out, uint64_t room) {
    uint64_t length;
    const unsigned char *key = wf_cmap_key_set_key(set, index, &length);
    uint64_t copied = length < room ? length : room;
    if (copied != 0)
        memcpy(out, key, (size_t)copied);
    return length;
}

void *wf__shared_map_new(uint64_t slot_size, uint64_t slot_align, uint64_t capacity) {
    void *object = wf__shared_new(sizeof(void *));
    *(wf_cmap **)((unsigned char *)object + WF_SHARED_STATE_OFFSET) = wf_cmap_create_entries(slot_size, slot_align, capacity);
    return object;
}

/* Maps as ordinary values: each is this table's address, wherever it lies.
 *
 * A program that holds maps so names one object in a statement and writes by
 * wf__map_own_entry and wf__map_own_entries wherever no entry is locked alone.
 * Only the active rules' lowering calls wf__shared_map_new,
 * wf__table_held_entry to write, wf__table_held_entries, wf__table_hold_key,
 * wf__table_hold_keys, wf__table_hold_slot, wf__keyed_table_clear and the
 * wf__atomic_group functions, and only those calls give a hold key records. */
void *wf__map_new(uint64_t slot_size, uint64_t slot_align, uint64_t capacity, uint64_t tag_offset,
                  uint32_t tag_width, uint64_t none_tag) {
    wf_cmap *map = wf_cmap_create_entries(slot_size, slot_align, capacity);
    wf_cmap_set_tag(map, tag_offset, tag_width, none_tag);
    return map;
}

void *wf__map_own_entry(void *table, const unsigned char *key, uint64_t length, uint32_t access) {
    return wf_cmap_own_entry((wf_cmap *)table, key, length, access);
}

void wf__map_own_entries(void *table, const wf_key_set *set, uint32_t access) {
    wf_cmap_own_entries((wf_cmap *)table, set, access);
}

void wf__map_settle(void *table) { wf_cmap_settle((wf_cmap *)table); }

void *wf__map_take_contents(void *table) { return wf_cmap_take_contents((wf_cmap *)table); }

/* The maps cleared while a statement holds anything of its object, each a
 * new map with the entries a clear took out and its release. The statement
 * keeps the list in its frame, and every thread that runs a part of it finds
 * the list through the scheduler (wf__par_statement): what it offers to other
 * threads joins before it suspends or gives anything up, and a suspension
 * moves the list to the thread that resumes it (completion/bridge.c,
 * wf_hold_suspend). Parts may add at the same time. */
void wf__statement_begin(void **cleared) {
    *cleared = NULL;
    wf__par_set_statement(cleared);
}

void wf__statement_end(void **cleared) {
    wf__par_set_statement(NULL);
    wf_cmap_release_cleared((wf_cmap *)*cleared);
}

void wf__map_clear(void *table, void (*release)(void *)) {
    wf_cmap *taken = wf_cmap_take_contents((wf_cmap *)table);
    void **cleared = wf__par_statement();
    if (cleared == NULL) {
        release(taken);
        return;
    }
    taken->cleared_release = release;
    void *head = __atomic_load_n(cleared, __ATOMIC_RELAXED);
    do {
        taken->cleared_next = head;
    } while (!__atomic_compare_exchange_n(cleared, &head, taken, 1, __ATOMIC_RELEASE, __ATOMIC_RELAXED));
}

void *wf__table_held_entry(void *table, const unsigned char *key, uint64_t length, uint32_t write) {
    wf_cmap *map = table;
    return wf_cmap_held_entry(map, key, length, write != 0);
}

void wf__table_held_entries(void *table, const wf_key_set *set, struct wf_table_selection *out) {
    wf_cmap *map = table;
    if (map->whole_hold == NULL)
        abort(); /* Mutable selections require the enclosing whole hold. */
    out->base = map->whole_hold;
    out->first = wf_cmap_hold_keys(map->whole_hold, set);
}

uint64_t wf__keyed_table_count(void *table, uint64_t tag_offset, uint32_t tag_width, uint64_t none_tag) {
    return wf_cmap_count_held((wf_cmap *)table, tag_offset, tag_width, none_tag);
}

uint64_t *wf__keyed_table_drain(void *table) { return (uint64_t *)wf_cmap_drain((wf_cmap *)table); }

uint64_t wf__keyed_table_scan_within(void *table, uint64_t cursor, uint64_t count, uint64_t limit,
                                    wf_key_set *set, uint32_t *needs, uint64_t tag_offset,
                                    uint32_t tag_width, uint64_t none_tag) {
    return wf_cmap_scan_within((wf_cmap *)table, cursor, count, limit, set, needs, tag_offset, tag_width, none_tag);
}

uint64_t wf__keyed_table_scan(void *table, uint64_t cursor, uint64_t count, wf_key_set *set, uint64_t tag_offset,
                              uint32_t tag_width, uint64_t none_tag) {
    return wf_cmap_scan((wf_cmap *)table, cursor, count, set, tag_offset, tag_width, none_tag);
}

/* The cleared entries go to a map of their own, which release, the table's
 * drop helper, drains and frees once the statement's hold is given up
 * (wf__table_hold_release). */
void wf__keyed_table_clear(void *table, uint64_t tag_offset, uint32_t tag_width, uint64_t none_tag,
                           void (*release)(void *)) {
    wf_cmap_clear((wf_cmap *)table, tag_offset, tag_width, none_tag, release);
}

uint64_t wf__keyed_table_release_reserve(void *table) { return wf_cmap_release_reserve((wf_cmap *)table); }

/* No statement reaches a table that is freed, so no guard's watch is
 * registered on it; one still registered would be left on a freed list. */
void wf__keyed_table_free(void *table) {
    wf_cmap *map = (wf_cmap *)table;
    if (__atomic_load_n(&map->watch.count, __ATOMIC_RELAXED) != 0u)
        abort();
    wf_cmap_destroy(map);
}

/* The table's watches stay with it: a statement that holds a whole and
 * swaps writes it, and releases it as written. */
void wf__keyed_table_swap(void *a, void *b, uint64_t tag_offset, uint32_t tag_width, uint64_t none_tag) {
    wf_cmap_swap((wf_cmap *)a, (wf_cmap *)b, tag_offset, tag_width, none_tag);
}

/* The table's user of the running thread. */
static inline wf_cmap_user *table_user(wf_cmap *map) { return wf_cmap_user_at(map, wf__driver_index()); }

/* [WAIT-2] A statement's first take of a map is a wait like one of an
 * object, so it lets the driver's other contexts run when the monitor asks:
 * once, while the statement holds nothing and no take is under way. The two
 * takes below ask only whether the run's word has moved, and leave the rest
 * to a function of its own, which they end in: every statement on a map
 * passes there, and a call it returned from would have it save registers. */
static inline int first_passes(uint32_t flags, uint32_t stage, void *frame) {
    return (flags & WF_TABLE_FIRST) != 0 && stage == 0 && wf__context_pass(frame);
}

static inline void *table_take(wf_cmap *map, const unsigned char *key, uint64_t length, uint32_t flags,
                               wf_table_entry *entry, void *frame) {
    wf_cmap_user *u = table_user(map);
    int held = wf_cmap_holds_whole(map);
    int stable_absence = (flags & WF_TABLE_STAYS_ABSENT) != 0;
    entry->map = map;
    if ((flags & WF_TABLE_READS) != 0)
        return (void *)(uintptr_t)wf_cmap_read_entry(u, key, length, held, stable_absence, &entry->inner, frame);
    if ((flags & WF_TABLE_PRESENT_ONLY) != 0)
        return wf_cmap_lock_present_entry(u, key, length, held, stable_absence, &entry->inner, frame);
    return wf_cmap_lock_entry(u, key, length, held, &entry->inner, frame);
}

static __attribute__((noinline, cold)) void *table_take_asked(wf_cmap *map, const unsigned char *key,
                                                              uint64_t length, uint32_t flags,
                                                              wf_table_entry *entry, void *frame) {
    if (first_passes(flags, entry->inner.stage, frame))
        return NULL;
    return table_take(map, key, length, flags, entry, frame);
}

void *wf__table_lock_entry(void *table, const unsigned char *key, uint64_t length, uint32_t flags,
                           wf_table_entry *entry, void *frame) {
    wf_cmap *map = (wf_cmap *)table;
    if (__builtin_expect(wf__run_word_moved(), 0))
        return table_take_asked(map, key, length, flags, entry, frame);
    return table_take(map, key, length, flags, entry, frame);
}

/* Ends an entry's lock and answers whether it held a cell a write could
 * have reached. A read writes nothing, whatever `present` says. */
static int unlock_entry(wf_table_entry *entry, uint32_t present) {
    wf_cmap_user *u = table_user(entry->map);
    if (entry->inner.reads) {
        wf_cmap_unread_entry(u, &entry->inner);
        return 0;
    }
    int had_cell = entry->inner.cell != NULL;
    wf_cmap_unlock_entry(u, &entry->inner, present != 0u);
    return had_cell;
}

void wf__table_unlock_entry(wf_table_entry *entry, uint32_t present) {
    wf_cmap *map = entry->map;
    if (unlock_entry(entry, present))
        table_written(map);
}

void wf__table_unlock_entry_unwritten(wf_table_entry *entry, uint32_t present) {
    (void)unlock_entry(entry, present);
}

void wf__table_hold_begin(void *hold, void *table) { wf_cmap_hold_begin((wf_cmap_holding *)hold, (wf_cmap *)table); }

void wf__table_hold_read(void *hold) { ((wf_cmap_holding *)hold)->read = 1; }

void wf__table_hold_whole(void *hold) { wf_cmap_hold_whole((wf_cmap_holding *)hold); }

uint64_t wf__table_hold_key(void *hold, const unsigned char *key, uint64_t length) {
    return wf_cmap_hold_key((wf_cmap_holding *)hold, key, length);
}

uint64_t wf__table_hold_keys(void *hold, const wf_key_set *set) {
    return wf_cmap_hold_keys((wf_cmap_holding *)hold, set);
}

/* The user is the taking thread's, since a statement may suspend between
 * building its hold and taking it, and while it waits for it. */
static __attribute__((noinline, cold)) int hold_take_asked(wf_cmap_holding *h, uint32_t flags, void *frame) {
    if (first_passes(flags, h->stage, frame))
        return 1;
    return wf_cmap_hold_take(table_user(h->map), h, frame);
}

int wf__table_hold_take(void *hold, uint32_t flags, void *frame) {
    wf_cmap_holding *h = (wf_cmap_holding *)hold;
    if (__builtin_expect(wf__run_word_moved(), 0))
        return hold_take_asked(h, flags, frame);
    return wf_cmap_hold_take(table_user(h->map), h, frame);
}

void *wf__table_hold_slot(void *hold, uint64_t position) {
    const wf_cmap_holding *selection = hold;
    if (selection->primary != NULL)
        return wf_cmap_hold_slot(selection->primary, selection->first + position);
    return wf_cmap_hold_slot(selection, position);
}

void *wf__table_entries_slot(void *base, uint64_t first, const wf_key_set *set, uint64_t index) {
    if (first != WF_TABLE_READ_FIRST)
        return wf__table_hold_slot(base, first + index);
    /* The map stays held while the reference is used, so each lookup finds
     * the index as the selection found it. */
    wf_cmap *map = base;
    uint64_t length;
    const unsigned char *key = wf_cmap_key_set_key(set, index, &length);
    void *slot = wf_cmap_held_entry(map, key, length, 0);
    return slot != NULL ? slot : map->none;
}

/* Gives up a hold, waking the table's watches when the statement may have
 * written the table. The hold's own keys do not say so: a guarded read holds
 * its entry too, and a write below an entry only looked up adds no key. */
static void hold_release(void *hold, int written, uint64_t tag_offset, uint32_t tag_width, uint64_t none_tag) {
    wf_cmap_holding *h = (wf_cmap_holding *)hold;
    wf_cmap *map = h->map;
    /* Taken while the hold still keeps every other clear out. */
    wf_cmap *cleared = h->user != NULL && h->whole && !h->read && map->whole_hold == h
                           ? wf_cmap_take_cleared(map) : NULL;
    wf_cmap_hold_release(table_user(map), h, tag_offset, tag_width, none_tag);
    if (written)
        table_written(map);
    wf_cmap_release_cleared(cleared);
}

void wf__table_hold_release(void *hold, uint64_t tag_offset, uint32_t tag_width, uint64_t none_tag) {
    hold_release(hold, 0, tag_offset, tag_width, none_tag);
}

void wf__table_hold_release_written(void *hold, uint64_t tag_offset, uint32_t tag_width, uint64_t none_tag) {
    hold_release(hold, 1, tag_offset, tag_width, none_tag);
}

void wf__watch_table(void *watch, void *table) { wf__watch_unit(watch, &((wf_cmap *)table)->watch); }

/* One type group, sorted by object identity before any of its objects is
 * held. Equal map handles combine their keys before taking the map once.
 * `wrote` says whether the statement may write the object or map; it
 * travels with its target through the sort. `step`, on a run's first target,
 * says how far the run's take has come: a statement that waits for a later
 * run suspends and asks for the group again. */
enum { TARGET_NEW, TARGET_MERGED, TARGET_TAKEN };
typedef struct wf_atomic_target {
    void *object;
    wf_cmap_holding *hold;
    uint32_t wrote;
    uint32_t step;
} wf_atomic_target;

/* Sorts the group by identity; a sorted group stays as it is, so a
 * statement that resumes and asks again sees the same order. */
static void atomic_group_sort(wf_atomic_target *targets, uint64_t count) {
    for (uint64_t i = 1; i < count; ++i) {
        wf_atomic_target item = targets[i];
        uint64_t j = i;
        while (j != 0 && (uintptr_t)targets[j - 1].object > (uintptr_t)item.object) {
            targets[j] = targets[j - 1];
            --j;
        }
        targets[j] = item;
    }
}

/* The end of the run of targets from `i` that name one object. */
static uint64_t atomic_group_run(const wf_atomic_target *targets, uint64_t count, uint64_t i) {
    uint64_t end = i + 1;
    while (end < count && targets[end].object == targets[i].object) ++end;
    return end;
}

/* Combines the keys of the run of targets from `i` to `end`, which name one
 * map, in the first one's hold. */
static void atomic_group_merge(wf_atomic_target *targets, uint64_t i, uint64_t end) {
    wf_cmap_holding *primary = targets[i].hold;
    for (uint64_t j = i + 1; j < end; ++j) {
        wf_cmap_holding *secondary = targets[j].hold;
        uint64_t first = primary->count;
        wf_cmap_held *keys = held_keys(secondary);
        for (uint64_t k = 0; k < secondary->count; ++k)
            wf_cmap_hold_key(primary, keys[k].key, keys[k].length);
        primary->wants |= secondary->wants;
        primary->read &= secondary->read;
        /* Before take, user is NULL: release only preparatory scratch,
         * never acquired entries, so no tag metadata is consumed. */
        wf_cmap_hold_release(table_user(secondary->map), secondary, 0, 0, 0);
        secondary->primary = primary;
        secondary->first = first;
    }
}

/* Takes the sorted group's objects, each once, from the first the statement
 * does not hold yet, or answers 1 when it is to suspend with those it holds.
 * `first` says that it held nothing before this group. */
static int atomic_group_take(wf_atomic_target *targets, uint64_t count, int first, void *frame) {
    atomic_group_sort(targets, count);
    for (uint64_t i = 0, end; i < count; i = end) {
        wf_atomic_target *target = &targets[i];
        end = atomic_group_run(targets, count, i);
        if (target->step == TARGET_TAKEN)
            continue;
        int alone = first && i == 0;
        if (target->hold != NULL) {
            if (target->step == TARGET_NEW) {
                atomic_group_merge(targets, i, end);
                target->step = TARGET_MERGED;
            }
            if (wf__table_hold_take(target->hold, alone ? WF_TABLE_FIRST : 0, frame))
                return 1;
        } else if (alone ? wf__shared_acquire(target->object, 1, frame)
                         : wf__shared_take(target->object, 1, frame)) {
            return 1;
        }
        target->step = TARGET_TAKEN;
    }
    return 0;
}

int wf__atomic_group_take(void *record, uint64_t count, void *frame) {
    return atomic_group_take(record, count, 0, frame);
}

/* The statement's first group, which holds nothing before it: its first
 * ordinary object is acquired as a statement of one object is, so a guard's
 * reservation refuses it and it parks with nothing held. Holding that
 * object, it takes the others, which follow it in identity order, as an
 * earlier object's holder, whom a reservation admits. */
int wf__atomic_group_acquire(void *record, uint64_t count, void *frame) {
    return atomic_group_take(record, count, 1, frame);
}

void wf__atomic_group_release(void *record, uint64_t count, uint64_t tag_offset,
                              uint32_t tag_width, uint64_t none_tag) {
    wf_atomic_target *targets = record;
    while (count != 0) {
        uint64_t first = count - 1;
        while (first != 0 && targets[first - 1].object == targets[count - 1].object) --first;
        /* An object several targets name is written if any may write it;
         * one none may write starts no sweep of its watches. */
        uint32_t wrote = 0;
        for (uint64_t i = first; i < count; ++i) wrote |= targets[i].wrote;
        if (targets[first].hold != NULL)
            hold_release(targets[first].hold, wrote != 0, tag_offset, tag_width, none_tag);
        else if (wrote)
            wf__shared_unlock(targets[first].object, 1);
        else
            wf__shared_unlock_unwritten(targets[first].object, 1);
        count = first;
    }
}
