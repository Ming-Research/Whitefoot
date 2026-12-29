/* The runtime's concurrent map: a hash index from 64-bit keys to 64-bit
 * values that many threads read and change at once. A change to a key runs
 * once with that key's entry held exclusively; a read takes no lock and
 * copies the value out. Its design and the measurements that chose it are in
 * research/investigations/concurrent-map/DESIGN.md.
 *
 * Keys lie in [1, 2^62 - 2]. Every operation goes through a user, which one
 * thread holds at a time from wf_cmap_enter to wf_cmap_leave.
 */
#ifndef WF_CONCURRENT_MAP_H
#define WF_CONCURRENT_MAP_H

#include <stdint.h>

typedef struct wf_cmap wf_cmap;
typedef struct wf_cmap_user wf_cmap_user;

/* Users a map can have at once. */
#define WF_CMAP_MAX_USERS 128

/* A map sized for capacity keys, or a small default when capacity is zero. */
wf_cmap *wf_cmap_create(uint64_t capacity);
/* Frees the map and its nodes; it has no users left. The caller must first
 * drain any slots whose payloads need releasing. */
void wf_cmap_destroy(wf_cmap *map);
/* A user of map for the calling thread; NULL when map already has
 * WF_CMAP_MAX_USERS. */
wf_cmap_user *wf_cmap_enter(wf_cmap *map);
void wf_cmap_leave(wf_cmap_user *user);
/* 1 and the value when key is present, else 0. */
int wf_cmap_get(wf_cmap_user *user, uint64_t key, uint64_t *value);
/* Inserts or replaces; 1 when key was absent. */
int wf_cmap_insert(wf_cmap_user *user, uint64_t key, uint64_t value);
/* 1 when key was present and is now removed. */
int wf_cmap_remove(wf_cmap_user *user, uint64_t key);
/* Runs edit once on key's value with its entry held exclusively; 1 when key
 * was present, 0 without running edit otherwise. */
int wf_cmap_update(wf_cmap_user *user, uint64_t key, void (*edit)(uint64_t *value, void *env), void *env);

/* A map of entries sized for capacity keys: byte-string keys of any length,
 * each with a slot of slot_size bytes aligned to slot_align, at most 16, that
 * the caller fills. A keyed statement locks one entry, or reads it beside
 * other readers; a statement over the map holds every entry, or a hold of
 * the entries whose keys it was given. */
wf_cmap *wf_cmap_create_entries(uint64_t slot_size, uint64_t slot_align, uint64_t capacity);
/* The user numbered index, below WF_CMAP_MAX_USERS, which one thread holds
 * at a time; a runtime numbers its threads and never leaves. */
wf_cmap_user *wf_cmap_user_at(wf_cmap *map, unsigned index);

/* A statement's record of one entry, which it keeps in its frame until the
 * unlock. `stage` is zero before the statement asks for the entry. A take
 * that waits too long answers NULL: the statement then suspends with
 * `frame`, holding what it held before, and calls again with the same record
 * when it resumes, on whichever thread, with that thread's user. */
typedef struct {
    uint32_t stage;
    uint8_t fresh;
    uint8_t upgraded; /* the statement holds the whole map to lock it */
    uint8_t reads;    /* the statement only reads it, beside other readers */
    void *cell;
    void *table;
    wf_cmap_user *marked; /* the user it entered the map as, or NULL */
} wf_cmap_entry;

/* Locks key's entry, creating it when absent, and returns its slot's address;
 * entry->fresh is 1 when the entry was created, its slot filled with zeros.
 * With held set, the caller holds the whole map. */
void *wf_cmap_lock_entry(wf_cmap_user *user, const unsigned char *key, uint64_t length, int held,
                         wf_cmap_entry *entry, void *frame);
/* Locks only a present key. An absent key returns the immutable shared None
 * slot and records cell == NULL; unlock must receive present == 0 then.
 * stable_absence holds the map whole and rechecks an absence until release.
 * held has the same contract as wf_cmap_lock_entry. */
void *wf_cmap_lock_present_entry(wf_cmap_user *user, const unsigned char *key, uint64_t length, int held,
                                 int stable_absence, wf_cmap_entry *entry, void *frame);
/* Unlocks the entry: kept when present, else removed with its slot, which
 * then holds nothing to release. */
void wf_cmap_unlock_entry(wf_cmap_user *user, wf_cmap_entry *entry, int present);
/* For a keyed statement whose block only reads its entry: the slot of key's
 * entry, read beside other such statements and no writer, or a slot of
 * zeros no statement writes when the key is absent; wf_cmap_unread_entry
 * ends the read. */
const void *wf_cmap_read_entry(wf_cmap_user *user, const unsigned char *key, uint64_t length, int held,
                               int stable_absence, wf_cmap_entry *entry, void *frame);
void wf_cmap_unread_entry(wf_cmap_user *user, wf_cmap_entry *entry);
/* Holds every entry of the map, waiting out keyed statements under way;
 * statements over the whole map hold it in the order they asked. Answers 0
 * once it holds the map, and 1 when the statement is to suspend and to call
 * again; *stage is zero before the first call. While a statement holds it,
 * wf_cmap_holds_whole answers nonzero to it, and it locks the entries it
 * names as one holding the whole map does. */
int wf_cmap_hold(wf_cmap_user *user, uint32_t *stage, void *frame);
void wf_cmap_unhold(wf_cmap_user *user);
int wf_cmap_holds_whole(const wf_cmap *map);

/* A key set: distinct byte-string keys in the order each was first
 * inserted. `len` is the number of keys; `store` is the set's memory, NULL
 * while it has none, taken from the includer's host. */
typedef struct wf_key_set {
    uint64_t len;
    void *store;
} wf_key_set;

/* An empty set with room for capacity keys. */
void wf_cmap_key_set_new(wf_key_set *set, uint64_t capacity);
/* The pool-granted bytes of its item/index store and byte arena, including
 * capacity not occupied by a key. A storeless set retains zero bytes. */
uint64_t wf_cmap_key_set_bytes(const wf_key_set *set);
/* The index of key in the set: that of its first insertion when the set
 * has it, else len, after appending it. */
uint64_t wf_cmap_key_set_insert(wf_key_set *set, const unsigned char *key, uint64_t length);
/* The bytes of the key at index, below len; they stay where they are until
 * the set next changes. */
const unsigned char *wf_cmap_key_set_key(const wf_key_set *set, uint64_t index, uint64_t *length);
/* Gives all the set's grants back, leaving it empty; or gives back the
 * memory of a set whose `store` alone is at hand, NULL for none. When the
 * includer keeps spares (WF_CMAP_SPARE_KEYS), a small set's memory stays as
 * the calling thread's spare instead, for its next set; the heap reading
 * records either as the same release of the set's granted bytes. Only tests
 * give a spare back (wf_cmap_key_set_drop_spare): a runtime thread keeps its
 * one bounded spare until the process ends, and one that exits leaves it
 * unreturned, already outside the reading. */
void wf_cmap_key_set_release(wf_key_set *set);
void wf_cmap_key_set_free_store(void *store);
void wf_cmap_key_set_drop_spare(void);

/* A hold of several entries of one map, which a statement keeps in its own
 * frame from wf_cmap_hold_begin to wf_cmap_hold_release, so that one
 * statement may hold entries of several maps, and of several header
 * bindings of one map, at once. Each key added has a position, counted from
 * zero in the order of addition; repeated keys share one entry.
 *
 * One added key: its bytes, which stay as they are until the hold is taken;
 * its tag; its locked cell and slot, the cell kept only by the first of
 * equal keys, its leader; `rank`, which in the record at index i names the
 * position of the key that is i-th in the hold's lock order, by tag, then
 * by bytes, a proper prefix first; whether its entry was created for the hold; and
 * whether it leads its run of equal keys. */
typedef struct {
    const unsigned char *key;
    uint64_t length;
    uint64_t tag;
    void *cell;
    void *slot;
    uint64_t rank;
    uint32_t fresh;
    uint32_t leads;
} wf_cmap_held;

/* Keys a hold keeps in itself before it takes memory from the host. */
#define WF_CMAP_HOLD_INLINE 4

typedef struct wf_cmap_holding {
    wf_cmap *map;
    /* The user that took it, NULL until it is taken: the one it entered the
     * map as when it holds entries alone. */
    wf_cmap_user *user;
    /* The added keys: NULL while they fit in inline_keys, else host memory
     * of room keys, given back at the release. */
    wf_cmap_held *keys;
    uint64_t count;
    uint64_t room;
    /* The table its cells were locked in. */
    void *table;
    /* The map's generation when it was taken (wf_cmap_swap). */
    uint32_t generation;
    /* How the added keys stand: increasing, nondecreasing, or neither. */
    uint8_t order;
    /* It was asked to hold the whole map. */
    uint8_t wants;
    /* It holds the whole map, having taken it itself. */
    uint8_t whole;
    /* The map was held whole before it was taken. */
    uint8_t held;
    /* A merged target forwards its positions into the primary hold. */
    struct wf_cmap_holding *primary;
    uint64_t first;
    uint32_t read;
    /* How far its take has come, zero before and after. */
    uint32_t stage;
    wf_cmap_held inline_keys[WF_CMAP_HOLD_INLINE];
} wf_cmap_holding;

/* Selects a key under the map's whole hold. A read returns NULL for an
 * absent key; a write materializes None under that hold, which must not be
 * a read-only one: a request to write under it stops the program, since its
 * release unlocks no cell the write would lock. */
void *wf_cmap_held_entry(wf_cmap *map, const unsigned char *key, uint64_t length, int write);
/* Begins an empty hold of map's entries. */
void wf_cmap_hold_begin(wf_cmap_holding *hold, wf_cmap *map);
/* Asks the hold, before it is taken, to hold the whole map: the take waits
 * out every statement holding entries of the map and every whole hold
 * before it, as wf_cmap_hold does, keeps new ones out until the release,
 * and locks the added keys' entries under that hold; with no key added it
 * holds the map only, as a statement that counts the map does. */
void wf_cmap_hold_whole(wf_cmap_holding *hold);
/* Adds one key, or every key of a set in the set's order, and answers the
 * position of the key, or of the set's first key, the set's key i being at
 * that position plus i. The set stays as it is until the hold is taken. */
uint64_t wf_cmap_hold_key(wf_cmap_holding *hold, const unsigned char *key, uint64_t length);
uint64_t wf_cmap_hold_keys(wf_cmap_holding *hold, const wf_key_set *set);
/* Holds the entries of the added keys together, creating the absent ones,
 * for a statement that reaches no other entry of the map: their cells are
 * locked in increasing order of the keys' tags, then of their bytes, a
 * proper prefix first, without repeats, the order every hold uses, so two holds never wait for each other in a cycle. When
 * it would wait past its patience, meets a cell it holds itself, which two
 * of its keys of one hash make it do, or finds the table full, it gives
 * everything back and holds the whole map instead, as wf_cmap_hold does,
 * setting hold->whole; when the statement already holds the whole map, it
 * locks the entries under that hold. Answers 0 once taken, and 1 when the
 * statement is to suspend, holding nothing of this map but perhaps its
 * closed gate, and to call again. */
int wf_cmap_hold_take(wf_cmap_user *user, wf_cmap_holding *hold, void *frame);
/* The slot of the key added at position, below the count added. */
void *wf_cmap_hold_slot(const wf_cmap_holding *hold, uint64_t position);
/* Releases what wf_cmap_hold_take holds: each entry kept when its slot's
 * tag, the tag_width bytes (1, 2, 4 or 8) at tag_offset, differs from
 * none_tag, else removed with its slot; then the whole map when the hold
 * took it. A hold never taken only gives its memory back. Either way the
 * hold is empty after. Entries held when the map's entries were swapped
 * went with the other map and are left as they are. Whether the statement
 * wrote the map is its caller's to know: the hold does not see a write
 * below an entry it only looked up. */
void wf_cmap_hold_release(wf_cmap_user *user, wf_cmap_holding *hold, uint64_t tag_offset, uint32_t tag_width,
                          uint64_t none_tag);

/* Says where in a slot its tag lies, `width` bytes at `offset` (1, 2, 4 or
 * 8), and which value is None, as the exclusive operations below read it. */
void wf_cmap_set_tag(wf_cmap *map, uint64_t offset, uint32_t width, uint64_t none_tag);
/* How long an exclusive write's reference lasts and which earlier ones have
 * ended. KEEP: the reference may be used after the statement that selects
 * it. PASSED: no reference an earlier access of the running statement
 * selected without KEEP is in use. UNKEPT, only with PASSED: no reference
 * selected with KEEP may be used again either. */
enum { WF_CMAP_OWN_KEEP = 1, WF_CMAP_OWN_PASSED = 2, WF_CMAP_OWN_UNKEPT = 4 };
/* Selects key's entry to be written, making it None when absent, in a map
 * no other context reaches meanwhile, or that the caller's statement holds
 * whole for writing. The slot stays where it is while other keys are
 * written and the index grows. An entry left None is removed by a later
 * call that `access` lets reclaim it, or by wf_cmap_settle, a swap, a clear
 * or the release of the whole hold. */
void *wf_cmap_own_entry(wf_cmap *map, const unsigned char *key, uint64_t length, uint32_t access);
/* The same for every key of a set; wf_cmap_held_entry then finds each. */
void wf_cmap_own_entries(wf_cmap *map, const wf_key_set *set, uint32_t access);
/* Removes every entry an exclusive write left None, before the map becomes
 * one that keyed statements may reach. No reference to an entry is used
 * after. */
void wf_cmap_settle(wf_cmap *map);
/* A new map of map's layout with map's entries, map being left empty where
 * it is. */
wf_cmap *wf_cmap_take_contents(wf_cmap *map);

/* Exchanges the entries of two maps of one slot layout, with their counts,
 * tables and memory, while each map keeps its identity: its gate, its whole
 * holds' lock, its users and their marks, and the includer's members. No
 * other statement may be inside either map: the caller holds a's whole
 * map, or neither map is shared. A hold holding either map whole has its
 * entries settled first, each slot's tag read as wf_cmap_hold_release reads
 * it. */
void wf_cmap_swap(wf_cmap *a, wf_cmap *b, uint64_t tag_offset, uint32_t tag_width, uint64_t none_tag);

/* The number of entries, exact while the map is held or has no users; a
 * hold's own entries count as they stood when it was taken. */
uint64_t wf_cmap_count(wf_cmap *map);
/* The count for a statement holding the map whole: the entries of its hold
 * counted as they stand now, each slot's tag read as wf_cmap_hold_release
 * reads it. */
uint64_t wf_cmap_count_held(wf_cmap *map, uint64_t tag_offset, uint32_t tag_width, uint64_t none_tag);
/* One step of a scan [SHARE-1] by a statement holding the map whole, or
 * reading it whole: inserts into set, in increasing order of position and
 * then of bytes, every key whose slot is present, read by its tag as
 * wf_cmap_hold_release reads it, and whose position, its tag times the
 * golden ratio, lies in [cursor, the answer), the answer being 0 when the
 * step reaches the last position. An empty map ends the scan at once. The
 * step's homes run from cursor's to the table's end when count is at least
 * live, without a key bound, and otherwise up to about count keys later or
 * about count * 10 * capacity / live cells later, capped at the capacity, so
 * sparse tables get a proportionally larger cell budget; zero count means
 * ten. It writes nothing of the map or any hold, so statements reading the
 * map whole may scan it at once. */
uint64_t wf_cmap_scan(wf_cmap *map, uint64_t cursor, uint64_t count, wf_key_set *set, uint64_t tag_offset,
                      uint32_t tag_width, uint64_t none_tag);
/* The byte-bounded scan under the same whole-map hold: the return value
 * is Next's cursor when *needs is 0, or Needs' exact peak growth when it
 * is 1. Admission includes whole positions, store/arena growth and scratch. */
uint64_t wf_cmap_scan_within(wf_cmap *map, uint64_t cursor, uint64_t count, uint64_t limit,
                             wf_key_set *set, uint32_t *needs, uint64_t tag_offset,
                             uint32_t tag_width, uint64_t none_tag);

/* Empties a map its caller's hold holds whole, as wf_cmap_swap with a new
 * empty map of its layout would, and keeps that map, now holding the old
 * entries, for the caller to release once the hold is given up:
 * wf_cmap_take_cleared, before the hold's release, answers the maps
 * cleared under it, and wf_cmap_release_cleared, after, runs each one's
 * release on it, which drains and frees it. */
void wf_cmap_clear(wf_cmap *map, uint64_t tag_offset, uint32_t tag_width, uint64_t none_tag,
                   void (*release)(void *));
wf_cmap *wf_cmap_take_cleared(wf_cmap *map);
void wf_cmap_release_cleared(wf_cmap *cleared);

/* Tries the map's short lock, detaches its spare cells and unprotected
 * retired tables, then frees them after unlocking and returns their
 * counted heap bytes, including table headers. A closed whole-map gate
 * protects all retired tables; otherwise a matching publication protects
 * while its entry user is active, or unconditionally for a word-map user.
 * Returns 0 at once when the lock is busy, or when nothing is reclaimable.
 * It changes no entry, waits for no holder, helps no move, and needs
 * neither a user nor a whole hold. */
uint64_t wf_cmap_release_reserve(wf_cmap *map);

/* With no users left: the slot of an entry not yet drained, whose value the
 * caller releases before calling again, or NULL once every entry has been. */
void *wf_cmap_drain(wf_cmap *map);

#endif
