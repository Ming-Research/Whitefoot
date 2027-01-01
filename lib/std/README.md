# The Whitefoot standard library

This directory is the standard library package the compiler carries from its
own build [MOD-10]: its graph `modules.wfg`, one directory per module, and
each module's `module.wfm` interface and implementation records. A program
names a module `std::<path>`; a module program lists it in the graph row of
each module that names it, and a source bundle may name any of them. A check
reads a library module only when it names it. Editing these records means
rebuilding the compiler.

The host modules `std::time`, `std::io`, `std::text`, `std::fs`, `std::net`
and `std::process` declare the host types and functions whose definitions the
build supplies; the specification states their interface text [PRE-2]. The
container modules below, under `std::collections`, are ordinary Whitefoot
modules checked like any other; their interfaces are their documentation.

## Collections

| Module | Operations and boundary |
| --- | --- |
| [`std::collections::vector`](collections/vector/module.wfm) | Reserve, growing append, indexed insertion/removal, and ordered consumption over `Box<Slots<T>>`. |
| [`std::collections::deque`](collections/deque/module.wfm) | Reference-taking endpoints, logical visitation and drain over `Box<Ring<T>>`; explicit consuming rebase produces a new backing. No automatic endpoint growth or zero-copy two-span interface. |
| [`std::collections::slab`](collections/slab/module.wfm) | Explicit reserve growth within a bounded backing, lazily materialized slots, generation handles, borrowed lookup/edit, reuse, expiry, exhaustion returning the offered owner, and explicit consumption. Handles are relative to the supplied slab. |
| [`std::collections::hash_map`](collections/hash_map/module.wfm) | Generic owning keys and values with supplied hash/equality, growing insertion, shrinking removal, borrowed lookup/edit, rehash, resumable bounded scan, and explicit consumption. No stable bucket index or payload address. |
| [`std::collections::priority_queue`](collections/priority_queue/module.wfm) | Growing boxed binary heap with supplied comparison, proved-nonempty borrowed peek and owning pop/replacement, bottom-up heapify, ordered drain, and explicit final consumption. Indexed operations additionally report resident positions and support arbitrary-position removal/replacement. |
| [`std::collections::ordered_map`](collections/ordered_map/module.wfm) | Owning B-tree with supplied ordering, insertion/replacement, complete deletion and rebalancing, borrowed lookup/edit, ordered and bounded-range visitation, positioned cursors that step either way and report their rank, and explicit consumption. The tree itself is private. |

The caller-selected capacity ceiling bounds backing growth, or logical entries
for the fixed-node ordered map. See [the language manual](../../docs/manual/README.md)
for the contracts and [the container investigation](../../research/investigations/containers-and-resources/X1-LIBRARY.md)
for comparison evidence and remaining interface limits. These evolving libraries
do not claim native parity for every operation.

`slab_new` chooses an initial backing capacity within the type's ceiling.
`slab_reserve` returns `Ok` after ensuring at least `capacity` reserved slots,
including a no-op when the backing already suffices, or `Err` without mutation
when `capacity` exceeds the ceiling. Existing cells retain
their indices, generations, occupancy and payloads, so handles still select the
same values after growth. The free-list end marker is the ceiling rather than
the initial capacity, so reuse can still reach every newly reserved slot.
Growth may relocate the backing; it preserves handles rather than payload
addresses, and ordinary reference validity prevents references into the cells
from surviving it. `slab_insert` keeps the current capacity and returns the
offered owner when no reusable or reserved slot remains. Capacity refusal is
not an allocation-failure outcome.

`SlabVisit` and `SlabEdit` lend a payload only after checking its handle's
index, generation and occupancy. `slab_visit` supplies a read-only value;
`slab_edit` permits its member to write the payload and return ordinary owned
data while preserving the outer storage length and capacity. Missing or stale
handles return `Err` without calling the member. Neither operation returns a
reference or authenticates a different Slab. The edit environment must be
disjoint from the Slab's cells under the ordinary effect-path rules.

`HashMap<K, V, ceiling>` uses a `HashMapKey` binding for hash and equality.
`hash_map_len` and `hash_map_capacity` report its logical length and usable
capacity. `hash_map_put` returns `HashMapInserted` or `HashMapReturned`, whose
fields are `reason` and `pair`: `HashMapReplaced` returns the old complete pair
after installing the offered pair, and `HashMapFull` returns the offered pair.
`hash_map_try_put` keeps the current capacity. The bucket count is zero or a
power of two, and capacity counts the pairs a map holds before it rebuilds:
three quarters of its buckets, rounded up, and at most the ceiling, which
bounds the pairs a map holds. `hash_map_put` first rebuilds a map whose
capacity is below its ceiling once its filled buckets and the buckets removals
vacated number its capacity or more: at the same bucket count when fewer than
half its capacity, rounded down, are filled, and otherwise from zero buckets to
two or at twice its buckets; a map whose capacity has reached its ceiling is
not rebuilt, so its vacated buckets remain until `hash_map_rehash` or a
shrinking removal.
`hash_map_reserve` is a no-op at or below current capacity and refuses requests
above the ceiling; `hash_map_rehash` rebuilds at the same bucket count.
`hash_map_scan` resumes from a cursor and lends the pairs homed in at most
`limit` buckets per call, `limit` at least one: zero starts a pass and ends it,
a pair present throughout a pass is lent at least once whatever happens between
calls, a pair may be lent again after the map changes, and a pass over an
unchanged map lends each pair once. Keys that share a home or crowd adjacent
homes lengthen a call, so a call can lend more than `limit` pairs. Capacity
refusal is not an allocation-failure outcome.

`hash_map_lookup` and `hash_map_each` borrow stored pairs for callbacks.
`hash_map_edit` permits its callback to change the value while reading the key,
and the callback can return ordinary owned data. `hash_map_remove` returns the
removed owned pair. After a successful removal, a map with no pair left
releases its backing; otherwise it shrinks when eight times its remaining
length is below its bucket count, into the least power of two that is at least
eight buckets and four buckets per pair. Removing an absent key changes
nothing. A shrinking removal clears vacated buckets, allocates a second backing,
moves every remaining pair and calls its hash callback, and releases the old
backing before returning. This applies to a map reserved to its ceiling too,
so later insertions may grow it again. Supply a `HashMapConsume` binding to `hash_map_free` and
`hash_map_pair_consume` to consume every key and value, including `nodrop`
owners. Hash/equality consistency determines ordinary map contents; ownership
and bounded probing do not assume those laws. Neither iteration order nor
stable indices are promised.

`PriorityQueue<T, ceiling>` starts empty at zero capacity. A `PriorityOrder<T, E>`
binding compares borrowed elements using a borrowed environment; a negative
comparison puts the left element first. `priority_queue_push` grows from zero
to one, then doubles or saturates at the ceiling, and returns the offered owner
in `Err` when the length has reached that ceiling. `priority_queue_reserve`
takes a caller-proved total within the ceiling. `priority_queue_len` publishes
the relation used to prove nonemptiness for callback-based `priority_queue_peek`,
owning `priority_queue_pop`, and `priority_queue_replace_top`.

`priority_queue_heapify` consumes an initialized `Box<Slots<T>>` and builds the
heap bottom-up in O(n), without allocating. `priority_queue_drain` consumes in
pop order in O(n log n) while retaining capacity; `priority_queue_free` consumes
in reverse physical-slot order in O(n) and releases the backing. Both accept
explicit consuming callbacks for arbitrary elements, including `nodrop` owners.
Ordering requires a consistent comparator and environment, but bounded sift
progress and ownership preservation hold for every returning comparator. Equal
priorities have no stability guarantee, and no operation promises stable slot
identity or an escaping reference.

The indexed operations use the same `PriorityQueue<T, ceiling>` and shared
sifts. `priority_queue_push_indexed` and `priority_queue_heapify_indexed` have
the ordinary ownership outcomes and additionally report initial placements
and every exchanged resident position. `priority_queue_remove_at_indexed`
returns the selected owner and repairs the entry installed from the end;
`priority_queue_replace_at_indexed` exchanges an offered owner at the selected
position, returns the old owner and repairs in either direction. Both require
`index < queue.storage.inner.len`. `priority_queue_peek_at` lends an entry at
that same proved bound so a caller can validate its identity before mutation.

Each indexed mutation accepts `order_env` and `position_env` separately. Its
generic arguments are a `PriorityOrder` binding, the position-environment
type, a function-kind `placed` argument, and the ceiling. The callback has
`fn placed(env: &P, value: &T, index: u64) -> result: unit reads(value), writes(env)`;
it receives only entries still resident in the heap. The caller separately
retires a removed or replaced identity's membership. Position state must be
disjoint from the queue and comparator state. A handle-based consumer must
validate the current position and complete handle; a saved index is neither
stable identity nor a standing bounds proof. Correct ordering and reverse
metadata depend on the supplied behaviors, while heap bounds and bounded sift
progress do not assume their logical laws.
Reports are sequential, with the first update visible to the second callback.
A faithful reporter restores the complete reverse map by operation return.
While reverse metadata is live, the caller uses indexed mutations throughout;
plain mutations on this same queue type do not maintain that metadata. The
library checks each supplied position's bound, while the application owns the
entry-identity and membership protocol.

Plain operations retain their existing public signatures and use the shared
sifts with a no-op reporter. The owner selected sharing on maintenance grounds
from the [matched comparison](../../research/experiments/container-representation/indexed-library/RESULTS.md#measured-result): indexed cells stay within control
variation, and the plain path shows no repeatable material regression.
The measured plain code erases the no-op calls. A remaining single-cohort
possible benefit is not a proven speedup, and the result establishes no native
parity. The [trial](../../research/investigations/containers-and-resources/X1-LIBRARY.md#indexed-composite-trial)
records the exact operation and comparison boundaries.

`OrderedMap<K, V, ceiling>` uses an `OrderedKey` binding whose borrowed
environment and keys determine a negative, zero, or positive comparison.
`ordered_map_put` returns `OrderedInserted` or `OrderedReturned`: an
`OrderedReplaced` reason returns the old complete pair, and `OrderedFull`
returns the offered pair unchanged. Replacement remains available at the
logical ceiling. The empty map allocates no nodes; split promotion grows the
tree, and deletion releases merged nodes and contracts the root.

`ordered_map_lookup` and `ordered_map_edit` use callbacks returning arbitrary
owned results, with only the value writable during editing. `ordered_map_each`
visits every pair in order; `ordered_map_range` visits the half-open interval
`[lower, upper)`. An `OrderedCursor` is an owned position the caller keeps
and hands back with the map: `ordered_map_first` and `ordered_map_last` place
one at either end, and `ordered_map_seek` at the first pair at or after
(`OrderedAtLeast`) or after (`OrderedAbove`) a probe, or the last at or before
(`OrderedAtMost`) or before (`OrderedBelow`) it, ordered by a caller function
that may be the map's own comparison; `ordered_map_step` moves it one pair
`OrderedForward` or `OrderedBackward`, `ordered_map_read` lends its pair to
a callback, and `ordered_map_rank` counts the pairs before it by summing whole
subtrees, not by stepping. The loop stays in the caller, which can stop at any pair, lend one
pair to several callbacks, or walk two maps together. An insertion or removal
makes earlier cursors read nothing, rank nothing and refuse to step; editing a value or
replacing a present key does not. `ordered_map_remove` returns the owned pair. Supply a consuming
callback to `ordered_map_free` for all remaining keys and values, including
`nodrop` owners. Comparison consistency determines sorted semantics; progress
and ownership do not depend on it. The implementation uses fanout 16 and
bundles each separator with its right child link. The
[matched comparison](../../research/experiments/container-representation/ordered-library/RESULTS.md)
includes C matching the original source, a direct C B-tree and native AVL;
wide-pair transfers and reserved storage costs remain. Both single-descent
insertion trials failed their replacement-cost criteria. The owner adopted
this implementation as the reusable measured baseline, with no default representation
or native parity claim. The
[ordered-map trial](../../research/investigations/containers-and-resources/X1-LIBRARY.md#ordered-map-trial-at-v068)
records the source and representation choices.

From the repository root, after building `whitefootc`:

```sh
compiler/target/gate/whitefootc tests/programs/containers/grow-vector-program.wf -o /tmp/whitefoot-grow-vector
```

The callers and shared allocation observer stay in `tests/programs/containers/`;
each caller names the modules it uses through an alias header.
The Slab caller also bundles `slab-membership-program.wf`, which exercises weak
indexes and a retained-membership protocol over one object. The separate
`indexed-store.wf` and `indexed-membership-program.wf` bundle composes Slab,
HashMap and PriorityQueue for multiple live objects under both policies,
including reverse-position repair, expiry/reuse and complete owning cleanup.
Its checked handle protocol supplies neither independent retention tickets nor
unforgeable membership or surviving references. The ordinary Rust corpus tests
build these callers, execute sequential and parallel outputs, and check the
exact release ledger. They run
through canonical `make check`; there is no separate library test stage or
Makefile. Research experiments remain explicitly invoked outside that gate.

## Float and integer text

[`std::float_text`](float_text/module.wfm) reads text as `f64` or as an
[80-bit extended number](#80-bit-extended-numbers) and writes both and `i64`
into caller-owned byte windows in Whitefoot. It uses
no heap allocation or host calls. The interface records carry the contract of
each operation. A write takes `destination`, `start` and `end` with
`start <= end <= destination^.len`, writes only inside `[start, end)`, and
returns the index after the last byte written, or `WriteTooSmall` (for the
extended number `FixedTooSmall`) carrying the length the text needs, leaving
the window unchanged.

| Operation | Contract |
| --- | --- |
| `i64_write` | The shortest decimal text of the integer, with a leading `-` for a negative value; at most `integer_text_max` bytes. |
| `digits_write` | Lays out a `FloatDigits` with `precision` (1 to 17) in the `%g` style: fixed notation when the decimal exponent is at least -4 and below the precision, otherwise `d.ddde+XX` with at least two exponent digits; trailing zeros are dropped; at most `float_text_max` bytes. |
| `f64_read` | Reads a decimal number that fills the whole window and returns the correctly rounded `f64` (ties to even), `ReadSyntax`, or `ReadOverflow` and `ReadUnderflow` carrying the infinity or zero the value rounds to. |
| `f64_shortest` | The fewest decimal digits that read back as the same `f64` (the nearest such digits, then the even one), or `NonFinite` for an infinity or NaN. |
| `f64_significant` | The value correctly rounded to a given count (1 to 17) of significant digits. |
| `extended_read` | Reads the whole window as C's `strtold` does, decimal or hexadecimal or `inf`, `infinity` or `nan` in any case, and returns the correctly rounded number (ties to even), or the same three errors as `f64_read`. A leading space and a NaN payload are `ReadSyntax`. |
| `extended_write_fixed` | C's `%.{places}Lf` text for 0 to 16,445 places, rounded from the exact value with ties to even; at most `extended_text_max` bytes. `FixedNotFinite` reports an infinity or NaN. |

Both digit selectors return `Infinite(negative: ...)` for infinities and
`NotANumber()` for every NaN. The caller chooses their spelling. For a finite
value, pass the selected digits to `digits_write`. Use precision 17 for the
shortest digits or the requested precision for significant digits. The
layout step does not round the digits again.

## 80-bit extended numbers

[`std::extended`](extended/module.wfm) computes in the x87 80-bit extended
format, C's `long double` on x86-64 Linux, with integer operations alone, so
its results are the same on every target. They have x87's bits, with one
difference: there is one NaN, where x87's have a sign and a payload.

| Operation | Contract |
| --- | --- |
| `extended_from_i64` | The integer's value, always exact. |
| `extended_add`, `extended_subtract`, `extended_multiply`, `extended_divide` | The exact result rounded once to nearest, ties to even. Zeros, infinities and invalid operands give what x87 gives with its exceptions masked. |
| `extended_ceiling` | The least integral number at or above the value; a value above -1 and below zero gives negative zero. |
| `extended_to_i64` | The value with its fraction dropped, or `None` for NaN, an infinity and a value outside `i64`. |
| `extended_round` | A magnitude of up to 128 bits and a note of anything below them, rounded once to the format. |
| `significand_rounds_up` | Whether dropped bits round the kept ones up, to nearest with ties to even: the decision `extended_round` makes, for rounding to another format. |
| `extended_zero`, `extended_infinity`, `extended_nan` | The zero or infinity of a sign, and the NaN. |

Its text is in `std::float_text`. This gives whole milliseconds, rounded up,
for a number of seconds, as `extended_to_i64`'s result:

```whitefoot
let thousand = extended_from_i64(value: 1000_i64);
let product = extended_multiply(left: seconds, right: thousand);
let whole = extended_ceiling(value: product);
let milliseconds = extended_to_i64(value: whole);
```
