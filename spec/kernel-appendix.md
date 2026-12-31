# Kernel Specification Appendices

## A. Prelude

This appendix owns the prelude: the nominals, constructors, built-in bounds and functions every module receives.

[PRE-1] The prelude contributes ordinary nominal, constructor, built-in-bound and function declarations to every module. Their source visibility, collisions, typing, ownership and calls are the ordinary rules; an entry's prelude origin supplies only its deterministic diagnostic ordinal [TYPE-6, DIAG-1].

These compiler-owned declaration records are language-defined declaration data, not writer source records [PROG-2], and the compiler validates each complete record against this rule.

The prelude's opaque structs [TYPE-2] are the five storage shapes and the cell `Box` [TYPE-12], built by the construction rows [OP-13], the shared-object handles `Shared` and `SharedRead`, the frozen-object handle `Frozen`, the concurrent hash map `ConcurrentHashMap`, the key set `KeySet` and the `Entries` a reference over a key set names, and the decision-cell handle `DecisionCell`, each defined below. An opaque struct is not const-eligible [CONST-2]; its capability modifier and the ordinary ownership closure are exactly [OWN-1, PROV-6]. Their declarations are:

```
opaque struct Array<T, const n: u64> {
  readonly len: u64;
}

opaque nocopy struct Slots<T, const n: u64> {
  readonly len: u64;
  readonly cap: u64;
}

opaque nocopy struct Ring<T, const n: u64> {
  readonly len: u64;
  readonly cap: u64;
  readonly head: u64;
}

opaque nocopy struct Segments<T> {
  readonly len: u64;
}

opaque nocopy struct Paged<T> {
  readonly len: u64;
  readonly cap: u64;
}

opaque nocopy struct Box<T> {
  inner: T;
}

opaque nocopy struct Shared<T> {
}

opaque nocopy struct SharedRead<T: drop> {
}

opaque nocopy struct Frozen<T: drop> {
  readonly inner: T;
}

opaque nocopy struct ConcurrentHashMap<V: drop> {
}

opaque nocopy struct KeySet {
  readonly len: u64;
  readonly bytes: u64;
}

opaque nocopy struct Entries<V: drop> {
  readonly len: u64;
}

opaque nocopy struct DecisionCell {
}
```

The complete enum declarations are:

```
enum Bool {
  True();
  False();
}

enum Option<T> {
  None();
  Some(value: T);
}

enum Result<T, E> {
  Ok(value: T);
  Err(error: E);
}

enum Overflow {
  Overflow();
}

enum DivError {
  DivideByZero();
  DivOverflow();
}

enum NarrowError {
  NarrowError();
}

enum ScanStep {
  Next(next: u64);
  Needs(bytes: u64);
}

enum DecisionState {
  Open();
  Written();
  Killed();
}
```

A `DecisionCell` is an owning handle retaining one opaque control verdict of type `DecisionState`. `decision_cell_new` forms a new cell in `Open`; `decision_cell_share` forms another handle to the same cell. Releasing a handle releases that handle, and releasing the last handle releases the cell [STOR-3]. Handles move into contexts and aggregates under the ordinary ownership rules [OWN-1, WAIT-3]; the verdict has no source-addressable field or path and is reached only by the operations below.
`decision_cell_read` observes the verdict. `claim_written` changes `Open` to `Written`, and `claim_killed` changes `Open` to `Killed`; each leaves either decided state unchanged. Their results and effect points follow [SHARE-3]. A claim decides only this control verdict, independently of whether the caller changes any other value, so a claim preceding a no-op write has the same meaning. An `Open` observation establishes only the returned snapshot and no fact about a later observation or claim. Guard admission is [SHARE-2].

The two built-in numeric bounds `Int` and `Float` admit exactly the integer and the floating-point types of the operation table [OP-17] and imply `copy` under PROV-6, and the built-in equality bound `Eq` admits exactly the equality types [OP-16] and implies `copy` likewise. They are not source declarations, interface groups, implicit behaviors or logical-law bundles; a source actual cannot bind or extend any of the three.
The prelude also contributes the reference-kind name `Run` [TYPE-8]; it denotes no type and has no constructor.

The complete function declarations are the following records, each written as the head of a GRAM-2 `fn_decl` — `"fn" IDENT generics? "(" param_list? ")"` and the rest of `fn_sig` from `->` on — so a record carries `fn_decl`'s `generics?` where a function-kind parameter's `fn_sig` [FN-3] carries none. A record's final semicolon is table punctuation, not a new top-level source production. Each signature uses ordinary parameter paths under EFF-1 and the same requirement and postcondition templates as any contract [REL-1]. The type parameters `W` and `X` of the window operations are the compiler-owned window type parameter OP-10 fixes, and the `W` of `free_empty` is the wider shape parameter OP-14 fixes. No proposition is available merely from a function's name, implementation, result constructor, or prelude origin.

```
fn box_new<T>(value: T) -> result: Box<T> pure;
fn array_filled<T: copy, const n: u64>(value: T) -> result: Array<T, n> pure repeatable contract {
  ensures result.len == n;
  ensures forall filled(k in 0_u64..result.len): result[k] == value;
};
fn slots_new<T, const n: u64>() -> result: Slots<T, n> pure repeatable contract {
  ensures result.len == 0_u64;
  ensures result.cap == n;
};
fn ring_new<T, const n: u64>() -> result: Ring<T, n> pure repeatable contract {
  ensures result.len == 0_u64;
  ensures result.cap == n;
  ensures result.head == 0_u64;
};
fn box_array_filled<T: copy>(count: u64, value: T) -> result: Box<Array<T>> pure contract {
  ensures result.inner.len == count;
  ensures forall filled(k in 0_u64..result.inner.len): result.inner[k] == value;
};
fn box_segments_filled<T: copy>(lengths: &[u64], value: T) -> result: Box<Segments<T>> reads(lengths) contract {
  ensures result.inner.len == lengths^.len;
  ensures forall sized(d in 0_u64..result.inner.len): result.inner[d].len == lengths^[d];
  ensures forall filled(d in 0_u64..result.inner.len, k in 0_u64..result.inner[d].len): result.inner[d][k] == value;
};
fn box_slots_new<T>(capacity: u64) -> result: Box<Slots<T>> pure contract {
  ensures result.inner.len == 0_u64;
  ensures result.inner.cap == capacity;
};
fn box_ring_new<T>(capacity: u64) -> result: Box<Ring<T>> pure contract {
  ensures result.inner.len == 0_u64;
  ensures result.inner.cap == capacity;
  ensures result.inner.head == 0_u64;
};
fn box_paged_new<T>(capacity: u64) -> result: Box<Paged<T>> pure contract {
  ensures result.inner.len == 0_u64;
  ensures result.inner.cap == capacity;
};
fn slots_from_array<T, const n: u64>(values: Array<T, n>) -> result: Slots<T, n> pure repeatable contract {
  ensures result.len == n;
  ensures result.cap == n;
};
fn slots_into_array<T, const n: u64>(values: Slots<T, n>) -> result: Array<T, n> pure repeatable contract {
  requires values.len == n;
  ensures result.len == n;
};
fn place_back<W, T>(window: &W, value: T) -> result: unit writes(window.len), writes(window.next) repeatable contract {
  requires window^.len < window^.cap;
  ensures window^.len == entry(window)^.len + 1_u64;
};
fn take_back<W, T>(window: &W) -> value: T writes(window.last), writes(window.len) repeatable contract {
  requires window^.len > 0_u64;
  ensures window^.len + 1_u64 == entry(window)^.len;
};
fn insert_at<W, T>(window: &W, index: u64, value: T) -> result: unit writes(window.filled), writes(window.len), writes(window.next) repeatable contract {
  requires index <= window^.len;
  requires window^.len < window^.cap;
  ensures window^.len == entry(window)^.len + 1_u64;
};
fn remove_at<W, T>(window: &W, index: u64) -> value: T writes(window.filled), writes(window.len) repeatable contract {
  requires index < window^.len;
  ensures window^.len + 1_u64 == entry(window)^.len;
};
fn append<W, X>(destination: &W, source: &X) -> result: unit writes(destination.free), writes(destination.len), writes(source.filled), writes(source.len) repeatable contract {
  requires source^.len <= destination^.cap - destination^.len;
  ensures destination^.len >= entry(destination)^.len;
  ensures destination^.len >= entry(source)^.len;
  ensures source^.len == 0_u64;
};
fn split_off<W, X>(source: &W, index: u64, destination: &X) -> result: unit writes(source.filled), writes(source.len), writes(destination.free), writes(destination.len) repeatable contract {
  requires index <= source^.len;
  requires source^.len - index <= destination^.cap - destination^.len;
  ensures source^.len == index;
  ensures destination^.len >= entry(destination)^.len;
};
fn grow<T>(cell: &Box<Slots<T>>, capacity: u64) -> result: unit writes(cell) contract {
  requires capacity >= cell^.inner.cap;
  ensures cell^.inner.cap == capacity;
  ensures cell^.inner.len == entry(cell)^.inner.len;
};
fn grow_paged<T>(cell: &Box<Paged<T>>, capacity: u64) -> result: unit writes(cell) contract {
  requires capacity >= cell^.inner.cap;
  ensures cell^.inner.cap == capacity;
  ensures cell^.inner.len == entry(cell)^.inner.len;
};
fn paged_page_len<T>() -> result: u64 pure repeatable contract {
  ensures result >= 1_u64;
};
fn place_front<W, T>(window: &W, value: T) -> result: unit writes(window) repeatable contract {
  requires window^.len < window^.cap;
  ensures window^.len == entry(window)^.len + 1_u64;
  ensures window^.cap == entry(window)^.cap;
  ensures window^.head >= 0_u64;
  ensures window^.head <= window^.cap;
};
fn take_front<W, T>(window: &W) -> value: T writes(window) repeatable contract {
  requires window^.len > 0_u64;
  ensures window^.len + 1_u64 == entry(window)^.len;
  ensures window^.cap == entry(window)^.cap;
  ensures window^.head >= 0_u64;
  ensures window^.head <= window^.cap;
};
fn clear<W, T: drop>(window: &W) -> result: unit writes(window.filled), writes(window.len) contract {
  ensures window^.len == 0_u64;
  ensures window^.cap == entry(window)^.cap;
};
fn swap<T>(first: &T, second: &T) -> result: unit writes(first), writes(second) repeatable;
fn shared_new<T>(value: T) -> result: Shared<T> pure;
fn map_new<V: drop>(capacity: u64) -> result: ConcurrentHashMap<V> pure;
fn shared_share<T>(shared: &Shared<T>) -> result: Shared<T> reads(shared);
fn shared_read<T: drop>(shared: &Shared<T>) -> result: SharedRead<T> reads(shared);
fn shared_read_share<T: drop>(shared: &SharedRead<T>) -> result: SharedRead<T> reads(shared);
fn frozen_new<T: drop>(value: T) -> result: Frozen<T> pure;
fn frozen_share<T: drop>(frozen: &Frozen<T>) -> result: Frozen<T> reads(frozen);
fn map_count<V: drop>(map: &ConcurrentHashMap<V>) -> count: u64 reads(map) repeatable;
fn map_scan<V: drop>(map: &ConcurrentHashMap<V>, cursor: u64, count: u64, keys: &KeySet) -> next: u64 reads(map), writes(keys) contract {
  ensures keys^.len >= entry(keys)^.len;
};
fn map_scan_within<V: drop>(map: &ConcurrentHashMap<V>, cursor: u64, count: u64, limit: u64, keys: &KeySet) -> result: ScanStep reads(map), writes(keys) contract {
  ensures keys^.len >= entry(keys)^.len;
  ensures entry(keys^.bytes) <= keys^.bytes;
  ensures keys^.bytes <= entry(keys^.bytes) + limit;
};
fn map_clear<V: drop>(map: &ConcurrentHashMap<V>) -> result: unit writes(map);
fn key_set_new(capacity: u64) -> result: KeySet pure contract {
  ensures result.len == 0_u64;
};
fn key_set_insert(keys: &KeySet, key: &[u8]) -> index: u64 reads(key), writes(keys) contract {
  ensures keys^.len >= entry(keys)^.len;
  ensures keys^.len <= entry(keys)^.len + 1_u64;
  ensures index < keys^.len;
};
fn key_set_bytes(keys: &KeySet) -> bytes: u64 reads(keys) contract {
  ensures bytes == keys^.bytes;
};
fn key_set_read_key(keys: &KeySet, index: u64, out: &[u8]) -> length: u64 reads(keys), writes(out) repeatable contract {
  requires index < keys^.len;
};
fn free_empty<W>(window: W) -> result: unit pure contract {
  requires window.len == 0_u64;
};
fn release<T: drop>(value: T) -> result: unit pure;
fn decision_cell_new() -> result: DecisionCell pure;
fn decision_cell_share(cell: &DecisionCell) -> result: DecisionCell reads(cell);
fn decision_cell_read(cell: &DecisionCell) -> result: DecisionState reads(cell);
fn claim_written(cell: &DecisionCell) -> result: DecisionState reads(cell);
fn claim_killed(cell: &DecisionCell) -> result: DecisionState reads(cell);
fn shared_close<T>(shared: Shared<T>) -> result: Option<T> pure waits;
```

The definition of `release` returns `unit` and releases its parameter under the ordinary leaving-edge rules [STOR-3, PROV-6].
A value of type `Shared<T>` or `SharedRead<T>` is a handle to a shared object whose state has type `T`, and a value of type `Frozen<T>` is a handle to a frozen object whose value has type `T`, which the handle's read-only field `inner` projects [EXEC-2, SHARE-1].
`shared_new` and `frozen_new` are each the creation of such an object [EXEC-2], which receives their argument. `map_new` creates a concurrent hash map whose every entry is `None`, sized for its argument's number of `Some` entries. `shared_share`, `shared_read_share` and `frozen_share` are each a share of the object their argument names, and `shared_read` is the read-only share [SHARE-1], whose `SharedRead<T>` names the object its `Shared<T>` argument names.
`shared_close` is the close of the shared object its argument names [EXEC-2]: it returns `Some` holding the state when it receives the state, and `None` otherwise.
A value of type `ConcurrentHashMap<V>` is a concurrent hash map, which holds for each sequence of bytes, its key, an entry of type `Option<V>`: `Some` with the value the map holds under that key, or `None`. A map's entries are the places its subscripts select [OP-4]: a subscript of a map by a reference of kind `&[u8]` selects the entry under the bytes the reference names, a place of type `Option<V>`, and a reference formed by subscripting a map with a place `ks` of type `KeySet`, of kind `&Entries<V>`, names at each index the entry under `ks`'s key at that index, and its `len` is `ks`'s. The value its subscript captures [REF-1] is the selection of entries made at its formation, one of its own for each formation, so indices below two formations, or below a formation and a key, separate nothing [OWN-7]. The reference depends on the place `ks` and inherits the key-set dependencies of both operands. Aliases, projections and reference arguments retain these dependencies [REF-1]. A write to a selecting set or a prefix of its path, or any event that invalidates a reference to that set [REF-2], invalidates each dependent reference. Releasing a map, and a call of `map_clear`, each release every value the map's entries hold [STOR-3], one after another in an order that is an input of the execution [EXEC-7].
`map_count` returns how many entries of the map its argument names are `Some`.
Each execution gives every sequence of bytes a position, a `u64`, the same in every map; which position each sequence has is an input of the execution [EXEC-7].
`map_scan` with cursor `c` takes an extent `e`, an integer greater than `c` and at most two to the 64th, which is an input of the execution [EXEC-7] and which an implementation may choose by `count`; `count` states nothing else. It inserts into its key set, as `key_set_insert` does, each key whose entry in the map is `Some` and whose position `p` satisfies `c <= p < e`, in increasing order of position and, among keys of one position, in lexicographic order of their bytes as unsigned values with a proper prefix first; it returns `e` modulo two to the 64th, so `0` exactly when `e` is two to the 64th.
`map_scan_within` uses `map_scan`'s cursor, extent, count hint and insertion order, with a byte limit and the result type `ScanStep`. Its outcomes are:
- With no `Some` key at or after the cursor, it inserts nothing and returns `Next(next: 0_u64)`.
- With a first position at or after the cursor holding a `Some` key whose complete insertion alone needs peak heap growth `n > limit`, it inserts nothing and returns `Needs(bytes: n)`, leaving the cursor unchanged. Here `n` is the peak increase above the heap held on entry [PRE-2] needed to insert all that position's keys, including temporary storage, with fresh storage for every required allocation, so retrying that call with `limit >= n` makes progress while the map is unchanged.
- With that first position's complete insertion fitting the limit, it inserts all `Some` keys of a prefix of positions starting at the cursor and returns `Next(next: e modulo two to the 64th)`. The prefix includes that first position and every included position in full. At every point in the call, its increase above the heap held on entry [PRE-2], including temporary storage, is at most `limit`.
The retained-storage bound of `map_scan_within` is its declared byte-measure postcondition [REL-1, TYPE-12].
`map_clear` makes every entry of the map its argument names `None`, releasing the values they held.
A value of type `KeySet` is a key set: its `len` distinct keys, the key at each index from zero being the one whose first insertion was that many insertions of a new key after the set was made.
`key_set_new` returns an empty set with room for its argument's number of keys.
`key_set_insert` returns the index of its key: the key's own index when the set holds it, and otherwise `len`, after adding the key there.
`key_set_bytes` observes the set's byte measure through its declared equality postcondition [TYPE-12], and the value it returns is an input of the execution [EXEC-7].
`key_set_read_key` returns the length of the set's key at `index` and writes the key's first bytes, as many as both that length and `out`'s `len` allow, to `out`'s elements from index zero, leaving the rest of `out` as it was.
Each record is an ordinary callable boundary usable by a direct call or a function-kind binding under FN-2 through FN-5, whose definition the build supplies as it supplies every definition that has no Whitefoot body [SCOPE-3]. A reference passed to it lasts through that call's return and is not retained beyond it [REF-3]. A missing definition or incompatible physical representation is a build/link failure, not a source-language rejection.
A record's requirement templates are discharged at each call [REL-6], and its declared postconditions, range postconditions included, are instantiated after the call only by the ordinary selected-result rules [CALL-6]; its declaration has no Whitefoot body to verify against them [REL-6]. What a record's call gives besides is stated by the operation table [OP-17], the rule on constructions [OP-13] and the table of fact sources [STATE-2], and no other compiler-owned fact or alternative acceptance judgment exists.
The declaration preorder is each opaque struct above in written order with its refused constructor and its fields in declaration order, then each enum above in written order with its variants and their fields in declaration order, then `Int`, `Float`, `Eq`, `Run`, then each construction function above in written order, then each window operation and `paged_page_len` above in written order, then `swap`, `shared_new`, `map_new`, `shared_share`, `shared_read`, `shared_read_share`, `frozen_new`, `frozen_share`, `map_count`, `map_scan`, `map_scan_within`, `map_clear`, `key_set_new`, `key_set_insert`, `key_set_bytes`, `key_set_read_key`, `free_empty`, `release`, `decision_cell_new`, `decision_cell_share`, `decision_cell_read`, `claim_written`, `claim_killed` and `shared_close`, each with its type, const and value parameters in declared order and then each name and bound variable its range postconditions declare, in written order [REL-1]. Owner-local fields and parameters do not enter compilation-root name lookup. This preorder fixes each PRE-1 diagnostic ordinal [DIAG-1].
Rejection: none.

## B. Host module interfaces

This appendix owns the exact interface text of the six host modules whose definitions the build supplies, the body of each of their functions that has one, and for each module the histories of host execution events of chapter 9 it permits, a termination by the host among them; for example, a clock's readings in one context never decrease.

The fieldless opaque structs of the host modules take this row of the type property table [TYPE-12]:

| Type form | Parts | Copy | Drop | `==` | Placement | Storage | Subscript (slot map injective; contiguous) | Measures | Release does work | Changes by itself | Settles once | Shared access (shared handle; one-word cell; host handle) | Layout ceiling | Reference origin |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `std::time::Clock`, `std::time::WallClock`, `std::process::MemoryMeter`, `std::io::HandleFactory`, `std::io::InputStream`, `std::io::OutputStream`, `std::text::Args`, `std::text::HostString`, `std::fs::DirectoryRead`, `std::fs::DirectorySource`, `std::fs::DirectoryWrite`, `std::fs::HostPaths`, `std::fs::ReadFile`, `std::fs::RelativePath`, `std::fs::WriteFile`, `std::net::SocketAddress`, `std::net::TcpListener`, `std::net::TcpReceive`, `std::net::TcpSend`, `std::process::ExitStatus`, `std::process::ProcessExit`, `std::process::StopListener`, `std::process::StopSignals` | none | by parts | by parts | by parts | any but const item | inline | none | none | no | by host table | by host table | host handle | (32, 16) | none |

[PRE-2] The host modules are the six standard library modules [MOD-10] `std::time`, `std::io`, `std::text`, `std::fs`, `std::net` and `std::process`, registered by these rows of the standard library's graph:

```
pkg::time: [];
pkg::io: [pkg::time];
pkg::text: [];
pkg::fs: [pkg::io, pkg::text];
pkg::net: [pkg::io, pkg::time];
pkg::process: [pkg::io, pkg::text, pkg::fs, pkg::time];
```

A host module has no implementation record, and its interface record is exactly the text this rule gives for it. A function it declares for which this rule gives a body means that body, which forms the module's opaque structs as any body forms a struct: a call of the function has the meaning of a call of a function with that body [FN-1], and the build supplies a definition with that meaning [SCOPE-3]. Every other function it declares is a host function [HOST-3], and a call of one is a host call [HOST-2]. What each module states below of a host function is the outcomes the host may produce for its calls and the histories of host execution events the module permits; a host that meets this appendix gives no other history.
A host handle is an opaque struct [TYPE-2] a host module declares with no fields: it has a host-supplied representation and the row above of the type property table [TYPE-12], and only a host function returns one.
An opaque struct a host module declares with fields, `Instant`, `CancelState`, `CancelSource` or `CancelWatch`, takes the row of its class in the type property table [TYPE-12], and its fields have their declared visibility [MOD-6]. Its values originate in definitions the build supplies [TYPE-2].
Each module's table below gives, for each opaque struct its record declares, its cells in the columns Changes by itself and Settles once of the type property table [TYPE-12].

`std::time`, the record `time/module.wfm`:

```
public opaque nocopy struct Clock {
}

public opaque nocopy struct WallClock {
}

public opaque struct Instant {
  ticks: u64;
}

public fn clock_share(clock: &Clock) -> result: Clock reads(clock) doc "Returns a clock that reads the same monotonic clock as clock.";

public fn wall_clock_share(clock: &WallClock) -> result: WallClock reads(clock) doc "Returns a wall clock that reads the same calendar time as clock.";

public fn now(clock: &Clock) -> result: Instant writes(clock) doc "Returns the current reading of the monotonic clock, not before any reading an earlier call through clock returned.";

public fn instant_after(instant: Instant, nanoseconds: u64) -> result: Instant pure doc "Returns the instant nanoseconds after instant, or the latest instant when that lies beyond it.";

public fn nanoseconds_from(earlier: Instant, later: Instant) -> result: u64 pure repeatable doc "Returns the nanoseconds from earlier to later, or zero when later is not after earlier.";

public fn instant_reached(deadline: Instant, instant: Instant) -> result: Bool pure repeatable doc "Returns whether instant is at or after deadline.";

public fn sleep_until(deadline: Instant, cancel: &CancelWatch) -> result: Result<unit, unit> reads(cancel) waits doc "Returns Ok with unit when the monotonic clock reaches deadline, or Err with unit when cancel ends the wait.";

public fn unix_nanoseconds(clock: &WallClock) -> result: i64 reads(clock) doc "Returns the calendar time as nanoseconds since 1970-01-01T00:00:00Z.";

public fn local_offset_seconds(clock: &WallClock, at: i64) -> result: Option<i64> reads(clock) contract {
  ensures when Some(value: offset): -86400_i64 < offset;
  ensures when Some(value: offset): offset < 86400_i64;
} doc "Returns the local time offset of the second containing at, as specified by PRE-2.";

public opaque struct CancelSource {
  state: Shared<CancelState>;
}

public opaque struct CancelWatch {
  state: SharedRead<CancelState>;
}

public opaque nocopy struct CancelState {
  public fired: Bool;
}

public fn cancel_state(watch: &CancelWatch) -> result: SharedRead<CancelState> reads(watch) doc "Returns a read-only shared view retaining watch's cancellation state.";

public fn cancel_source() -> result: CancelSource pure doc "Creates an unfired cancellation state and returns its source handle.";

public fn cancel_share(source: &CancelSource) -> result: CancelSource reads(source) doc "Returns another source handle for the same cancellation state.";

public fn cancel_watch(source: &CancelSource) -> result: CancelWatch reads(source) doc "Returns a watch retaining source's cancellation state independently of its source handles.";

public fn cancel_fire(source: &CancelSource) -> result: unit reads(source) waits doc "Permanently fires source's cancellation state; repeated firings have no further effect.";

public fn cancel_never() -> result: CancelWatch pure doc "Returns a watch that never fires.";

public fn close_cancel_source(source: CancelSource) -> result: unit pure doc "Consumes and drops this source handle without firing it; remaining source handles, watches and shared views retain the state.";

public fn close_cancel_watch(watch: CancelWatch) -> result: unit pure doc "Consumes and drops this watch handle, including a never-firing watch.";
```

The host has one monotonic clock, whose reading never decreases, and every `Instant` is one of its readings or an instant `instant_after` forms from one. For a call of `now`, the host produces a reading of that clock. `now` writes its `Clock`, which orders two calls through one clock [HOST-1], so the reading the host produces for the later call is not before the one it produced for the earlier; calls through two clocks that `clock_share` relates are ordered only as [HOST-1] orders them. A context executes its waiting calls one at a time and no statement overlaps one [WAIT-2, PAR-1], so for a call of `now` that a context starts after it resumed from `sleep_until(deadline: d, cancel: c)` with `Ok`, or after it resumed from an operation with `DeadlinePassed` for `d`, the host produces a reading not before `d`. The calendar time the host produces for a call of `unix_nanoseconds` is a separate host value, which the host may move in either direction between calls. Through a `Clock`, `now` observes the monotonic clock's reading, and through a `WallClock`, `unix_nanoseconds` and `local_offset_seconds` observe the calendar time and the local time rule; the host changes each with no write by the program.
For a call of `local_offset_seconds(clock: c, at: t)`, the host reads its local time rule for the second s, the greatest integer not above t divided by 10^9, which is the calendar instant s seconds after 1970-01-01T00:00:00Z. Its offset d is the number of seconds by which the local calendar date and time that the following table gives for s, read as a UTC calendar date and time, follows s, negative when it precedes s. The host produces `Some` containing d when the table's conversion gives a local calendar time for s and d satisfies the postconditions of `local_offset_seconds`'s signature, and `None` otherwise. Each reading is an input of the execution [EXEC-7], as a clock reading is.

| Host | Local calendar date and time for s |
|---|---|
| POSIX | The broken-down time the host C library's `localtime` gives for s, whose rule the `TZ` environment variable selects when set and the host's system zone selects otherwise, daylight saving time included |
| Windows | The broken-down time the C runtime's `_localtime64_s` gives for s after `_tzset`, whose rule `TZ` in the C runtime's own format selects when set and the system zone's current rule selects otherwise |
| Another host whose C library has `localtime` | The broken-down time that `localtime` gives for s |
| Another host whose C library has no `localtime` | s itself, so the result is `Some` containing zero |

The functions that compare two instants have these bodies, so a guard may call them [REP-1]:

```
fn nanoseconds_from(earlier: Instant, later: Instant) -> result: u64 pure repeatable {
  return later.ticks -sat earlier.ticks;
}

fn instant_reached(deadline: Instant, instant: Instant) -> result: Bool pure repeatable {
  return instant.ticks >= deadline.ticks;
}
```

`CancelSource` and `CancelWatch` are opaque structs whose private fields hold, respectively, a `Shared<CancelState>` and a `SharedRead<CancelState>` of one shared cancellation state. Their capabilities and field-wise release follow [PROV-6]. The functions that make, share, read, fire and close them have these bodies:

```
fn cancel_state(watch: &CancelWatch) -> result: SharedRead<CancelState> reads(watch) {
  return shared_read_share::<CancelState>(shared: &watch^.state);
}

fn cancel_source() -> result: CancelSource pure {
  let unfired = False();
  let fresh = CancelState(fired: unfired);
  let made = shared_new::<CancelState>(value: move fresh);
  return CancelSource(state: move made);
}

fn cancel_share(source: &CancelSource) -> result: CancelSource reads(source) {
  let further = shared_share::<CancelState>(shared: &source^.state);
  return CancelSource(state: move further);
}

fn cancel_watch(source: &CancelSource) -> result: CancelWatch reads(source) {
  let view = shared_read::<CancelState>(shared: &source^.state);
  return CancelWatch(state: move view);
}

fn cancel_fire(source: &CancelSource) -> result: unit reads(source) waits {
  atomic state = &source^.state {
    set state^.fired = True();
  }
  return unit;
}

fn cancel_never() -> result: CancelWatch pure {
  let source = cancel_source();
  let watch = cancel_watch(source: &source);
  return move watch;
}

fn close_cancel_source(source: CancelSource) -> result: unit pure {
  return unit;
}

fn close_cancel_watch(watch: CancelWatch) -> result: unit pure {
  return unit;
}
```

A firing is the atomic statement of `cancel_fire`, and it takes its place in [SHARE-3]'s order as every atomic statement does, so it wakes the guards that read the state, and a statement that observes `fired` true is ordered after it and observes the shared updates completed before it. It also supplies the host-wait cancellation below. A program holds no `CancelState` outside such an object, the type being `nocopy` and no function returning one, so nothing but a firing changes a cancellation state, a second firing leaves it as it is, and its settles-once cell holds `yes`. Firing does not mean cancelled host calls have resumed, contexts have joined or cleanup has completed, and supplies no independent order on unrelated host effects, whose order remains [HOST-1]'s. A handle that ends, in a close or by a release, neither fires nor clears the state, which the other handles retain under [SHARE-1]. The source `cancel_never` makes ends with its call, so no firing reaches the state of the watch it returns, and every view of that state reads false. These handles consume no host handle credit.
A host function of any host module with a parameter `deadline: Option<Instant>` bounds the wait for its outcome by it and takes `cancel: &CancelWatch` immediately after it. With `None` no clock deadline bounds the wait. With `Some(d)`, when the host has produced no outcome for the call by the time the monotonic clock reaches `d`, the outcome `DeadlinePassed` is produced then. When the watch fires while the call is outstanding and no outcome has been produced for it, the outcome `Cancelled` is produced; for a watch already fired when the call starts, `Cancelled` is produced at once. Both outcomes are carried by `ReadFailed` where the error type is `ReadStop`, and with either the function has transferred nothing: it read, wrote, received or sent no byte and accepted or opened no connection and consumed no stop request. The context then resumes with that outcome as every waiting call resumes once its outcome has been produced [HOST-2]. `DeadlinePassed` is produced only by reaching the supplied deadline, and `Cancelled` only by the supplied watch firing. A call has one produced outcome, the first [HOST-2]: a deadline reached or a watch fired after the host has produced the call's outcome produces nothing, so the context resumes with the host's outcome and neither discards a completed transfer. A deadline and a firing that race may produce either outcome; that selection and a race with the host's own outcome are inputs of the execution [EXEC-7]. `sleep_until` takes a watch after its required deadline; the outcome produced when the clock reaches the deadline is `Ok(value: unit)` and the one produced by a firing is `Err(error: unit)`, under the same race rule. File-system functions take neither bound.

| Opaque struct | Changes by itself | Settles once |
|---|---|---|
| `Clock` | yes | no |
| `WallClock` | yes | no |
| `Instant` | no | no |
| `CancelSource` | no | no |
| `CancelWatch` | no | no |
| `CancelState` | no | yes |

`std::io`, the record `io/module.wfm`:

```
alias Instant = pkg::time::Instant;
alias CancelWatch = pkg::time::CancelWatch;

public opaque nocopy struct HandleFactory {
}

public opaque nocopy struct OutputStream {
}

public opaque nocopy struct InputStream {
}

public enum IoError {
  NotFound(public code: u32, public origin: u8);
  PermissionDenied(public code: u32, public origin: u8);
  AlreadyExists(public code: u32, public origin: u8);
  NotDirectory(public code: u32, public origin: u8);
  IsDirectory(public code: u32, public origin: u8);
  DirectoryNotEmpty(public code: u32, public origin: u8);
  ReadOnly(public code: u32, public origin: u8);
  ResourceBusy(public code: u32, public origin: u8);
  InvalidInput(public code: u32, public origin: u8);
  InvalidPath(public code: u32, public origin: u8);
  Unsupported(public code: u32, public origin: u8);
  TimedOut(public code: u32, public origin: u8);
  DeadlinePassed();
  Cancelled();
  BrokenPipe(public code: u32, public origin: u8);
  WriteZero(public code: u32, public origin: u8);
  UnexpectedEnd(public code: u32, public origin: u8);
  ConnectionRefused(public code: u32, public origin: u8);
  ConnectionReset(public code: u32, public origin: u8);
  ConnectionAborted(public code: u32, public origin: u8);
  NotConnected(public code: u32, public origin: u8);
  AddressInUse(public code: u32, public origin: u8);
  AddressUnavailable(public code: u32, public origin: u8);
  ResourceExhausted(public code: u32, public origin: u8);
  FileTooLarge(public code: u32, public origin: u8);
  NoSpace(public code: u32, public origin: u8);
  QuotaExceeded(public code: u32, public origin: u8);
  CrossDevice(public code: u32, public origin: u8);
  DeviceFailure(public code: u32, public origin: u8);
  Other(public code: u32, public origin: u8);
}

public enum DescriptionError {
  DescriptionTooSmall(public required: u64);
  DescriptionUnavailable();
}

public enum ReadStop {
  ReadEnd();
  ReadFailed(public error: IoError);
}

public fn error_copy_description(error: &IoError, destination: &[u8], start: u64, end: u64) -> result: Result<u64, DescriptionError> reads(error), writes(destination) contract {
  requires start <= end;
  requires end <= destination^.len;
  ensures when Ok(value: next): start <= next;
  ensures when Ok(value: next): next <= end;
} doc "Copies the description of error under PRE-2.";

public fn error_copy_class_description(error: &IoError, destination: &[u8], start: u64, end: u64) -> result: Result<u64, DescriptionError> reads(error), writes(destination) contract {
  requires start <= end;
  requires end <= destination^.len;
  ensures when Ok(value: next): start <= next;
  ensures when Ok(value: next): next <= end;
} doc "Copies the host's description of the class of error under PRE-2.";

public fn factory_share(factory: &HandleFactory) -> result: HandleFactory reads(factory) doc "Returns a factory that draws on the same host handle budget as factory; an acquisition through either spends a credit of that one budget and a close through either returns one.";

public fn write_once(factory: &HandleFactory, output: &OutputStream, source: &[u8], start: u64, end: u64, deadline: Option<Instant>, cancel: &CancelWatch) -> result: Result<u64, IoError> reads(source), reads(cancel), writes(factory), writes(output) waits contract {
  requires start <= end;
  requires end <= source^.len;
  ensures when Ok(value: next): start <= next;
  ensures when Ok(value: next): next <= end;
} doc "Writes bytes of source from start toward end to output with one host write; Ok carries the index after the last byte written, and DeadlinePassed or Cancelled reports that the wait ended with no byte written.";

public fn read_next(factory: &HandleFactory, input: &InputStream, destination: &[u8], start: u64, end: u64, deadline: Option<Instant>, cancel: &CancelWatch) -> result: Result<u64, ReadStop> reads(cancel), writes(factory), writes(input), writes(destination) waits contract {
  requires start <= end;
  requires end <= destination^.len;
  ensures when Ok(value: next): start <= next;
  ensures when Ok(value: next): next <= end;
} doc "Reads bytes of input into destination from start toward end with one host read; Ok carries the index after the last byte read, ReadEnd reports the end of the input, and DeadlinePassed or Cancelled reports that the wait ended with no byte read.";
```

Factories that `factory_share` relates draw on one budget, so whether the host finds a credit for an acquisition through one of them depends on what the others hold; within one context their operations are ordered only as [HOST-1] orders them.
The budget the invocation's factory draws on starts with c(n) credits on a POSIX host, where n is the soft open-files limit when the invocation starts and c(n) = max(0, min(n, 2^20) - 64), and with 4096 credits on every other host. Through a `HandleFactory`, `open_files_limit` observes the open-files limit, which another process may change with no write by the program.
A runtime-produced `IoError` with a nonzero `code` carries the failed condition's host error code: an `errno` value on POSIX hosts, and a Windows system error code, including Winsock codes, on Windows. Windows native `NTSTATUS` failures are converted to that system error-code namespace; equivalent socket conditions may be normalized to a common system code before classification. A runtime-synthesized condition in a variant with a `code` field carries zero. In a runtime-produced variant with an `origin` field, that field identifies the failed operation class, with the following meanings; it is independent of the error variant and is not an additional code to format.

| `origin` | Failed operation class |
|---|---|
| 0 | Runtime-synthesized condition |
| 1 | Open |
| 2 | Read, receive, directory iteration or stop observation |
| 3 | Write or send |
| 4 | Status query during open |
| 5 | Listen or stop-listener acquisition |
| 6 | Accept |
| 7 | Connect |
| 8 | Close |
| 9 | Synchronization, truncation or namespace operation |
| 10 | Socket address query |
| 11 | Open-files limit query or change |

`error_copy_description` selects a description by the following table. Its selection ignores `origin`. The host text is host-version dependent.

| Error | Description bytes |
|---|---|
| `DeadlinePassed` or `Cancelled` | The fixed text in the table below |
| A variant carrying `code` zero | The fixed text in the table below |
| A variant carrying nonzero `code`, on POSIX | The host C library's message for that code in the C locale, chosen without changing the process or thread locale observed by the program |
| A variant carrying nonzero `code`, on Windows | The system message returned by `FormatMessageW` with `FORMAT_MESSAGE_FROM_SYSTEM` and `FORMAT_MESSAGE_IGNORE_INSERTS`, language identifier `0x0409` (US English), converted to UTF-8 with all trailing CR and LF characters removed |

The fixed texts are ASCII bytes, without the table's backticks:

| Variant | Fixed text |
|---|---|
| `NotFound` | `Not found` |
| `PermissionDenied` | `Permission denied` |
| `AlreadyExists` | `Already exists` |
| `NotDirectory` | `Not a directory` |
| `IsDirectory` | `Is a directory` |
| `DirectoryNotEmpty` | `Directory not empty` |
| `ReadOnly` | `Read-only resource` |
| `ResourceBusy` | `Resource busy` |
| `InvalidInput` | `Invalid input` |
| `InvalidPath` | `Invalid path` |
| `Unsupported` | `Unsupported operation` |
| `TimedOut` | `Timed out` |
| `DeadlinePassed` | `Deadline passed` |
| `Cancelled` | `Cancelled` |
| `BrokenPipe` | `Broken pipe` |
| `WriteZero` | `Write returned zero bytes` |
| `UnexpectedEnd` | `Unexpected end of input` |
| `ConnectionRefused` | `Connection refused` |
| `ConnectionReset` | `Connection reset` |
| `ConnectionAborted` | `Connection aborted` |
| `NotConnected` | `Not connected` |
| `AddressInUse` | `Address in use` |
| `AddressUnavailable` | `Address unavailable` |
| `ResourceExhausted` | `Resource exhausted` |
| `FileTooLarge` | `File too large` |
| `NoSpace` | `No space left` |
| `QuotaExceeded` | `Quota exceeded` |
| `CrossDevice` | `Cross-device operation` |
| `DeviceFailure` | `Device failure` |
| `Other` | `Other I/O error` |

`error_copy_class_description` describes its argument's variant, its class, and its selection ignores `code` and `origin`. A class has a code on a host exactly when the following table names one for that host and, on a POSIX host, the host C library's `<errno.h>` defines the named constant; that code is the constant's value on a POSIX host and the system error code shown on Windows. For a class with a code on the host, the selected description is the one `error_copy_description` selects for that variant carrying that code as its `code`; a class with no code on the host selects no description.

| Variant | POSIX code | Windows code |
|---|---|---|
| `NotFound` | `ENOENT` | `ERROR_FILE_NOT_FOUND` (2) |
| `PermissionDenied` | `EACCES` | `ERROR_ACCESS_DENIED` (5) |
| `AlreadyExists` | `EEXIST` | `ERROR_ALREADY_EXISTS` (183) |
| `NotDirectory` | `ENOTDIR` | `ERROR_DIRECTORY` (267) |
| `IsDirectory` | `EISDIR` | None |
| `DirectoryNotEmpty` | `ENOTEMPTY` | `ERROR_DIR_NOT_EMPTY` (145) |
| `ReadOnly` | `EROFS` | `ERROR_WRITE_PROTECT` (19) |
| `ResourceBusy` | `EBUSY` | `ERROR_BUSY` (170) |
| `InvalidInput` | `EINVAL` | `ERROR_INVALID_PARAMETER` (87) |
| `InvalidPath` | `ENAMETOOLONG` | `ERROR_INVALID_NAME` (123) |
| `Unsupported` | `ENOTSUP` | `ERROR_NOT_SUPPORTED` (50) |
| `TimedOut` | `ETIMEDOUT` | `ERROR_SEM_TIMEOUT` (121) |
| `DeadlinePassed` | None | None |
| `Cancelled` | None | None |
| `BrokenPipe` | `EPIPE` | `ERROR_BROKEN_PIPE` (109) |
| `WriteZero` | None | None |
| `UnexpectedEnd` | None | None |
| `ConnectionRefused` | `ECONNREFUSED` | `ERROR_CONNECTION_REFUSED` (1225) |
| `ConnectionReset` | `ECONNRESET` | `ERROR_NETNAME_DELETED` (64) |
| `ConnectionAborted` | `ECONNABORTED` | `ERROR_REQUEST_ABORTED` (1235) |
| `NotConnected` | `ENOTCONN` | `ERROR_NOT_CONNECTED` (2250) |
| `AddressInUse` | `EADDRINUSE` | `WSAEADDRINUSE` (10048) |
| `AddressUnavailable` | `EADDRNOTAVAIL` | `WSAEADDRNOTAVAIL` (10049) |
| `ResourceExhausted` | `EMFILE` | `ERROR_TOO_MANY_OPEN_FILES` (4) |
| `FileTooLarge` | `EFBIG` | `ERROR_FILE_TOO_LARGE` (223) |
| `NoSpace` | `ENOSPC` | `ERROR_DISK_FULL` (112) |
| `QuotaExceeded` | `EDQUOT` | `ERROR_NOT_ENOUGH_QUOTA` (1816) |
| `CrossDevice` | `EXDEV` | `ERROR_NOT_SAME_DEVICE` (17) |
| `DeviceFailure` | `EIO` | `ERROR_IO_DEVICE` (1117) |
| `Other` | None | None |

Each description function selects at most one description by its rule above. For a selected description of byte length n, a window of length at least n receives all n bytes beginning at `start` and the host produces `Ok(start + n)`; every byte outside that copied range is unchanged, and no terminating NUL is written. For a shorter window the host produces `DescriptionTooSmall(required: n)` and leaves the entire destination unchanged. For a code the host cannot describe, a class with no code on the host, or a failure to obtain or encode the selected description, the host produces `DescriptionUnavailable` and leaves the entire destination unchanged.

| Opaque struct | Changes by itself | Settles once |
|---|---|---|
| `HandleFactory` | yes | no |
| `OutputStream` | no | no |
| `InputStream` | no | no |

`std::text`, the record `text/module.wfm`:

```
public opaque nocopy struct Args {
}

public opaque nocopy struct HostString {
}

public enum ArgError {
  InvalidIndex();
}

public enum CopyError {
  CopyTooSmall(public required: u64);
}

public enum Utf8Error {
  Utf8Invalid();
}

public enum Utf8CopyError {
  Utf8CopyTooSmall(public required: u64);
  Utf8CopyInvalid();
}

public fn args_count(args: &Args) -> result: u64 reads(args) doc "Returns the number of invocation arguments.";

public fn arg_get(args: &Args, position: u64) -> result: Result<HostString, ArgError> reads(args) doc "Returns the invocation argument at position, or InvalidIndex when position is not below the argument count.";

public fn host_bytes_len(value: &HostString) -> result: u64 reads(value) doc "Returns the length of value in bytes.";

public fn host_copy_bytes(value: &HostString, destination: &[u8], start: u64, end: u64) -> result: Result<u64, CopyError> reads(value), writes(destination) contract {
  requires start <= end;
  requires end <= destination^.len;
  ensures when Ok(value: next): start <= next;
  ensures when Ok(value: next): next <= end;
} doc "Copies every byte of value into destination from start; Ok carries the index after the last byte copied, and CopyTooSmall carries the length the window needs when it is shorter.";

public fn host_copy_name_bytes(value: &HostString, destination: &[u8], start: u64, end: u64) -> result: Result<u64, CopyError> reads(value), writes(destination) contract {
  requires start <= end;
  requires end <= destination^.len;
  ensures when Ok(value: next): start <= next;
  ensures when Ok(value: next): next <= end;
} doc "Copies the name bytes of value [PRE-2] into destination from start; Ok carries the index after the last byte copied, and CopyTooSmall carries the length the window needs when it is shorter.";

public fn host_utf8_len(value: &HostString) -> result: Result<u64, Utf8Error> reads(value) doc "Returns the length in bytes of the UTF-8 text value denotes, or Utf8Invalid when it denotes none.";

public fn host_copy_utf8(value: &HostString, destination: &[u8], start: u64, end: u64) -> result: Result<u64, Utf8CopyError> reads(value), writes(destination) contract {
  requires start <= end;
  requires end <= destination^.len;
  ensures when Ok(value: next): start <= next;
  ensures when Ok(value: next): next <= end;
} doc "Copies the UTF-8 text value denotes into destination from start; Ok carries the index after the last byte copied, Utf8CopyTooSmall carries the length the window needs when it is shorter, and Utf8CopyInvalid reports a value that denotes no UTF-8 text.";
```

The name bytes of a sequence of host code units, a path component or the text of a `HostString`, are its bytes on a POSIX host, and on a Windows host the WTF-8 encoding of its UTF-16 code units: each surrogate pair is the UTF-8 encoding of the scalar value it denotes, and each other code unit, an unpaired surrogate included, is the one to three bytes of the UTF-8 encoding form applied to its value. A sequence that is text therefore has its UTF-8 encoding as its name bytes on both hosts, and distinct sequences have distinct name bytes; `host_copy_name_bytes` copies a `HostString`'s.

| Opaque struct | Changes by itself | Settles once |
|---|---|---|
| `Args` | no | no |
| `HostString` | no | no |

`std::fs`, the record `fs/module.wfm`:

```
alias HandleFactory = pkg::io::HandleFactory;
alias IoError = pkg::io::IoError;
alias ReadStop = pkg::io::ReadStop;
alias HostString = pkg::text::HostString;

public opaque nocopy struct RelativePath {
}

public opaque nodrop struct DirectoryRead {
}

public opaque nodrop struct DirectoryWrite {
}

public struct Directory {
  public read: DirectoryRead;
  public write: DirectoryWrite;
}

public opaque nodrop struct ReadFile {
}

public opaque nodrop struct WriteFile {
}

public opaque nodrop struct DirectorySource {
}

public enum PathError {
  PathInvalid();
}

public enum ListStop {
  ListEnd();
  ListFailed(public error: IoError);
}

public opaque nocopy struct HostPaths {
}

public enum PathEncoding {
  NativeBytes();
  Utf8();
}

public fn relative_path(value: HostString) -> result: Result<RelativePath, PathError> pure doc "Returns value as a path relative to a directory, or PathInvalid when it cannot name one.";

public fn open_read(factory: &HandleFactory, root: &DirectoryRead, path: &RelativePath) -> result: Result<ReadFile, IoError> reads(root), reads(path), writes(factory) waits doc "Opens for reading the file that path names below root [PRE-2].";

public fn open_host_read(factory: &HandleFactory, paths: &HostPaths, base: &DirectoryRead, path: &HostString) -> result: Result<ReadFile, IoError> reads(paths), reads(base), reads(path), writes(factory) waits doc "Opens for reading the existing regular file that path names, looked up from base as a host path [PRE-2].";

public fn open_host_read_bytes(factory: &HandleFactory, paths: &HostPaths, base: &DirectoryRead, path: &[u8], start: u64, end: u64, encoding: PathEncoding) -> result: Result<ReadFile, IoError> reads(paths), reads(base), reads(path), writes(factory) waits contract {
  requires start <= end;
  requires end <= path^.len;
} doc "Opens for reading the existing regular file that the bytes of path from start to end name in encoding, looked up from base as a host path [PRE-2].";

public fn open_host_directory_read(factory: &HandleFactory, paths: &HostPaths, base: &DirectoryRead, path: &HostString) -> result: Result<DirectoryRead, IoError> reads(paths), reads(base), reads(path), writes(factory) waits doc "Opens the read half of the existing directory that path names, looked up from base as a host path, never creating a directory [PRE-2].";

public fn open_host_directory_read_bytes(factory: &HandleFactory, paths: &HostPaths, base: &DirectoryRead, path: &[u8], start: u64, end: u64, encoding: PathEncoding) -> result: Result<DirectoryRead, IoError> reads(paths), reads(base), reads(path), writes(factory) waits contract {
  requires start <= end;
  requires end <= path^.len;
} doc "Opens the read half of the existing directory that the bytes of path from start to end name in encoding, looked up from base as a host path, never creating a directory [PRE-2].";

public fn open_host_directory(factory: &HandleFactory, paths: &HostPaths, base: &DirectoryRead, path: &HostString) -> result: Result<Directory, IoError> reads(paths), reads(base), reads(path), writes(factory) waits doc "Opens both halves of the existing directory that path names, looked up from base as a host path, never creating a directory [PRE-2].";

public fn open_host_directory_bytes(factory: &HandleFactory, paths: &HostPaths, base: &DirectoryRead, path: &[u8], start: u64, end: u64, encoding: PathEncoding) -> result: Result<Directory, IoError> reads(paths), reads(base), reads(path), writes(factory) waits contract {
  requires start <= end;
  requires end <= path^.len;
} doc "Opens both halves of the existing directory that the bytes of path from start to end name in encoding, looked up from base as a host path, never creating a directory [PRE-2].";

public fn read_at(factory: &HandleFactory, file: &ReadFile, destination: &[u8], file_offset: u64, start: u64, end: u64) -> result: Result<u64, ReadStop> writes(factory), writes(file), writes(destination) waits contract {
  requires start <= end;
  requires end <= destination^.len;
  ensures when Ok(value: next): start <= next;
  ensures when Ok(value: next): next <= end;
} doc "Reads bytes of file at file_offset into destination from start toward end with one host read; Ok carries the index after the last byte read, and ReadEnd reports the end of the file.";

public fn open_directory(factory: &HandleFactory, root: &DirectoryRead, name: &[u8], start: u64, end: u64) -> result: Result<DirectoryRead, IoError> reads(root), reads(name), writes(factory) waits contract {
  requires start <= end;
  requires end <= name^.len;
} doc "Opens the directory that the bytes of name from start to end name below root.";

public fn open_directory_write(factory: &HandleFactory, root: &DirectoryWrite, name: &[u8], start: u64, end: u64) -> result: Result<DirectoryWrite, IoError> reads(root), reads(name), writes(factory) waits contract {
  requires start <= end;
  requires end <= name^.len;
} doc "Opens the write half of the directory that the bytes of name from start to end name below root, as open_append names a file [PRE-2], creating it empty when no entry has that name. An existing directory is opened with its entries kept. A host refusal, including a name that names a file or other non-directory entry, is an IoError.";

public fn open_directory_source(factory: &HandleFactory, directory: &DirectoryRead) -> result: Result<DirectorySource, IoError> reads(directory), writes(factory) waits doc "Opens the listing of the entries of directory.";

public fn directory_next(source: &DirectorySource, destination: &[u8], start: u64, end: u64) -> (result: Result<unit, ListStop>, next: u64, entries: u64) writes(source), writes(destination) waits contract {
  requires start <= end;
  requires end <= destination^.len;
  ensures start <= next;
  ensures next <= end;
} doc "Writes a record of the kind and name bytes of each of the next entries of source, other than . and .., into destination from start toward end [PRE-2]; next is the index after the records written, entries counts them, and ListEnd reports that no entry remains.";

public fn open_file(factory: &HandleFactory, root: &DirectoryRead, name: &[u8], start: u64, end: u64) -> result: Result<ReadFile, IoError> reads(root), reads(name), writes(factory) waits contract {
  requires start <= end;
  requires end <= name^.len;
} doc "Opens the file that the bytes of name from start to end name below root for reading.";

public fn open_append(factory: &HandleFactory, root: &DirectoryWrite, name: &[u8], start: u64, end: u64) -> result: Result<WriteFile, IoError> reads(root), reads(name), writes(factory) waits contract {
  requires start <= end;
  requires end <= name^.len;
} doc "Opens the file that the bytes of name from start to end name below root for appending, creating it empty when no entry has that name.";

public fn create_new_file(factory: &HandleFactory, root: &DirectoryWrite, name: &[u8], start: u64, end: u64) -> result: Result<WriteFile, IoError> reads(name), writes(factory), writes(root) waits contract {
  requires start <= end;
  requires end <= name^.len;
} doc "Creates the file that the bytes of name from start to end name below root, as open_append names a file, empty and opens it for appending; when an entry has that name it returns AlreadyExists and changes no entry [PRE-2].";

public fn append_once(factory: &HandleFactory, file: &WriteFile, source: &[u8], start: u64, end: u64) -> result: Result<u64, IoError> reads(source), writes(factory), writes(file) waits contract {
  requires start <= end;
  requires end <= source^.len;
  ensures when Ok(value: next): start <= next;
  ensures when Ok(value: next): next <= end;
} doc "Appends bytes of source from start toward end to the end of file with one host write; Ok carries the index after the last byte appended.";

public fn sync_file(factory: &HandleFactory, file: &WriteFile) -> result: Result<unit, IoError> writes(factory), writes(file) waits doc "Hands every byte appended to file before this call to the host's durability mechanism; Ok reports that the host accepted them.";

public fn truncate_file(factory: &HandleFactory, file: &WriteFile, length: u64) -> result: Result<unit, IoError> writes(factory), writes(file) waits doc "Sets the length of file to length bytes, removing the bytes past it or adding zero bytes up to it; the next append writes after them. Ok reports that the host set the length.";

public fn rename_file(factory: &HandleFactory, root: &DirectoryWrite, from: &[u8], from_start: u64, from_end: u64, to: &[u8], to_start: u64, to_end: u64) -> result: Result<unit, IoError> reads(from), reads(to), writes(factory), writes(root) waits contract {
  requires from_start <= from_end;
  requires from_end <= from^.len;
  requires to_start <= to_end;
  requires to_end <= to^.len;
} doc "Renames the file selected by from[from_start..from_end] to to[to_start..to_end], both names below root as open_append names a file [PRE-2], replacing any entry at the destination atomically: an observer sees the whole old file or the whole renamed file at the destination, with no absent or partial intermediate state. Ok reports that the host renamed the file; a host refusal, including a missing source name, is an IoError.";

public fn move_file(factory: &HandleFactory, from_root: &DirectoryWrite, from: &[u8], from_start: u64, from_end: u64, to_root: &DirectoryWrite, to: &[u8], to_start: u64, to_end: u64) -> result: Result<unit, IoError> reads(from), reads(to), writes(factory), writes(from_root), writes(to_root) waits contract {
  requires from_start <= from_end;
  requires from_end <= from^.len;
  requires to_start <= to_end;
  requires to_end <= to^.len;
} doc "Renames the file selected by from[from_start..from_end] below from_root to to[to_start..to_end] below to_root, each name below its root as open_append names a file, with the atomic replacement and outcome of rename_file [PRE-2]. The two directories must be on one host file system; a move between file systems is a host refusal.";

public fn remove_file(factory: &HandleFactory, root: &DirectoryWrite, name: &[u8], start: u64, end: u64) -> result: Result<unit, IoError> reads(name), writes(factory), writes(root) waits contract {
  requires start <= end;
  requires end <= name^.len;
} doc "Removes the name given by the bytes of name from start to end below root as open_append names a file [PRE-2]. Ok reports that the host removed the name; a host refusal, including a missing name, is an IoError.";

public fn sync_directory(factory: &HandleFactory, root: &DirectoryWrite) -> result: Result<unit, IoError> writes(factory), writes(root) waits doc "Hands every directory entry changed below root before this call to the host's durability mechanism; Ok reports that the host accepted them.";

public fn close_read(factory: &HandleFactory, file: ReadFile) -> result: Result<unit, IoError> writes(factory) waits doc "Closes file.";

public fn close_write(factory: &HandleFactory, file: WriteFile) -> result: Result<unit, IoError> writes(factory) waits doc "Closes file.";

public fn close_directory(factory: &HandleFactory, directory: DirectoryRead) -> result: Result<unit, IoError> writes(factory) waits doc "Closes directory.";

public fn close_directory_write(factory: &HandleFactory, directory: DirectoryWrite) -> result: Result<unit, IoError> writes(factory) waits doc "Closes the write half of a directory.";

public fn close_directory_source(factory: &HandleFactory, source: DirectorySource) -> result: Result<unit, IoError> writes(factory) waits doc "Closes the directory listing source.";
```

`Directory` has an ordinary public constructor, fields, partial-move and destructuring rules, and its linearity follows its fields. No relation between its two fields is implied by constructing it.
Which of the bytes `sync_file` and directory entries `sync_directory` hand to the host's durability mechanism survive a failure of the host is outside this specification [SCOPE-3].
A file open through a `WriteFile` or `ReadFile` keeps its bytes and remains usable through that handle after its name is changed or replaced by `rename_file` or `move_file`, or removed by `remove_file`.
A name given with a root to a `std::fs` operation is the name bytes of a path component, and denotes an entry directly below that root exactly when that component is nonempty and other than `.` and `..`; for an operation given a name that denotes no such entry, on a Windows host one that is the name bytes of no component included, the host produces `InvalidPath`. `open_file`, `open_directory`, `open_append` and `open_directory_write` open the entry their name denotes only when that entry is not a symbolic link; for an entry that is one, the host produces `Err` and opens no object, the link's target included.
For a call of `create_new_file`, the host tests whether an entry has its name and creates the file in one host operation, so no entry comes to have that name between the test and the creation, and it produces `Ok` only when it created the entry itself: when no entry has that name it creates an empty file and produces it open for appending, and when an entry has that name, a directory or a symbolic link included, it produces `AlreadyExists`, opens no object and changes no entry, the link's target included.
For a call of `directory_next`, the host writes into the window of destination from start toward end one record for each of the next entries of source's directory, other than its `.` and `..` entries, in the order the host's enumeration reports them: the entry's kind byte by the table below, the byte count of its name bytes as two bytes, low byte first, and its name bytes. The records follow one another from start; next is the index after the last of them and entries counts them. When it produces `Ok` over a nonempty window it has written at least one record, `ListEnd` reports that no entry remains to be written, and for a nonempty window shorter than the host's enumeration needs it produces `ListFailed`. Over an empty window it produces `Ok`, writes nothing and leaves the enumeration where it was.

| Kind byte | Entry on a POSIX host, by its `d_type` | Entry on a Windows host, by its attributes |
|---|---|---|
| 0 | `DT_UNKNOWN` | `FILE_ATTRIBUTE_DEVICE`, without `FILE_ATTRIBUTE_REPARSE_POINT` or `FILE_ATTRIBUTE_DIRECTORY` |
| 1 | `DT_REG` | None of `FILE_ATTRIBUTE_REPARSE_POINT`, `FILE_ATTRIBUTE_DIRECTORY` and `FILE_ATTRIBUTE_DEVICE` |
| 2 | `DT_DIR` | `FILE_ATTRIBUTE_DIRECTORY`, without `FILE_ATTRIBUTE_REPARSE_POINT` |
| 3 | `DT_LNK` | `FILE_ATTRIBUTE_REPARSE_POINT` |
| 4 | Every other value | None |

For a call of `relative_path`, the host produces `PathInvalid` for a value that begins with a separator, on a Windows host for one that begins with a letter and `:`, for one that holds a zero code unit, and for one with a component `..`, and otherwise produces the value as a `RelativePath`; the components of a path are the sequences of code units between its separators and its ends, a separator being `/` on a POSIX host and `/` or `\` on a Windows host, so `..x` and `x..` are components of their own and `a/../b` is invalid.
For a call of `open_read`, the host opens the file that path names below root by looking up its components in order, the first below root and each later one below the directory the one before it names, a component that is `.` or empty selecting the directory it is looked up in, so a path whose last component selects a directory names no file; it produces `Err` and opens no object when a component names an entry that is a symbolic link, on a Windows host a reparse point, the last component included, as for an operation given a name, so the file it opens is below root.
`HostPaths` is the authority to look up host paths, which the six host-path opens `open_host_read`, `open_host_read_bytes`, `open_host_directory_read`, `open_host_directory_read_bytes`, `open_host_directory` and `open_host_directory_bytes` take; no host function returns one. When the invocation [PROG-3] supplies `Inputs`, its `host_paths` field is `Some` containing a `HostPaths` on a POSIX host and on a Windows host, and `None` on every other host.
A host-path open's path is a sequence of native code units: a byte on a POSIX host, and on a Windows host a UTF-16 code unit, whose native bytes are its two bytes, low byte first. It is the code units whose native bytes `host_copy_bytes` copies from its `HostString`, or those that the bytes of `path` from `start` to `end` denote in its encoding: with `NativeBytes` the bytes are the native bytes of the code units, unpaired UTF-16 surrogates included, and with `Utf8` they are UTF-8 text, whose code units are its bytes on a POSIX host and its UTF-16 encoding on a Windows host. For an empty path, a path holding a zero code unit, a window whose code units number at least the host's limit — `PATH_MAX` on a POSIX host and 32767 on a Windows host — a `NativeBytes` window of odd length on a Windows host, and a `Utf8` window that is not UTF-8 text, the host produces `InvalidPath`, a runtime-synthesized condition, and looks nothing up. Otherwise, on a POSIX host it looks the path up as POSIX `openat` does with base's directory as its starting directory: a path beginning with `/` starts at the host's root directory and ignores base, every other path starts at base, each `..` component selects the parent of the directory that the components before it reached after following their symbolic links, and every symbolic link the lookup reaches, its last component included, is followed. On a Windows host, where `\` and `/` are both separators, it looks the path up in the Win32 path dialect by the first matching row of the following table, and every symbolic link and junction the lookup reaches, its last component included, is followed.

| Windows path form | Lookup |
|---|---|
| Extended: begins `\\?\` | The rest of the path as written, below the host's `\??\` namespace, without normalization |
| Device: two separators, then `.` or `?`, then a separator or the end | None; the host produces `InvalidPath` carrying `ERROR_INVALID_NAME` and origin 1 |
| UNC: begins with two separators | The normalized path |
| Drive-absolute: a letter, `:` and a separator | The normalized path |
| Drive-relative: a letter and `:` | The rest after `:`, as a relative path, when base is on that drive; otherwise the normalized path, starting at the current directory the host held for that drive when the invocation started |
| Root-relative: begins with one separator | The path normalized after the root of base's drive or share |
| Relative: every other path | The path normalized after base |

The normalized form of a path is the one the host's `GetFullPathNameW` produces from it: each `/` becomes `\`, each `.` component is removed, each `..` component removes the component before it but never the drive or share root, and the last component loses its trailing periods and spaces; a relative or root-relative path is normalized after the path the host reports for base when the open looks it up. A relative path, or a drive-relative path on base's drive, whose normalized form begins with the path the host reports for base, compared code unit for code unit, and then ends or continues after a separator is looked up from base's directory object by the components after base, so a rename of base or of a directory above it does not change what it opens; every other normalized path, one that spells base in another letter case included, is looked up by its full spelling, and for one the host normalizes to a device path it produces `InvalidPath` carrying `ERROR_INVALID_NAME` and origin 1. The open creates no entry, changes no process state such as the working directory, and makes one lookup of the path; for a host refusal of the lookup or the open the host produces `Err` carrying its code and origin 1 — on a POSIX host `ENOENT` as `NotFound`, `ENOTDIR` as `NotDirectory`, and `EACCES` and `EPERM` as `PermissionDenied`, and on a Windows host `ERROR_FILE_NOT_FOUND` and `ERROR_PATH_NOT_FOUND` as `NotFound`, `ERROR_DIRECTORY` as `NotDirectory`, and `ERROR_ACCESS_DENIED` as `PermissionDenied`.
`open_host_read` and `open_host_read_bytes` open a regular file; for a directory they open the host produces `IsDirectory`, and for another kind of object they open `Unsupported`, each a runtime-synthesized condition that closes what was opened. The other four open an existing directory and never create one; for an object that is not a directory the host produces `NotDirectory`. `open_host_directory` and `open_host_directory_bytes` produce the read and write halves of the one directory the lookup opened, which close separately, and spend two handle credits; when either half cannot be obtained, the host produces `Err`, holds neither half and spends no credit. A directory a host-path open produces is an ordinary `DirectoryRead` or `Directory`, below which the name rule above holds.

| Opaque struct | Changes by itself | Settles once |
|---|---|---|
| `RelativePath` | no | no |
| `DirectoryRead` | no | no |
| `DirectoryWrite` | no | no |
| `ReadFile` | no | no |
| `WriteFile` | no | no |
| `DirectorySource` | no | no |
| `HostPaths` | no | no |

`std::net`, the record `net/module.wfm`:

```
alias HandleFactory = pkg::io::HandleFactory;
alias IoError = pkg::io::IoError;
alias ReadStop = pkg::io::ReadStop;
alias Instant = pkg::time::Instant;
alias CancelWatch = pkg::time::CancelWatch;

public opaque nocopy struct SocketAddress {
}

public opaque nodrop struct TcpListener {
}

public opaque nodrop struct TcpReceive {
}

public opaque nodrop struct TcpSend {
}

public struct TcpConnection {
  public receive: TcpReceive;
  public send: TcpSend;
}

public struct AcceptedConnection {
  public connection: TcpConnection;
  public peer: SocketAddress;
}

public enum IpAddress {
  Ipv4(public a: u8, public b: u8, public c: u8, public d: u8);
  Ipv6(public a: u16, public b: u16, public c: u16, public d: u16, public e: u16, public f: u16, public g: u16, public h: u16);
}

public fn socket_address_v4(a: u8, b: u8, c: u8, d: u8, port: u16) -> result: SocketAddress pure doc "Returns the IPv4 socket address a.b.c.d with port.";

public fn socket_address_v6(a: u16, b: u16, c: u16, d: u16, e: u16, f: u16, g: u16, h: u16, port: u16) -> result: SocketAddress pure doc "Returns the IPv6 socket address whose eight groups are a to h, with port.";

public fn socket_address_ip(address: &SocketAddress) -> result: IpAddress reads(address) doc "Returns the family and the address of address: Ipv4 with its four octets, or Ipv6 with its eight groups, each in written order [PRE-2].";

public fn socket_address_port(address: &SocketAddress) -> result: u16 reads(address) doc "Returns the port of address [PRE-2].";

public fn tcp_listen(factory: &HandleFactory, address: &SocketAddress) -> result: Result<TcpListener, IoError> reads(address), writes(factory) waits doc "Opens a TCP listener bound to address.";

public fn tcp_accept(factory: &HandleFactory, listener: &TcpListener, deadline: Option<Instant>, cancel: &CancelWatch) -> result: Result<AcceptedConnection, IoError> reads(cancel), writes(factory), writes(listener) waits doc "Accepts the next connection on listener and returns it with the address of its peer; DeadlinePassed or Cancelled reports that the wait ended with no connection accepted.";

public fn tcp_connect(factory: &HandleFactory, address: &SocketAddress, deadline: Option<Instant>, cancel: &CancelWatch) -> result: Result<TcpConnection, IoError> reads(address), reads(cancel), writes(factory) waits doc "Opens a TCP connection to address; DeadlinePassed or Cancelled reports that the wait ended with no connection opened.";

public fn receive_next(receive: &TcpReceive, destination: &[u8], start: u64, end: u64, deadline: Option<Instant>, cancel: &CancelWatch) -> result: Result<u64, ReadStop> reads(cancel), writes(receive), writes(destination) waits contract {
  requires start <= end;
  requires end <= destination^.len;
  ensures when Ok(value: next): start <= next;
  ensures when Ok(value: next): next <= end;
} doc "Receives bytes into destination from start toward end with one host receive; Ok carries the index after the last byte received, ReadEnd reports that the peer finished sending, and DeadlinePassed or Cancelled reports that the wait ended with no byte received.";

public fn send_once(send: &TcpSend, source: &[u8], start: u64, end: u64, deadline: Option<Instant>, cancel: &CancelWatch) -> result: Result<u64, IoError> reads(source), reads(cancel), writes(send) waits contract {
  requires start <= end;
  requires end <= source^.len;
  ensures when Ok(value: next): start <= next;
  ensures when Ok(value: next): next <= end;
} doc "Sends bytes of source from start toward end with one host send; Ok carries the index after the last byte sent, and DeadlinePassed or Cancelled reports that the wait ended with no byte sent.";

public fn local_address(receive: &TcpReceive) -> result: Result<SocketAddress, IoError> reads(receive) doc "Returns the address of this end of the connection whose receiving half is receive, as the host reports it [PRE-2].";

public fn listener_address(listener: &TcpListener) -> result: Result<SocketAddress, IoError> reads(listener) doc "Returns the address listener is bound to, as the host reports it [PRE-2].";

public fn close_listener(factory: &HandleFactory, listener: TcpListener) -> result: Result<unit, IoError> writes(factory) waits doc "Closes listener.";

public fn close_receive(factory: &HandleFactory, receive: TcpReceive) -> result: Result<unit, IoError> writes(factory) waits doc "Closes the receiving half of a connection.";

public fn close_send(factory: &HandleFactory, send: TcpSend) -> result: Result<unit, IoError> writes(factory) waits doc "Closes the sending half of a connection.";
```

`TcpConnection` and `AcceptedConnection` have ordinary public constructors, fields, partial-move and destructuring rules, and their linearity follows their fields. No relation between two fields is implied by constructing either.
A `SocketAddress` is one IPv4 address or one IPv6 address together with a port. `socket_address_v4` gives the IPv4 address whose four octets in written order are `a` to `d`, `socket_address_v6` gives the IPv6 address whose eight 16-bit groups in written order are `a` to `h`, and each gives `port` as its port. The peer the host produces for a call of `tcp_accept` and the addresses it produces for calls of `local_address` and `listener_address` are its report of one endpoint in that same form: its family is the family the host reports, so an IPv4 peer that the host reports through an IPv6 listener as an IPv4-mapped address is an IPv6 address, and an IPv6 report keeps its address and port without its scope identifier or flow label. `tcp_listen` and `tcp_connect` establish a socket from a `SocketAddress`, which is an IPv4 address or an IPv6 address, and a connection `tcp_accept` returns belongs to such a listening socket, so the host reports the endpoint of every socket a program holds as one of those two families. A host report of any other form, whether of a third family or too short to hold the address of its family, is a failure of the trusted base [SCOPE-3]: the host terminates the execution with a report, and no context resumes from `tcp_accept`, `local_address` or `listener_address` with an address. `socket_address_ip` returns `Ipv4` carrying the four octets of an IPv4 address, or `Ipv6` carrying the eight groups of an IPv6 address, in written order, and `socket_address_port` returns the port. For all arguments, `socket_address_ip` of `socket_address_v4(a: a, b: b, c: c, d: d, port: p)` returns `Ipv4(a: a, b: b, c: c, d: d)`, `socket_address_ip` of `socket_address_v6` returns `Ipv6` with that call's eight groups in the same order, and `socket_address_port` of either returns `p`. Reading an address reads only that value.
For a call of `local_address`, the host produces its report of the local endpoint of the connection whose receiving half `receive` is: for a connection `tcp_accept` returned, the address and port its peer reached; for a connection `tcp_connect` opened, the address and port the host gave its own end. A receiving half denotes its connection until `close_receive` consumes it, whether or not the sending half has been closed. The query transfers no byte and leaves the connection's state unchanged.
For a call of `listener_address`, the host produces its report of the endpoint the listener `listener` is bound to, which for a listener opened on port 0 is the port the host chose. A listener denotes its endpoint until `close_listener` consumes it. The query accepts no connection and leaves the listener's state unchanged. For a host refusal of either query the host produces `Err` carrying its code and origin 10.

| Opaque struct | Changes by itself | Settles once |
|---|---|---|
| `SocketAddress` | no | no |
| `TcpListener` | no | no |
| `TcpReceive` | no | no |
| `TcpSend` | no | no |

`std::process`, the record `process/module.wfm`:

```
alias IoError = pkg::io::IoError;
alias Instant = pkg::time::Instant;
alias CancelWatch = pkg::time::CancelWatch;
alias HandleFactory = pkg::io::HandleFactory;
alias InputStream = pkg::io::InputStream;
alias OutputStream = pkg::io::OutputStream;
alias Args = pkg::text::Args;
alias Directory = pkg::fs::Directory;
alias HostPaths = pkg::fs::HostPaths;
alias Clock = pkg::time::Clock;
alias WallClock = pkg::time::WallClock;

public opaque nocopy struct ExitStatus {
}

public opaque nocopy struct StopSignals {
}

public opaque nodrop struct StopListener {
}

public enum StopKind {
  Interrupt();
  Terminate();
}

public opaque nocopy struct MemoryMeter {
}

public opaque nocopy struct ProcessExit {
}

public struct Inputs {
  public args: Args;
  public drivers: u64;
  public cwd: Directory;
  public stdout: OutputStream;
  public stderr: OutputStream;
  public handles: HandleFactory;
  public stdin: InputStream;
  public clock: Clock;
  public wall_clock: WallClock;
  public stops: StopSignals;
  public memory_meter: MemoryMeter;
  public host_paths: Option<HostPaths>;
  public process_id: Option<u64>;
  public exit: ProcessExit;
}

public fn exit_status(code: u8) -> result: ExitStatus pure doc "Returns the status that reports code when the entry returns it or exit_now ends the execution with it.";

public fn exit_share(exit: &ProcessExit) -> result: ProcessExit reads(exit) doc "Returns an exit capability that ends the same execution as exit.";

public fn exit_now(exit: &ProcessExit, status: ExitStatus) -> result: unit writes(exit) waits doc "Ends the execution with status as PRE-2 states; the call does not complete.";

public fn stop_listen(factory: &HandleFactory, stops: &StopSignals) -> result: Result<StopListener, IoError> reads(stops), writes(factory) doc "Spends one handle credit and starts intercepting stop requests; a second listener while one is open returns ResourceBusy.";

public fn stop_next(factory: &HandleFactory, listener: &StopListener, deadline: Option<Instant>, cancel: &CancelWatch) -> result: Result<StopKind, IoError> reads(cancel), writes(factory), writes(listener) waits doc "Returns the next stop request in runtime observation order, keeping requests observed while no context waits; requests the host merged before runtime observation arrive as one.";

public fn close_stop_listener(factory: &HandleFactory, listener: StopListener) -> result: Result<unit, IoError> writes(factory) waits doc "Closes listener, restores the host default and returns its handle credit.";

public fn meter_share(meter: &MemoryMeter) -> result: MemoryMeter reads(meter) doc "Returns a meter that observes the same process memory as meter.";

public fn heap_in_use(meter: &MemoryMeter) -> bytes: u64 writes(meter) doc "Returns the program heap bytes counted as specified by PRE-2.";

public fn resident_bytes(meter: &MemoryMeter) -> bytes: Option<u64> writes(meter) doc "Returns Some resident bytes reported by the host, or None when unavailable.";

public fn release_map_reserve<V: drop>(map: &ConcurrentHashMap<V>, meter: &MemoryMeter) -> freed: u64 reads(map), writes(meter) doc "Releases map reserve storage as specified by PRE-2 and returns the decrease in program heap bytes.";

public struct OpenFilesLimit {
  public soft: u64;
  public hard: u64;
}

public fn open_files_limit(factory: &HandleFactory) -> result: Result<OpenFilesLimit, IoError> reads(factory) doc "Returns the soft and hard limits on the files the process may hold open, as specified by PRE-2.";

public fn raise_open_files_limit(factory: &HandleFactory, wanted: u64) -> result: Result<OpenFilesLimit, IoError> writes(factory) doc "Raises the soft limit on the files the process may hold open to wanted, as specified by PRE-2.";
```

`Inputs` is the struct of the invocation's values: an entry [PROG-3] may take it as its parameter, and the invocation then supplies each of its fields as this rule states. `Inputs` and `OpenFilesLimit` have ordinary public constructors, fields, partial-move and destructuring rules, and their linearity follows their fields. No relation between two fields is implied by constructing either.
When the invocation supplies `Inputs`, its `drivers` field holds the number of drivers the runtime uses to execute contexts [WAIT-2], after applying the runtime's configuration and host rules. That count is an input of the execution [EXEC-7], fixed before the entry runs, fixed for the whole execution, and at least one. Driver threads may start on first need; their later start must establish that same number of drivers. A runtime unable to establish it stops with a report under [SCOPE-3]. These guarantees describe the invocation-supplied value; source construction and assignment retain the ordinary field rules [TYPE-2, SET-1].
On an embedded, single-threaded or single-driver target the count is one. On a target supporting multiple drivers, the runtime first selects a requested count by the following table, then uses one on a host without a kernel completion ring and otherwise clamps the selected count to at least one and at most its driver upper bound. The available CPU count is the number of CPUs on which the process may run.

| `WF_DRIVERS` setting on a target supporting multiple drivers | selection |
|---|---|
| Unset, empty, or an integer equal to zero | The available CPU count. |
| A positive integer at most the runtime's driver upper bound | That integer. |
| A negative integer, an integer over the runtime's driver upper bound, or text the runtime's integer parser does not accept | Stop before entry with a configuration diagnostic and no program outcome [SCOPE-3]. |

When the invocation supplies `Inputs`, its `process_id` field holds `Some` containing the identifier the host gives the operating-system process executing the program, which is the value of `getpid` on POSIX and of `GetCurrentProcessId` on Windows, on a host that gives that process an identifier, and `None` on a host that gives it none. That value is an input of the execution [EXEC-7], fixed before the entry runs and for the whole execution; this describes the invocation-supplied value, and source construction and assignment retain the ordinary field rules [TYPE-2, SET-1].
`ProcessExit` is a capability of the invocation, which supplies it as the `exit` field of `Inputs`; `exit_share` returns a further capability for the same execution, so a spawned context can hold one [WAIT-3]. `exit_now` is the one host function of these modules whose permitted histories end with its call's context end event [HOST-2, EFF-4], which carries the status the call is given [EXEC-8]. A status that `exit_status` returns reports its `code`: the build reports it as the code the process exits with, whether the entry returns it or `exit_now` ends the execution with it [EXEC-8].
`StopSignals` is a capability of the invocation. While no `StopListener` is open, the host default applies: on POSIX the signal's default action is a host termination of [HOST-2], which may come at a point where no context is in a host call. POSIX SIGINT and Windows CTRL_C_EVENT produce `Interrupt`; POSIX SIGTERM and Windows CTRL_BREAK_EVENT, CTRL_CLOSE_EVENT, CTRL_LOGOFF_EVENT and CTRL_SHUTDOWN_EVENT produce `Terminate`. A stop request is an input of the execution [EXEC-7]. A termination the host imposes after its grace period is a host termination at that point.
`MemoryMeter` observes this execution's process memory. The heap the program holds consists of the requested bytes of every live allocation made for emitted program storage, including direct page and directory allocations, plus the granted sizes of live runtime-pool blocks and the requested bytes of the host descriptor registry. Allocator usable-size rounding, unused pool reserves, released blocks retained by an allocator, executable mappings and stacks do not contribute to that holding. An empty frame block a context keeps as a spare for later calls is unused pool reserve. Moving the block into that reserve releases its grant for heap accounting, and reusing the block allocates its grant again. When nothing allocates or releases while the host takes the reading for a call of `heap_in_use`, neither another context nor a statement of the call's own context that overlaps it [PAR-1], the reading it produces equals that holding. Otherwise the nonnegative reading may differ from the holding at every single instant during the reading by at most the bytes those concurrent allocations and releases moved. For a call of `resident_bytes`, the host produces `Some` containing the operating system's resident set size of the process, which includes resident pages independently of whether their allocations remain live, or `None` when it cannot report it; a failure to obtain a resident-set reading does not terminate the execution. Each memory reading is an input of the execution [EXEC-7], as a clock reading is; reads write their meter, and meters related by `meter_share` observe the same process with ordering governed by [HOST-1]. Through a `MemoryMeter`, `heap_in_use`, `resident_bytes` and `release_map_reserve` observe the process memory, which the host changes with no write by the program.
A call of `release_map_reserve` changes no entry of the map its argument names. The host may release storage the map holds beyond what holding its entries needs, and produces the number of bytes by which that release lowers the heap the program holds, which is an input of the execution [EXEC-7].
The open-files limit is the host's per-process limit on the files a process may hold open. For calls of `open_files_limit` and `raise_open_files_limit` the host reads and changes it by the following table, where a limit the host reports as unlimited reads as 2^64 - 1, for a refusal by the host it produces `Err` carrying its code and origin 11 and changes nothing, and each reading is an input of the execution [EXEC-7].

| Host | `open_files_limit(factory: f)` | `raise_open_files_limit(factory: f, wanted: w)` |
|---|---|---|
| POSIX | `Ok` containing the soft and hard `RLIMIT_NOFILE` limits `getrlimit` reports | `Ok` containing the limits, unchanged, when w is at most the soft limit; otherwise the outcome of `setrlimit` setting the soft limit to w and keeping the hard limit, which the host refuses when w exceeds the hard limit, and whose success returns `Ok` containing the limits `getrlimit` reports after it and adds max(0, c(m) - c(n)) credits to the budget f draws on, n being the soft limit before the call and m the soft limit after it |
| Every other host, Windows included | `Unsupported`, a runtime-synthesized condition | `Unsupported`, a runtime-synthesized condition, changing nothing |

| Opaque struct | Changes by itself | Settles once |
|---|---|---|
| `ExitStatus` | no | no |
| `StopSignals` | no | no |
| `StopListener` | no | no |
| `MemoryMeter` | yes | no |
| `ProcessExit` | no | no |

Rejection: none.

## C. Worked example

This appendix owns the complete program in byte-exact canonical form.

[EX-1] The following complete program is byte-exact canonical form:

```
alias ExitStatus = std::process::ExitStatus;
alias exit_status = std::process::exit_status;

enum Sign {
  Neg();
  Zero();
  Pos();
}

fn sign_of(x: i32) -> result: Sign pure {
  doc "Conditional value produced by returning from branches (canonical for return position).";
  if x < 0_i32 {
    return Sign::Neg();
  } else if x == 0_i32 {
    return Sign::Zero();
  } else {
    return Sign::Pos();
  }
}

fn fill_eight() -> total: u64 pure {
  doc "A Slots window appended by place_back under a counted header invariant, then measured.";
  let r = slots_new::<u64, 8>();
  for (
    i in 0_u64..8_u64,
    invariant h: r.len == i
  ) {
    place_back(window: &r, value: i);
  }
  let n = r.len;
  return n;
}

fn main() -> status: ExitStatus pure {
  doc "let-initializer match with give and a reference read through postfix access.";
  let a = 40_i32;
  let p = &a;
  let v = match p^ +checked 2_i32 {
    Ok(value: w) => {
      give w;
    }
    Err(error: e) => {
      let failed = exit_status(code: 1_u8);
      return move failed;
    }
  }
  let code = cvt::<i32, u8>(v);
  let success = exit_status(code: code);
  return move success;
}
```

Rejection: none.
