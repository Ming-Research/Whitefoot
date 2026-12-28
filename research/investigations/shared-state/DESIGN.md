# Shared state: one handle, locked by parts

This record keeps the working names of the discussion, `Table` and `Keys`;
specification v0.86 names them `KeyedTable` and `KeySet`, with `KeyedEntries`
for the entries a binding names over a set (`design/language/waiting/shared-objects/keyed-tables`).

## The question

A shared object is state that several contexts reach through `Shared<T>`
handles, only inside an atomic statement whose block has exclusive access to
the state [SHARE-1, SHARE-2, SHARE-3]. firn's keyspace needed more than one
lock. PR #202 added a second sharing primitive, `SharedMap<V>`, with keyed
and whole-map statements and rules for nesting them, and PR #208 added shared
reads of one key, holding only the entries a whole-map statement reaches, and
a condition over the whole program that kept the second sound.

On 2026-10-02 the owner judged that direction a workaround that had grown
without a design ("`Shared<store>` is a hack, like interior mutability plus a
reference count; SharedMap enlarged the workaround without thinking it
through, so the trouble keeps growing", written in Chinese), and asked for a
design that

1. makes sharing between spawned contexts convenient,
2. keeps concurrency safe, including freedom from deadlock, and
3. handles locking a part of a shared thing, such as a shared hash map,
   elegantly, which the first design had not considered.

This record holds the design reached in that discussion, its grounds, and the
alternatives refused on the way. The owner's rulings are quoted as given,
translated from Chinese.

## Why the first design grew special forms

- A handle is an owned value, and two handles can name one object. The
  checker takes two roots as two storages, so one statement holding two
  objects could form two writable references to one state. The first design
  deferred several objects in one statement for exactly this reason
  ([shared objects](../io-model/SHARED.md#why-a-statement-and-not-a-function)).
- Without several objects in one statement, freedom from deadlock had to come
  from holding one object at a time: object statements do not nest, and state
  that changes together must live in one object. firn's `Meta` holds its
  expiry queue, its append-only buffer, its client count, its stop flag and
  its random seed under one lock.
- A map needs blocks that hold several parts at once: an entry and the log,
  or several entries. Each need became a statement form (keyed, whole-map, an
  entry under a held map state), a table of what may nest in what, an
  exception by which one form counts as no waiting call, and, once statements
  on different entries ran beside each other, a rule about blocks that run
  two object statements and a condition over the whole program
  ([holding only the entries](../concurrent-map/DESIGN.md#holding-only-the-entries-a-statement-reaches)).
- In `atomic s = &h { }` the target and its binding repeat what the compiler
  already knows, but the block's extent does not: which statements form one
  step cannot be inferred, which is why the first design refused an implicit
  scope. With one object the target and the extent coincide; with a map they
  separate, and the special forms were one target per statement standing in
  for one extent over several targets.

## The design

### Sharing: owned handles and a count

Sharing is unchanged: `shared_new` makes a state, `shared_share` makes
another handle to it, each context holds its own handle, and the state is
released with the last one [SHARE-1]. A spawn still takes values [WAIT-3].

A spawn taking references to a state its starter owns was considered and
refused. The owner's objection settled it: passing references removes only
the reference count, while the content is still reached only under an
exclusion established at run time. An effect row cannot describe that content
as written: a row entry excludes every other access for the whole call, a
spawned call lasts its context's life, so `writes(store)` would forbid the
second spawn ("once it is written there is no parallelism"). And because the
same state can be reached through two names either way, its identity is
checked at run time, which owned handles serve as well.

### Meaning: a block owns the whole state at one point

    atomic s = &h when g { body }

with the guard optional. The body executes with exclusive access to the whole
state the handle `h` names and takes effect at one point, and the statements
on one state take effect in one order [SHARE-3]. This is today's object
statement unchanged. An implementation may hold less than the whole state
wherever the program's outcomes are those it has under exclusive access (the
sentence [SHARE-3] gained in v0.86). Everything below about parts is that
liberty: the owner's words were "it is still an optimization, with the same
effect as locking the whole object".

### Parts

- A *keyed table* is a field type of a shared state (`Table<V>`, name open).
  It holds an `Option<V>` entry for every byte string, its key. Its entries
  can be locked one by one, and an operation on the whole table, such as
  counting its `Some` entries, locks it whole.
- The table is the only type whose parts are identified by values known at
  run time. It appears only as a field of a shared state, is built empty with
  a capacity inside the argument of `shared_new`, and is never moved into or
  out of a state whole, so it has no second, unshared representation to
  convert to and from. The owner later withdrew this confinement (Q18): a
  table is a value `keyed_table_new` builds, with the one representation
  wherever it is, and a statement may write over a state's table or swap it,
  which exchanges the tables' entries so the state's table never moves
  (compiler/waiting-contexts/state-locks).
- `SharedMap<V>` disappears: `Shared<Table<V>>` is the old map, and
  `SharedMapState<V>` is the table.
- The table's interior stays concurrent in the runtime. Entries under
  different keys are inserted, removed and moved to a larger table by
  different contexts at the same time, so the table's structure must allow it;
  a single-threaded hash map inside a state could only be locked whole, which
  is firn before PR #202 ([the cell design](../concurrent-map/DESIGN.md#the-cell-design)).

### Entries are named in the header

The header of an atomic statement is evaluated before its block. A table's
entries are reached only through bindings in that header:

    atomic s = &store^.state, slot = &s^.map[key] { ... slot ... }
    atomic s = &store^.state, slots = &s^.map[keys] { ... slots^[i] ... }

- Every key a statement uses on one table must be known before any of that
  table's entries is locked, because they are locked together in one order
  (below). The header is the place the language already evaluates first;
  today's keyed statement `atomic e = &m[k]` had no such problem because its
  key was in its target.
- The table has no index operation inside a block. A key computed inside a
  block cannot be used on the table, since there is nowhere to write it; an
  attempt is a type error at the index, not a rule about where keys come
  from.
- A key set named in the header cannot be changed in the block: the binding
  refers to it, and a write to it invalidates the binding [REF-2].
- Object fields need no header binding, since their identity is fixed by the
  declaration: the body writes `s^.meta.log`.
- Operations on the whole table are written in the body and lock the table
  whole. Nothing else ever locks a whole table, so no slow path appears
  unwritten.

Half of `hold` came back, as the owner agreed: parts whose identity the
declaration fixes are found by the compiler, and parts whose identity is a
value are named before the block.

### Keys: a set in insertion order

`KeySet` is an ordinary value, built before the statement by ordinary code:

- it owns copies of its keys, since an aggregate holds no reference [REF-3];
- its keys are kept in the order each was first inserted, and a key
  inserted twice is one element;
- `key_set_insert` answers the key's index, that of its first insertion,
  so a program keeps a key's last value or count in its own data at that
  index;
- iterating it visits the keys in that order; the entries are locked in an
  order of the runtime's, all of them when the statement begins, so the
  visiting order and the locking order need not agree;
- two different positions are two different keys, so `slots^[i]` and
  `slots^[j]` for different `i` and `j` are different entries.

The first version kept the keys in byte order, each with a payload, so that
the order a reader saw was the locking order. The owner replaced it on
2026-10-04 (direction E of "MSET after the redesign", below): commands need
their arguments' order, and keeping byte order at every insertion was the
key set's cost in `MSET`.

The multi-key commands keep their Redis results: `MSET` keeps for each index
the last value's position, so the last value wins; `DEL` acts on a key once,
at its first index; `EXISTS` counts each argument, so a key named twice
counts twice.

### Locking: order, taking and release

- **Units (first layout).** Each table is a unit whose entries are locked by
  key, or whole. All other fields of the state form one unit together, as
  today's object lock does. Units are ordered by the declaration order of
  their first fields, and one table's entries by the runtime's order of their
  keys, a hash of each key and then its bytes (the first layout used the
  keys' byte order, which "Keys: a set in insertion order" replaced).
- **Taking.** The implementation takes each unit before the block first uses
  it, and takes an earlier unit before any later one. A table's entries named
  in the header are taken in one step, sorted, before the guard and the block,
  since the take reads the keys the statement reads when it begins; a later
  unit, such as the log after the entries, is taken only on the path that
  reaches it: `INCR` takes the log only when it logs.
- **Release.** After the statement's last taking on a path, a unit may be
  released once the block no longer uses it or any reference derived from it.
  The first implementation releases every unit when the block ends.
- **One point.** Every taking precedes every release, which is two-phase
  locking, so every execution equals one in which the statements on a state
  run one after another, each with the whole state to itself. A block's
  behaviour depends only on what it reads, and it reads what it would read in
  that serial execution.
- **No deadlock.** Every wait is for a lock that comes after every lock the
  waiter holds: a later unit is later in the order, and one table's entries
  are taken together, sorted. A cycle of waits would need a lock to come after
  itself. A block contains no waiting call and no atomic statement [SHARE-2],
  so it waits for nothing else.
- **No order rule in the source.** A statement holds parts of one state only,
  without a rule saying so: a state's content is reached only through its own
  binding, and a block contains no atomic statement. The order is the
  implementation's, applied the same way to every statement.

### Type invariants

A type invariant is owed at a construction and at a function's entry, not
over a value's whole life, and [TYPE-11] already makes the edges of an atomic
block on a state of such a struct points of the same kind: established at the
block's entry and owed at every edge leaving it, the monitor invariant of the
concurrency model
([section 5](../io-model/CONCURRENCY-MODEL.md#5-monitor-invariants)). Locking
by parts does not weaken it: by the two-phase argument above, each block runs
as it would with the whole state, where the invariant held at its entry, and a
block's behaviour depends only on what it reads. (In the discussion I first
called this a next step; the specification has carried it since v0.82.)

### Guards

A guard reads parts and writes nothing. When it is false the statement
releases everything it holds and waits until another statement writes a part
the guard read, then takes its parts again and re-evaluates. Waking more often
than needed changes nothing, since how often a guard is evaluated is not
observable [SHARE-3]: the first implementation wakes a guard that reads an
entry at any write to that entry's table. A guard on an entry is what a
blocking pop needs, which the first design could not express.

The promise that a begun statement whose guard stays true takes effect
[WAIT-2] is restated for a state of several units: each lock is taken in
finitely many steps, a table's entries through the wait bound that ends in the
table's line of whole holds, and other units through the object lock's
handoff.

### The layout is chosen in lowering

No rule a program sees depends on which fields share a lock: the order and the
taking points are the implementation's. The first layout above follows from
the declaration alone. A finer one, such as a lock per field that blocks touch
separately, may use the whole program, because an entry's composition lowers
its whole closure (the incremental-compilation decisions in
`design/compiler/incremental-compilation.md`). If composition ever stops
lowering the whole closure, the layout must again follow from the declaration
alone; the design tree records that dependency where the layout is chosen.

### What leaves the language

- the handle type `SharedMap<V>` and the functions `shared_map_new`,
  `shared_map_share` and `shared_map_count` as they stand;
- the four target forms of [SHARE-2] and the table of what each block may
  contain;
- the statement on an entry under a held map state, `atomic e = &s^[k]`, and
  the exception that counts it as no waiting call;
- the rule about blocks that run two object statements and the condition over
  the whole program that PR #208 added;
- the pre-run of a block's key computations (the twin of PR #208) and its
  five conditions.

## The runtime

- **The table** is today's concurrent index unchanged in role: cells with a
  lock bit and a claim bit, claims of empty cells for new keys, cooperative
  moves to a larger table, probes that take no lock, reader counts, the gate
  and tickets of whole holds, and sets of entries locked in one order
  ([the cell design](../concurrent-map/DESIGN.md#the-cell-design),
  [holding only the entries](../concurrent-map/DESIGN.md#holding-only-the-entries-a-statement-reaches)).
- **The other unit** is today's object lock and its queue of parked contexts.
- **A state hold** takes a statement's units in order. A table that falls back
  to its whole hold, after a wait past its bound, for two keys of one hash, or
  when its new keys do not fit its cells, does so at its own place in the
  order: it holds more than asked, with the same outcomes.
- **Reader counts.** A statement that only reads an entry adds one to the
  entry's reader count and subtracts it after, two locked read-modify-writes
  where an exclusive hold takes one. `GET` answers 2.6% lower on 4 server
  CPUs and 4.0% lower on 1, while readers of one list double
  ([shared reads](../concurrent-map/DESIGN.md#shared-reads-of-one-key)). The
  owner accepted the cost (Q7) and asked for other remedies later.

## firn under the design

Every atomic statement of firn at `cea9188d4` was mapped onto the design: 56
statements in nine files.

- **19 disappear into the bodies around them.** 16 object statements nested
  in entry or whole-map blocks become uses of `s^.meta` in the one body, and
  the 3 entry statements under a whole-map state become `slots^[i]`. Each
  nested object statement is the last action of its body, so folding it in
  moves no read or write; only `run_expire` holds two, in the two branches of
  one `if`.
- **12 statements on one key** become
  `atomic s = &store^.state, slot = &s^.map[key] { ... }` with their bodies
  unchanged. Seven only read; five write only to remove an expired key.
- **13 statements on one key also reach `meta`**, always on a conditional tail
  of the body: to log the change, and for `EXPIRE` and `SET` with an expiry to
  queue the expiry. In every one but `SET`, whether `meta` is reached depends
  on what the block finds in the entry, so only the block can decide it. With
  `meta` declared after `map`, the lowering takes it at its first use, after
  the entry, and holds it as briefly as today's nested statement did.
- **3 statements on several keys** move their key computation into a `Keys`
  built before the statement: `DEL` with no payload, since a key named twice
  is removed and counted once today; `EXISTS` with an occurrence count, since
  a live key named twice counts twice and an expired one counts zero today;
  and `MSET` with the position of each key's last value. Their loops visit
  distinct keys in the order the command first names them, so the removals
  of keys they find expired are recorded in that order, as Redis records
  them; with the first layout's byte order those records came out in byte
  order, which replayed to the same state but was not Redis's file. The one-key branches of `DEL` and
  `EXISTS` exist only because their many-key statements held the whole map,
  and can fold into them.
- **1 statement counts the table** (`DBSIZE`) and holds it whole, as today.
- **8 statements reach only `meta`**: the client count, the random seed, the
  stop flag, the expiry worker's batch and the append-only writer's exchange of
  its buffer every 10 ms. One of them carries the only guard,
  `when s^.meta.clients == 0_u64`. They leave the table's entries free because
  the table is a unit of its own, and the guard is woken by writes to the unit
  holding `meta`, not by every write to an entry.
- **None fails to fit.** No key is computed in a block from what the block
  writes or from shared content. The one key that comes from shared content,
  `expire_key`'s, is taken out of the expiry queue by an earlier statement of
  its own, and `expire_key`'s check that the entry still expires at the queued
  instant covers the gap. No two keys of the map become known at different
  points, and no guard reads an entry.
- **Handles.** `Keyspace` becomes a `Shared<KeyspaceState>` handle beside the
  `logging` flag, and `KeyspaceState` holds `map: Table<Entry>` and then
  `meta: Meta`. `keyspace_new` makes one state and `keyspace_logging` shares
  one handle. `logging` stays outside the state: replay runs through a handle
  whose flag is false while the serving handles carry true, and the bodies
  read it as an ordinary field of the handle's holder.

## Measured

`redis-bench.sh quick` on the owner's i9-14900K under WSL2, firn at
`f8ca277a9`, and then with the two fixes below, against firn at `cea9188d4`,
the branch before this design, with the runs of each build interleaved
([raw lines](../../experiments/io-completion-bench/shared-state-14900k-samples.csv)).
Ratios are the head's rate to `cea9188d4`'s.

The first comparison, at `f8ca277a9`, found two costs the design did not
intend:

| Test | 4 CPUs | 8 CPUs | 16 CPUs |
|---|---:|---:|---:|
| `LPUSH` | 0.89 | 0.86 | 0.78 |
| `RPOP` | 0.88 | 0.83 | 0.82 |
| `SADD` | 0.84 | 0.86 | 0.78 |
| `HSET` | 0.89 | 0.88 | 0.83 |
| `MSET` | 0.58 | 0.19 | 0.06 |

- **`MSET`.** Every statement that names keys builds a key set, and its
  store and arena came from the context pool, whose free lists sit behind
  one lock every driver takes: about eight takes and gives for ten keys.
  The cost grew with the drivers. Each thread now keeps the last set it
  freed for its next one.
- **One hot key.** firn's client grew from 80 to 280 bytes with the
  connection commands, and a read of one of its fields through a reference
  copied the whole client first; at 280 bytes LLVM no longer removed the
  copies, and `SADD`'s compiled statement made seven copy calls where
  `cea9188d4`'s and the migration's, `0e992aa3d`, before the connection
  commands, made one
  ([profiles and copies](../../experiments/io-completion-bench/shared-state-14900k-profiles.txt)).
  A field read through a reference now loads that field alone.

After both, on 4, 8 and 16 server CPUs, `SET`, `GET`, `INCR`, `ZADD` and
`LRANGE_100` answered 0.97 to 1.02, the four tests on one hot key 0.89 to
1.00, and `MSET` 0.80, 0.84 and 0.90; with the append-only file on, on 4,
0.88 to 1.00. Two costs remain:

- `MSET` builds an ordered set that owns its keys' bytes, a binary search
  and a copy per key, where `cea9188d4`'s statement collected the keys'
  places in the request and sorted them. Profiles of `MSET` on four drivers
  show the head's time in `run_mset`, where the set's insertion is
  inlined, and in `insert_key`, where `cea9188d4`'s went to sorting its
  held keys (`sift_held`). It is the price of keys that are values when a
  statement begins.
- On one hot key the head stays 4% to 11% below on some counts. Profiles of
  `SADD` on four drivers spend 60% of the CPU waiting for the cell in both
  builds and show no further step of the head's, so the cause is unknown.

The append-only file's records and every reply are unchanged (firn under
the design, above).

## Refused along the way

- **A block with no target whose locks, keys included, the compiler derives
  from every access.** The keys of a loop such as `MSET`'s are computed inside
  the block, so the compiler had to run the part of the block that computes
  them before taking any lock: the generated code differs from the written
  code, that part runs twice and must answer the same both times, and five
  conditions guard it (PR #208 met a clock read, a key formed out of bounds
  after a dropped guard, and others). Naming entries in the header replaces
  it.
- **The whole map written in the header while only the reached entries are
  locked**: the header misstates what is locked ("the header is misleading;
  what is locked is just those few objects").
- **Locking the whole table when the keys come too late**: it lets slow code
  through unseen, against making the default the best.
- **A rule that every key used on a table must exist before the statement**:
  a rule about one container written into the language ("I want the error to
  be the language's own, from the type system or ownership").
- **Taking some locks later than others by a fixed order of kinds**, maps
  before objects: an order prescribed for one optimization ("a hack on a
  hack").
- **An order of store types inferred from every atomic statement**: it needs
  every function body.
- **Lock levels declared in store types**: unnecessary once a statement holds
  one state, whose fields already give the order.
- **An order of fields over separate handles placed in a struct**: the same
  two handles can sit in two structs in opposite orders. Sharing the struct
  whole removes that.
- **A plan before the block in which every lock is declared with `hold`**: it
  stated parts whose identity the declaration already fixes; only the part
  naming entries survives, as the header.
- **Taking each entry at its first use in code order**: two statements meeting
  two keys in opposite orders wait for each other.
- **Sharing by reference**: above.
- **Shards owned by contexts, reached by messages**: every command pays two
  hand-offs, a command over keys of two shards needs a protocol between their
  owners, and the queue between contexts is the same run-time exclusion moved,
  not removed.
- **Transactions that read optimistically and retry**: a block runs once, moves
  values and writes its context's locals, so it cannot be repeated.

## Open

- finer layouts chosen at composition;
- releasing a unit once its block no longer uses it, after the last taking;
- wait lists per entry instead of per table;
- a cheaper read of one entry than the reader count;
- `MSET`'s remaining cost (below).

## MSET after the redesign

The owner approved the names, the payload operations and the header spelling
as v0.86 wrote them (Q25), and the design landed in main as specification
v0.89. `MSET` stayed below `cea9188d4` on every measurement: 0.80, 0.84 and
0.90 on 4, 8 and 16 CPUs of the 14900K (Measured, above), and in a later
Linux runner comparison of the redesign's head 0.95 and 0.88 on one server
CPU at depths 1 and 16 and 0.84 on two at depth 16, where `SET` and `GET`
answered 0.97 to 1.00 (run 37178917372 of a withdrawn branch, whose
`published` line is this design's head). A later key-preparation design
measured worse, 0.69 in that last cell, and was withdrawn; it is not
reconsidered here.

**The question.** Which work makes `MSET` slower than `cea9188d4`, and does
keeping the key set in byte order at every `key_set_put`, the binary search,
the move of later items and the copy of the key's bytes, account for most of
it? The redesign's statement (`run_mset`, `apps/firn/commands/strings.wf`)
builds the set from the request's spans, takes the entries in the set's order,
and then copies each value from the request; `cea9188d4`'s collected the keys'
places in the request and sorted them when it took the hold. The candidates,
not exclusive: H1, the ordered insertion; H2, the copy of the keys' bytes into
the set's arena; H3, the hold over a key set and its release; H4, work in
`run_mset` around the set.

**Measurement 1, before any change.** On one Linux runner, firn images of
`cea9188d4` (`base`) and of main at `263a9c564` (`main`), each built by its own
compiler with `--full-lto`, and the `main` image again under a second name
(`main-twin`), measured interleaved by `redis-bench.sh compare` on two server
CPUs: `MSET`, `SET` and `GET` at depths 16 and 1, six passes of ten seconds,
the order reversed on even passes; then a flat `perf` profile of each image
under `MSET` at depth 16. The criteria, fixed before the run:

- a cell is valid when the median over passes of `main-twin`'s rate to
  `main`'s lies within 0.98 to 1.02, and inconclusive otherwise;
- the loss is the median of `main`'s rate to `base`'s per pass, in each
  valid `MSET` cell, with `SET` and `GET` as controls;
- the profiles attribute the loss when the symbols of one hypothesis, as a
  share of `main`'s samples per request, exceed their share in `base` by at
  least half of the loss; otherwise they do not separate the hypotheses, and
  the next measurement changes one hypothesis's work in a diagnostic image
  instead.

**Measurement 1's result: inconclusive.** Run 37186349691, an Intel Xeon
Platinum 8573C runner with four CPUs. Every image answered every check, and
`main-twin` matched `main` in every cell (medians 1.000). But the rates do
not resolve the question: redis-benchmark's own rate divides by a clock that
ticks every 250 ms, and the sized runs lasted about five seconds, so `MSET`
at depth 16 read 759,805 or 725,557 requests a second, one tick apart, and
nothing between; at depth 1 every image and test answered 200,000, the two
client threads' limit. The profiles took the same number of samples for the
same requests (52K for `base`, 51K for `main`), so at two server CPUs `main`
spent no more server CPU per `MSET` than `base`, but that run counts spinning
for a cell (`try_entry`, 13% in both) as work, and one run carries no spread.

The raw samples of the runs below that produced them, Measurements 2, 3 and 8,
are kept in
[mset-after-redesign.csv](../../experiments/io-completion-bench/mset-after-redesign.csv),
one line per measured run with its run id, image and revision.

**Measurement 2.** The same images on the same kind of runner, the rate
taken over the run's wall time and the server's CPU time per request read
from `/proc` before and after each run, at one and at two server CPUs, the
other settings as before. The criteria, fixed before the run:

- a cell is valid when the median over passes of `main-twin`'s CPU per
  request to `main`'s, and of its rate to `main`'s, lie within 0.98 to 1.02;
- the loss is the median per pass of `main`'s CPU per request to `base`'s,
  in each valid `MSET` cell, the rates beside it; `SET` and `GET` are the
  controls, and a control off by more than 0.03 makes the comparison suspect;
- the profiles at one server CPU, where no other driver contends for a cell,
  attribute a loss as Measurement 1 states.

Measurement 2's first run on a GitHub runner (37187368625) stopped at 33
minutes when the runner received a shutdown signal, before any sample was
kept; samples are now printed as they are taken. Its repeat (37189513763)
runs there, and the owner's i9-14900K, a 32-CPU Hyper-V Linux machine, runs
the same images as a self-hosted runner. There, before any sample was read,
the matrix was narrowed to depth 16, `MSET` with `SET` as the control, and
1, 4 and 16 server CPUs, about 25 minutes instead of two hours: depth 1 is
bound by the client, `GET` and `SET` control the same thing, and 1 and 16
CPUs bound the range; the criteria are unchanged.

**Measurement 2's result on the 14900K** (run 37190448134; Linux 6.8 in a
Hyper-V machine of 32 CPUs, depth 16, six passes of ten seconds). Every
cell is valid: `main-twin` to `main` lay within 0.989 to 1.012 in CPU per
request and at 1.000 in rate.

| server CPUs | `MSET` CPU per request, `main` to `base` | `MSET` rate | `SET` CPU per request |
|---|---:|---:|---:|
| 1 | 1.087 (1.396 to 1.515 µs) | 0.914 | 0.997 |
| 4 | 1.096 (2.050 to 2.221 µs) | 1.000 | 1.007 |
| 16 | 1.075 (2.179 to 2.335 µs) | 1.000 | 1.006 |

At 4 and 16 CPUs the client bounds both images' rate, about 1.04 million
`MSET`s a second, so the loss shows only as CPU. The first two passes alone
gave the same medians within 0.013, so a probe of two short passes would have
answered this question.

The profiles at one CPU, task-clock nanoseconds over the same 6,623,520
requests, attribute the 0.89 s more that `main` spends (134 ns per `MSET`):

- the statement's own work does not grow: `base`'s `run_mset`, `sift_held`,
  `wf__shared_map_held`, `hold_keys`, `key` and `release_keys` took 2.26 s;
  `main`'s `run_mset`, `insert_key`, `wf__table_hold_take`, `fill_slots`,
  `hold_keys`, `hold_release` and the unnamed addresses beside them about
  2.07 s. `insert_key` itself is 0.17 s; the ordered insertion (H1) cannot
  be half the loss;
- the request parser grows by 0.24 s: `wf_protocol.read_line`, absent from
  `base`, takes 0.35 s while `parse_multibulk` falls by 0.11 s, about 1.7 ns
  per bulk argument, which also fits `SET`'s three arguments costing 4 ns
  more;
- the cell locks grow by 0.32 s: `try_entry` by 0.18 s and `acquire_entry`
  by 0.14 s, at one CPU, where nothing contends;
- the rest, about 0.3 s, lies in addresses the report did not name.

So the profiles reject H1 as the main cause by the criterion; none of H1 to
H4 alone reaches half the loss, and two causes outside the key set appear:
the parser and the cell locks. The next measurements name the unnamed
addresses and change one cause at a time in a diagnostic image, at one CPU
and two short passes first.

**Measurement 3: the parser.** The diagnostic image `lean`
(`research/mset-lean-line`, not for merge) puts a loop for the common count
line, one to nine digits without a sign or leading zero, in front of
`read_line`, which it keeps for every other line, so replies are unchanged.
On the 14900K at one CPU, two passes of five seconds (run 37191941173):
CPU per `MSET` `base` 1.407 and 1.380 µs, `main` 1.531 and 1.519, `main-twin`
1.495 and 1.513, `lean` 1.437 and 1.498. Two short passes leave a spread of
4% in one image, too wide for a 3% effect, so the profiles decide it, over
3,312,055 requests each: `read_line` and `parse_multibulk` together took
0.345 s in `main`, the parse in `lean` 0.235 s and in `base` 0.217 s. The
parser's share of the loss, about 33 ns per `MSET`, is confirmed and is
recovered by the common-line loop. The rates still step by about 5%: the
wall time includes redis-benchmark's exit, which waits for its 250 ms tick,
so CPU per request is this comparison's measure.

The unnamed addresses are in `libc.so.6`, the largest at one address that
takes 0.107 s in `base` and 0.165 to 0.193 s in the images of `main`, which
fits the key set's copies and moves (H1 and H2) at about 20 ns per `MSET`.
`try_entry` took 0.465 s in `base` and 0.53 to 0.56 s in the others, about
20 ns per `MSET` at one CPU; its code differs from `base`'s only in a test
of the statement's own hold on an already locked cell, which this workload
never reaches, so the cause is not yet known.

**Measurement 4: every nanosecond.** The same three images on the 14900K at
one CPU, each profiled for 19,885,260 `MSET`s at 999 samples a second with
DWARF-unwound callers and every row above 0.01% kept (run 37192870481):
`base` spends 1,390.3 ns of server CPU per `MSET`, `main` 1,499.3 and `lean`
1,465.8. The per-symbol differences of `main` from `base` sum to 109.8 ns of
the 109.1 measured, and group as follows:

| Source | ns per `MSET` | Rows |
|---|---:|---|
| request parser | +38.7 | `read_line` +55.2, `parse_multibulk` -16.5; `lean` leaves +2.6 |
| statement code outside libc | -83.9 | removed: `sift_held` 100.0, `wf__shared_map_held` 91.1, `hold_keys` 43.8, `wf__shared_map_key` 33.4, `release_keys` 18.1; added: `run_mset` itself +110.4 (the key set's search and comparison inlined into it), `wf__table_hold_take` 35.2, `insert_key` 25.5, `fill_slots` 14.5, `hold_release` 9.3, `hold_keys` 7.6 |
| libc called from the statement | +114.8 | three code regions of libc, +42.0, +37.2 and +21.3, one more +9.0, and their PLT stubs +7.9 |
| cell locks | +19.4 | `try_entry` +9.8, `acquire_entry` +9.6 |
| kernel | +21.9 | send path, the same reply bytes; `lean` shows +6.7, so part is variation |
| other | +3.0 | `bytes_new` +4.3 and smaller rows |

The libc region that grows by 37.2 ns is called from `try_entry` (the
lock's key comparison, also in `base`) and from `run_mset`, where the key
set's binary search compares keys; the other regions appear only in the new
images and are below the caller report's 1% threshold. Which libc functions
they are, copies, moves or comparisons, needs libc's symbols. So the key set
does cost about 115 ns per `MSET` in libc against the old statement's sort,
but the redesigned hold saves about 84 ns in its own code, leaving the
statement about 31 ns dearer; the parser, now explained, adds 39 ns; the
cell locks 19 ns; the kernel row is within this run's variation.

**Measurement 5: libc named.** With libc's symbols installed on the 14900K,
the same profile of `base` and `main` (run 37193530245; 1,407 and 1,527 ns
of CPU per `MSET`) names the libc rows and their callers:

| Function and caller | `base` ns | `main` ns |
|---|---:|---:|
| `__memcmp_avx2_movbe` from `try_entry`, the lock's key comparison | 37.6 | 39.4 |
| `__memcmp_avx2_movbe` from `wf__shared_map_held`, the old sort's comparisons | 35.2 | 0 |
| `__memcmp_avx2_movbe` from `run_mset`, the key set's binary search, inlined | 0 | 89.5 |
| `__memmove_avx_unaligned_erms` from `insert_key`, the key's bytes copied and the later items moved | 0 | 52.7 |

So the key set's libc work is its search, 89.5 ns against the old sort's
35.2 ns of comparisons, and its copy and move, 52.7 ns; the two calls per
key, a copy of about 16 bytes and a move of the items after it, are one
function and are not separated. Against that the old statement also paid
`sift_held`, 100 ns, sorting without libc. Keeping order at every insertion
therefore costs more than one sort at the hold by roughly the difference of
those, about 30 to 50 ns, and owning the keys' bytes adds the copy.

**Measurement 6: the cell locks.** Counters in diagnostic copies of both
runtimes (`research/mset-count-base`, `research/mset-count-main`, not for
merge), over 4,194,304 `MSET` statements each on one driver: `base` made
41,941,167 calls of `acquire_entry` and 41,841,167 of `try_entry`, `main`
41,941,104 and 41,841,104, so the 19 ns are not more calls but about 1 ns
more in each of the twenty. `perf annotate` of both on the 14900K (run
37194884311) puts most samples of `acquire_entry` in both on the instruction
after the load of the probed cell's key word, a cache miss in a table of
262,144 cells, and those of `try_entry` on the compare-and-swap that locks
the cell and on the return from comparing the node's key.

The `acquire_entry` row is a moved cost: `cea9188d4` computed each key's
64-bit hash once while collecting the keys (`wf_cmap_set_add`, under
`wf__shared_map_key`) and sorted the hold by that hash, then length, then
bytes (`held_order`), so its sort compared integers and called `memcmp`
only on equal hashes; `main` sorts the key set by bytes, calling `memcmp`
for every comparison of the binary search, and computes the hash later, in
the hold's loop. The `try_entry` row, about 10 ns, stays unexplained; the
instruction profile agrees with a different cache state of the key bytes it
compares, now in the key set's store rather than in the request, and
separating that needs the processor's counters, which this virtual machine
does not expose.

**Measurement 7: three ways to build a key set.** The owner chose direction E
on 2026-10-04: a key set keeps its distinct keys in first-insertion order,
inserting returns the key's stable index, payloads leave the language, and
the order the hold locks entries in is the implementation's. Before writing
its rules, a fixture (`keyset-order-bench.c` in this directory at commit
`1b1556b6f`) builds a set from
ten keys of redis-benchmark's shape (`key:` and twelve digits from 100,000)
and yields them in lock order, three ways: v0.89's ordered insertion; E,
a 64-bit hash per key, a 32-slot index table for repeats, the key appended
and copied, and an insertion sort of the indices by hash, length and bytes
at the hold; and `cea9188d4`'s collection, places and hashes with no copy
and a heap sort. A probe on the owner's Apple M1 Pro (`clang -O2`, best of
five runs of a million sets each, run while the host was otherwise lightly
loaded): ordered 399.8 ns per set, E 140.2, `cea9188d4` 156.5. E's
checksum equals the ordered one's, so the two produce the same keys and the
same last-wins values. This is a single-threaded fixture with its own
storage; E's cost in firn is measured on the 14900K once it is implemented.
Measurement 8 superseded it, and the fixture left the tree; it
remains at that commit.

**Measurement 8: E in firn.** E implemented (PR #221) and measured on the
14900K at one CPU against `cea9188d4` (`base`) and PR #212's head
`b098d8996` (`b212`), the same commands with the byte-ordered set. The
first run (37205750504) put E at 1.476 and 1.446 µs of CPU per `MSET`
against `b212`'s 1.534 and `base`'s 1.359 and 1.383, and its profile named
two costs of the implementation, not the design: the hold's heap sort of
ten ranks, 114.8 ns, and 27 ns of `calloc`, `malloc` and `free` for firn's
per-command index arrays. Insertion over the ranks for up to 32 keys, and
one reusable array in firn's client, replaced them. The second run
(37207940703), two passes of five seconds:

| Image | CPU per `MSET`, µs | Profile ns per `MSET` |
|---|---:|---:|
| `base` | 1.388, 1.394 | 1,411.5 |
| `b212` | 1.517, 1.535 | 1,541.7 |
| E | 1.297, 1.351 | 1,402.6 |

`memcmp` fell from `b212`'s 130.9 ns to 34.4, `cea9188d4`'s 71.4 less the
old sort's share, and `memmove` from 50.0 to 8.1; `try_entry` is back at
`base`'s cost (144.1 against 146.5 ns), so the unexplained 10 ns of
Measurement 6 went with the byte-ordered set. E carries the parser's
`read_line` (56.0 ns), which PR #218 removes separately, so E without that
regression would spend about 3% less than `cea9188d4` per `MSET`.

## Independent shared-object targets

Amendment S replaces the table-field layout and header grants described above.
TYPE-9 places ConcurrentHashMap values only in Shared state; an entry may
contain a Shared map handle. SHARE-2 names each held object directly and treats
unifying state types as pairwise possible aliases. Several entries and key sets
may use one handle place; a whole target is alone on its handle place.

The checker keeps possible state-root overlap on ordinary resolved reference
paths. It removes table grants, row checks and provenance sets. Lowering owns
targets and ordered type groups in its existing atomic module. The existing map
hold record supplies per-target positions; a group sorts objects by identity and
merges duplicate objects into a primary hold. Direct single-entry targets retain
the direct lock/unlock calls. Lazy groups use aligned words rather than Boolean
address slots. These responsibilities follow the existing checker, lowering and
runtime boundaries and introduce no additional analysis pass.

Read groups share present cells. An absent key has no cell to exclude an insert,
so a multi-key read falls back to a whole read hold and probes shared None without
allocating. Guard-read entries keep exclusive holds until their watches are
registered. Split chunks retain the current write-footprint rule.

Firn separates its keys and Meta objects, names both where a command needs them,
and swaps a fresh shared map for FLUSHALL. Whole-map iteration remains a library
gap recorded in docs/todo.md; no SCAN or BGSAVE claim follows from this amendment.

### Conformance transitions

TYPE-9's position judgment changes the runtime-capacity reference case from a
rejection to acceptance; a separate generic reference instance and by-value
negative distinguish the new boundary. Rewritten map cases retain their original
observations unless the table below explicitly names a replaced observation.

| Retired case | Technical reason |
|---|---|
| share-neg-table-subscript-in-block | no table reached through a binding exists |
| share-neg-table-entry-after-replace | it assigned a table value (`set s^.map = move fresh`); no expression yields a map value now [TYPE-9], and the whole-write invalidation it showed is `share-neg-map-entry-after-swap`'s |
| share-neg-table-entry-not-through-the-binding | no header has a binding to go through; a target that is no handle is `share-neg-target-not-shared`, and a map inside a local struct is `type9-neg-map-field` |
| share-neg-table-through-a-box | `type9-neg-map-box-content` |
| share-pos-table-whole-binding-swapped | `share-pos-map-swapped` |
| share-pos-table-row-names-no-table | vacuous: a state holds no map |
| share-pos-table-local-indexed | a map that no shared object holds no longer exists (rulings 1, 3); its absent-`None` and counting observations are `share-pos-map-whole-target-entry`'s |
| share-neg-table-reached-without-binding | no state contains a map |
| share-neg-table-two-whole-bindings | the same refusal as `share-neg-target-handle-twice` |
| share-neg-table-row-names-table-without-binding | no row can reach a map except through a whole target (SHARE-2's consequence sentence) |
| share-neg-table-whole-binding-unused | the same observation as new `share-neg-target-unused` |
| share-neg-table-whole-binding-through-a-box | `type9-neg-map-box-content` |
| share-neg-table-reached-through-a-box | `type9-neg-map-box-content` |
| share-neg-table-state-alias-write | the header provenance they tested retires: a map is reached only through its own target's state, and no second binding over one state exists |
| share-neg-table-state-alias-beside-whole | the header provenance they tested retires: a map is reached only through its own target's state, and no second binding over one state exists |
| share-neg-table-state-alias-join | the header provenance they tested retires: a map is reached only through its own target's state, and no second binding over one state exists |
| share-neg-table-state-alias-backedge | the header provenance they tested retires: a map is reached only through its own target's state, and no second binding over one state exists |
| share-pos-table-whole-binding-content-write | the same observation (a `swap` through a whole target keeps it valid) is in `share-pos-map-swapped` |
| share-neg-table-owned-borrow-without-reference | there is no local map [TYPE-9]; `type9-neg-map-field` refuses its struct |
| share-neg-table-state-payload-alias | Header grants and table provenance retire; map placement is now TYPE-9 and whole writes invalidate entries under ordinary REF-2. |
| share-neg-table-state-subfield-alias | Header grants and table provenance retire; map placement is now TYPE-9 and whole writes invalidate entries under ordinary REF-2. |

The backend row-grant mutation and local-table-publication tests retire because
those mechanisms no longer exist. Their write-selection, set-index and swap
mutation tests continue against map targets. Pinned grant and local-reference
repairs retire with their diagnostics; target overlap, unused targets and ordinary
key-set/subscript repairs continue in shared_maps.rs. The old nested-table writer
fixture is replaced by a nested Shared handle; its reference permission tests
continue for whole maps and separate metadata. Runtime local-selection tests
now take explicit whole holds and retain their allocation, stability, growth and
release observations.

A single-entry read beside other targets likewise upgrades on an absent key and
rechecks it under the whole hold. Without that protection a writer could insert
that key and change the second object before its acquisition, yielding the old
absence beside the new metadata. Single-target reads require no such upgrade.

The rewritten nested-reader witness preserves both present/absent selections,
key-set agreement and its exit status 18; a reader first copies the inner handle
out and then holds its map whole in a separate statement. The replacement witness
uses a fresh shared map and swap rather than assigning a map value, which TYPE-9
no longer admits. Its exit changes from 12 to 22 because it additionally observes
the two displaced entries through the fresh handle and their count after an
equal-object swap. This is a replacement of the removed assignment mechanism,
not a changed acceptance expectation.

Found while porting: FLUSHALL's displaced map and expiry queue must leave scope
before sending its reply, as its existing resource-release description promises.
They now live in the successful branch, so both are released after the atomic
statement and before the reply. The firn introduction now describes its separate
objects rather than claiming that all commands on distinct keys never wait.

The static lock key orders a source nominal's module path before its name,
rather than comparing the two as one joined symbol. Constant and function-kind
arguments use the existing stable source-identity spelling; compilation-local
function instance numbers cannot order locks consistently across fragments.

### Rewritten and new witnesses

The mappings below retain the declared acceptance or rejection, except for the
TYPE-9 reference judgment and the replacement witness described above. Run
numbers are exact declared exits, not counts of assertions.

| Old case | Amendment S case | Declared verdict |
|---|---|---|
| type9-neg-runtime-capacity-outside-box | type9-pos-runtime-capacity-reference | run 0 |
| share-pos-table-keyed-counter | share-pos-map-keyed-counter | run 7 |
| share-pos-table-entries-start-none | share-pos-map-entries-start-none | run 13 |
| share-pos-table-key-set-entries | share-pos-map-key-set-entries | run 8 |
| share-pos-key-set-insertion-order | share-pos-key-set-insertion-order | run 37 |
| share-pos-key-set-insert-index | share-pos-key-set-insert-index | run 41 |
| share-pos-table-two-keys-one-entry | share-pos-map-two-keys-one-entry | run 9 |
| share-pos-table-beside-a-field | share-pos-map-entry-beside-an-object | run 80 |
| share-pos-table-guard-on-entry | share-pos-map-guard-on-entry | run 9 |
| share-pos-table-replaced | share-pos-map-swapped | run 22 |
| share-pos-table-key-set-counts | share-pos-map-key-set-counts | run 6 |
| share-pos-table-entry-through-a-copy | share-pos-map-entry-through-a-copy | run 6 |
| share-pos-table-count-after-writes | share-pos-map-count-after-writes | run 5 |
| share-neg-table-key-not-bytes | share-neg-map-key-not-bytes | reject SHARE-2 |
| share-neg-table-binding-unused | share-neg-map-entry-target-unused | reject SHARE-2 |
| share-neg-table-key-set-written | share-neg-map-key-set-written | reject REF-2 |
| share-neg-table-entry-after-swap | share-neg-map-entry-after-swap | reject REF-2 |
| share-neg-table-entries-past-the-set | share-neg-map-entries-past-the-set | reject OP-4 |
| share-neg-table-key-read-outside-row | share-neg-map-key-read-outside-row | reject EFF-2 |
| share-neg-table-entries-as-a-range | share-neg-map-entries-as-a-range | reject REF-4 |
| share-neg-table-key-computed-in-block | share-neg-map-key-computed-in-block | reject TYPE-5 |
| share-neg-table-key-reads-the-state | share-neg-map-key-reads-a-target | reject SHARE-2 |
| share-neg-table-key-moved | share-neg-map-key-moved | reject SHARE-2 |
| share-pos-table-as-the-state | share-pos-map-as-the-state | run 6 |
| share-pos-table-entries-through-a-set-reference | share-pos-map-entries-through-a-set-reference | run 5 |
| share-pos-table-key-written-in-the-block | share-pos-map-key-written-in-the-block | run 1 |
| share-pos-table-entry-swapped | share-pos-map-entry-swapped | run 3 |
| share-neg-table-key-range-reads-the-state | share-neg-map-key-range-reads-a-target | reject SHARE-2 |
| share-pos-table-whole-binding-entry | share-pos-map-whole-target-entry | run 22 |
| share-pos-table-whole-binding-entries-over-set | share-pos-map-whole-target-entries-over-set | run 3 |
| share-pos-table-whole-binding-count-sees-own-writes | share-pos-map-whole-target-count-sees-own-writes | run 21 |
| share-pos-table-whole-binding-passed-to-callee | share-pos-map-whole-target-passed-to-callee | run 1 |
| share-pos-table-whole-binding-guard | share-pos-map-whole-target-guard | run 1 |
| share-neg-table-mixed-entry-and-whole | share-neg-target-handle-twice | reject SHARE-2 |
| share-neg-table-subscript-offset-not-a-key | share-neg-map-subscript-offset-not-a-key | reject OP-4 |
| share-neg-table-entries-place-not-borrowed | share-neg-map-entries-place-not-borrowed | reject OP-4 |
| share-neg-table-moved-key-set-offset | share-neg-map-moved-key-set-offset | reject OP-4 |
| share-neg-table-whole-row-write-invalidates | share-neg-map-row-write-invalidates-entry | reject REF-2 |
| share-neg-table-selected-key-set-write-invalidates | share-neg-map-selected-key-set-write-invalidates | reject REF-2 |
| share-pos-table-whole-binding-alias | share-pos-map-whole-target-alias | run 22 |
| share-neg-table-reference-key-set-offset | share-neg-map-reference-key-set-offset | reject OP-4 |
| share-neg-table-key-write-invalidates-payload | share-neg-map-key-write-invalidates-payload | reject REF-2 |
| share-neg-table-key-set-holder-offset | share-neg-map-key-set-holder-offset | reject OP-4 |
| share-pos-table-nested-readers | share-pos-map-handle-in-an-entry | run 18 |

| New case | Declared verdict |
|---|---|
| share-neg-target-index-not-a-map | reject SHARE-2 |
| share-neg-target-reads-a-binding | reject SHARE-2 |
| share-neg-target-unused | reject SHARE-2 |
| share-neg-target-whole-handle-twice | reject SHARE-2 |
| share-neg-targets-same-type-one-call | reject EFF-5 |
| share-neg-targets-same-type-one-root | reject REF-2 |
| share-neg-targets-type-parameter-overlaps | reject EFF-5 |
| share-pos-map-two-handles-one-entry | run 9 |
| share-pos-targets-different-types-disjoint | run 7 |
| share-pos-targets-guard-over-two-objects | run 9 |
| share-pos-targets-opposite-orders | run 6 |
| share-pos-targets-same-map-whole-and-entry | run 71 |
| share-pos-targets-same-object-two-handles | run 6 |
| type9-neg-map-box-content | reject TYPE-9 |
| type9-neg-map-entry-value | reject TYPE-9 |
| type9-neg-map-field | reject TYPE-9 |
| type9-neg-map-type-argument-in-a-result | reject TYPE-9 |
| type9-neg-runtime-capacity-type-argument-value | reject TYPE-9 |
| type9-pos-map-type-argument-behind-a-handle | run 3 |
| type9-pos-runtime-capacity-type-argument-reference | run 0 |
| share-pos-targets-repeated-type-parameter-disjoint | accept |
| share-neg-targets-const-parameter-overlaps | reject EFF-5 |
| share-neg-targets-const-expression-overlaps | reject EFF-5 |

### Firn entry-path IR comparison

The owner's criterion, stated before the comparison, is one entry lock and one
unlock on each single-key path, with no additional hold bookkeeping between
them and no added odd-alignment flag slot. This is an IR check, not a throughput
measurement. The comparison uses the amendment A compiler and firn at
`520759233bbdfd3556890c128693e30c3d0c7e48`, and amendment S at
`9d873c27c12b4abf4c147572b18c74e30fd11c16`, on macOS arm64 with Apple clang 21.0.0 (clang-2100.3.34.2), target
arm64-apple-darwin25.6.0.
For each revision, build the gate compiler and emit firn with:

```sh
perl .github/run-check.pl ir/build make -C compiler build
perl .github/run-check.pl ir/firn compiler/target/gate/whitefootc --emit-llvm --graph apps/firn/modules.wfg --entry firn -o /tmp/firn.ll
perl .github/run-check.pl ir/opt /usr/bin/clang -x ir -O2 -Wno-override-module -S -emit-llvm /tmp/firn.ll -o /tmp/firn-O2.ll
```

The observed functions are `wf_commands.run_pop.resume` and
`wf_commands.run_get.resume`. Count entry lock/unlock calls and 72-byte
`llvm.memcpy`/`llvm.memmove` calls in those functions, and inspect their
unoptimized frame allocations and the blocks containing each optimized copy.

| Observation | Amendment A | Amendment S |
|---|---|---|
| Optimized run_pop entry lock / unlock | 1 / 1 | 1 / 1 |
| Optimized run_get entry lock / unlock | 1 / 1 | 1 / 1 |
| Optimized run_pop 72-byte copies | 3 | 1, only on removal/drop |
| Optimized run_get 72-byte copies | 1 | 1 |
| run_pop frame | aggregate with two i1 flags | independent eight-byte-aligned slots, one aligned i64 lazy-group word |
| run_get frame | aggregate with i1 and existing i8 | aggregate with the existing i8, no hold flag |

Both direct entry paths retain the same lock/body/unlock sequence. Ordinary
entry work contains no added group descriptor, taken-state test or hold-state
store. run_pop's normal live-list pop accesses the held cell directly; its
remaining copy moves a removed value into its drop slot. The older raw IR had
five run_pop lock call sites and two run_get sites from lazy acquisition; the
new raw IR has one each. Those static counts do not mean the old execution took
five or two locks: optimization already reduced each to one.

The frame-alignment explanation is supported by `plan_target_frame` in
`compiler/src/target.rs`: independent slots require common alignment without
padding. Removing the atomic i1 slots lets run_pop take that path, whereas
run_get's existing byte slot still prevents it. The remaining GET copy is
recorded in `docs/todo.md`; this comparison does not claim it was removed.

Final IR emission, optimization and executable construction at this revision
each returned 0. Both functions' raw IR and optimized resume bodies were
byte-identical to the earlier amendment S observation at
`d7fcb9efb2c99457b8c19dfa7fb44699e7f6375b`, after the derived-root and type-order
repairs; the counts and allocation inspection above were repeated on the final
output.

Found while checking the ports: the native guard harness retained a map handle
in a local used by its later cleanup, and program fixtures retained constructor
`move`s after their state became Copy, stale named-argument order and
noncanonical indentation. These were corrected without changing assertions.
All four ported map programs passed on one and four drivers. The firn build
succeeded, but its maintained network tests are Linux-only (the macOS filter
selected zero), and a supplemental macOS smoke attempt stopped at loopback
bind with `Operation not permitted`. Its network and replay behavior remains
unverified on this host.

### Review of derived roots and type arguments

The independent review found that resolved loop and window prefixes discarded
possible atomic aliases. The pre-fix compiler's permission ledger permitted
and split a loop writing `a^[i]` and `b^[i+1]` through two handles to one array.
Those families overlap across iterations. Prefixes now retain the complete
relation; the maintained compiler test also requires that two writes at the
same iteration index remain permitted. Entailment-window and call-window
prefixes were corrected for the same reason. All other empty alias inventories
are initial unresolved spellings or constant roots and are resolved before
storage judgments; they do not project an already resolved place.

The pre-fix checker also rejected `Pair<T,T>` beside `Pair<u8,u16>` with EFF-5,
although no single substitution makes those types equal, and accepted the
corresponding simultaneous write through `Array<u8,n>` and `Array<u8,4>`.
The root judgment now retains one substitution across the two types, including
const and function arguments, with an occurrence check so dereferencing a
substitution terminates. It remains pairwise rather than merging targets into
classes. The concrete lock key pads numeric const values so their order is
numeric: 2 before 10. Stable symbolic spellings never select a concrete lock
order because FN-2 evaluates the concrete instance's const arguments.
The order test also exposed that compiler-native Box types lacked a source
nominal inventory entry and fell through to the source-nominal rank. Box now
uses its PRE-1 position and recursively orders its referent; the same test
requires Box to precede a source nominal.

Unresolved symbolic const expressions need a ground separate from ordinary
syntactic unification: `n + 1` and `4` can name one capacity. The provisional
choice is to consider an unresolved comparison possibly equal, while comparing
values when the retained substitutions evaluate both sides. This avoids
assuming distinct storage without an arithmetic judgment, at the cost of
refusing some generic-body calls, such as two capacities `n + 1` and `n + 2`.
The open design question is whether to retain this conservative judgment or
specify syntactic const-term unification. The precision cost and reopening
condition are in `docs/todo.md`. No SMT or acceptance work limit is introduced.
The additional witnesses above state the judgments directly.

The review also found stale comments from header grants and table-value
replacement; they were removed, and map construction's IR comment now names
its owned Shared handle. A remaining checker-tree sentence claiming an
atomic row restriction was removed because SHARE-2 now derives the callee
whole-map condition from placement and ordinary reference formation.

After these repairs, `make -C compiler format lint build`, the numeric-order
test, the split-loop alias test and the focused native conformance adapter all
returned 0. The adapter exercised 92 share-/type9- cases. The numeric-order
test was also run once with the numeric padding deliberately replaced by
lexical ordering: it failed with the required 2-before-10 assertion, and the
correct implementation was restored. The old compiler's contradictory
results above were observed before changing it; the new cases retain those
distinguishing observations.

## One object per statement

This section is the design of the stopped pull request 523 (branch
`one-object-core`, head fd2a01fe1), brought here from the branch's copy of
this file; chapter 12 of the redesigned specification (`spec/next/`) takes it
over. The amendment, the board items and the design card it names are the
branch's: none of them reached main, and the design tree nodes it names have
since moved under `design/decisions/`. Item 477 brought its rules to main's
front end as the draft's shared-state rules, beside the active ones
([what part 1 holds](../spec-redesign/ONE-OBJECT.md#part-1-on-main)), and item
1778 the lock units and the map as a value to its lowering and runtime, where
"A map as a value" below and the key condition of "Lock units" describe the
branch and [part 2](../spec-redesign/ONE-OBJECT.md#part-2-on-main) what main
does.

The branch's specification amendment of 2026-10-23 (its `spec/log.md` entry
"an atomic statement holds one shared object") replaces the independent
targets above (board item `one-object-statement`). The independent-targets design kept a statement sound
with facts only the runtime had: two handles of one state type may name one
object, so the checker compared the paths of every two targets whose state
types unify as paths from one root, and lowering sorted objects by identity
and merged duplicate holds. Under one object a statement names one handle
place and binds a reference to the object's whole state. State that changes
together is one state, its parts reached by ordinary paths from one root and
told apart by OWN-7 as the parts of any value are, and two objects are never
held together, so neither comparison nor merge remains.

### What the specification changes

- GRAM-4 and SHARE-2: one target, `atomic s = &h when g { ... }`; entry and
  key-set targets, possibly equal handles, unified-type roots and the lock
  order across objects are retired with their uses in REF-1, OWN-7, EFF-2,
  HOLD-1, FN-1, TYPE-11, RANGE-2 and RANGE-3.
- SHARE-3 states the equivalence the lowering relies on: an implementation
  may hold less of the state, or hold it together with other statements, only
  where every outcome equals exclusive access to the whole state, and a part
  that a fact of the statement's checking names counts as accessed.
- SHARE-1, TYPE-9 and PRE-1: a `ConcurrentHashMap<V>` is an ordinary affine
  value made by `map_new`; `shared_map_new` is retired; `m[k]` and `&m[ks]`
  select entries on any map place; `release_map_reserve` takes the map.
- PRE-2: a watch's `fired` reads the cancellation flag without holding the
  state, only as a place atom of a guard or block; each read takes effect at
  its own point before the statement's point and names no fact.

### Lock units

The lowering divides the state into units: one per map reached from the root
through struct fields only, and one object unit for every other part, maps
inside arrays, `Option`s, `Box`es and other maps' entries included. Units are
ordered by field path and taken at first use together with every earlier
unit, guard units before the guard, so no two statements take two units in
opposite orders. A map unit is an entry lock when every reach of that map in
the guard and block is `s^.m[k]` with one key binding declared outside the
statement that the statement neither rebinds nor writes, at the binding or at
any byte the key names, through the key or another reference to those bytes;
any other reach takes the map whole. An
invariant the checking uses, a type invariant of the state, affine or with a
range, or a local or loop invariant in the block, takes every unit whole,
since its facts may name parts the block never reaches (SHARE-3).

Field order is now a writer's lever: a state declares its map fields first
so that statements on different keys run their blocks side by side and meet
only at the other fields. A statement that selects entries by a key set takes
its map whole, where a key-set target took only the set's entries; finer units
for that case belong to the lock-unit work (`one-object-lock-units`). An
entry lock inserts its entry only when a write of the guard or block may
change the entry's variant: the checker keeps, for each written path, whether
its place has an enum payload step before a dynamic selector truncates it, as
it kept a flag per entry target before, so a statement that writes only
inside the entry's payload takes no cell for a missing key.

### A map as a value

A statement waiting on a map unit keeps the map's address, so a write or a
`swap` of a value holding maps exchanges the maps' contents rather than their
addresses. A map that no statement holds, written outside any statement or
under its object's own lock, takes a local hold when it is first written;
`shared_new` and the map's release settle it, and a `map_clear` under it
releases the entries it takes out at once rather than when the hold is
settled. The design tree had refused a local map whose access rules differed
by position and whose hidden hold had to be settled at publication; access
is now one rule in every position (an ordinary path and OP-4), and the hold
is settled at those two points only.

### Cancellation flags

A guard or block reads a watch's flag through the watch's one field, the
handle of its cancellation state: an acquire read of the state's atomic
mirror, which the firing sets in its held transition, so a read of true also
sees every update completed before the firing. A guard that reads a flag
false cannot use the object watches' buckets and sweep, since it never holds
the cancellation state and so cannot pass a notification on; it links its
watch on a plain list in the cancellation state and then reads the flag
again, and the first firing, after setting the flag, wakes the whole list
under the watch lock, so a watch linked before the firing is woken by it and
one linked after it sees the flag set. A guard that read the flag true does
not link. A statement whose guard reads a flag waits through the general
watch path even when its object has one unit, where a guard on one object
alone uses the fused object wait.

### Conformance transitions

Cases whose rule that amendment retires are removed: two targets whose handle places
may overlap or are proved apart, an index step on a target or a handle place
reached through another target, state types of two targets compared by
unification, one object held once through two handles, locks over several
objects in one order, entry-target keys read when the statement begins, and
alias partitions of two targets of one invariant-bearing type (one target's
leaving edges stay pinned by the `type11-neg-atomic-*` cases). The partition
case that rebound one of two targets also pinned that a rebound binding still
owes the state's invariant on leaving, which one binding keeps: it is
rewritten for one binding as `type11-neg-range-atomic-rebound-binder`, with
an affine counterpart, `type11-neg-atomic-rebound-binder`. The TYPE-9 map
placement cases reverse their verdicts and are replaced by positive cases
under new ids. Every other case that used several targets, entry or key-set
targets or `shared_map_new` is rewritten for one object with its verdict
kept: two objects a statement held together become two fields of one state,
and an entry target becomes a subscript or a borrow inside the block.

### A rebound binding at a leaving edge

The affine counterpart of the rebound-binding case found a soundness defect
in TYPE-11, older than one object per statement. TYPE-11 owed each type
invariant at an edge leaving the block over the binding's referent, as an
invariant stated at that edge, and a place written through a rebound binding
names its current target [ENT-2]. So the block of
`type11-neg-atomic-rebound-binder`

```wf
atomic a = &state {
  let top = a^.high;
  // The state's low now equals its high: the invariant is broken.
  set a^.low = top;
  // From here a names the local value, and no term names the state.
  set a = &fresh;
  set a^.low = 0_u64;
  set a^.high = 1_u64;
}
```

had its invariant judged over `fresh`, which is in order, and was accepted,
while the statement left the shared state with `low == high`. main's compiler
at cb5be3621, run in CI on both cases, accepted it too and already refused
the range form, `type11-neg-range-atomic-rebound-binder`: the range walk
judges the invariant over the binding's value at the block's entry, which is
the state.

Three rules were weighed:

- Each affine type invariant is unproved at every edge leaving a block in
  which some `set` rebinds the binding, reachable or not. FN-9 already treats
  a reference parameter the body rebinds this way: no term of the body names
  the storage it received, so a relation over its exit state is unproved at
  every return. It refuses a block that rebinds its binding and leaves the
  state in order, which can name its other value through a reference
  variable of its own.
- Refusing every `set` that rebinds an atomic statement's binding. It also
  refuses statements whose state has no invariant, such as the guard read
  through an alias of a rebound binding that
  `fn8-pos-guard-through-alias-of-rebound-atomic-binder` accepts, and makes
  the binding the one reference variable that cannot be rebound [REF-1].
- A proof root for the statement's state, which a rebinding leaves naming
  the state, so the leaving edge proves the state's last value and a block
  that rebinds and keeps the state in order is accepted. The state's storage
  then has two identities in the proof, and the binding is treated apart
  from a rebound reference parameter, as the entry referents that decision
  `exact-reference-path-identity`
  (`design/decisions/language/checks-and-proofs/proof-identity.md`) refuses
  would treat it.

The first is chosen, following the design card one-object-rebound-binder on
the board item one-object-core: it reuses the rule that already covers the
other reference variable whose rebinding leaves its storage unnamed, and
adds no identity to the proof. TYPE-11 states it, RANGE-3 now names the
statement's state where it named the binding's referent, the checker records
each affine invariant of such a block unproved at every leaving edge without
judging it, and the repair names the rebinding `set`, asks for the binding to
stay on the state and for the other value to be named through a reference
variable of its own. The Lean model under `proof/` leaves atomic statements
outside its fragment, so the model has no case for this rule.

### Firn under one object

A keyspace holds `data: Shared<Data>`, `Data` being the keys' map followed by
the metadata, and keeps `server` as its own object. A statement that held a
key's entry and the metadata as two targets now holds `data` and reaches
`d^.keys[key]` and `d^.meta` by paths; the flush makes an empty map before
the statement, swaps it with `d^.keys` inside and releases the old entries
after it. No helper's parameter type changed: helpers still take
`&Option<Entry>`, `&Entries<Entry>` and `&Meta`, now formed from the state's
paths. Two costs of the rewrite: every statement spells the state path where
a target binder stood, and the multi-key commands (`DEL`, `MSET`, `MGET` and
the other key-set statements) take the keys' map whole.

`set_key` in `commands/strings.wf` shows the first cost. Its statement names
the key's entry at four places, each now `&d^.keys[key]` where it was
`slot`. Two of its lines before, with the entry and the metadata as two
targets:

```wf
atomic slot = &store^.keys[key], m = &store^.meta {
  let kind = entry_kind(slot: slot, client: client);
  log_removal(log: &m^.log, key: key);
}
```

and after, every part reached by its path from the one binding:

```wf
atomic d = &store^.data {
  let kind = entry_kind(slot: &d^.keys[key], client: client);
  log_removal(log: &d^.meta.log, key: key);
}
```
