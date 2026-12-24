# Model checking the runtime's protocols

**Question.** The concurrent map's claims and the shared objects' hand-off
rested on arguments in comments, stress tests and tests with broken builds.
The map's first claim protocol let one key take two cells, and a review found
it, not a test ([the map's design](../concurrent-map/DESIGN.md), "Reuse and a
key's second cell"). Do these protocols keep their safety properties in every
execution the C11 memory model allows of small clients, and can a checker find
that first fault again?

**Answer.** In every client that finished, no execution breaks a property, so
no fault of the runtime was found. The first claim protocol, put back, fails
within a second or two the assertion that key K has exactly one cell, and
every other planted fault is reported. This holds for the clients listed below, of two or three
threads with one or two statements each. It is no proof for any number of
threads.

The clients, the case table and the planted faults are in
[`compiler/src/backend/model/`](../../../compiler/src/backend/model/run.sh);
[`runtime-model.yml`](../../../.github/workflows/runtime-model.yml) runs them
in `weekly.yml` and on request. Its header says what a failure means.

## The tool

[GenMC](https://github.com/MPI-SWS/genmc) v0.20.0 with LLVM 19, as the image
`genmc/genmc@sha256:a01682f5a7ec385efc4415f536b0afcafc47523a987af036dae62169c04fa709`.
It visits every execution of a C program under a memory model, one for each
class of equivalent interleavings, and reports races, failed assertions and
uses of freed memory. With `--check-liveness` it also reports a wait that
nothing ends.

It reads `concurrent_map.c` and `completion/bridge.c` themselves. A separate
model, in TLA+ for example, could cover more threads and longer runs. It was
not chosen because it can differ from the code, does not show an error in a
C11 memory order, and must follow each change of the code.

## What each client checks

Every map client ends by counting the cells that hold each key and reading its
value. A plain word that every statement on K sets and clears makes two writers
at once a race.

| `map.c` case | Threads | Beyond one writer at a time and no use of freed memory |
|---|---|---|
| 1 | insert K; remove G, then insert K | K has one cell and both updates |
| 2 | insert K; insert K; remove G | the same |
| 3 | insert K; insert or remove K in turn | K has at most one cell |
| 4 | insert K; hold the whole map | the hold sees no statement under way |
| 5 | remove K; read K | the reader races with no write of the slot |
| 6 | insert K; insert K, at the table's threshold | the move loses no update |
| 7 | hold K and G; hold G and K | both keys have both updates |
| 8 | hold K and G; insert K | the same |
| 9 | insert K; insert H, at the threshold | the move loses neither key |
| 10 | insert K; a payload-only write of K, absent at first | that write claims no cell |
| 11 | remove K; a payload-only write of K, present | K has no cell at the end |
| 12 | take K, insert G as the same user, then end K as another user; hold the whole map | the hold sees no statement under way, and both keys have their update |
| 13 | insert K, whose release starts a move while G is held; end G. Then a hold of the whole map | the hold finishes what the move listed, and no key is lost |
| 14 | insert K; hold the whole map; hold the whole map | the insert enters between the holds only while the gate is open |

K and G start at one cell. `HASTY` uses up a statement's patience at its first
wait, so that it holds the whole table. `WF_CMAP_TAG_MASK=1` leaves two
hashes for all keys. `STABLE=1` asks that an absent key stay absent until the
payload-only statement ends.

Every shared-object client ends with the number of updates made, no waiter, no
claim, no watch and no holder left; two holders at once race on the count.

| `shared.c` case | Threads |
|---|---|
| 1, 5 | two, three statements that park |
| 2, 6 | one, two that park, and one that takes (it parks too, in a claim of its own) |
| 3 | two that take |
| 7 | one that parks, two that take |
| 4, 8 | a guarded statement, and one, two that park |
| 9 | two guarded, one that parks |
| 10 | a guarded statement, one that takes |
| 11 | a guarded statement, one that parks, one that takes |
| 12 | a guarded statement, a thread that takes twice |
| 13 | two guarded statements that write nothing, one that parks |
| 14 | one that takes to write, two that take to read, as a map's lock is taken |
| 15 | two that take to write, one that takes to read |

`DUE=2` starts each statement with the vain wakes after which an unlock hands
it the object; at `DUE=0` an unlock wakes it to try again. `AGED` makes each
watch older than the threshold, so that its notification reserves the object.

## Results

Run [51581017271](https://github.com/Ming-Research/Whitefoot/actions/runs/51581017271)
on the commit ccdffc781, 2026-12-24, on GitHub's `ubuntu-24.04`, up to four
rows at a time. Case 9 under IMM is run
[51595691402](https://github.com/Ming-Research/Whitefoot/actions/runs/51595691402)
on 0c712ba21, with the same runtime and clients. The rows of `shared.c` and
all the planted faults are run
[51621692376](https://github.com/Ming-Research/Whitefoot/actions/runs/51621692376)
on 267c0af8e, which changed the objects' claims and nothing `map.c` compiles.
Times are in seconds, at
least 1. Every row ends with no error. The counts are the same under both
models.

| Client | Flags | Complete executions | Blocked | RC11 s | IMM s |
|---|---|---|---|---|---|
| `map.c` | `CASE=1` | 156 | 55 | 12 | 14 |
| `map.c` | `HASTY, CASE=1` | 764 | 18 | 18 | 38 |
| `map.c` | `CASE=2` | 1,260 | 253 | 26 | 38 |
| `map.c` | `WF_CMAP_TAG_MASK=1, CASE=2` | 55,560 | 12,703 | 469 | 810 |
| `map.c` | `CASE=3` | 32 | 5 | 5 | 4 |
| `map.c` | `WF_CMAP_TAG_MASK=1, CASE=3` | 32 | 5 | 5 | 4 |
| `map.c` | `HASTY, CASE=3` | 78 | 0 | 5 | 6 |
| `map.c` | `CASE=4` | 15 | 8 | 4 | 3 |
| `map.c` | `HASTY, CASE=4` | 15 | 8 | 3 | 3 |
| `map.c` | `CASE=5` | 17 | 2 | 11 | 9 |
| `map.c` | `HASTY, CASE=5` | 140 | 9 | 12 | 11 |
| `map.c` | `CASE=6` | 725 | 219 | 18 | 35 |
| `map.c` | `HASTY, CASE=6` | 2,557 | 58 | 35 | 119 |
| `map.c` | `CASE=7` | 72 | 14 | 6 | 19 |
| `map.c` | `HASTY, CASE=7` | 95 | 0 | 6 | 50 |
| `map.c` | `CASE=8` | 80 | 5 | 7 | 8 |
| `map.c` | `HASTY, CASE=8` | 90 | 0 | 7 | 20 |
| `map.c` | `CASE=9` | 47,791 | 70,140 | 874 | 1729 |
| `map.c` | `CASE=10` | 6 | 0 | 5 | 4 |
| `map.c` | `STABLE=1, CASE=10` | 26 | 8 | 5 | 5 |
| `map.c` | `HASTY, CASE=10` | 13 | 0 | 5 | 4 |
| `map.c` | `CASE=11` | 6 | 2 | 11 | 8 |
| `map.c` | `STABLE=1, CASE=11` | 24 | 2 | 10 | 9 |
| `map.c` | `HASTY, CASE=11` | 38 | 0 | 11 | 9 |
| `map.c` | `CASE=12` | 43 | 12 | 5 | 5 |
| `map.c` | `CASE=13` | 11,431 | 3,120 | 193 | - |
| `map.c` | `CASE=14` | 158 | 49 | 4 | 4 |
| `shared.c` | `CASE=1, DUE=0` | 20 | 13 | 1 | 1 |
| `shared.c` | `CASE=1, DUE=2` | 20 | 13 | 1 | 1 |
| `shared.c` | `CASE=2, DUE=0` | 15 | 11 | 1 | 1 |
| `shared.c` | `CASE=2, DUE=2` | 15 | 11 | 1 | 1 |
| `shared.c` | `CASE=3, DUE=0` | 10 | 7 | 1 | 1 |
| `shared.c` | `CASE=3, DUE=2` | 10 | 7 | 1 | 1 |
| `shared.c` | `CASE=4, DUE=0` | 50 | 53 | 1 | 4 |
| `shared.c` | `CASE=4, DUE=2` | 50 | 53 | 1 | 4 |
| `shared.c` | `CASE=4, DUE=2, AGED` | 50 | 53 | 1 | 3 |
| `shared.c` | `CASE=5, DUE=0` | 3,978 | 2,973 | 12 | - |
| `shared.c` | `CASE=5, DUE=2` | 2,988 | 2,285 | 9 | - |
| `shared.c` | `CASE=6, DUE=0` | 2,934 | 2,568 | 10 | - |
| `shared.c` | `CASE=6, DUE=2` | 1,890 | 1,444 | 6 | - |
| `shared.c` | `CASE=7, DUE=0` | 1,794 | 1,855 | 6 | - |
| `shared.c` | `CASE=7, DUE=2` | 1,080 | 823 | 4 | - |
| `shared.c` | `CASE=8, DUE=2` | 39,400 | 39,175 | 259 | - |
| `shared.c` | `CASE=8, DUE=2, AGED` | 33,448 | 31,591 | 230 | - |
| `shared.c` | `CASE=9, DUE=2` | 111,112 | 66,390 | 575 | - |
| `shared.c` | `CASE=9, DUE=2, AGED` | 105,160 | 62,070 | 555 | - |
| `shared.c` | `CASE=10, DUE=0` | 30 | 31 | 1 | 1 |
| `shared.c` | `CASE=10, DUE=2` | 30 | 31 | 1 | 2 |
| `shared.c` | `CASE=10, DUE=2, AGED` | 30 | 31 | 1 | 3 |
| `shared.c` | `CASE=11, DUE=2` | 14,519 | 14,407 | 124 | - |
| `shared.c` | `CASE=11, DUE=2, AGED` | 13,087 | 12,583 | 114 | - |
| `shared.c` | `CASE=12, DUE=0` | 433 | 347 | 2 | 24 |
| `shared.c` | `CASE=12, DUE=2` | 415 | 311 | 2 | 25 |
| `shared.c` | `CASE=12, DUE=2, AGED` | 415 | 311 | 2 | 24 |
| `shared.c` | `CASE=13, DUE=2` | 94,678 | 60,912 | 485 | - |
| `shared.c` | `CASE=13, DUE=2, AGED` | 88,726 | 56,592 | 467 | - |
| `shared.c` | `CASE=14, DUE=0` | 454 | 336 | 2 | - |
| `shared.c` | `CASE=15, DUE=0` | 558 | 460 | 2 | - |

A dash marks a row that is not run. The planted faults, under RC11:

| Fault | Client | What GenMC reports |
|---|---|---|
| The first claim protocol (`first-claim.patch`) | map 1 | a race on the plain word: two writers of K at once |
| The same, without the plain word | map 1, map 2 | `cells_of(K, &value) == 1` fails |
| A cell is unlocked with a relaxed store | map 1 | an access to memory not yet seen as allocated |
| A whole-map hold does not wait for the statements under way | map 4 | a race |
| A claim does not look for a move | map 9 | `cells_of(H, &value) == 1` fails |
| A writer does not wait for the readers | map 5 | a race |
| A reader does not look at the key again | map 5 | a race |
| A whole-map hold that parks does not look again for a statement that left meanwhile | map 4 | `atomic_load(&a->woken)` fails: the hold is never woken |
| A statement leaves the map with a release decrement, not a sequentially consistent one | map 4 | the same: a lost wake |
| A user's mark is a flag, not a count | map 12 | `inside_k == 0` fails: the hold sees K still held |
| A statement that met a closed gate gives the map's lock back before it marks itself | map 14 | `gate == 0` fails as it enters |
| A mover drops what is left of a block it gives up | map 13 | `cells_of(G, &value) == 1` fails |
| A shared object's lock is released with a relaxed store | shared 1 | a race |
| A wake that comes before the park is dropped | shared 1 | a wait without end |
| A take queues its claim without looking whether the object has come free | shared 3 | a wait without end |
| A claimant parks although an unlock granted it before it did | shared 3 | a wait without end |
| An unlock grants a run of claims without looking whether each only reads | shared 14 | a race |
| An unlock does not look for the reservation's owner in the queue | shared 12, `AGED` | a wait without end |

`run.sh self-test` shows that the judge refuses a planted fault marked good, a
good case marked as a fault, a case that does not finish, and a planted fault
that no longer matches the source.

## How the checked build differs from the production build

| Difference | Reason |
|---|---|
| A table of 4 cells, 2 or 3 users, small chunks of nodes | A full scan or a move is then a few steps |
| `WF_SHARED_SPINS` is 0 | A miss parks at once; more looks only repeat the first |
| `WF_CONTEXT_RECORD_BUCKETS` and `WF_FILE_READINESS_BATCH` are 1 | GenMC sets static storage up again for each execution |
| A weak compare-and-swap is a strong one | A spurious failure only repeats its read |
| A pause in the map is an assumption that ends the execution | The execution in which the awaited write was seen covers it. So a wait nothing ends does not show in the map |
| A spin lock's test-and-set is a compare-and-swap whose failure only reads | GenMC then sees its waiter as waiting and can report a wait without end |
| A map statement that parks waits on its thread, in the client's stand-ins for the runtime's waits, and the client asserts that it was woken | GenMC has no contexts. The map's waits are assumptions, so only the assertion shows a lost wake |
| The functions the shared objects' waits call are inlined | GenMC takes a loop for a wait only when it calls nothing. Without this, cases 6, 7, 11 and 12 with `DUE=2` did not finish |
| Allocation, `memcpy`, `memset` and `memcmp` are the clients' own, by whole words | GenMC has no model of the host's |
| The clock is fixed | A watch's age is a setting of the client |
| Drivers and contexts are made by hand, one for each thread | The scheduler and the host are outside these protocols |

The unit is first cut to what `main` reaches, because GenMC's passes do not
finish on the whole of `bridge.c` in minutes.

## What is not covered

- **More threads or longer statements.** Nothing here extends to them.
- **Whether a wait in the map ends.** A deadlock of the map only leaves
  executions blocked. A trial with `--check-liveness` did not finish cases 1
  and 3 in 20 minutes each.
- **The move with two keys and patience used up** (`HASTY`, case 9) did not
  finish in 90 minutes under either model
  ([run](https://github.com/Ming-Research/Whitefoot/actions/runs/51169591784),
  commit c0c5d613b). Each half is covered apart.
- **Load buffering.** RC11 excludes executions in which a read sees a write
  that depends on it in program order. The map's cases and the two-thread
  shared cases also pass under IMM, a weaker model that allows some of them.
  Two of the shared cases with three threads (6 and 7) did not finish under
  IMM in 7 minutes in a trial made before the waits were inlined, and none is
  in the table.
- **Statements over several objects** (`wf__atomic_group_acquire`), and guards
  that watch several units or a map. Each client has one object.
- **A mix of read holds and parked statements on one object.** Only a map's
  lock is taken to read, and only by claims, which cases 14 and 15 cover.
- **The unfinished move (case 13) under IMM** did not finish in 600 s
  ([run](https://github.com/Ming-Research/Whitefoot/actions/runs/51519712147),
  commit 3a6ad40b2). It runs under RC11 only.
- **The map's swaps, scans and the release of its reserve.**

## The other two protocols

- **The scheduler's deque: check it next, as work of its own.** `sched/core.c`
  has a push, a pop and a steal over `top` and `bottom`, a few lines each,
  whose correctness is a matter of memory order alone. The clients would be an
  owner that pushes and pops beside one or two thieves, with each task taken
  exactly once.
- **Wake-ups: half is done.** The race between a context that parks and the
  one that wakes it is in every shared-object client, and the planted lost
  wake is found. An idle driver's or lane's sleep goes through the operating
  system and needs stand-ins for its calls. Decide on it after the deque,
  which will show what the lanes' side needs.
