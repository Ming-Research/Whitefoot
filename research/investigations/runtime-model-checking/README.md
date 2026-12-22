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

K and G start at one cell. `HASTY` uses up a statement's patience at its first
wait, so that it holds the whole table. `WF_CMAP_TAG_MASK=1` leaves two
hashes for all keys. `STABLE=1` asks that an absent key stay absent until the
payload-only statement ends.

Every shared-object client ends with the number of updates made, no waiter, no
claim, no watch and no holder left; two holders at once race on the count.

| `shared.c` case | Threads |
|---|---|
| 1, 5 | two, three statements that park |
| 2, 6 | one, two that park, and one that takes (it cannot park, so it queues a claim) |
| 3 | two that take |
| 7 | one that parks, two that take |
| 4, 8 | a guarded statement, and one, two that park |
| 9 | two guarded, one that parks |
| 10 | a guarded statement, one that takes |
| 11 | a guarded statement, one that parks, one that takes |
| 12 | a guarded statement, a thread that takes twice |
| 13 | two guarded statements that write nothing, one that parks |

`DUE=2` starts each statement with the vain wakes after which an unlock hands
it the object; at `DUE=0` an unlock wakes it to try again. `AGED` makes each
watch older than the threshold, so that its notification reserves the object.

## Results

Run [51188269342](https://github.com/Ming-Research/Whitefoot/actions/runs/51188269342)
on the commit 5d569e7b9, 2026-12-22, on GitHub's `ubuntu-24.04`, up to four
rows at a time; the longer of two readings, in seconds, at least 1. Every row
ends with no error. The counts are the same under both models.

| Client | Flags | Complete executions | Blocked | RC11 s | IMM s |
|---|---|---|---|---|---|
| `map.c` | `CASE=1` | 156 | 102 | 1 | 3 |
| `map.c` | `HASTY, CASE=1` | 296 | 33 | 2 | 6 |
| `map.c` | `CASE=2` | 1,260 | 474 | 6 | 14 |
| `map.c` | `WF_CMAP_TAG_MASK=1, CASE=2` | 55,560 | 35,768 | 132 | 382 |
| `map.c` | `CASE=3` | 32 | 10 | 1 | 1 |
| `map.c` | `HASTY, CASE=3` | 42 | 5 | 1 | 2 |
| `map.c` | `WF_CMAP_TAG_MASK=1, CASE=3` | 32 | 10 | 1 | 1 |
| `map.c` | `CASE=4` | 4 | 2 | 1 | 1 |
| `map.c` | `HASTY, CASE=4` | 4 | 2 | 1 | 1 |
| `map.c` | `CASE=5` | 17 | 2 | 1 | 1 |
| `map.c` | `HASTY, CASE=5` | 102 | 2 | 1 | 2 |
| `map.c` | `CASE=6` | 725 | 91 | 6 | 23 |
| `map.c` | `HASTY, CASE=6` | 1,896 | 181 | 8 | 37 |
| `map.c` | `CASE=7` | 72 | 14 | 2 | 26 |
| `map.c` | `HASTY, CASE=7` | 53 | 5 | 3 | 36 |
| `map.c` | `CASE=8` | 80 | 10 | 2 | 6 |
| `map.c` | `HASTY, CASE=8` | 54 | 5 | 3 | 16 |
| `map.c` | `CASE=9` | 47,791 | 19,019 | 306 | 1239 |
| `map.c` | `CASE=10` | 6 | 1 | 1 | 1 |
| `map.c` | `HASTY, CASE=10` | 7 | 0 | 1 | 1 |
| `map.c` | `STABLE=1, CASE=10` | 9 | 3 | 1 | 1 |
| `map.c` | `CASE=11` | 6 | 4 | 1 | 1 |
| `map.c` | `HASTY, CASE=11` | 20 | 2 | 1 | 1 |
| `map.c` | `STABLE=1, CASE=11` | 6 | 4 | 1 | 1 |
| `shared.c` | `CASE=1, DUE=0` | 20 | 13 | 1 | 1 |
| `shared.c` | `CASE=1, DUE=2` | 20 | 13 | 1 | 1 |
| `shared.c` | `CASE=2, DUE=0` | 13 | 12 | 1 | 1 |
| `shared.c` | `CASE=2, DUE=2` | 13 | 12 | 1 | 1 |
| `shared.c` | `CASE=3, DUE=0` | 6 | 7 | 1 | 1 |
| `shared.c` | `CASE=3, DUE=2` | 6 | 7 | 1 | 1 |
| `shared.c` | `CASE=4, DUE=0` | 50 | 53 | 1 | 5 |
| `shared.c` | `CASE=4, DUE=2` | 50 | 53 | 1 | 5 |
| `shared.c` | `CASE=4, DUE=2, AGED` | 50 | 53 | 1 | 7 |
| `shared.c` | `CASE=5, DUE=0` | 3,978 | 2,973 | 18 | - |
| `shared.c` | `CASE=5, DUE=2` | 2,988 | 2,285 | 14 | - |
| `shared.c` | `CASE=6, DUE=0` | 2,244 | 2,053 | 11 | - |
| `shared.c` | `CASE=6, DUE=2` | 1,848 | 1,683 | 9 | - |
| `shared.c` | `CASE=7, DUE=0` | 952 | 1,111 | 5 | - |
| `shared.c` | `CASE=7, DUE=2` | 886 | 939 | 3 | - |
| `shared.c` | `CASE=8, DUE=2` | 39,400 | 39,175 | 207 | - |
| `shared.c` | `CASE=8, DUE=2, AGED` | 33,448 | 31,591 | 185 | - |
| `shared.c` | `CASE=9, DUE=2` | 111,112 | 66,390 | 775 | - |
| `shared.c` | `CASE=9, DUE=2, AGED` | 105,160 | 62,070 | 756 | - |
| `shared.c` | `CASE=10, DUE=0` | 22 | 24 | 1 | 1 |
| `shared.c` | `CASE=10, DUE=2` | 22 | 24 | 1 | 1 |
| `shared.c` | `CASE=10, DUE=2, AGED` | 22 | 24 | 1 | 2 |
| `shared.c` | `CASE=11, DUE=2` | 16,610 | 17,826 | 106 | - |
| `shared.c` | `CASE=11, DUE=2, AGED` | 15,734 | 16,710 | 100 | - |
| `shared.c` | `CASE=12, DUE=0` | 269 | 271 | 2 | 22 |
| `shared.c` | `CASE=12, DUE=2` | 221 | 235 | 2 | 21 |
| `shared.c` | `CASE=12, DUE=2, AGED` | 221 | 235 | 2 | 19 |
| `shared.c` | `CASE=13, DUE=2` | 94,678 | 60,912 | 664 | - |
| `shared.c` | `CASE=13, DUE=2, AGED` | 88,726 | 56,592 | 631 | - |

A dash marks a row that is not run. The planted faults, in the same run under
RC11:

| Fault | Client | What GenMC reports |
|---|---|---|
| The first claim protocol (`first-claim.patch`) | map 1 | a race on the plain word: two writers of K at once |
| The same, without the plain word | map 1, map 2 | `cells_of(K, &value) == 1` fails |
| A cell is unlocked with a relaxed store | map 1 | an access to memory not yet seen as allocated |
| A whole-map hold does not wait for the statements under way | map 4 | a race |
| A claim does not look for a move | map 9 | `cells_of(H, &value) == 1` fails |
| A writer does not wait for the readers | map 5 | a race |
| A reader does not look at the key again | map 5 | a race |
| A shared object's lock is released with a relaxed store | shared 1 | a race |
| A wake that comes before the park is dropped | shared 1 | a wait without end |
| A claim borrows a hold without the exact check | shared 7 | a race |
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
| `WF_SHARED_TAKE_WITNESS` is set: after a look that misses, a take with a queued claim waits in the client's hook until its claim is granted or the hint says it may borrow a hold | Production's loop repeats these two looks, without the lock and without a write, until one of them holds. The hook leaves out only rounds that change nothing, and GenMC sees it as a wait |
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
- **Read holds of a shared object.** No compiled program takes one: lowering
  asks only for write holds.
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
