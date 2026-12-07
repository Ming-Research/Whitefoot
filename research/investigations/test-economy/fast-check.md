# The fast check's build

The wf-agents engine runs `fast.yml` each time an agent asks for tests while it writes, and keeps each work's build on
the 14900K (`.github/fast-state.sh`). This record says where one request's time went, what was changed, and what the
same request costs after the change. The measurements were made on the 14900K in December 2026, before and after
the change.

## How it was measured

- Processor seconds: the user and system time of a command and of every process it waited for (`wait4`), with one
  cargo job on one fast core (core 10, its sibling thread left idle). Clock time is given only beside it: other work
  ran on the machine's other cores.
- The request is the one a real work asked for (run 45893022979 of 26 November 2026): one line added to
  `compiler/src/lowering/builder.rs` (`parameters::merge_equal_block_parameters(function)?;` once more), the two
  library tests `backend::tests::owned_places::a_cleanup_only_join_parameter_releases_its_owner_exactly_once` and
  `backend::tests::payload_enums::unchanged_by_value_parameters_are_read_in_place_across_branches`, and the check
  `static`.
- Before the change, each step of the job was run as `fast.yml` and `fast-state.sh` ran it, on main's built state at
  commit ed3543075. After the change, the steps of the new `fast.yml` were replayed, each under the meter, with the
  branch's own `.github/fast-state.sh`: main's copy built by `refresh`, then a new work's first request, a later
  request, the same request again and a request naming a conformance case, then `refresh` after a merge, then the job
  `runtime` twice in one checkout. The work's directories were kept in memory, which changes waiting, not processor
  seconds.

## Where the time went before

| Piece of the request | Processor s |
|---|---|
| the build: every test program, `gate` profile, rustc's cache off | 369.1 |
| of it, the library with its tests (the program both tests are in) | 217.3 |
| of it, the library alone and the programs `corpus` and `whitefootc`, which no named test was in | 151.8 |
| the two tests | 2.4 |
| `static` (clippy 25.1) | 38.0 |
| the rest (git, cargo's listing, `junit.py`) | 0.6 |
| **the request** | **410.1** |

Three causes, each shown by taking it out and measuring again:

1. **The cache was off.** GitHub sets `CI=true` in every job, also on a self-hosted runner, and with it cargo passes no
   `-C incremental` to rustc unless `CARGO_INCREMENTAL=1` is set. `fast.yml` set nothing. With the cache on, the
   same build took 177.9 s.
2. **The crate's own ThinLTO.** At an optimisation level above 0, cargo's default `lto = false` still runs ThinLTO
   over the crate's 256 units of code generation. The request changed the code of 2 units, and ThinLTO made rustc
   optimise and generate 169 of them again. With `lto = "off"` (and nothing else changed) the build took 24.8 s: 9.6 s
   the library, 14.5 s the library with tests. The tests took the same time (2.29 and 2.25 s). The conformance walk
   took 130.8 s instead of 102.1 s.
3. **The path.** rustc's cache of a crate is good only at the path it was made at. A work's first request starts from
   a copy of main's directory at another path, so with the cache on it still compiled everything again: 393.3 s at
   `gate`, 258.5 s with `lto = "off"`. The same copy put back at main's own path took 177.5 s.

Building only the library's test program, which holds both tests, took 14.6 s instead of 25.2 s with `lto = "off"`.

## What was changed

- `.github/fast-state.sh` builds and runs every test of the fast workflow in a box (bubblewrap): a mount of the work's
  directory, or main's, over one path, seen only by the processes in the box. In the box the build sets
  `CARGO_INCREMENTAL=1` and `CARGO_PROFILE_GATE_LTO=off`. The `gate` profile is unchanged, so the gate and every
  other check build as before. Where bubblewrap cannot make the box, the job stops and says why.
- `fast-state.sh select` names the test programs that hold the named tests: the library, a binary or a test program
  under `compiler/tests/`, by the module a test's name begins with, and the corpus test for named cases.
- `fast.yml` builds and runs only those programs, in the box, and takes `fast-state.sh` from its own commit, main's,
  so that a work whose branch is older than the script runs the steps the workflow names.
- The three jobs of `fast.yml` clear the runner's checkout with `fast-state.sh clear`, which keeps
  `compiler/.scratch`, where the job `runtime` builds the runtime's test programs. Those programs belong to that
  checkout alone, and make builds again each one older than its sources.
- The job `static` of `fast.yml` sets `CARGO_INCREMENTAL=1`, so its clippy keeps rustc's cache in the runner's
  `compiler/target`. That checkout's path does not change, so the job needs no box. The gate's static group builds
  as before.

## After the change

| Step | Expected | Measured processor s (clock s) |
|---|---|---|
| main's copy from nothing (`refresh`, not a timing: eight cores) | – | 400.8 (72.7) |
| a new work's first request: the seed (a copy of main's directory, 1.8 GB) | ~0.5 | 1.19 (1.40) |
| its build (the library's test program) | ~15 | 14.64 (14.84) |
| its two tests, listed and run | ~2.5 | 2.54 (2.73) |
| the job `tests` in all | ~18 | **18.44** |
| a later request, the job `tests` | ~17 | **17.34** (build 14.67) |
| the same request again | ~3 | **2.71** (build 0.04) |
| a request naming the case `conformance/type11-pos-formal-written-length-publication` (the corpus test built: 10.03) | ~12 | **10.23** |
| main's copy after a merge (`refresh`, every test program) | ~25 | **25.34** |
| the job `runtime` in a checkout it ran in before | ~10 | **10.77**, against 41.59 when it built every program (1 of 106 objects written) |

In every request the two tests passed, and `junit.py` wrote them as passed. Each build compiled only the
`whitefoot` package: no third-party crate.

`static` was replayed the same way: the job's steps on the runner's checkout, on the disk, so that the bytes written
count. The expected numbers were written before the run.

| Run of the job `static` with the cache | Expected | Measured processor s | Written |
|---|---|---|---|
| first, nothing built | 60 to 75 | **47.76** (clippy 34.11) | 449 MB |
| the same commit again | ~12.9 | **14.00** (clippy 0.03) | 48 MB |
| the request's change, committed | ~21.6 | **22.90** (clippy 8.53) | **426 MB** |

Without the cache the same change cost 38.0 s (clippy 25.1) and wrote 19 MB (the disk's count, 39 MB). The owner
chose the cache for `static`: 17 s less of clippy for about 400 MB more written a run.

The first run missed its expectation (60 to 75 s), which was taken from a run of the same job on eight cores (71.9
s). A build on many cores costs more processor seconds than on one: 528 against 372 s for the whole build from
nothing, measured on this machine, about 1.4 times. 71.9 s / 1.4 is about 51 s (worked out), near the 47.76 s
measured.

With `static` under the cache, the round-1 request now costs about 41 s for a new work's first request (18.44 + 22.90)
and 40 s for a later one (17.34 + 22.90), against 410 s.

Both `runtime` runs ended with status 2 on one core, after every test passed: the group took 92 s and 61 s of clock,
over its 40 s budget, because its tests wait. On the runners it runs with every processor.

## What was not changed, and why

- **The seed stays a copy** of main's directory (1.8 GB written for a new work). A seed by hard links writes 450 MB,
  but rustc writes some of a build's files where they stand: a work's build changed the content of main's
  `*.pre-lto.bc` files at `gate` and the times of its `.fingerprint` and `.d` files. Whether main's next build stays
  right after that was not measured. Since 2026-12-04 the compiler machine's file system is Btrfs, and the seed is a
  clone by the file system (`cp --reflink=always`), where a plain copy would have been the 1.8 GB written here; a
  file system that cannot clone stops the run and says so, and no run falls back to a plain copy (decision
  `fast-state-seeds-are-clones`). The numbers above are those of the copy, not of the clone.
- **Large units built again with the same bytes.** A line that moves the lines below it in its file makes rustc
  generate again the units that hold generic copies of code below it (`alloc::vec`, `core::iter::adapters::map` and
  others, merged over many modules), with the same bytes: 36 to 69 s against 10 to 17 s for the same statement put on
  the function's first line. For a change of a function's body that moves no line (in `driver/packages.rs`), the
  units were generated again all the same (41.8 s). Why was not found.
- **What a request writes.** With the cache, each request writes about 660 MB: rustc's dependency graph (338 MB) and
  query cache (252 MB) of the library with tests, written whole each time, and the test program (54 MB). The next
  request reads both. Without the query cache rustc stopped with an internal compiler error. No setting of rustc's
  writes less of them.

## The fast check in seconds, December 2026 (the criterion, written before the measurements)

On 2026-12-07 the owner set that a fast check of a Whitefoot project takes seconds and does not wait. This section
records the criterion the later measurements of this work are read against. It is written before any number of the
work is taken; the numbers it cites from the engine's records and from this record's first part are the ones the
criterion is derived from.

### What a request is, and how its time is counted

- A request is what an agent names to `run_tests` in one call: some tests by name, and perhaps the checks `static`,
  `runtime` and `proof`. The engine runs `fast.yml` for it on the 14900K, and the agent waits for the whole run.
- Times are the user plus system seconds of a step on one core (as in "How it was measured" above, and as
  `.github/run-check.pl` prints them), because the machine runs many requests at once and extra threads save no
  capacity. Clock seconds are given beside them where the wait is meant. A queue time is the engine's
  `timed_jobs.queued_millis`: the time a job waited for a runner.
- A light request is one source edit, at most five named tests, none of them over 5 seconds on one core.

### The criterion

| Quantity | Limit |
|---|---|
| Job `tests` of a light request: user+sys seconds | at most 20, of which the build at most 15 |
| Job `tests` of a light request, on a quiet 14900K: clock | at most 25 s |
| Job `tests` of a request that names a family of cases (at most 50 `conformance/<id>` or `ledger/<id>`) | at most 30 s clock |
| Job `static` | at most 25 s user+sys |
| Queue of a job, 90th percentile | at most 5 s |
| Any single test a request may name | at most 5 s on one core; a longer test is not named by a fast request |
| Per request, queue and job together, 90th percentile, a day after the change | at most 30 s |

Where the numbers come from: the request of "After the change" above (a later request: 17.34 s for `tests`, 22.90 s
for `static`, with the library at about 345,000 lines). The library is now 435,074 lines (`find compiler/src -name
'*.rs' | xargs cat | wc -l`), and the library with its tests is one crate, which rustc reads from its first line on
each build. The owner accepted (question `build-floor`) that the floor of a light request stays at about 15 to 20
seconds of build until the compiler is split into crates, which is another item. A build above 15 s is reported as
that floor, not as a failure of this work.

### What the engine's records show before the change (queried 2026-12-07)

Whitefoot works only, `timed.source = 'fast'`, jobs created since 2026-12-06:

- Per request, queue plus the longest job: median 59 s, 90th percentile 368 s, 99th 947 s, longest 1,277 s
  (1,014 requests).
- Jobs: `tests` 557, 136 s on average, queue 47 s; `static` 719, 44 s on average, queue 51 s; `runtime` 25;
  `proof` 29. `static` was in 1,155 of 1,867 requests since the first record.
- Queue on the 14900K, average per day: 2 s (12-04), 9 s (12-05), 39 s (12-06), 78 s (12-07).
- Job `tests` of requests that name no whole walk, median 22 to 43 s on 12-04 to 12-07; of those that name one of the
  walks (the corpus walk, the ledger walk, the new checker's whole-corpus tests), median 92 to 196 s, 90th
  percentile 509 to 769 s. That count was made by test-name prefix and is replaced below by one by exact name.
- No fast run of these works was placed on GitHub's machines (`timed.picked_machine`: 412 `build_here`, 28 `first`,
  1,137 `only`, 23 `from_title`, all on the 14900K).
- Whitefoot's results carry no per-test time: `timed_tests` has 5,541 fast and 292,145 full results of Whitefoot
  with `millis` empty, while every other project's results are timed (wf-agents: 67,835 fast results, 89 of them
  flagged over the line by the engine).
