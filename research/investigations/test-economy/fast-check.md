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
| Any single test a request may name | at most 5 s on one core; a longer test is not named by a fast request (amended below) |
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
- Named by exact test name, in the architect's query over the last 1,712 requests (2026-12-07, taken from the item's
  background, not re-run here): the ledger walk 83 times and the corpus walk 49 times, although the tests' naming text
  already said of the corpus walk that it "runs every case, which takes some minutes". Naming text alone did not stop
  a whole walk from being named.
- No fast run of these works was placed on GitHub's machines (`timed.picked_machine`: 412 `build_here`, 28 `first`,
  1,137 `only`, 23 `from_title`, all on the 14900K).
- Whitefoot's results carry no per-test time: `timed_tests` has 5,541 fast and 292,145 full results of Whitefoot
  with `millis` empty, while every other project's results are timed (wf-agents: 67,835 fast results, 89 of them
  flagged over the line by the engine).

### What was changed

- **Per-test seconds reach Whitefoot's results.** Whitefoot's results were the only ones of the engine's projects
  with no per-test time (queried 2026-12-07 over `timed_tests`: Whitefoot fast 5,541 and full 292,145 results, none
  with `millis`; wf-agents fast 67,835, 89 of them flagged over the engine's line; Firn, Halo, Snowghost and
  Whitefoot-kit all timed), so the engine's judgment of a test that took too long never applied to it. The gate's
  test commands (`compiler/Makefile`, `.github/shard-tests.pl`) and the fast workflow now ask libtest for each
  test's seconds (`-Z unstable-options --report-time`), which stable libtest accepts where `RUSTC_BOOTSTRAP` is
  set; the variable is given through cargo's target runner (`--config "target.'cfg(unix)'.runner=['env',
  'RUSTC_BOOTSTRAP=1']"`), which runs a test binary alone, so rustc never sees it. `.github/junit.py` writes the
  seconds of a result line (`test a::b ... ok <1.234s>`) as the testcase's `time` and still reads every line
  without one. The gate's summary of "ten largest completion gaps" counted result lines ending in `ok`, which the
  suffix would have emptied; it is now the ten slowest tests by their reported seconds.
- **Whole walks are refused, a part is named.** `.github/fast-state.sh names` sorts what an agent named into
  tests, `conformance/<id>` cases and `ledger/<id>` entries, and refuses a test listed in
  `.github/fast-whole-walks.txt` before anything is built, with the part to name instead; the results say of the name
  that it failed, with that text. `ledger/<id>` is new: `conformance::adapter::ledger::the_ledger_reaches_its_target_under_the_draft_rules`
  judges only the entries named in `WHITEFOOT_LEDGER_ENTRIES`, each as a test of its name, and says an entry the
  draft's rules cannot yet judge as passed with the words. The fast workflow takes `fast-state.sh`, `junit.py` and
  the list from main's commit, so that a commit older than this change is read and held as main has it, and a
  commit whose ledger test does not read the entries named is refused `ledger/<id>` instead of walking the whole
  ledger.
- **The list holds** the corpus walk, the ledger walk, the receipt walk (`a_shared_proof_receipt_cache_reaches_every_declared_source_verdict`)
  and the five tests that check every conformance case with the new checker's recordings
  (`driver::tests::kernel_corpus::*`, `relation_formation::every_relation_...`, `property_table::every_type_property_...`).
  These five have no part to name yet: each asserts totals over the corpus (`kernel_corpus.rs`: `formed > 3000`),
  so a narrowing by case would change what they assert. They run in the full check.
- **Not changed:** the requests' build floor (the library with its tests is one crate), `static`'s steps, and the
  engine's per-step seconds, which it has no row for in Whitefoot's fast or nightly runs (`timed_steps`).

### The seconds of each test (measured 2026-12-07 on hosted ubuntu-24.04, the gate's parts)

A temporary workflow ran the gate's own parts (`make check-group`, unit parts 1 to 4 of 4 and the corpus parts
`walk-1/3`, `receipts` and `rest`) on the branch with the new test commands, and printed each part's tests by the
seconds libtest reported (`<N.NNNs>`, in the part's own run on four threads, so wall seconds of a test beside others;
the part's annotation holds the tests down to about 1 s and was read for those at or over 5 s). The corpus parts
`walk-2/3` and `walk-3/3` were not read: they run the same walk and ledger tests over other shards. Every test of the
parts carried a time (855, 855, 854, 854 results in the four unit parts, 2 in `walk-1`, 1 in `receipts`, 293 of 294 in
`rest`: the one line that lacked it is the ignored test `driver_count_matches_started_roles_under_three_cpu_affinity`,
which libtest never runs there and so gives no seconds), and the step that runs the tests compiled nothing: in each part 9 `Compiling`
lines were counted before the first test result and 0 after it. A replay of the fast workflow's own steps (the
`run:` text of the steps `Read the names`, `Build the tests`, `Run the named tests` and `Name the results`, read from
`fast.yml` and run on a hosted machine, with the commit's own `fast-state.sh`, `junit.py` and list) built the tests in
2 m 23 s from nothing and then ran them with `Finished ... in 0.01s` and `0.00s` and no `Compiling` line, so cargo's
target runner did not change the build; its names came out as asked: the library test and the ledger fixture test
with `<3.502s>` and `<0.000s>` after their results, the case and one ledger entry run in the corpus program (the
entry `ok`, the id no entry has said as such), and the corpus walk, the ledger walk and a kernel test refused with
the part to name. The results file the replay wrote was cut from the notice that carried it and was not read; the
job's results are read by the first request after the merge.

Tests of 10 s or more, which the fast check refuses (`.github/fast-whole-walks.txt`), by seconds:

| Seconds | Test |
|---|---|
| 168 | `conformance::adapter::a_shared_proof_receipt_cache_reaches_every_declared_source_verdict` |
| 147 | `driver::pinned_repairs::each_pinned_repair_is_carried_out_by_its_programs` |
| 129 | `driver::tests::property_table::every_type_property_the_active_checker_decides_the_table_gives_or_the_redesign_changed` |
| 118 | `driver::tests::kernel_corpus::the_derivation_runs_over_every_function_of_the_corpus` |
| 106 | `driver::tests::relation_formation::every_relation_the_active_checker_forms_the_new_formation_forms` |
| 87 | `driver::pinned_repairs::every_rejection_kind_has_a_repair_pair` |
| 72 | `driver::tests::kernel_corpus::no_obligation_the_old_checker_refutes_is_proved_by_the_new` |
| 59 | `conformance::adapter::the_corpus_reaches_its_declared_verdict_through_the_ordinary_compiler_path` (one third of the cases) |
| 54 | `driver::tests::kernel_corpus::the_state_builds_for_every_form_of_the_corpus` |
| 53 | `driver::tests::receipts::a_one_line_edit_of_firn_reanalyzes_one_function` |
| 41 | `driver::tests::doc_edit_differential::every_doc_text_gets_the_verdict_a_fresh_build_gives` |
| 40 | `receipt_coverage::every_accepted_analysis_is_taken_from_its_receipt_under_other_paths` |
| 37 | `driver::tests::doc_edit_differential::a_walk_of_doc_and_code_edits_agrees_with_fresh_builds_and_reuses_over_docs_alone` |
| 37, 35 | `semantic::entailment::state::tests::generated_flows_close_incrementally_like_the_complete_closure`, `...::seeded_closures_match_complete_closures_on_real_programs` |
| 26 | `conformance::adapter::ledger::the_ledger_reaches_its_target_under_the_draft_rules` (one third of the entries) |
| 25, 19, 15 | the three `semantic::tests::kernel_derive::probes::a_{guarded,flag,symmetric}_chain_s_work_grows_at_most_five_fold_when_it_doubles` |
| 22 | `backend::tests::ranges::blocked_compute_matches_independent_oracles_at_runtime_dimensions` |
| 20 | `backend::tests::enumeration_records::a_record_that_contradicts_its_family_layout_ends_the_walk` |
| 14, 14, 13 | `backend::tests::enumeration_records::a_batch_of_only_self_and_parent_entries_asks_the_host_again`, `backend::tests::deterministic_target::a_forced_short_write_reports_the_absolute_endpoint_after_the_host_prefix`, `...::a_mid_stream_read_failure_stops_the_drain_after_the_bytes_it_delivered` |
| 16, 16, 16, 15 | the four `programs::network::firn_answers_*_as_redis_does` of commands naming a key twice, config and echoes, connection commands, string commands |
| 12 | `programs::containers::indexed_memberships_match_the_model_and_release_every_owner_in_both_lowering_modes` |
| 10, 10 | `backend::tests::cost_shape::the_output_batch_costs_one_host_write_per_full_batch`, `backend::tests::ranges::irregular_compute_matches_independent_sort_and_graph_oracles` |

Thirty-two more tests took 5 to 10 s: in the unit parts nine of `backend::tests::*`, `semantic::tests::float_conversion::*`
and `semantic::kernel::derive::tests::*` at 5.0 to 9.8 s, two in part 2, six in part 3, four in part 4; in
`rest` eleven (`doc_examples::documentation_examples` 9.2 s, `programs::cache_slots::*` and `cache_slot_corners::*` 5.3 to
9.1 s, `programs::containers::*` 8.8 s, `programs::network::firn_closes_a_client_silent_past_its_idle_limit_on_both_routes`
8.2 s). They are named in requests as they are, and each adds its seconds to the request.

**Amendment of the criterion.** The row "any single test a request may name: at most 5 s" was a first guess made
before this table. The request's own limit leaves what the build does not use: 25 s clock less 15 s of build is 10 s.
So the line for a single test is 10 s, and the list holds the tests over it; the 32 tests of 5 to 10 s stay
nameable, each making a request longer by its seconds, and the engine's judgment of a test by its time, now applied
to Whitefoot's results, flags a new test over its own line at the check before a merge.

### The stages of `static` (measured 2026-12-07 on a hosted machine, nothing cached)

`make check-group GROUP=static` of the branch, the stages in order, each with `run-check.pl`'s clock seconds and its
user plus system seconds (one run; a hosted machine with two to four cores and no cargo cache, so the compiler's
lint stage is dearer than on the 14900K, where the fast job keeps rustc's cache):

| Stage | Clock s | user+sys s |
|---|---|---|
| repository-invariants (a dozen self-tests of the CI scripts, in one stage) | 28.3 | 26.1 |
| compiler/lint (clippy over all targets) | 42.7 | 60.1 |
| test-change-scope | 3.3 | 3.3 |
| test-fast-state | 2.9 | 1.3 |
| spec-archives | 1.8 | 1.9 |
| design-lint | 1.6 | 1.5 |
| conformance | 1.2 | 1.2 |
| spec-next | 1.1 | 1.0 |
| source-size, safety-claims, readme-translation, guidance, performance-instrument, spec-prose-integrity | 0.1 to 0.8 each | under 1.2 each |
| **the group** | **85.4** | **99.2** |

In the fast job `static`, which keeps rustc's cache on the 14900K, the engine's own records give 44 s on average over
719 jobs (queue excluded), against the criterion's 25 s of user+sys; the earlier measurement of "After the change" above
gave 22.9 s for the job with a warm cache. Two stages hold nearly all of it: clippy, which a request needs when it
changed Rust, and the dozen self-tests of the CI scripts, 26 s whether or not the request touched a script. Not
changed in this work: whether a request that changed no script and no workflow needs the dozen self-tests is a change
to what `static` checks, and which self-test is the dear one is not known from one stage time. It goes to the
observations as an item: time each self-test, and name the check a request needs by what it changed.

The gate's own report step (`Ten slowest tests`, read from `gate.yml` and run by a temporary workflow on the unit part 1/4
and the corpus part `rest`, with the gate's own stamping of the stage log, run 47959690795) printed a ranking of ten
tests in each: 855 result lines in the unit part, the slowest `driver::tests::kernel_corpus::the_derivation_runs_over_every_function_of_the_corpus`
at 70.4 s; 294 in `rest`, the slowest a `receipt_coverage` test at about 55 s.

### Not measured before the merge

`fast.yml` runs from main, so the changes to it, to `fast-state.sh`'s `names` and to the list act on a request only
after the merge. What the hosted replay above shows is the steps' behavior; the seconds of a request on the 14900K,
the queue of the 14900K after the walks are gone, and the PR 650 comparison are read from the engine's records a day
after the merge with the queries of the criterion's section, and the results are added here.

## The other projects' fast checks (queried 2026-12-07)

Each project's results carry per-test time, so these are the engine's own numbers, not guesses. Jobs `tests` of
fast requests created since 2026-12-06, in seconds:

| Project | Requests | Median | 90th percentile | Longest | Queue (mean) |
|---|---|---|---|---|---|
| Firn | 72 on the 14900K | 154 | 553 | 1,061 | 43 |
| Halo | 50 | 99 | 197 | 315 | 77 |
| Snowghost | 57 | 20 | 43 | 139 | 4 |
| Whitefoot-kit | 37 (14900K), 36 (macOS) | 17, 21 | 19, 29 | 21, 32 | 23, 7 |

Per-test times, over all of each project's recorded results (fast and full, mean seconds, runs):

- **Firn** (754 fast results of which 342 over 5 s; 140 full results of which 80 over 5 s): `redis-suite` 530 s (37),
  `aof-sync-fault` 306 s (37), `test` 189 s (184), `path-probe` 136 s (3), `network::blocking_lists::blocking_lists_race_first_loss_2000`
  109 s (4), `firn` 60 s (61), `network::blocking_lists::blocking_lists_pop_racing_the_command_that_creates_its_list_with_no_other_waiter`
  60 s (9), `network::firn_rewrite_keeps_concurrent_non_idempotent_writes_exactly_once` 60 s (6), `hash-map-release` 59 s (6),
  `network::zset_ranges::sorted_set_reads_across_many_nodes_answer_as_redis_does` 37 s (5), `list-ceiling` 34 s (12),
  `safety-witnesses` 25 s (55), and a longer tail of `network::` tests at 5 to 36 s.
- **Halo** (540 fast results, 231 over 5 s): `hosts-vm` 320 s (26), `oracle` 92 s (113), `roots-mutant-constants` 85 s (22),
  `roots-mutant-frame-closure` 83 s (22), `roots-base` 63 s (24), `roots-mutant-open-upvalues` 61 s (32),
  `double-text` 57 s (24), `hosts-lib` 33 s (37).
- **Snowghost** (64 fast results, 55 over 5 s): `renderer` 17 s (58), `binary-size-check` 115 s (2).
- **Whitefoot-kit** (122 fast results, 81 over 5 s): `ci-check` 8 s (61), `mk-check` 5 s (85), the rest below 4 s.

What each project should change (inferred from these times and the names an agent named in slow requests; the
projects' own repositories were not read and none of their tests was run for this record, so each cause stays
inferred until the project's own request is timed):

- **Firn:** the names `test`, `redis-suite`, `aof-sync-fault`, `firn`, `gate-sync`, `design-lint`, `design-ready`,
  `hash-map-release`, `path-probe` and `list-ceiling` are suites and gate steps (the same names run in its full check at
  100 to 700 s), named as tests in 24 of the slow requests (`test`), 8 (`gate-sync`) and fewer for the rest; they
  belong in the full check and not in a fast request, so Firn's list of names it refuses should hold them and its
  naming text should say what to name instead (the one test file or the `network::` module that holds the change). The
  `network::` tests that wait in real time (`blocking_lists_race_first_loss_2000` at 109 s, the pop-racing pair at
  60 s, `firn_rewrite_keeps_concurrent_non_idempotent_writes_exactly_once` at 60 s, and the `zset_ranges` and
  `streams` cross-node reads at 20 to 37 s) are over any seconds-level line: each should be timed in Firn and either
  given a bounded work size or listed as a full-check test.
- **Halo:** `oracle` (92 s, in 113 results) and the `roots-*` and `double-text` checks (57 to 85 s) are scripts that
  compare against the reference interpreter; the fast request should name the one case or family it changed (they
  take their input from a directory of cases) and keep the whole comparison for the full check. `hosts-vm`
  (320 s) and `compile-time-trial-1` (343 s) are measurements or host trials and are not tests for a fast request.
- **Snowghost:** `renderer` at 17 s is the only test over the line; the median request is 20 s and the 90th
  percentile 43 s, so a bound is enough: guard it with the same per-test line, and time `renderer` to see whether it
  is a build or a run.
- **Whitefoot-kit:** within the line (median 17 s on the 14900K); only hold it with the per-test line.

The architect opens one item for each project from this list.

## PR 650's overflow to GitHub's machines

The fast check is declared on the 14900K first and on GitHub's machines second (`wf-agents.toml`, `ci.fast.runners`;
decision `fast-checks-overflow-to-hosted-machines`), for a run the 14900K has no idle runner for. Among the fast runs
of the engine's records that name a machine (`timed.picked_machine`), none was placed on `github`: 412 were
`build_here`, 28 `first`, 1,137 `only`, 23 `from_title`, all on the 14900K, because the engine cannot count idle
runners (the item's observation O2909). A GitHub machine builds the tests from a fresh checkout with no cache, which
the "Where the time went before" table above puts at hundreds of seconds. Recommendation, to be given after the
measurement below: remove `github` from `ci.fast.runners` when the queue's 90th percentile is within 5 s on the
14900K, since the overflow never ran and would only trade a wait for a slower run; keep it only if the queue stays
above that line after the walks are gone. The owner decides, and the decision `fast-checks-overflow-to-hosted-machines`
is changed only then.
