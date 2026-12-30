# What the ledger comments cost a cached build that moves directory

The question: the text the compiler hands to clang, whose SHA-256 keys the
cached object of a whole-program build, carried each function's lock ledger as
`; lock:` comments that name the source file by its display path. A program
built from a second directory with absolute paths therefore had a different
text, and clang compiled it again, although the program is the same. After the
change the text clang reads leaves the ledger comments out
(`LlvmModule::host_text`) and `--lock-ledger`, `--dispatch-ledger` and
`--emit-llvm` still print them. Does the object of the second directory now hit
the cache, how much of a rebuild's seconds was the recompile, and do the cold
build, the bytes it writes and the executable stay as they were?

The numbers below are a reference, not what the change is accepted on. On
2026-12-04 the owner decided that this change has no timing measurement as an
acceptance condition and that no further measurement run is made: what the
change must show, which build steps are no longer redone, is shown by the
ordinary tests listed under "What shows the change" below. The runs here were
made before that decision.

## How it is measured

`measure.sh` ran on a GitHub-hosted runner (`ubuntu-24.04`, strace) from the
compiler at the merge base (A) and the compiler of the change (C), both built
with `cargo build --release`, as a temporary workflow that has been removed
from the branch (a checked-in workflow may not read `research/`).

- Programs, each built with `--cache` and no `--fragments`:
  - Firn (`firn` entry of `firn/modules.wfg` with `--par --par-call-grain off`,
    the arguments of its `firn-test` target) from the downstream repository
    Ming-Research/Firn-wf at its tip, with submodules. It is the program of the
    report this question comes from (one cold build about 76 s,
    `research/experiments/cache-slots/README.md`). If either compiler refuses
    it, the script says so and the README says so; nothing is substituted
    silently.
  - `apps/firn` of this repository, which both compilers build and one cold
    build of which takes about 3 s: only the mechanism, since its seconds do
    not reproduce the report's (`research/experiments/fragment-text-writes/README.md`).
- Scenario, as in the question's report: copy the program to directory `a`; copy
  it to directory `b` and edit one `doc "..."` string of one `.wf` source there.
  Build `a` with an absolute graph path into cache `abs` and with the relative
  graph path (working directory `a`) into cache `rel`. Then build `b` the same
  two ways, each into its own cache. The builds of `b` are what is compared:
  `abs` is the second directory read through a different absolute path, `rel`
  reads the same relative spelling as the first build.
- The cold build with `--fragments function` (cache `frag`, relative spelling,
  directory `a`), once per round and compiler: the change renders the host
  text for such a build too, although no fragment is compiled from it, and
  that cost is what this build shows.
- Rounds: three; in each the compilers take turns going first and every cache
  starts empty. Each build reports `objects_compiled`, `objects_reused`,
  `module_reused` (`--report`) and its wall seconds.
- The emitted module of `a` and of `b` (`--emit-llvm`, absolute path): the
  number of `; lock:` lines, the number of lines in which the two modules
  differ, and how many of those are not `; lock:` lines; the number of
  `@.wf_wait.` constants and how many name the directory. Those constants carry
  source paths on purpose (they are program data) and the change does not touch
  them; they are counted in the output of Firn, of Halo-wf (`tests/halo-vm`
  `suite` and `tests/halo-bench` `bench`) and of Snowghost-wf (`renderer`
  `layout_oracle`), each at the commit the run names.
- Bytes and equality: one cold build of `a` per compiler under `strace`, as
  process 1 of a PID namespace of its own (`sudo unshare --pid --fork`) so the
  staging directory has the same name in every build; the bytes written to
  files by the process tree plus the executable's size, and `cmp` of the two
  executables.

## Criteria, written before the first run

1. The problem reproduces: with A, the build of `b` through `abs` compiles more
   objects than through `rel`, and its median seconds exceed the median of
   `rel` by more than the larger of the range of `rel` and 1 second; the two
   modules of `a` and `b` differ in `; lock:` lines and in no other line except
   `@.wf_wait.` constants. If it does not reproduce, the measured numbers are
   reported as they are and 2 applies to them.
2. The change removes it: with C, the build of `b` through `abs` compiles as
   many objects as through `rel`, and its median seconds are not above the
   median of `rel` by more than the larger of the range of `rel` and 1 second.
3. Nothing else moves: C's cold build of `a` (median of the three rounds) is not
   slower than A's by more than the larger of A's range and 1 second, the bytes
   it writes are not more than A's, and the executables of A and C are
   `cmp`-identical; and C's cold `--fragments function` build (phase
   `frag-cold`) is not slower than A's by more than the larger of A's range and
   1 second. If the executables differ the program is slower or faster only if its
   code differs, so the differing bytes are reported and the claim of
   unchanged program speed is withdrawn until it is measured.
4. The count of path-carrying wait-site constants is only reported.

## Added after the first run

The first run (workflow run 47295970368, `apps/firn`) showed two things the
criteria above did not foresee, and the measurement was extended before the
final run; the criteria above are unchanged and are judged as written.

- Both compilers refuse Firn-wf's tip (`InvalidAliasTarget` for
  `std::collections::ordered_map::OrderedNode`), so the downstream scenario
  cannot be run with the merge-base compiler or the change. Firn-wf pins an
  older compiler release in its `whitefoot.pin`; the question's scenario is
  therefore repeated once with that release alone (arm P, no change to compare
  against) to check the question's own numbers (79.71 s, 50.51 s, 328 lock
  lines, 29.2 s). That release predates the generation of wait-site constants
  (`backend/emitter/wait_sites.rs`, added by `cfbe76a07`, which is in none of
  the three pinned releases), so any count of them it gives is 0 by
  construction and is not a count of Firn-wf's wait sites.
- apps/firn has path-bearing wait-site constants, which keep the second
  directory's program text different. The script therefore counts them with the
  merge-base compiler, the compiler that generates them, for Halo-wf at
  the commit `compiler-compare.yml` builds and at its tip, and for Snowghost-wf
  at its tip and at the older commit `3ec4bb491`; a program whose commit the
  compiler refuses is reported with the error. The phase `frag-cold` times the
  cold `--fragments function` build, since the change renders the host text
  for fragmented builds too.

## Results

Three runs of `measure.sh` as a temporary workflow on `ubuntu-24.04` runners,
all with the compiler code of commit 29bb0bde3 as C and the merge base
3aae02861 as A (no compiler file changed after 29bb0bde3):

| Run | Commit of the script | End |
|---|---|---|
| 47295970368 | 1e4e8e66c | completed |
| 47298065886 | 6b4c319f7 | completed |
| 47301183392 | 21226422e | cancelled by the owner during the measuring step |

The cancelled run published its notices at the cancel: the rows of every
`apps/firn` build of its three rounds and two to three rounds of the Firn-wf
pinned-compiler arm, but not the emission counts of the pinned arm, nor any
count for Halo-wf or Snowghost-wf. Each run is a different runner, so seconds
are compared within a run, never across runs.

### apps/firn, a second directory (medians of three rounds, range in brackets)

The scenario is the question's: build `a` into a cache, then `b`, which has one
`doc` string edited, with an absolute graph path (`edit-abs`) and with the
relative one (`edit-rel`). `compiled` is `objects_compiled` of the report; the
program has 18 objects.

| Phase | Run | A seconds | C seconds | compiled A / C |
|---|---|---|---|---|
| `edit-abs` | 1 | 8.39 (0.11) | 8.41 (0.23) | 1 / 1 |
| | 2 | 11.04 (0.57) | 11.18 (0.18) | 1 / 1 |
| | 3 | 8.25 (0.15) | 8.33 (0.06) | 1 / 1 |
| `edit-rel` | 1 | 2.85 (0.03) | 2.90 (0.06) | 0 / 0 |
| | 2 | 3.74 (0.38) | 3.76 (0.03) | 0 / 0 |
| | 3 | 2.83 (0.04) | 2.90 (0.06) | 0 / 0 |
| cold build, absolute (`fill-abs`) | 1 | 14.04 (0.61) | 14.01 (0.23) | 18 / 18 |
| | 2 | 19.52 (1.14) | 18.72 (0.31) | 18 / 18 |
| | 3 | 13.76 (0.45) | 13.97 (0.16) | 18 / 18 |
| cold `--fragments function` (`frag-cold`) | 1 | 27.64 (1.69) | 28.09 (0.76) | 1005 / 1005 |
| | 2 | 40.76 (3.28) | 39.21 (2.66) | 1005 / 1005 |
| | 3 | 27.38 (1.10) | 27.07 (1.11) | 1005 / 1005 |

The emitted modules of `a` and `b` (runs 2 and 3, which decode the wait-site
constants before looking at them; run 1 counted 0 naming the directory because
it did not): 134 `; lock:` lines, 278 differing lines, 10 of them not lock
lines, and all 10 are lines of the 5 `@.wf_wait.` constants (each in `a` and
in `b`), all 5 naming the directory. Bytes written by one cold build of `a` and the
executable (run 2, run 3): A 29,495,730 and 29,495,728, C 29,465,989 and
29,465,987 bytes; the executables are 784,864 bytes and `cmp`-identical under
equal process ids in both runs.

### Firn-wf at its tip

Firn-wf at f55123ca2402 is refused by A and by C in every build
(`error[MOD-4]: InvalidAliasTarget` for `std::collections::ordered_map::OrderedNode`
at `firn/commands/ranges.wf:7:7`; the pin of Firn-wf names an older compiler), so
no cache comparison could be made on it with these compilers.

### Firn-wf with the compiler its `whitefoot.pin` names (run 3, arm P)

The question's scenario with release `wf-63b7cbb03820` alone, no change to
compare against, edit in `./deps/halo-wf/lib/fpconv/dtoa/dtoa.wf`:

| Phase | seconds, median (range) | n | compiled |
|---|---|---|---|
| `fill-abs` | 127.59 (1.74) | 3 | 18 |
| `fill-rel` | 127.66 (1.23) | 3 | 18 |
| `edit-abs` | 100.83 (2.19) | 2 | 1 |
| `edit-rel` | 59.59 (0.74) | 2 | 0 |
| `frag-cold` | 219.65 (7.24) | 2 | 5714 |

Round 3 of `edit-abs`, `edit-rel` and `frag-cold` was not published. The
absolute spelling compiles one object and takes about 41 s more than the
relative one, against 29.2 s in the question's report (79.71 s and 50.51 s) on
another machine. The count of its `; lock:` lines (328 in the report) was not
published. This release predates wait-site constants, so the 0 such constants it
would give is no count of Firn-wf's wait sites.

### Against the criteria

1. Met on apps/firn in all three runs: A's `edit-abs` compiles 1 object against
   0 and takes 5.4 to 7.3 s more than `edit-rel`, over the larger of the range
   of `edit-rel` and 1 s; the modules differ in `; lock:` lines and wait-site
   constants only. On Firn-wf it is shown by arm P alone (one object, about
   41 s more), not with A, which refuses the program.
2. Not met on apps/firn in any run: C's `edit-abs` compiles 1 object, as A's
   does, and its seconds equal A's. The 5 wait-site constants, which spell the
   absolute display path into the program's data (`backend/emitter/wait_sites.rs`),
   keep the second directory's module text different, so clang compiles the one
   object again whatever the lock ledger does. Whether the change helps a
   program with wait sites in the same way (it removes the lock-ledger part of
   the difference; the wait-site part is left as the owner asked) is therefore
   not shown by apps/firn; the test named below shows it for a program with a
   lock ledger and no wait site.
3. Met on apps/firn in all three runs: C's cold build, its cold
   `--fragments function` build and the bytes it writes are not above A's by
   more than the larger of A's range and 1 s (largest excess of a median 0.45 s,
   `frag-cold` of run 1), the bytes are 29,741 fewer in run 2 and in run 3, and
   the executables are identical.
4. Reported: apps/firn has 5 path-carrying wait-site constants. Halo-wf and
   Snowghost-wf have no count: the script counts them after every build, run 3
   was cancelled before that, run 2's notice that would carry the counts of the
   two tips was cut at the 4,096 characters GitHub keeps, and the fetch of
   Snowghost-wf at 3ec4bb491 failed in run 3. Firn-wf's tip cannot be counted,
   the compiler refuses it. The counts stay open; they need a run of the
   script, which the owner has ruled out for this change.

## What shows the change

The tests that carry the change are ordinary tests, which need no timing:

- `programs::cache_slot_corners::a_slot_survives_a_failed_build_a_damaged_record_and_a_moved_program`:
  a program with an `atomic` statement built from a second directory into the
  same cache reports `objects_compiled` 0 and `module_reused` true, prints its
  `--lock-ledger` lines with the second directory's paths, and `--emit-llvm`
  over the same cache still writes those lines. Before the change the same
  build reported `objects_compiled` 1.
- `backend::tests::shared_maps::the_host_text_of_a_program_does_not_depend_on_the_display_path`
  and `backend::tests::match_dispatch::the_host_text_leaves_out_the_dispatch_ledger`:
  the host text has no `; lock:` or `; dispatch:` line and is the complete text
  with exactly those lines removed, so what clang compiles differs from before
  in comment lines only.
- `backend::emission::declaration_tests::ledger_comments_are_in_the_complete_text_and_not_in_the_host_text`:
  both ledger kinds survive the module's cache encoding.
