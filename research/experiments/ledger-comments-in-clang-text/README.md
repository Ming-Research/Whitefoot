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

## How it is measured

`measure.sh` runs on a GitHub-hosted runner (`ubuntu-24.04`, strace) from the
compiler at the merge base (A) and the compiler of the change (C), both built
with `cargo build --release`, as a temporary workflow that is removed before
the full check (a checked-in workflow may not read `research/`).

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
  directory's program text different. They are therefore counted with the
  merge-base compiler, the compiler that generates them, for Halo-wf at
  the commit `compiler-compare.yml` builds and at its tip, and for Snowghost-wf
  at its tip and at the older commit `3ec4bb491`; a program whose commit the
  compiler refuses is reported with the error. The phase `frag-cold` times the
  cold `--fragments function` build, since the change renders the host text
  for fragmented builds too.

## Results

Not run yet. The run, its commit and its numbers are written here when it has
finished.
