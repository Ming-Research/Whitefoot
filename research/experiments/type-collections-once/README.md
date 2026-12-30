# Collecting a program's types once for each emission

The emitter decided whether a run type has a release helper by collecting the
types of the whole program again each time a cleanup named a run type. This
experiment measures what collecting them once for each emission
(`CleanupPlan` in `compiler/src/backend/emitter/cleanup.rs`) changes. The
numbers are in [RESULTS.md](RESULTS.md).

The instrument was a temporary workflow, `.github/workflows/tmp-type-collections.yml`,
with its script `.github/tmp-type-collections.sh` and a patch of the change
for Halo's older compiler, `.github/tmp-type-collections-pin.patch`. All three
are removed from the branch. The workflow and the script are in git at commit
`cdcf267d5` (the `tc-measure` commits `1c89652a6`..`cdcf267d5` of the work
branch), the patch at `eb1e0725a`, and a run is the workflow's push-triggered
run on a `wf-try/` branch whose head commit message holds `tc-measure`.

## Question

On the same machine, with the merge base's compiler and the branch tip's
compiler built from the same sources apart from the change and the same
one-line counter:

1. How many times does `program_types` run while Halo's end-to-end program
   (`tests/halo-e2e`, entry `test`, `--cache`) and Firn (`apps/firn`, entry
   `firn`) build, and how long does the build take?
2. Is every output of the two compilers byte-identical: the LLVM text and the
   built program of those builds, the program built with `--par` and with
   `--fragments function`, the LLVM text of each single-file program of
   `tests/programs`, ordinary and `--par`, and the LLVM text of every fragment
   that `--fragments function` hands to the host compiler, for `apps/firn` and
   for each single-file program?

Halo's rebuild is measured after a change of six lines in
`later_scripts_probe` (its return codes `105`..`118` become `205`..`218`), from
copies of the cold build's cache, three rebuilds of each compiler interleaved.

## Written before the run

Expected, from the owner's report of 2026-12-02 on a similar machine and a
patched copy of the merge base: the merge base's compiler runs `program_types`
about 3,800 times in Halo's rebuild (the report: 3,782) and about 340 times in
Firn's test program's build (the report: 339), and the branch's compiler a
handful of times, one for each emission of a program (the report's copy: 4
calls of which 1 computed); Halo's rebuild takes about 66 s with the merge
base's compiler and about 23 s with the branch's.

The change is rejected if any output of the two compilers differs by a byte, or
if the branch's compiler's collections in Halo's rebuild are not a small
constant independent of the program's number of releases (at most 10), or if
its rebuild takes more than 0.6 of the merge base's measured time. The
numbers of the report above are the expectation; the comparison is with the
merge base's compiler measured in the same run.

## Instrument

Both compilers get the same line, which prints `WF-TYPE-COLLECTION` to standard
error at the start of `program_types`, before they are built; the count of such
lines in a build's standard error is its collections. The builds' wall time is
the span of the command, and `--report`'s `front_end_ms` and `compile_ms` are
kept beside it. The product's report has no span for the lowering alone; its
`front_end_ms` includes the lowering of the emitted module in these builds, so
the lowering's own seconds are not measured separately.

Halo-wf pins an older compiler (its `whitefoot.pin`), and the merge base's
compiler refuses Halo's current sources (a `RedundantCondition` under OP-5 at
`lib/halo/embed/engine.wf:105:12`, the first run's failure). Halo is therefore
built by two arms of the pinned compiler, one with the change applied as a
patch and one without. Firn (`apps/firn`) and `tests/programs` are built by
the merge base's compiler and the branch tip's.

The fragment texts are read by a second instrument, the same in both
compilers: where the build writes a fragment's LLVM text for the host compiler,
it first appends the text, under a line naming the fragment, to the file that
the environment variable `TC_FRAGMENT_DUMP` names. It changes no emitted byte.
Each build writes its own file, from an empty cache, and the files of the two
compilers are compared with `cmp`; the merge base's compiler built a second
time is the control for every program.

The two programs of a pair differ in 19 or 20 bytes at least: the 20-byte
build-id the linker computes, which covers the runtime source's path
`/tmp/whitefootc-<process id>-.../concurrent_map.c` that is compiled in. The
program comparison therefore masks the process id of that path and accepts a
difference only inside the build-id note; where the files differ more (the
`--fragments` build), it compares every section but the symbol and string
tables and names the sections that differ. The same compiler built twice is
the control (`halo-frag-control-program`). The control shows that the linked
program of a `--fragments function` build is not a fixed function of the
fragments' texts (two builds of the merge base's compiler differ in the machine
code of `apps/firn` and of 13 of the 99 programs), so for those builds the
fragment texts are the comparison that decides.
