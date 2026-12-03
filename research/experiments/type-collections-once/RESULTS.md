# Results: collecting a program's types once for each emission

Measured 2026-12-03 on the 14900K runner by the temporary workflow described in
[README.md](README.md). The numbers below are those of run 47057137493 (commit
`eb1e0725a`), the last of four runs that built the programs; the three before
it, 47048658661 (at `5b3e1903a`), 47051146718 (at `1e12f3dc3`) and
47053875952 (at `27519d1b6`), gave the same counts and the same range of times,
quoted where they bear on a claim, and five earlier runs failed before any
build. The merge base's and the branch tip's own compilers on `apps/firn`
`--par` and `--fragments function` and on `tests/programs` `--fragments
function` are in three later runs, 47062229411 (at `26751d118`), 47063916787
(at `a2bbee28b`) and 47065661204 (at `cdcf267d5`), the last of which compares
the fragments' LLVM texts. One run builds each program once or, for Halo's
rebuild, three times for each arm, so the times are those of one machine on one
day; the spread between the three rebuilds and between runs is given.

## Collections of the program's types

`program_types` runs, counted in the build's standard error:

| Build | Merge base / pin without the change | Branch tip / pin with the change |
|---|---|---|
| Halo end-to-end, cold, cached | 3,782 | 3 |
| Halo, after a six-line change, cached | 3,782 (three rebuilds) | 3 (three rebuilds) |
| Halo, `--par` | 7,557 | 3 |
| Halo, `--fragments function` | 3,782 (and 3,782 in the control, the same compiler again) | 1 |
| `apps/firn`, cold, cached | 30 (three builds) | 2 (three builds) |
| `apps/firn`, `--par` | 32 (three runs) | 2 (three runs) |
| `apps/firn`, `--fragments function` | 30 (three runs, and 30 in each control) | 1 (three runs) |

The branch's count is one for each program an emitter emits: the dispatch
layout's census of the program, its census of each selected program, and the
emission itself; the fragment build skips the census. The count does not grow
with the number of releases (the new tests hold it equal at 1 and at 20
releasing drops).

The report of 2026-12-02 counted 3,782 for Halo's rebuild and 339 for Firn's
test program. 3,782 reproduces exactly. `apps/firn` of this repository is not
that program: it has 30.

## Time

Wall time of the build command, in seconds:

| Build | Without the change | With the change |
|---|---|---|
| Halo, after the six-line change (three rebuilds) | 63.71, 63.46, 64.50 | 22.51, 22.64, 22.51 |
| the same, over the four runs (12 rebuilds each) | 61.29 to 73.22 | 22.19 to 25.66 |
| Halo, cold | 94.70 | 50.36 |
| Halo, `--par`, cold | 147.95 | 70.96 |
| Halo, `--fragments function`, cold | 104.73 (control 106.51) | 65.89 |
| `apps/firn`, cold (three builds) | 9.96, 10.05, 9.68 | 10.02, 9.72, 9.86 |

The rebuild after the change takes 0.35 of the time (22.5 s against 63.7 s),
against the written rejection limit of 0.6 and the expectation of 66 s to 23 s.
`--report`'s `front_end_ms`, which holds the lowering, fell from 52,291,
51,369 and 52,960 ms to 11,338, 11,562 and 11,534 ms in the three rebuilds; its
`compile_ms` (clang and the link) did not change (11,289, 11,956, 11,417 against
11,049, 10,953, 10,857 ms). The fall of about 41 s in the front end is the fall
of the total.

`apps/firn` takes the same time with and without the change (its front end 3.6
to 3.8 s in both, its compile 5.9 to 6.2 s): with 30 collections, they were
never a share of its build. The expectation written for it, about 5 s to under
1 s, was Firn's test program's, which this repository does not hold.

The three later runs built `apps/firn` once for each arm and option, from an
empty cache, and the seconds move more between runs than between arms: `--par`
16.40 and 16.56 s, 11.02 and 10.84 s, 11.45 and 11.93 s (without and with the
change, in the three runs); `--fragments function` 27.20 and 24.48 s, 19.03 and
18.78 s, 37.99 and 38.19 s, where the merge base's compiler built a second time
took 28.24, 18.83 and 27.44 s. None of this is a claim about a change in time:
the same compiler's second build differs from its first by as much as the arms
differ from each other.

## Outputs

Compared for the merge base's and the branch tip's compilers (Firn and the
programs) and for the pinned compiler with and without the change (Halo), in
the same run:

- The LLVM text of Halo's cold build (38,660,328 bytes both) and of its rebuild
  after the change (38,660,328 bytes both), and of `apps/firn` (3,812,394
  bytes both): identical.
- The LLVM text of every single-file program of `tests/programs`, ordinary and
  `--par`: identical for the 99 programs that compile (198 texts). The six
  `raw_deflate*.wf` programs exit with status 1 in both arms and emit no text;
  their 12 comparisons found nothing to compare. Their exit statuses are equal.
- The linked programs of Halo (cold, after the change, `--par`) and of
  `apps/firn`: equal in every byte outside the 19 or 20 bytes of the linker's
  build-id, after the process id in the compiled-in runtime path is masked.
  The build-id covers that path, so it differs between any two builds, which
  the earlier work on `SHARE-1` judgments (item 648) recorded for two builds of
  one compiler.
- The linked programs of Halo's `--fragments function` build: the files differ
  in length (1,644,832 against 1,644,784 bytes), and so do two builds of the
  merge base's compiler (1,644,832 against 1,644,816, the control). The
  machine code and every section other than the symbol and string tables are
  equal in both pairs. The difference is in the symbol and string tables, in
  the control as well.
- The linked program of `apps/firn` `--par` (the three later runs): equal in
  every byte but 19 or 20 bytes of the build-id.
- The linked programs of the `--fragments function` builds of `apps/firn` and
  of the 99 compiling programs of `tests/programs`: not byte-equal for any pair
  of builds. For 86 programs, in the merge base against the branch and in the
  merge base against itself (the control), the machine code `.text` and every
  section other than the build-id note, the section-name table and the symbol
  and string tables are equal, and the symbol names are equal once the process
  id and ThinLTO's `.llvm.<hash>` suffix are replaced. For 13 programs in the
  pair of compilers and 13 in the control (the first six listed, `lock_on_use`,
  `map_lock_order`, `map_payload_updates`, `map_resets`, `map_value_reads` and
  `map_watch`, are in both), and for `apps/firn`, the machine code `.text`,
  equal in size, differs in some bytes. Of the six listed, the two compilers
  differ in 4 to 7 bytes and two builds of the merge base's in 29 to 69 in one
  run (`apps/firn`: 204 and 229), and in 46 to 85 and 24 to 28 in another
  (`apps/firn`: equal `.text` with 40 bytes of `.rodata` apart between the
  compilers, 492 bytes of `.text` apart in the control). Two builds of one
  compiler differ in the machine code of these programs, so the linked program
  cannot decide for them.
- The LLVM text of every fragment that `--fragments function` hands to the host
  compiler, and of the one module of `--par`, read where the build writes it
  (the second instrument; run 47065661204): `apps/firn` `--par`, 4,589,938
  bytes, identical; `apps/firn` `--fragments function`, 984 fragments and
  19,083,482 bytes in each of the merge base's, the branch's and the control's
  build, identical; the 99 compiling programs of `tests/programs` `--fragments
  function`, 8,240,198 bytes in each of the three builds, identical, program by
  program (101 comparisons of the merge base against the branch, all
  identical, and 100 of the merge base against itself, all identical; the 6
  `raw_deflate*.wf` programs exit with status 1 in every build and write no
  text, so each kind has 6 more comparisons with nothing to compare).

## Reading against what was written before

- Not rejected by a byte of difference: every text is equal (the module's
  ordinary and `--par` texts and, for `apps/firn` and the 99 programs, every
  fragment's text of the `--fragments function` build), and every linked
  program of Halo and `apps/firn` `--par` is equal in every byte that two builds
  of one compiler keep equal. The comparison of a program as one file, which
  the earlier criterion asked for, cannot hold for any two builds (the
  build-id), so it is not the criterion that was used. For the `--fragments
  function` builds of `apps/firn` and of 13 programs the linked program does not
  hold even between two builds of one compiler, whose fragment texts are
  equal; the texts are what decides there.
- Collections are 3, 3, 3 and 1 for Halo, at most 10, and do not depend on the
  program's releases.
- The rebuild is 0.35 of the time, not above 0.6.

## What was not measured

- Halo was built by the compiler its `whitefoot.pin` names, with the change
  applied as a patch (a three-way application onto that older source, one
  three conflicts resolved by hand, in `cleanup_run_types`, in the arm of a
  match in the cleanup of a window, and in `runs.rs`), not by the merge base's
  compiler, which refuses Halo's current sources. The arms of `apps/firn` and
  `tests/programs` are the real compilers.
- The lowering's seconds alone: no span of the report holds them, so the fall
  of `front_end_ms` stands for them.
- The fragments' texts of Halo's `--fragments function` build: its arms are the
  pinned compiler, with the change applied as a patch, and the second
  instrument was put into the merge base and the branch tip only. Its linked
  program was compared by sections (above).
- Why two builds of one compiler give different machine code for 13 programs
  and `apps/firn` from equal fragment texts. The fragments are compiled to
  ThinLTO bitcode and linked with the compiled-in runtime, whose staged path
  holds the compiler's process id; this was not examined further, and the
  change touches neither.
- Any machine but the 14900K, and any program other than these.
