# Results: a reworded `doc` string and the whole-program check

Measured on 2026-12-04 on the 14900K runner by the temporary workflow
described in [README.md](README.md), once. These figures are a reference for
the size of the effect; the change is accepted on the tests the README lists,
and no timing is a condition of it. One run builds each case three times for
each compiler, the two compilers alternating which goes first, so the numbers
are those of one machine on one day; the spread of the three builds is given.
A build's *front end* is `front_end_ms` of its `--report`, which covers the
checks and lowering of the entry's module, the lookup of its recorded module
and the publication of a new one, and its *wall time* is the span of the
command.

## Run 1: commit `0c5cc9ea9`, run 47287084120

The merge base's compiler is `base`, the change's is `branch`. `apps/firn`
(entry `firn`) is the program, `--cache` its cache.

| Build | `base` front end, ms | `branch` front end, ms | `base` wall, s | `branch` wall, s | Module reused (`base`, `branch`) |
|---|---|---|---|---|---|
| cold, empty cache | 3566.0–3597.8 (mean 3586.5) | 3584.9–3640.2 (mean 3613.7) | 9.57–9.64 | 9.61–9.67 | no, no |
| no edit | 47.4–53.4 (mean 50.2) | 46.2–49.0 (mean 47.7) | 0.11–0.12 | 0.11–0.12 | yes, yes |
| one word of an interface `doc` string | 1991.3–2021.1 (mean 2003.0) | 268.1–270.4 (mean 269.4) | 2.09–2.11 | 0.35 | no, yes |
| one word of a function body's `doc` string | 1844.1–1865.8 (mean 1855.5) | 93.8–95.4 (mean 94.5) | 1.94–1.96 | 0.16–0.17 | no, yes |
| one constant of a function body | 1831.2–1832.4 (mean 1831.8) | 1842.3–1863.9 (mean 1850.8) | 5.77–5.78 | 5.79–5.81 | no, no |
| cold `--check`, empty cache | not reported | not reported | 2.82–2.91 | 2.89–2.92 | — |

The time the change's compiler spent on the records' text without `doc`
strings and on writing it, summed over a build: 16.0–16.3 ms in a cold build,
14.9–16.3 ms in a cold check, 10.0–13.4 ms after an interface `doc` edit,
0.52–0.54 ms after a body `doc` edit or a constant edit and none with no
edit.

The linked programs of the two compilers are the same apart from the linker's
20-byte build-id in each of the 12 builds, and the LLVM text of the two
compilers is byte for byte the same after each of the four edits. The LLVM
text after a reworded `doc` string is byte for byte the unedited program's, for
both compilers.

The protocol and a criterion for rejecting the change were written before the
run, and the results are set against that criterion here. The criterion was
withdrawn afterwards as an acceptance condition, so none of the rows below
rejects or accepts the change:

- the front end after a reworded `doc` string is 0.27 s and 0.09 s, under
  the 5 s limit; the merge base's is 2.0 s and 1.9 s on this program, so the
  item's 48.67 s and 24 to 26 s, which are of a program that is not in this
  repository, are not reproduced here;
- the cold build, the no-edit build and the cold check are within the spread
  of the repetitions: the cold front end is 27 ms (0.75 %) slower on average
  against spreads of 32 ms and 55 ms;
- the time on the text without `doc` strings is 16 ms in a cold build or a
  cold check, under the 1 s limit;
- the build after an edited constant is 19 ms (1.0 %) slower in its front end
  on average than the merge base's, 1842.3–1863.9 against 1831.2–1832.4, which
  is more than the base's spread of 1.2 ms and about the change's own
  spread of 21.6 ms, and 0.03 s slower in wall time. This is the one row where
  the criterion as written was not met.

### Raw rows of the run

`label arm scenario repetition seconds status load reused front_end_ms
compile_ms link_ms meanings_us`; `-` is a field a `--check` does not report.

```
base-cold-1 base cold 1 9.57 0 0.97 false 3566.0 5909.5 28.3 0
base-check-1 base check 1 2.82 0 0.97 - - - - 0
branch-cold-1 branch cold 1 9.61 0 0.98 false 3584.9 5916.1 30.4 16253
branch-check-1 branch check 1 2.89 0 0.98 - - - - 15887
branch-cold-2 branch cold 2 9.62 0 0.98 false 3616.1 5901.2 31.8 16019
branch-check-2 branch check 2 2.91 0 0.98 - - - - 16275
base-cold-2 base cold 2 9.62 0 0.99 false 3597.8 5918.4 31.4 0
base-check-2 base check 2 2.89 0 0.99 - - - - 0
base-cold-3 base cold 3 9.64 0 0.99 false 3595.8 5939.6 30.2 0
base-check-3 base check 3 2.91 0 0.99 - - - - 0
branch-cold-3 branch cold 3 9.67 0 0.99 false 3640.2 5930.4 30.3 16267
branch-check-3 branch check 3 2.92 0 0.99 - - - - 14856
base-none-1 base none 1 0.12 0 0.96 true 53.4 2.5 27.2 0
branch-none-1 branch none 1 0.12 0 0.96 true 47.8 2.5 29.4 0
branch-none-2 branch none 2 0.12 0 0.96 true 49.0 2.5 28.5 0
base-none-2 base none 2 0.11 0 0.96 true 47.4 2.5 26.5 0
base-none-3 base none 3 0.12 0 0.96 true 49.9 2.5 27.6 0
branch-none-3 branch none 3 0.11 0 0.96 true 46.2 2.5 25.6 0
base-doc-interface-1 base doc-interface 1 2.11 0 0.96 false 2021.1 2.8 31.2 0
branch-doc-interface-1 branch doc-interface 1 0.35 0 0.96 true 270.4 2.5 29.6 12565
branch-doc-interface-2 branch doc-interface 2 0.35 0 0.96 true 268.1 2.5 31.4 10002
base-doc-interface-2 base doc-interface 2 2.09 0 0.96 false 1996.5 2.6 25.9 0
base-doc-interface-3 base doc-interface 3 2.09 0 0.96 false 1991.3 2.6 30.2 0
branch-doc-interface-3 branch doc-interface 3 0.35 0 0.96 true 269.6 2.5 31.2 13423
base-doc-body-1 base doc-body 1 1.94 0 0.96 false 1844.1 2.6 31.6 0
branch-doc-body-1 branch doc-body 1 0.17 0 0.96 true 94.3 2.6 28.8 524
branch-doc-body-2 branch doc-body 2 0.17 0 0.96 true 95.4 2.5 28.1 524
base-doc-body-2 base doc-body 2 1.95 0 0.96 false 1856.5 2.7 26.5 0
base-doc-body-3 base doc-body 3 1.96 0 0.97 false 1865.8 2.7 27.6 0
branch-doc-body-3 branch doc-body 3 0.16 0 0.97 true 93.8 2.5 27.8 532
base-constant-1 base constant 1 5.77 0 0.97 false 1831.2 3851.2 31.6 0
branch-constant-1 branch constant 1 5.80 0 0.97 false 1842.3 3870.3 30.3 538
branch-constant-2 branch constant 2 5.79 0 0.97 false 1846.3 3855.4 28.1 521
base-constant-2 base constant 2 5.77 0 0.98 false 1832.4 3850.3 27.8 0
base-constant-3 base constant 3 5.78 0 0.98 false 1831.7 3858.0 31.5 0
branch-constant-3 branch constant 3 5.81 0 0.98 false 1863.9 3855.4 32.1 539
```

## Not measured

A second run of the same instrument on commit `738e324dd`, after the record's
publication was changed (`baf6c47db`), was started and its result was never
read. This record holds no figure for that compiler.
