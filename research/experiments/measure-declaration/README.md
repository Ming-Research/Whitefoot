# The seven declared measurements: provisional values and the functional run

The timing workflows that compare a change with its base became measurements of
`wf-agents.toml` (`compare-firn`, `compiler-compare`, `compute-placement`,
`compute-regression`, `firn-check-time`, `hash-map-bench`,
`interpreter-compare`), each the file `measure/<name>` that the engine's
measure workflow runs on the NUC. The engine reads the declarations and the
workflow from main, so they can be named to the engine only after the merge that
adds them. This record holds what was settled before that merge and what is
still open.

## Provisional values

`resolution` and `too_long` of every declaration are those of the engine's own
`rust-build` declaration, 2 in a hundred of the base's value and one hour, which
that declaration took from the five rounds of one run. No run of these
measurements on the NUC has set a value of its own, so each is a guess about this
measurement, not a finding.

| Value | Set | To be replaced by |
| --- | --- | --- |
| `resolution` of the deciding metric (`wall`; `rps` for `compare-firn`) | 0.02 | the twin's ratio interval of the first request on the NUC: the smallest part of the base's value the twin's own noise lets the engine tell apart |
| `too_long` | 1 hour | the first slice's preparation of each side (a compiler build per commit, then its images) plus six rounds of every piece, summed over the slices of the longest request the declaration's text tells an agent to make; `firn-build` and `firn-bytes` have it from their NUC readings (`research/experiments/measure-firn-first-run/`), `fast-check` from its first requests there (`research/investigations/test-economy/fast-check.md`), the others still have a guess |
| `cores` | 1 for the single-core measurements; 4 for `compute-regression` and `compute-placement`; 6 for `compare-firn` | fixed by what each script uses: the widest piece's workers, CPUs 0-3, two server CPUs and four client CPUs |

The first request names `interpreter-compare` (item 237 needs it), reads its
time and its twin's interval, and sets the values; the others follow.

What would reject a value: a twin interval wider than `resolution` leaves its
pieces unsettled until `too_long`; a slice that does not end within `too_long`
is cancelled and says so. Either one is read from the first run's result.

## What the functional run covers

A temporary workflow on the 14900K ran one small slice of each measurement
through `ci/measure.py`, after a direct prepare of each side that kept the log
lines the harness shows only on failure. It checks that each script runs end to
end, that the harness accepts what it writes (its CSV columns and metrics), that
the sides' compilers are the commits' own (the base's and the candidate's differ,
the base's and the twin's are the same), that `compute-regression`'s
known-slowdown control reads far above the twin, and that `firn-check-time`
fails and says why where the base's compiler does not accept the candidate's
Firn source. It does not set a number: other jobs ran beside it on that machine.

## Results of the functional run

Two runs of the temporary workflow, each on the 14900K with other jobs beside
it, each reading its results from the notices it wrote (the check run's
annotations). Their numbers say only that the pieces run and that the sides
differ where they should: one or two rounds on a shared machine set no value.

### First run: base `4adcb69bd9ea` (2026-11-25), candidate `2ce4dd96b643`

[Run 47581049833](https://github.com/Ming-Research/Whitefoot/actions/runs/47581049833).
The compilers of the two commits differ: the image digest of the base's
`whitefootc` is `08efd42340d5...`, the candidate's `acf3ed03e6fe...`, and the twin's is the base's.

| Measurement | Result |
| --- | --- |
| `compute-regression` | Prepared and timed (3 pieces, 2 rounds). The kernel images of the base and the twin have the same digests; the candidate's differ. Wall ratios to the base: twin 0.9989 to 1.0325, candidate 0.9956 to 1.0558. |
| `compute-regression` with `control=slow` | The candidate's images read 2.030 (`fir-w1`), 2.157 (`records-w2`) and 2.047 (`stencil-w1`) times the base's; the twin's read 1.0004, 1.0046 and 1.0456. The control is told apart from the twin by a factor of two. |
| `compute-placement` | Prepared and timed (16 pieces, 1 round): 277 images in each side, which the layout check found as their arms and placements claim; the three sides' image digests are equal. |
| `compare-firn` | Prepared and timed (4 pieces, 1 round, server on 1 CPU), rows with `rps` and `us_per_request`. The server images of the three sides differ in their bytes, the twin's from the base's as well. |
| `hash-map-bench` | Prepared and timed (7 operations at size 1000, 1 round). The base and the twin share one compiler tree; their benchmark images differ in their bytes. |
| `firn-check-time` | The base's compiler refused the candidate's Firn source (`MOD-4 InvalidAliasTarget`, `std::collections::ordered_map::OrderedDirection`, which the base's library lacks), and the prepare step exited 1 for it. |
| `interpreter-compare` | The prepare step of the base failed: the base's generator and template produce an `Inputs` pattern with no `exit` field, which the candidate's compiler refuses (`GRAM-10`). The candidate's compiler building the base's source is the measurement's rule, so a change of the language between the sides stops it. |
| `compiler-compare` | The prepare step failed in `git checkout` of the pinned Halo-wf commit `df3eb9ec...`, which a clone of the repository no longer holds. This was a defect of the pin the comparison's workflow carried; the script now pins a commit of Halo-wf's main line and says where a clone lacks one. |

The step `firn-check-time-old` named a base that the runner's checkout did not
hold, so that step tested nothing.

### Second run: base `3aae02861258` (2026-12-03), candidate `7ed29b15cf2a`

[Run 47581870782](https://github.com/Ming-Research/Whitefoot/actions/runs/47581870782).
The base's compiler differs from the candidate's (image digests `40237215f6ba...`
and `acf3ed03e6fe...`); the twin's is the base's.

| Measurement | Result |
| --- | --- |
| `interpreter-compare` | Prepared and timed (`coremark`, 2 rounds). One compiler, the candidate's, built all three sides, and the generated interpreter source has one digest in all of them; wall ratios to the base: twin 0.9993, candidate 1.0000. The three sides' images have three different digests (the same source, the same compiler, three scratch directories), see "What the twin does not remove" below. |
| `firn-check-time` | Prepared and timed (`check`, 2 rounds, about 5.9 s a check): wall ratios to the base: twin 0.9964, candidate 1.0040. Base and twin ran the same compiler, the candidate its own. |
| `firn-check-time` against `4adcb69bd9ea` (2026-11-25) | The prepare step of the base exited 1 and said: "firn-check-time: the compiler .../whitefootc does not accept the candidate's Firn source (exit 1); the first lines of its output:", then the compiler's `MOD-4 InvalidAliasTarget` on `std::collections::ordered_map::OrderedDirection`, which that commit's library lacks. |
| `compiler-compare` | Failed in the prepare step of the base: that compiler refused the Halo-wf commit the script then pinned (`76177394cad7`, Halo-wf's main of 2026-12-03) with `OP-5 RedundantCondition` at `lib/halo/embed/engine.wf:105`, and the script said which side's compiler and which commit. |

### Third run: the Halo-wf commits, compiler-compare without `fib`, the compiler's reproducibility

[Run 47582645208](https://github.com/Ming-Research/Whitefoot/actions/runs/47582645208),
candidate `cd4c9b251b18`, base `3aae02861258`.

| Question | Result |
| --- | --- |
| Which Halo-wf commits do the compilers accept? | Five commits of Halo-wf's main line (2026-11-25 to 2026-12-03: `555dac4f918a`, `f4e9ffa22846`, `1e29848bfc33`, `61d9fcd02d9c`, `76177394cad7`) against three compilers (the candidate's, `3aae02861258`'s and `4adcb69bd9ea`'s, a main commit of 2026-11-25): only `555dac4f918a` builds, with each of the three; the other four are refused by each (`OP-5 RedundantCondition` at `lib/halo/embed/engine.wf:105`). The script pins `555dac4f918ae1234ca0e6e3b17e175123933683`. |
| `compiler-compare` without `fib` | Prepared and timed (the seven hash-map operations at size 1000 and `coremark`, 2 rounds, 48 rows). The base's and the twin's compiler are one tree (image digest `40237215f6ba...`), the candidate's another (`acf3ed03e6fe...`). Two rounds of one-nanosecond cells on a shared machine are noise: the twin's wall ratio to the base reads 0.78 to 1.16 over the cells. |
| Does `whitefootc SOURCE -o IMAGE` give the same bytes for the same source? | No. The hash-map benchmark compiled three times by one compiler (twice in one directory, once in another) gave three files of 317,712 bytes, any two of which differ in 26 bytes. The directory is not the cause; the cause is not examined. The kernels of `compute-regression`, which `tests/performance/Makefile` builds through `--emit-llvm` and clang, and the 277 images of `compute-placement` were byte-identical across base and twin in the first run. |

### What the twin does not remove

The sides' images of one source differ in a few bytes when `whitefootc SOURCE -o
IMAGE` built them, even with one compiler (the third run's last row), so the
twin of `interpreter-compare`, `hash-map-bench`, `compiler-compare` and
`compare-firn` is a second build of the base's source, not the base's image. Its
ratio to the base shows what such a rebuild, a different checkout path and the
machine's own noise add, and the candidate's ratio is read against it. The twin
of `compute-regression` and `compute-placement` runs the base's bytes (the
prefix map of `tests/performance/Makefile` for the first).

### Fourth run: `compiler-compare` with the pinned Halo-wf commit

[Run 47583243680](https://github.com/Ming-Research/Whitefoot/actions/runs/47583243680),
candidate `58ea62f78b03`, base `3aae02861258`, pieces `fib` and `coremark`, 2
rounds: prepared and timed in 2 minutes 25 seconds, the candidate's compiler
build (34 s) included and the base's compiler cached. Wall ratios to the base: `fib` twin 0.9981, candidate 1.0008;
`coremark` twin 0.9990, candidate 0.9994. The Halo-wf build of the commit the
script pins is accepted by the candidate's compiler and the base's.

### Fifth run: the CPUs the scripts use, `compare-firn` on two server CPUs, `firn-check-time` as it stands

[Run 47584704927](https://github.com/Ming-Research/Whitefoot/actions/runs/47584704927),
candidate `2b6fc75e30329`, base `3aae02861258`, after the last change of
`.github/measure-build-cache.sh` and `measure/firn-check-time`.

| Question | Result |
| --- | --- |
| Which CPUs does `compare-firn` take? | `place 1 4` gave the server CPU 2 and the client CPUs 4, 5, 6 and 7 (five CPUs); `place 2 4` gave the server CPUs 2 and 4 and the client CPUs 6, 7, 8 and 9 (six CPUs: the servers on the cores 1 and 2 of the 14900K, the clients on its cores 3 and 4). The declaration's `cores = 6` is the larger. |
| Which CPUs does `compute-placement` take? | `taskset -c 0-3 nproc` printed 4 on a machine whose `nproc` is 32. The declaration's `cores = 4` is that. |
| `compare-firn` with `cpus=2` | Prepared and timed (`get-d16-c2`, 1 round): rate ratios to the base, twin 1.0066, candidate 1.0020. |
| `firn-check-time` as it stands | Prepared and timed (`check`, 2 rounds): wall ratios to the base, twin 0.9996, candidate 1.0016. |
| `firn-check-time`, the prepare phase's record of the compiler removed | The time phase exited 1: "the compiler the prepare phase used is gone (no record of it); the side must be prepared again". |
| `firn-check-time`, the record kept and the compiler moved away | The time phase exited 1 with the same message and the path of the tree. With the compiler put back, it exited 0 and wrote its wall seconds (5.89). |

### Sixth run: the layout reading of the placement study

[Run 47585794825](https://github.com/Ming-Research/Whitefoot/actions/runs/47585794825),
candidate `e524847b7597`: the steps of the `placement` experiment of
`compute-bench.yml` as they stand (the images built and layout-checked with
`placement.sh` at ROUNDS 0, then its `counters` mode), run by a temporary
workflow on the 14900K. The build exited 0 and wrote 277 rows of `images.tsv`
and no `raw.tsv`, so nothing was verified or timed; `counters` exited 0.
