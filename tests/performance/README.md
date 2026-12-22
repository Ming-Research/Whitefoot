# Compute kernels' timing instrument

The five programs and independent complete-result oracles live in
`tests/programs/compute/`: Mandelbrot, UTF-8 records, FIR, adaptive quadrature
and stencil. `Makefile` uses the current timing runner (`runner.c`) to compile
each revision's corresponding formal source, host adapter and independent
oracle with that revision's compiler and ordinary runtime. This compares the
same workload across a language port without requiring the older compiler to
parse newer source syntax or the newer source to use a retired native ABI. A
build failure is missing comparison evidence, never a passing performance
result. No historical source adapter or research-side baseline discovery is
used.

`measure/compute-regression` is the measurement the wf-agents engine runs
(`wf-agents.toml`, `[ci.measure.compute-regression]`; `.github/workflows/measure.yml`
and `ci/measure.py` run it). Each of its three sides, the commit the change
began from (`base`), a second checkout of it (`twin`) and the commit measured
(`candidate`), builds the five kernels with its own compiler and runtime through
this directory's `Makefile` and times them; the engine pairs the sides round by
round and judges the ratios, so no pass count, threshold or retest is decided
here. A piece is a kernel at a width of 1, 2 or 4 workers (the widths that fit
the host's CPU count; fewer than two CPUs refuse the run), and a run of it
verifies the image's output against the kernel's oracle, then times one process:
an unrecorded warmup and five measured calls. Fixture construction, reference
answers, checking, final release, printing and shutdown are outside timing;
output construction and all joined WF work are inside. Process CPU includes all
threads. The run's `wall` and `cpu` are the medians of its five calls.

The slowdown control, `control=slow` in the request's `arguments`, has the
candidate's images repeat real WF work and intermediate checking/release inside
the timed interval, so that every cell's candidate-to-base ratio shows it: the
instrument's check that a slower candidate is told apart from the twin. A
request that gives it is evidence of the instrument only.

The sides are built from checkouts at different paths, and the runtime's assert
messages embed their source path, so the linked images of unchanged code once
differed in every run, by the read-only data after the path string. `Makefile`
therefore compiles the runtime, runner and oracle with a source-path prefix map
(`PATH_MAPS`), which rewrites only embedded path strings; code that has not
changed links to the same bytes, and a kernel whose images are byte-identical in
two sides is timed like any other, the engine reading the ratio near 1.

## Other entries

`compare.sh BASELINE_IMAGES CANDIDATE_IMAGES FRESH_RESULTS` is a paired
measurement of two image sets with its own five passes and the thresholds of
`verdict.awk`: two adverse widths in one kernel fail, one is a visible suspect,
and CPU ratios below 0.90 are reported and never fail. It serves research runs
(`research/experiments/par-suite`, `research/investigations/data-placement`), is
never called by `make check`, and does not decide a change's regression, which
is the measurement's. `reduce.awk` and `verdict.awk` take the kernel list as
`-v kernels=`, which `compare.sh` reads from `KERNELS :=` in the `Makefile`; an
empty list, a repeated name or a name without rows is refused.

`sh tests/performance/test-verdict.sh` is the instrument's only check in
`make check`: it drives the reducer and the verdict with small synthetic tables
and no compiler.
