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
| `too_long` | 1 hour | the cold preparation of each side (a compiler build per commit, then its images) plus a round, from the first request on the NUC |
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

To be filled in from the run's annotations.
