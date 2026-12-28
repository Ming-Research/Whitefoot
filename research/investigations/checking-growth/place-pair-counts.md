# Place-pair counts across checker workers

Measured on 2026-12-28. `two_iterations_through_a_descent_grow_with_its_levels`
failed in [two merge checks][first] ([second][second]) with 1,076 pairs counted
at four levels and 2,751 at six, over its bound of 2.5 times.

`place_graph`'s counter counted on the calling thread only, while the checker
judges functions through `in_parallel`, where a worker may take the judged one.

## Attribution

A [temporary trial][trial] added a process-wide total beside the calling
thread's count and ran each test 60 times alone, on four CPUs and on one.

| Test and levels | Total pairs | Calling thread, usual run on four CPUs | Failures of 60 |
| --- | --- | --- | ---: |
| two iterations, 4/6/8 | 1607 / 2751 / 4183 | 1076 / 1840 / 2796 (56 to 59 runs) | 2 |
| two statements, 4/6/8 | 285 / 405 / 525 | 190 / 270 / 350 (58 to 60 runs) | 0 |
| key sets `root^.mine`, 2/4/8 | 348 / 438 / 618 | 232 / 292 / 412 (59 or 60 runs) | 0 |
| key sets `q0^.keys`, 2/4/8 | 369 / 495 / 747 | 246 / 330 / 498 (59 or 60 runs) | 0 |

The totals were the same in all 120 runs of each test, and on one CPU the
calling thread counted the total in each. A failure is a run where a worker
took the judged function at four levels and not at six. By reading
`permission/recording.rs`, a test's count holds three judgments of the
permission, the checker's own and the two its recording makes on the calling
thread; the roughly one third that goes missing is taken to be the checker's own.

## Other counters

Probes that report a write from a worker covered the checker's other test
counters in the test modules that read them. The set counter of `places/sets.rs`
is written on a worker, but only its `handed_over` field, from
`PlaceMap::for_function` in the permission's layers ([trial][sets]); no test
reads that field across a whole check.

[first]: https://github.com/Ming-Research/Whitefoot/actions/runs/52295315691
[second]: https://github.com/Ming-Research/Whitefoot/actions/runs/52333489053
[trial]: https://github.com/Ming-Research/Whitefoot/actions/runs/52335439478
[sets]: https://github.com/Ming-Research/Whitefoot/actions/runs/52342084282
