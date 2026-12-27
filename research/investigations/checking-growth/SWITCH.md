# Checking work at the switch

Run [52064000154](https://github.com/Ming-Research/Whitefoot/actions/runs/52064000154/job/160983315071),
job `counted`, measured the compiler of `0f88ac5a33`. The job succeeded.
The run also tried other checks, of which the static job failed.

## Programs and method

In trial commit `0474855ed6`, `.github/tmp-programs.rs` generates the inputs,
`.github/tmp-count.sh` measures them and `.github/workflows/tmp-switch.yml`
gives the build and machine. Use the counted job alone to repeat this part.
Each row uses a fresh process running `whitefootc --check` on one input.
The compiler used the gate profile with LTO off on hosted Linux.
The first invocation gave wall seconds and maximum resident KiB from
`/usr/bin/time`. The second ran under Callgrind and gave instructions
executed (Ir) for the whole process. Both gave the same exit status.
There is one reading of each kind per program. Times are for scale.
The entry alone costs 280 million instructions, so small ratios of totals
can hide large ratios in individual steps. No baseline was subtracted.

| Program | What one more level adds |
| --- | --- |
| base | Entry only |
| padded | A choice between references to fields and a write beside them before a read of the innermost field (O6199) |
| copies | One more struct of two copies of the previous type and a conditional copy of one field by value (O6199) |
| recur | A choice of two fields on the way to the reference handed to a recursive call (O6255) |
| join | A nested struct selected at a join (O6290) |
| mixed | One more input made of constants in the chain of choices (O6314) |
| loops | A counted loop filling an array of its own (O6666) |
| split | A choice of references before a loop reads through the result and writes beside the tree (O7055) |
| beside | The same choice with the destination in the other field of the selected leaf (O7055) |

The sources are the generators in `semantic/tests/kernel_derive/read_values.rs`
and `joined_values.rs` (two fields of a parameter), `semantic/tests/suggested_rows.rs`
(`stamp` with the exact effect row and no intervening read), the three
generators in `790408dfa:compiler/src/driver/tests/growth_probe.rs` and
the two bodies of `a_split_loop_lists_no_path_of_a_joined_reference` in
`lowering/rewrite/tests.rs`. The recursive input measures checking a
correct row. It does not time building a suggestion for a missing one.

## Readings

The `copies` goal `invariant same: x <= 1_u64;` is rejected at REL-6.
A parameter's selected field need not satisfy that bound. The other
programs are accepted. The ratio compares each total with the previous
row for that program, including where the size increases by two or four.

| Program | Levels | Ir | Ratio | Seconds | KiB |
| --- | ---: | ---: | ---: | ---: | ---: |
| base | 0 | 280036611 |  | 0.02 | 19652 |
| beside | 4 | 334061433 |  | 0.03 | 20520 |
| beside | 5 | 347276828 | 1.04 | 0.03 | 20696 |
| beside | 6 | 362779024 | 1.04 | 0.03 | 20764 |
| copies | 4 | 283161567 |  | 0.02 | 20456 |
| copies | 6 | 304805711 | 1.08 | 0.02 | 20568 |
| copies | 8 | 363052187 | 1.19 | 0.03 | 22868 |
| copies | 12 | 624396577 | 1.72 | 0.05 | 32536 |
| copies | 14 | 1354893107 | 2.17 | 0.12 | 56548 |
| copies | 16 | 3894174551 | 2.87 | 0.40 | 145948 |
| join | 6 | 295330274 |  | 0.02 | 20052 |
| join | 7 | 298429395 | 1.01 | 0.02 | 20364 |
| join | 8 | 301972241 | 1.01 | 0.02 | 20348 |
| loops | 8 | 825624812 |  | 0.07 | 21576 |
| loops | 9 | 1015070098 | 1.23 | 0.09 | 22032 |
| loops | 10 | 1242965020 | 1.22 | 0.10 | 22308 |
| mixed | 3 | 304604830 |  | 0.02 | 20264 |
| mixed | 4 | 329419265 | 1.08 | 0.03 | 20276 |
| mixed | 5 | 378663048 | 1.15 | 0.03 | 20988 |
| padded | 4 | 342088345 |  | 0.03 | 20812 |
| padded | 5 | 367267767 | 1.07 | 0.03 | 20848 |
| padded | 6 | 406583766 | 1.11 | 0.03 | 22100 |
| padded | 7 | 475099318 | 1.17 | 0.04 | 21792 |
| recur | 7 | 365065836 |  | 0.03 | 21328 |
| recur | 8 | 389376820 | 1.07 | 0.03 | 22100 |
| recur | 9 | 424527587 | 1.09 | 0.04 | 23284 |
| recur | 11 | 585823747 | 1.38 | 0.05 | 34084 |
| split | 4 | 331977770 |  | 0.03 | 20588 |
| split | 5 | 344450003 | 1.04 | 0.03 | 20724 |
| split | 6 | 358986282 | 1.04 | 0.03 | 21112 |

The earlier [measurements](README.md) found 57 and 65 seconds at
eight and five declarations and 86 seconds at ten loops. The whole checks
here took 0.02, 0.03 and 0.10 seconds. At six levels the two split-loop
checks took 0.03 seconds each, against the reported 24.4 seconds in
51903717681. At nine levels the recursive program used 23,284 KiB,
against the reported 1.4 GB in 51342050355. The older runs measured
different builds, sometimes inside a test process. These observations do
not give a same-machine speed ratio.

The old [path study](../shared-reference-targets/README.md#what-still-grows-with-the-paths)
counted only the formation of the selected value for `copies`.
That count slows its growth above the atom limit. The whole check here
still costs 2.88 times as much at 16 levels as at 14, and its memory
grows from 56,548 to 145,948 KiB. At 16 levels, two hash write functions
alone account for 18.45% and 13.60% of Ir. Those costs alone cannot
identify which part asks for the hashes. The increments for `padded`,
`mixed` and `recur` also grow across these sizes.

## Which calls still grow

The [counted job of 52068482283](https://github.com/Ming-Research/Whitefoot/actions/runs/52068482283/job/160997560628)
repeated the method on the compiler of `497b895372` with larger inputs.
It passed. Three unit shards in the same workflow failed on diagnostic
text. Use trial commit `ff3a0360b3` for the generators, sizes and script
above, and `.github/tmp-calls.py` for the call edges. The script prints
up to 70 edges involving the compiler with at least two million inclusive
instructions apiece. An edge missing from the list can still cost work.
A call includes the work of its callees. Recursive costs can count one
instruction at many depths, so the edge costs below must not be added.
For recursive edges the figures below count calls.

The equal-parts input of O6199 is `equal`. It builds each pair from two
copies of the preceding value starting at `1_u64`, then selects a field at
each branch. The earlier `copies` takes the outer value as a parameter.
Its last goal still fails. Removing just that goal gives `nogoal`, which
passes, as do all the other families in this run.

| Program | Levels | Ir | Ratio | Seconds | KiB |
| --- | ---: | ---: | ---: | ---: | ---: |
| base | 0 | 281209573 |  | 0.03 | 19988 |
| beside | 6 | 364129984 |  | 0.04 | 21264 |
| beside | 8 | 407215047 | 1.12 | 0.05 | 22444 |
| beside | 10 | 493023880 | 1.21 | 0.06 | 28088 |
| copies | 12 | 625778461 |  | 0.07 | 32680 |
| copies | 14 | 1357340601 | 2.17 | 0.18 | 56736 |
| copies | 15 | 2194135761 | 1.62 | 0.32 | 85972 |
| copies | 16 | 3898636518 | 1.78 | 0.61 | 146244 |
| equal | 12 | 528436334 |  | 0.06 | 22792 |
| equal | 14 | 837129032 | 1.58 | 0.10 | 29032 |
| equal | 15 | 1225715785 | 1.46 | 0.16 | 36444 |
| equal | 16 | 1998015938 | 1.63 | 0.29 | 51876 |
| join | 8 | 303256585 |  | 0.03 | 19948 |
| join | 10 | 313999507 | 1.04 | 0.03 | 20240 |
| join | 12 | 341610305 | 1.09 | 0.04 | 21740 |
| mixed | 5 | 379918058 |  | 0.04 | 21020 |
| mixed | 6 | 482088976 | 1.27 | 0.05 | 21708 |
| mixed | 7 | 725517511 | 1.50 | 0.07 | 21960 |
| nogoal | 12 | 910842607 |  | 0.11 | 33520 |
| nogoal | 14 | 2192266033 | 2.41 | 0.30 | 79780 |
| nogoal | 15 | 3438149356 | 1.57 | 0.50 | 118828 |
| nogoal | 16 | 5443595210 | 1.58 | 0.82 | 169484 |
| padded | 7 | 476593644 |  | 0.05 | 22736 |
| padded | 9 | 854717717 | 1.79 | 0.10 | 29676 |
| padded | 10 | 1387914853 | 1.62 | 0.16 | 38960 |
| padded | 11 | 2539337886 | 1.83 | 0.30 | 59112 |
| recur | 9 | 425900582 |  | 0.05 | 23376 |
| recur | 11 | 587133583 | 1.38 | 0.07 | 33256 |
| recur | 12 | 778571893 | 1.33 | 0.10 | 46632 |
| recur | 13 | 1152952565 | 1.48 | 0.16 | 74852 |
| split | 6 | 360222532 |  | 0.04 | 20904 |
| split | 8 | 399616080 | 1.11 | 0.05 | 22604 |
| split | 10 | 472542460 | 1.18 | 0.06 | 27808 |

| Input and levels | Call edge | Readings in level order |
| --- | --- | --- |
| padded 9, 10, 11 | `State::read` to `State::traced` | 377, 827, 1829 million Ir from four calls at each size |
| equal 14, 15, 16 | `permission::accumulate::accumulating` to `constant` | 275, 571, 1184 million Ir |
| equal 14, 15, 16 | Recursive `constant` to `try_process` | 196376, 392968, 786168 calls |
| copies and nogoal 14, 15, 16 | `derive::join::parts::Said::below` to itself | 65328, 130848, 261904 calls in each program |
| recur 11, 12, 13 | `check_function_signature_body` to `EffectGraph::list` | 78, 165, 346 million Ir |
| recur 11, 12, 13 | `PlaceMap::for_function` to `Places::list` | 68, 140, 291 million Ir |
| join 8, 10, 12 | Recursive `constant` to `try_process` | 988, 4052, 16332 calls |
| mixed 5, 6, 7 | `State::facts_through` to `derive::join::bounds` | 42, 109, 295 million Ir |
| split 8, 10 | `PlaceGraph::paths` on kept roots to itself | 2278, 9182 calls |
| beside 8, 10 | Same edge | 2273, 9177 calls |

In `equal` and `join` the permission check builds a `CheckedValue` for
a constant. The `Node::Construct` arm in `kernel/permission/accumulate.rs`
collects the fields recursively, including both occurrences of the same
part. In `copies` the growth at joins persists without the failing goal.
At 16 levels the call from `facts_through` into `join::bounds` costs
2106 million Ir in both forms. In `mixed` that call includes finding
places below a join. The calls from `parts::places` to `Said::below`
number 496, 1032 and 2088.

For `recur`, listing both effects and places visits paths through the
graph. At 13 levels the recursive path calls number 163844 for effects
and 81912 for kept roots. This identifies work still growing in the new
build. The earlier memory peak has no allocation profile here.

For O7055 the whole check no longer shows the sixfold step at the
original sizes. The two larger sizes above still show about four times
as many recursive calls for two extra choices. At ten levels, building
the overlap table calls `Places::list` through `PlaceMap::for_function`
for 43 and 44 million Ir respectively. The six-level edge did not make
the printed list. These measurements stop at checking and do not charge
the work to splitting the loop in lowering.
