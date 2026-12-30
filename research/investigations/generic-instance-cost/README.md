# Generic instance cost

Does the checker expand repeated type arguments even when there is only
one new concrete function at each level? Compare the same checked WF chain
of Pair<T,T> at depths 5 and 10 before and after sharing. No value of Pair
is built. Count input bytes for suffixes separately from ordering and
retained spellings, concrete tests and diagnostic visits. Measure actual
allocation for the identity work, compare the instances and emitted symbols
and execute the same entry (exit 7). Reject a fix if doubling the depth
more than triples the work for shared identities, loses or conflates an
instance, changes the result or makes naming depend on discovery order.

Separately, use the FN-12 module reader's two-field interface at 6, 7 and
8 levels (64, 128 and 256 argument lists from S0). Count formation, visits
and comparisons per stage, including the limit itself. Compare ratios for
each doubling and absolute totals. A loop is a candidate only if its
repetition can be avoided with identical judgments. Check attribution by
removing that repetition on the same inputs. Reject a claimed remedy if
the repeated visits persist, counts merely move to another step, or a
verdict changes. Count comparisons here, not elapsed seconds.

## Baseline after the kernel switch

[Fast run 52680308692](https://github.com/Ming-Research/Whitefoot/actions/runs/52680308692/job/163032533533)
on `c583f2a4e044c4c7ee71fb26c385f9634505fac1` built the tests and both
failed their growth assertions after successful source checks.

`semantic::tests::binding_chains::repeated_type_arguments_share_identity_work`
checked one concrete function per level including the root. The first six
symbols agreed between the two inputs. Neither run executed the program.

| Depth | Functions | Suffix input bytes | Order key bytes | Stable type bytes | Concrete type visits | Type renderer calls |
| --- | --- | --- | --- | --- | --- | --- |
| 5 | 6 | 537 | 11661 | 3508 | 434 | 399 |
| 10 | 11 | 18368 | 394158 | 52713 | 8815 | 8325 |

The suffix counts agree exactly with spelling `u8` at length 2, then
`Pair<T,T>` at twice the previous length plus 7, adding two brackets
per function. The byte counts are lengths, not allocation totals. The
renderer also supplies scalar spellings to the identity writer. These
calls do not imply a rejection was printed.

`driver::rule_tests::expansion::nominal_work_within_the_limit` checked
the reader of the interface. Lists count paths from S0 to the last
declaration. Completions include other roots and the rest of the check.

| Lists | FN-12 node visits | Source completions | Alias candidates | Type pairs popped | Lookup probes | Object scan entries | Stable type bytes |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 64 | 960 | 313 | 1163162 | 1734846 | 43652 | 237508 | 41143 |
| 128 | 1976 | 568 | 4391120 | 6795075 | 173447 | 770512 | 93587 |
| 256 | 4016 | 1079 | 17110632 | 27016974 | 695178 | 2889180 | 211823 |

Suffix and order key bytes were zero throughout. Lookup probes grew
slightly faster proportionally than type pairs, which had the largest
count. Each candidate begins a pair walk, so those columns overlap.
Object scan entries include non-objects. They count visits, not repeated
safety judgments. These counts do not attribute elapsed time.

## Additional comparisons before changing the checker

Use the same 64/128/256 reader to count layout passes, root scans, color
slots initialized, nodes entered and inline dependency edges examined.
Separate first visits from revisits of unchanged completed subgraphs,
and record invalidations on completion and view changes. A repeated
visit is not by itself evidence that it can be removed. If a completed
subgraph is rechecked unnecessarily, require the redundant visits to go
away and the corrected traversal (including setup) to grow by at most
3× per doubling. Reject a change that misses a newly closed cycle or
changes the first TYPE-2 report.

At depths 5 and 10 exercise repeated type arguments at an accepted frozen
content check, a rejection naming the type and an atomic target whose
body contributes to a receipt. Require evidence that each intended path
ran. Count work per consumer and bytes of each materialized representation,
including temporary output before shortening and the receipt body rendering.
Use the same source on both revisions. For each consumer require at most
3× the visits and bytes at depth 10, with no path text built for a successful
frozen search. Count only the targeted work, separating test-only name
recording and unrelated compiler setup. Check the visible fields, ordering
and receipt reuse independently. If a required payload cannot satisfy the
bound, isolate the exact source and rule before changing its presentation.

## Verification pending after the CI pause

The only executed comparison here is the red baseline above. The following
revisions identify the experiments to run after notification that CI can
resume. No timings, allocation reductions, successful builds or new verdicts
are inferred from the edits.

* Use 138cddfe61 for the baseline layout counters and compare the same
  reader at 4ec8d37c0c (lookup), 7ae1ce842a (alias buckets and traversal)
  and 73cb09ef00 (object candidates). Inspect layout setup, nodes, edges and
  completed revisits before deciding whether to retain any layout facts.
  The current change instruments layout checks and leaves the algorithm
  intact. Confirm completion and view changes independently.
* Compare the repeated-type generator before and after f04b57b12f. Apply the
  same consumer probes to both sides, including the later separate recorder
  counts. The added atomic and frozen fixtures first appear in a1f1d14c3f.
  Verify the concrete judgments, not just a symbolic body. Check allocation
  requests, emitted symbols, changed discovery order and exit status on the
  same inputs as described above.
* The applied repair and byte boundary cases are in e49d539265, the target
  allocation case in 0aa52e2445 and the display change in dcc694a684.
  Compare with and without the literal-edit guard. The mixed ledger case
  in c046a23e3a measures an existing bounded function spelling and fills the
  remaining bytes with a type. Check both the old binding chains and this
  combined boundary. Compare the independent-prefix test in debf68ffd7
  against a2c72552fa. The consumer counts and changed-state receipt check
  in 213ce5f5ab also await their first run.
* Retain deterministic regression assertions, remove investigation-only
  counters after attribution and run the affected compiler and static checks
  on the final revision. The selected type display convention is recorded in
  decision `long-type-arguments-keep-the-outer-name`.
