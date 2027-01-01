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

## Results

[Run 53031385609](https://github.com/Ming-Research/Whitefoot/actions/runs/53031385609)
ran the same tests at each revision. Its baseline is 138cddfe61 with the
later tests and test-only counters added, and "after" is b63e8e2505, the last
revision with every counter. The final code without the investigation-only
counters (9fe5826a66) passed all 36 selected tests. On the baseline 9 of the
31 that compile there failed.

### Reader of the interface

The steps are cumulative. Each names the revision that changed the count; the
last was counted at b63e8e2505.

| Step | Count | 64 lists | 128 lists | 256 lists |
| --- | --- | --- | --- | --- |
| Baseline | Lookup probes | 43652 | 173447 | 695178 |
| Lookup by substitution (4ec8d37c0c) | Lookup probes | 2072 | 3089 | 5130 |
| Baseline | Type pairs | 1734846 | 6795075 | 27016974 |
| Alias buckets (7ae1ce842a) | Type pairs | 22 | 22 | 22 |
| Alias buckets (7ae1ce842a) | Nominals bucketed | 1079 | 2096 | 4137 |
| Baseline | Object scan entries | 237508 | 770512 | 2889180 |
| Object candidates (73cb09ef00) | Object scan entries | 11402 | 21649 | 45208 |
| Baseline | Layout nodes walked | 73750 | 274191 | 1069320 |
| Baseline | Of them already complete | 71105 | 268222 | 1055931 |
| Baseline | Layout edges | 26821 | 99973 | 393733 |
| Baseline | Color slots initialized | 292653 | 973118 | 3511261 |
| Closed layouts kept (31267b3334) | Layout nodes walked | 2645 | 5969 | 13389 |
| Closed layouts kept (31267b3334) | Layout edges | 411 | 792 | 1557 |
| Closed layouts kept (31267b3334) | Color slots initialized | 2645 | 5969 | 13389 |
| Closed layouts kept (31267b3334) | Root visits, with cleanup | 7586 | 16278 | 35210 |

Between 96% and 99% of the layout nodes walked on the baseline had already
been found complete and free of cycles, so that repetition was avoidable. The
number of passes did not change (473, 855, 1621): a completion or a changed
view still starts one. No elapsed time was measured, so the counts do not say
how many of the seconds first reported came from each step.

### Repeated type arguments

| Work | Before, depth 5 | Before, depth 10 | After, depth 5 | After, depth 10 |
| --- | --- | --- | --- | --- |
| Bytes requested for identities | 57647 | 1534510 | 28885 | 38253 |
| Accepted frozen content, path bytes | 46272 | 2914123 | 0 | 0 |

The first row comes from
[run 52726730973](https://github.com/Ming-Research/Whitefoot/actions/runs/52726730973),
which compared 138cddfe61 with b63e8e2505. It adds every allocation made
inside the suffix, order key, stable spelling and concreteness functions,
temporaries and kept tables included, with the crate `allocation-counter`. It
leaves out allocations of the rest of the check. In that run the chain had one
`level` function per level on both sides, two builds gave the same symbols and
the program returned 7. The names of `level0` to `level2` stayed. From
`level3` on, where a type argument is longer than 64 bytes, the digest in
the name differs from the baseline's.

On the baseline the remaining consumers grew with the expanded type between
depths 5 and 10: atomic order components from 508 to 16380, the ledger name
from 1199 to 38890 bytes, the receipt rendering of the atomic body from 3817
to 39543 bytes, and the printed rejection from 1483 to 37246 bytes. The
regression tests now allow each at most three times its count at depth 5.

### Faults put in on purpose

[Run 53032504640](https://github.com/Ming-Research/Whitefoot/actions/runs/53032504640)
broke seven guards of 1bf468e7a7 at once. Six tests failed, each on the
assertion for its own fault: the unqualified target display, the `Entries`
identity taken from the display, ordered leaves put into the digest sorted, a
cycle hidden by an incomplete layout, equal shared keys compared again, and a
description put into a `release` edit. The seventh fault kept the latest
physical alias instead of the earliest, and the alias test passed. The test
now has three members that differ only in releases, so the last has two
physical matches to choose from.
