# Structural limits on implicit generic expansion

**One origin needs five vectors in indexed membership, two in the hash
map and Firn, and one in Halo.** These are the least positive B limits
over all checked units and phases of the four unchanged programs in
[run 50558391115](https://github.com/Ming-Research/Whitefoot/actions/runs/50558391115/job/156003011270).
[Run 50592066403](RESULTS.md#request-kinds-and-event-counts-from-the-compiler)
observed each request kind at the compiler and gave the same counts.
The pooled rule C fails an independence control. Closing private calls
can reduce five to two at a cost of 27,179 extra source bytes. These
observations concern the [proposed restrictions](../../investigations/generic-expansion/README.md).
All four programs pass the active compiler. No language threshold is
selected here.

## Which combinations survive?

An independently closed written application starts a new origin. An
open application keeps its origin even when substitution makes the
arguments concrete. Count different complete vectors at the same
declaration once per origin for B, with A equal to B(1). For C count
the union once per target, with allowance K times its number of
eligible origins. Both include nominal applications. A seed is free,
an implicit return to its vector counts, and duplicate sites still
carry their own obligations.

The table requires every phase of every unit to finish under the
limit. Each graph gives all thresholds in one analysis. The independent
bounded walks sample 1, 2, 4, 8 and each graph's transitions and
positive neighbours. Other entries in a row follow by monotonicity.
The last column gives the smallest fan exceeding a single origin's
allowance at that K, also sufficient for C with one eligible origin.

| K | B retains unchanged | Indexed specialization sufficient for B | C retains unchanged | Vectors for excess |
| ---: | --- | --- | --- | ---: |
| 1 | Halo | Neither copy | Indexed, hash map, Halo | 2 |
| 2 | Hash map, Firn, Halo | Close trace and store capacities | All four | 3 |
| 3 | Hash map, Firn, Halo | Close trace and store capacities | All four | 4 |
| 4 | Hash map, Firn, Halo | Close trace | All four | 5 |
| 5 | All four | None needed | All four | 6 |
| 6 | All four | None needed | All four | 7 |
| 8 | All four | None needed | All four | 9 |

At a target, K different vectors still fit. Add one open call with a
fresh constructor around the same parameter to get the minimal excess
in vectors. The independent fan projections have widths 1 through 6.
For binary chains the least failing depth is the first n with 2^n > K,
respectively 1, 2, 2, 3, 3, 3 and 4. The model's depth 1 through 6
records include the further transitions 16, 32 and 64. Those are
exhaustive counts of synthetic graphs only.

### Where the demand comes from

* In [indexed membership](../../../tests/programs/containers/indexed-membership-program.wf)
  byte 48044, the closed call to the trace with the owned payload
  reaches five different `place_back` vectors. Their elements are
  `RecordDue`, `HashMapSlot<u64, SlabHandle>`,
  `HashMapPair<u64, SlabHandle>`, `Record<Box<IndexedChild>>` and
  `SlabCell<Record<Box<IndexedChild>>>`. The five paths end in the
  priority queue, hash map twice and slab twice. The B(4) witness in
  `indexed-membership/unit-0.tsv` gives their offsets. The same maximum
  occurs at `take_back` and `free_empty`. Per-origin widths 1 through 5
  occur for 972, 59, 6, 12 and 12 concrete origin/target pairs.
* The three lookup sites in [indexed-store.wf](../../../tests/programs/containers/indexed-store.wf)
  at bytes 10276, 11871 and 14051 yield nine concrete caller/site edges
  to three lookup vectors. They retain `record_id_hash`,
  `record_id_equal` and `record_read_handle` with ceilings 0, 2 and 8.
  Each separate site can reach a shared key.
* The [hash-map client](../../../tests/programs/containers/hash-map-program.wf)
  gives 11 such edges to **nine** keys. Scalar and last use different
  hashes with the same equality, visitor and ceiling 8. Identity uses
  48, 64 and 2097152. Cycle and unit both use 3 with different bindings.
  Owned uses its shrink visitor at 64 and ordinary reader at 2. Those
  nine keys are spread over origins. The first A excess instead comes
  from the two `take_back` operations of `hash_map_rebuild` at bytes
  14498 and 15463 of the library body. It handles a bucket and a
  pending pair. The four width-two targets are `swap`, `free_empty`,
  `place_back` and `take_back`.
* Firn's concrete A witness starts at `store/attempt.wf` byte 3381 and
  reaches two `slots_new` sites in the ordered map at bytes 6223 and
  6342. Its composed concrete graph would fit C(1). Its symbolic
  `append` union contains 29 vectors from 27 eligible origins and stops
  on the 28th. The hash map and ordered map module checks also exceed
  C(1) symbolically. The other 37 module checks fit. All 22 Halo
  module checks and its composition fit A.

### Disqualifications and rewrites

This reduced case was checked, emitted and executed as `window`.
It isolates the two different window element types under one origin.

```whitefoot
fn pair<A, B>() -> result: unit pure {
  let a = slots_new::<A, 1>();
  let b = slots_new::<B, 1>();
  free_empty(window: move a);
  free_empty(window: move b);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  pair::<u8, u16>();
  return std::process::exit_status(code: 0_u8);
}
```

Add the following unused definition, as in `window-unrelated`.

```whitefoot
fn other() -> result: unit pure {
  pair::<u8, u16>();
  pair::<u8, u16>();
  return unit;
}
```

**Eliminate C.** For each of `slots_new` and `free_empty` the concrete
union stays at two while the eligible count grows from one to three.
The symbolic union stays at four while the eligible count grows from
two to four. C(1) now passes every phase. B still needs 2. The extra
function has no path from main. A source disconnected even from the
target contributes nothing. The defect is that another independent
client reaching the same target can subsidize the original one. For
any fixed K, the same construction with K + 1 types and enough copies
of the closed call changes the pooled verdict. This last generalization
is an argument, with the K = 1 program as a measured witness.

**Eliminate A for the required generic combinations.** Factoring the
operations into `one<T>` and forwarding A and B still fails at `one`.
Giving the two helpers different names would move the excess back
to the shared operations. Calling `one::<u8>()` and `one::<u16>()`
directly from main works for a private closed client. This loses the
generic pair. It cannot implement an unchanged generic library boundary
whose two element types depend on the caller. The library templates
themselves already fail A on their symbolic seeds. Closing every
client leaves those seeds in place. No viable specialization or helper
split preserving those operations and interfaces was found. This
disqualification is conditional on preserving the required compositions,
and makes no impossibility claim about other data structures.

**Keep B for further study.** For K = 4 the `trace-closed` copy gives
the two bindings of the private `indexed_trace` separate bodies, using
the selected make, read and consume functions directly. The new peak
is four at `take_back` and `free_empty`. For K = 2 or 3 the
`stores-closed` copy also fixes capacity in detach and expire at 0, 2
and 8 and in free at 0, 1, 2 and 8. It keeps general detach for other
uses. Payloads, generation bounds and callbacks stay parameterized in
these store helpers. Both copies preserve the external library interfaces,
the three lookup specializations and the client's behavior checks.
All direct substitutions still go through the active checker. Counts
of analyses and roots change with the set of functions. Success does
not assert byte identity between different sources. Copies must be
maintained for further bindings or capacities. Larger K avoids that
cost here and increases the worst allowed width for every origin.

## Work and size

All numbers below come from the [two original artifacts](delivered/50558391115).
Use the candidate JSONL `probe.workloads` (the record with
`kind=pilot`) and the corresponding `expansion-workload-NAME.tar.gz`.
Each quoted program unit is the bundle (unit 0) or entry composition
(Firn unit 39, Halo unit 22). See the unit header for the actual file
set. The two downstream source manifests count all fetched Whitefoot
records including graphs and dependencies. Node counts are the resolved
unit's syntax including library and prelude. They exclude the graph
file and count a shared interface once in that unit. Never sum syntax
nodes across modules to obtain written program size.

| Program | Source bytes | Source SHA-256 prefix | Nodes | Written sites | LLVM bytes | Definitions | LLVM SHA-256 prefix | Native .text | Image bytes |
| --- | ---: | --- | ---: | ---: | ---: | ---: | --- | ---: | ---: |
| indexed-membership | 74585 | f4a557d32e6d | 34484 | 521 | 1752188 | 409 | 72123002c10f | 275170 | 430168 |
| trace-closed | 90671 | a7cbe6369706 | 37766 | 627 | 1752060 | 409 | ffbc527e0734 | 275170 | 430128 |
| stores-closed | 101764 | 2e9b86612c52 | 39709 | 708 | 1777708 | 412 | dbffda9debe4 | 276514 | 430416 |
| hash-map | 74609 | 2871cc611cae | 26104 | 447 | 1013244 | 349 | afbdfeae5b3c | 264418 | 412624 |
| firn | 4061317 | 6236ad20449c | 737004 | 2177 | 32580151 | 5654 | 115a22227f4c | 3204002 | 4154256 |
| halo | 1883204 | b5a8842a1222 | 362463 | 933 | 34304052 | 1887 | f8911cd33e4e | 1418402 | 1824656 |
| window | 303 | 874bcb7d4a49 | 5562 | 27 | 28029 | 16 | 9f6eb8f82061 | 177570 | 288440 |
| window-unrelated | 397 | 7548de63ffdf | 5590 | 29 | 28229 | 17 | bf51431d570e | 177634 | 288472 |
| window-split | 331 | 72173c0af00e | 5568 | 27 | 28369 | 18 | 11ba647e0607 | 177698 | 288552 |
| window-closed | 256 | ae3fd3d3ad08 | 5546 | 26 | 28197 | 17 | c0214316b3fc | 177634 | 288496 |

### Reading the graph

The next table uses the concrete view. `seed` rows start the graph.
`origin` rows are distinct charged (origin, key) pairs. Group them by
origin and the declaration in `key` to obtain V, or deduplicate by
key alone for the target unions. The number of targets with no charge
counts declarations appearing in the key table with no such row.
`eligible` retains each source identity before instantiation. A site
origin joins to `site` for its record and byte offset. Other origins
use declaration IDs. Join only within one unit and phase. Arguments in
`key` refer to `term` rows. Links count all argument positions plus
child references in shared nodes, including repeated children.
The whole interner also holds written patterns and intermediate terms.

| Program | Seeds | Charged pairs | Vectors summed over pairs | Union keys | Charged targets | Zero | Reachable terms | Links | Whole interner |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| indexed-membership | 199 | 1061 | 1216 | 328 | 103 | 165 | 144 | 1309 | 599 |
| trace-closed | 201 | 4079 | 4358 | 306 | 91 | 178 | 144 | 1301 | 591 |
| stores-closed | 206 | 4031 | 4246 | 294 | 91 | 186 | 162 | 1320 | 632 |
| hash-map | 219 | 2208 | 2520 | 163 | 49 | 187 | 85 | 1016 | 268 |
| firn | 2627 | 2484 | 2656 | 529 | 256 | 2590 | 365 | 2339 | 1233 |
| halo | 1148 | 5069 | 5069 | 321 | 109 | 1155 | 113 | 955 | 388 |
| window | 128 | 2 | 4 | 4 | 2 | 129 | 20 | 28 | 79 |
| window-unrelated | 129 | 6 | 12 | 4 | 2 | 130 | 20 | 28 | 79 |
| window-split | 128 | 3 | 6 | 6 | 3 | 129 | 20 | 30 | 79 |
| window-closed | 128 | 4 | 4 | 4 | 2 | 129 | 20 | 28 | 77 |

A closed copy can **increase** the number of origin memberships while
decreasing B. The trace copy has nearly four times as many concrete pairs to
track as the original because requests inside the new bodies can now
start fresh origins. Counts for a symbolic view include all canonical
seeds and its reachable concrete requests. The following symbolic rows
use the same definitions as the concrete rows.

| Program | Seeds | Charged pairs | Vectors summed over pairs | Union keys | Charged targets | Zero | Reachable terms | Links | Whole interner |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| indexed-membership | 322 | 2017 | 2266 | 1063 | 109 | 204 | 691 | 3991 | 691 |
| trace-closed | 323 | 4942 | 5293 | 979 | 97 | 217 | 674 | 3761 | 674 |
| stores-closed | 331 | 4959 | 5240 | 1037 | 97 | 225 | 733 | 4000 | 733 |
| hash-map | 284 | 2415 | 2759 | 358 | 53 | 213 | 294 | 1690 | 294 |
| firn | 2894 | 12266 | 12527 | 10400 | 263 | 2618 | 1313 | 23227 | 1313 |
| halo | 1297 | 14125 | 14125 | 9377 | 113 | 1181 | 388 | 19166 | 388 |
| window | 168 | 20 | 24 | 24 | 6 | 162 | 79 | 111 | 79 |
| window-unrelated | 169 | 24 | 32 | 24 | 6 | 163 | 79 | 111 | 79 |
| window-split | 169 | 22 | 30 | 30 | 7 | 162 | 81 | 121 | 81 |
| window-closed | 168 | 22 | 22 | 22 | 6 | 162 | 77 | 105 | 77 |

### Compiler work

Requests count observer events before deduplication. Distinct calls
count caller, site and destination tuples for direct, bound and
operand calls. In run `50558391115` the call kinds were labels from the
written sites, and each phase kept only its total of events. In run
`50592066403` the compiler's entry points labelled each request and
every modeled request carried its own event count. Both runs give the
same value in every cell of this table and the next. In the later run
every request of the 213 phases agreed by kind and count. Other
relations have separate rows. For example Firn's concrete entry has
1,405 direct, 140 bound and 587 operand calls,
653 nominal edges, 68 reused fields, 193 supplies and 385 actuals
materialized by slot. Each triple below is **preflight / symbolic /
concrete** for the indicated unit. Preflight has no body checks,
analyses or roots, so the pairs omit it. Reuse counts renamed bodies
in symbolic validation. Roots count the results of fresh scheduled
analyses including retries. A published summary, a final retained
certificate and a draft terminal proof obligation are different units.

| Program | Requests | Distinct calls | Body checks | Reuse | Analyses | Proof roots |
| --- | --- | --- | --- | ---: | --- | --- |
| indexed-membership | 1368 / 3741 / 1643 | 679 / 1616 / 816 | 664 / 316 | 148 | 192 / 414 | 1596 / 2925 |
| trace-closed | 1336 / 3396 / 1611 | 653 / 1412 / 790 | 624 / 316 | 135 | 189 / 414 | 1479 / 2925 |
| stores-closed | 1351 / 3617 / 1631 | 662 / 1487 / 799 | 662 / 319 | 143 | 213 / 417 | 1779 / 2931 |
| hash-map | 1138 / 1923 / 1499 | 582 / 847 / 729 | 294 / 253 | 34 | 76 / 349 | 257 / 2568 |
| firn | 2529 / 23837 / 3355 | 1545 / 21473 / 2132 | 3125 / 2806 | 9159 | 436 / 3057 | 4498 / 23413 |
| halo | 1434 / 20538 / 1760 | 1094 / 20151 / 1396 | 1477 / 1355 | 8960 | 208 / 1477 | 2744 / 15417 |
| window | 10 / 29 / 6 | 3 / 9 / 5 | 3 / 2 | 0 | 42 / 83 | 37 / 37 |
| window-unrelated | 12 / 31 / 8 | 5 / 11 / 7 | 4 / 3 | 0 | 42 / 84 | 37 / 37 |
| window-split | 12 / 33 / 8 | 5 / 13 / 7 | 6 / 4 | 2 | 42 / 85 | 32 / 37 |
| window-closed | 11 / 28 / 7 | 4 / 8 / 6 | 4 / 3 | 0 | 41 / 84 | 32 / 37 |

The separate module verdicts add the following work to the entry
measurements above. This counts actual invocations including overlaps.

| Modules | Requests | Body checks | Reuse | Analyses | Proof roots |
| --- | --- | --- | ---: | --- | --- |
| Firn, 39 | 2132 / 22905 / 1736 | 2698 / 2381 | 8751 | 2327 / 6197 | 5624 / 19288 |
| Halo, 22 | 509 / 18926 / 677 | 1111 / 989 | 8552 | 1021 / 2028 | 3311 / 9264 |

### Timings and the same-source control

Times in milliseconds, one invocation per cell. Each row uses identical
source and options across compilers. The traced check includes graph
construction, all candidate traversals, comparisons and writing the
trace. A separate stock/instrument pair emits LLVM with detailed tracing
off. Check, lower and emit are internal intervals of that instrumented
emission. The driver times the semantic check of the selected program,
excluding other front-end work. The native column is a separate stock
build through linking. No stage times are added to whole-process times.

| Program | Check stock / traced | Emit process stock / instrument | Check | Lower | Emit | Native build |
| --- | --- | --- | ---: | ---: | ---: | ---: |
| indexed-membership | 1543.36 / 1802.06 | 1681.13 / 1674.03 | 1332.99 | 50.15 | 51.62 | 7362.30 |
| trace-closed | 1502.47 / 2084.18 | 1703.90 / 1690.91 | 1339.37 | 49.65 | 51.50 | 7368.05 |
| stores-closed | 1612.30 / 2155.31 | 1794.01 / 1812.23 | 1447.62 | 50.70 | 53.47 | 7496.45 |
| hash-map | 953.39 / 1191.20 | 1108.42 / 1114.30 | 835.30 | 45.26 | 43.12 | 6982.09 |
| firn | 69425.46 / 72226.19 | 71635.46 / 71811.11 | 60763.60 | 874.11 | 1270.05 | 129521.22 |
| halo | 34860.74 / 37402.13 | 36594.42 / 36883.84 | 31595.53 | 522.01 | 816.52 | 60107.38 |
| window | 41.26 / 47.61 | 111.88 / 112.32 | 17.09 | 0.59 | 1.37 | 4062.94 |
| window-unrelated | 41.45 / 48.94 | 111.76 / 112.84 | 17.49 | 0.60 | 1.38 | 4059.03 |
| window-split | 41.39 / 48.95 | 110.98 / 111.95 | 17.22 | 0.61 | 1.40 | 4055.98 |
| window-closed | 41.80 / 47.75 | 111.03 / 111.32 | 16.72 | 0.60 | 1.38 | 4100.15 |

For the four unchanged programs the detailed run took about 259, 238,
2801 and 2541 ms longer respectively, in table order. The trace-free
emission differences were about −7, +6, +176 and +289 ms. These single
pairs in fixed order cannot distinguish a small instrumentation cost
from run variation. In the pilot's alternating stock, instrument,
instrument, stock order the four emissions took 104.81, 106.00, 105.14
and 104.65 ms. No speed claim or attribution of proof time follows.
In particular this experiment has no breakdown of formation, automatic
derivation, certificate checking and propagation.

The concrete traversal intervals below are inside the traced run. They
exclude syntax extraction and writing the witness. An excess ends its
walk early. It has no compiler output of its own. Every program size
above is the unrestricted control for that source.

| Program | Complete | A | B(2) | C(1) | B(8) |
| --- | ---: | ---: | ---: | ---: | ---: |
| indexed-membership | 1.858 | 0.974 | 1.542 | 3.408 | 3.414 |
| trace-closed | 3.683 | 3.094 | 4.021 | 8.353 | 9.115 |
| stores-closed | 3.808 | 3.053 | 9.029 | 8.246 | 9.028 |
| hash-map | 2.220 | 1.992 | 4.704 | 4.301 | 4.688 |
| firn | 6.253 | 4.152 | 10.946 | 9.608 | 10.131 |
| halo | 5.948 | 11.950 | 12.186 | 10.814 | 12.111 |

## Controls and refusal

The [small inputs and oracles](RESULTS.md#small-input-oracles) give
the expected vectors before measurement. The concrete results below
include prelude work. B and C count all target kinds in that view.
Each emitted input ran silently to exit 0.

| Fixture | Syntax nodes | Requests | Bodies | Roots | B | C | LLVM bytes | Definitions | .text |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| distinct | 5583 | 8 | 8 | 27 | 4 | 4 | 27298 | 16 | 177698 |
| duplicate | 5583 | 6 | 4 | 27 | 1 | 1 | 26570 | 12 | 177442 |
| single | 5563 | 4 | 4 | 27 | 1 | 1 | 26462 | 12 | 177442 |
| reset | 5575 | 10 | 5 | 31 | 3 | 3 | 28222 | 13 | 177506 |
| repeated | 5576 | 6 | 4 | 27 | 2 | 2 | 26584 | 12 | 177442 |
| sources | 5574 | 6 | 5 | 27 | 2 | 1 | 26677 | 13 | 177506 |
| disjoint | 5574 | 6 | 6 | 27 | 2 | 2 | 26796 | 14 | 177570 |
| circuit | 5643 | 13 | 10 | 27 | 4 | 4 | 27480 | 18 | 177826 |

* The step functions alone have 7, 3 and 3 concrete keys on distinct,
  duplicate and single. Their 6, 4 and 2 calls show why removing one
  request at a repeated site would lose information. Reset has one
  seed and three implicit vectors. The shared child example has three
  step keys with one vector per function target. The two successive
  `Pair` nodes each reference their child twice. Both reach the same
  **nominal** target, hence the all-target minimum of two.
* The two eligible closed sites of sources contribute {u8, u16} and
  {u8}. Only the second contribution changes to {u32} in disjoint.
  The two concrete unions have sizes two and three. A refuses both
  on the first source. C(1) refuses only disjoint with three paths
  against two sources. Both pass B(2) and C(2). The separate model
  tests repeat the witnesses in reverse order. The symbolic sources
  view also counts the templates' own parameters and needs C(2).
* The four correlated inputs all reach 255. Changing the complement's
  binder makes only (1, 0) reach 256. The model checks each assignment
  alone, all four in both orders at B(4) and C(4), and refusal before
  the error at A. Both compilers report CONST-1 at `circuit.wf:6:16`
  on the erroneous variant. The model identifies the application at
  byte 117. It has no completed threshold or emitted product.
* Closed callback recursion checks both `apply<u64, inner>` and
  `apply<u64, outer>` and calls both actuals. The three FN-6 failures
  record `Grow>Grow`, `permute>permute` and `nested>nested` at byte
  pairs (140,145), (252,262) and (169,178) before discovery.
* Changing only the remote body leaves both modules accepted, both
  caller graphs identical and both variants within A. The FN-9
  component edge from forward to allocate is present even when the
  execution edge is absent. When the execution edge appears, the
  entry changes from exit 0 to STOR-8 at `main.wf:4:4`, with the path
  main → relay::forward → allocate. This agrees with the distinction
  in draft CALL-6 and MOD-17. Only the active compiler ran this pair.

### Is the refusal itself bounded?

In [run 50557828352](https://github.com/Ming-Research/Whitefoot/actions/runs/50557828352/job/156001198039)
the initial two-level sentinel exited 0 instead of 86. That stopped
the experiment before any larger input. The corrected run recorded
44 stops at the written graph with no compiler inventory files.
The branching family has one eligible origin for the excess target.
Both constructor orders at depths 8, 32 and 96 yielded these same
counts, including the ordinary roots of the compiled unit.

| Limit | Excess at | Vectors | Discovered keys | Expanded keys | Expanded pairs | Edges | Attempts | New terms | Pending |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| A | step1 | 2 | 133 | 129 | 129 | 6 | 134 | 2 | 4 |
| B(2), C(2) | step2 | 3 | 136 | 133 | 134 | 9 | 137 | 5 | 2 |
| B(4), C(4) | step3 | 5 | 142 | 136 | 137 | 15 | 143 | 11 | 5 |
| B(8), C(8) | step4 | 9 | 154 | 142 | 143 | 27 | 155 | 23 | 11 |

There were zero repeated arrivals in this family. Reset exercises five
repeats for four expanded pairs in the standalone model. The work above
excludes reading the suffix and computing eligibility on written edges.
The [operation bound](RESULTS.md#model-controls-and-refusal-cost) allows
both. Real programs need an extra distinction. Before inventory formation
the written producers already refuse indexed membership at A and B(2)
and Firn at A. The hash map's A excess requires the operand-directed
leaves. The producer test can only say to continue there. Each such
leaf has no outgoing calls and requires at most one key per reached
caller and site. The experiment uses ordinary and canonical place types
to form those final requests. It runs the unrestricted compiler to check
the comparison, and implements an actual early exit only for the explicit
branching family. A general checker would need to enforce the producer
bound before forming the leaves and separately account for type and
proof work. No time bound on the entire compiler follows.

## Reproducing the observations

Use the [measurement procedure](RESULTS.md#request-probe-on-the-same-input-and-the-small-fixtures).
For the recorded run the candidate was
`730ac6c44e341462e82e1a74bf98ec97fc8da688`, base and twin
`4fa0358637bf53aa952273983f44fec66630fa46`. The retained
[measurement patch](measurement.patch) reconstructs the temporary
`measure/firn-check-time` entry on that base, with the experiment
directory from the candidate. Apply it only on a disposable trial,
and request `firn-check-time` with `arguments=generic-expansion=probe`,
`publish_details=yes` and relative wall resolution 0.2. The normal
measurement has no research invocation. The tool and its self-tests
run only in the manual experiment.

The [fetcher](../../../.github/measure-firn.py) used the
[pins](../../../.github/measure-programs.pin) for Firn
`97b419016c6759161e8b990f5812fba67166b579` with its own
`deps/halo-wf` gitlink and standalone Halo
`555dac4f918ae1234ca0e6e3b17e175123933683`. There were 280 and 176
source records respectively. The Firn input uses `firn/modules.wfg`
entry `firn` with parallel emission and call grain off. Halo uses
`tests/halo-e2e/modules.wfg` entry `test`. The [program definitions
and runner](evidence.py) give the exact options. Both source checks
use the graph and designated entry with no cache. Neither downstream
executable was started. The indexed bundle uses `indexed-store.wf`
followed by `indexed-membership-program.wf`. The hash map bundle uses
`hash-map-program.wf` alone. Private rewrites stay in scratch.

The measurement ran on the NUC on logical core 2, in the gate
profile, with Rust 1.102.0-nightly (e25a27c33 2026-12-10). The earlier
[delivery pilot](RESULTS.md#repeating-the-pilot-with-downloadable-records)
established that a roughly 40 ms control has visible spread. The larger
sample therefore uses counts and one diagnostic pair per program,
with six interleaved rounds reserved for the small control. The six
stock pilot checks on each side succeeded with matching input and IR
digests and a single public fork and leaf. The base, twin and candidate
wall medians were 39.810, 39.036 and 39.351 ms. The engine's 95%
intervals for the paired changes were −3.93% to +0.99% for twin and
−3.30% to +17.80% for candidate. The wall series has no large-program
or instrumented timing in it.

The [timing ZIP](delivered/50558391115/measurement.zip) is artifact
17338259357. The [detail ZIP](delivered/50558391115/measurement-details.zip)
is artifact 17338532170. The [replay](replay.sh) checks the published
digests, the reconstructed script's Git blob, all 18 CSV readings and
three JSONL files, and reconstructs the fixture and workload graphs.
The 71 workload units have 213 phase comparisons, with no unexplained
edge or origin differences and no unmodeled rows. Resolving a function
actual at a supplied slot and observing when the compiler materializes
it are separate comparisons. Patterns and observations share the
compiler's declaration identities. This evidence is specific to the
captured forms and the active compiler. In particular it establishes
no general coverage for unobserved argument forms or an equivalence
between all active and draft obligations.

### Independent replay in CI

The replay uses the two ZIPs above as input. To repeat it, use the
manual pilot at `8c5c9f9ed4a0bedf5416bd3fb042007b7b936c0a` against
`34717bfb1f9f1881f8f338bf15faa78c7df70ac2`, with
`arguments=generic-expansion=pilot` and `publish_details=yes`.
This trial adds the replay in base preparation. It applies the saved
patch to a scratch copy and requires the measured script's Git blob
`c43aa622717b3fb1fe75b2889bfac7d16d72c86a`. It then checks both
download digests, the complete slice and a damaged copy.

In the [negative run](https://github.com/Ming-Research/Whitefoot/actions/runs/50561307154/job/156012302784)
the reader stopped before timing on a missing call at site 56.
Replacing main's request for fork with one for leaf kept the same
number of rows, both calls from fork and the entire key table.
The [first replay](https://github.com/Ming-Research/Whitefoot/actions/runs/50561466445/job/156012825784)
and [second replay](https://github.com/Ming-Research/Whitefoot/actions/runs/50561880387/job/156014096148)
each accepted the original download and required that exact failure
on the altered copy. They also checked the nine hash map lookup
combinations and the three indexed combinations across both rewrites.
The replay's own twelve pilot rounds provide no performance conclusion.
The twin's interval excluded equality twice. No entry in the comparison
tables uses the replay's timings.

The replay also reads the two slices of the probe whose observer labels
request kinds, and it reconstructs that trial's entry. On a copy of the
first slice's hash map trace it requires the request check to reject a
lost closed nominal request, a cleared event count and a direct call
relabelled as an operand request. To repeat it, use the manual pilot at
`87ffac54adabec6ca1546866da3cec687bff39f3` against
`b67ce4cdeebfb1b8bdecc54762196d557600e15f`. The base preparation of
both slices, [run 50615440965](https://github.com/Ming-Research/Whitefoot/actions/runs/50615440965/job/156181069919)
and [run 50615875927](https://github.com/Ming-Research/Whitefoot/actions/runs/50615875927/job/156182449068),
passed this replay. Their pilot rounds give no performance conclusion.
