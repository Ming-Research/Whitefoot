# One derivation for every obligation: results

Status: measurements of 2026-11-26 against the criteria `DESIGN.md` fixed
before any number was taken. The owner's answers to the two questions this
record asks are at the end.

## The instrument

- **Experiment compiler.** Branch `e1-derivation-ceiling`, never merged, on
  main at `0b8b4ad348b9e75aafdf3f3dbaa034c7aba78635`. Its final commit is
  `418f5988a40f8e014f483ed75d84d6c3fd6d5965`, named by the retention tag
  `derivation-ceiling-prototype`. That tag, in the work's local repository,
  resolves to `a872a5849d41713b49fc72149921ec45212b96ff`, which differs from
  `418f5988a` only in the `design/skill` submodule pointer; it is not
  confirmed on origin. The counters, the analysis script
  (`e1_analyze.py`), the timing script (`e1_time.py`) and the timing workflow
  (`tmp-e1-time.yml`) live on that commit; the probes are also here. The
  branch also carries main's `.github/fast-state.sh`, `.github/junit.py` and
  `.github/run-check.pl` (from `74a65faf6b68f09a6332bc61bf39d467e3611f48`),
  which the fast workflow on main calls; they change no compiler source.
- **Data run.** The test `conformance::adapter::e1_full` checks every
  conformance case's source verdict, every program of `tests/programs` (and
  its subdirectories, each compiled with the files its own tests compile it
  with), the probes and `apps/firn`, with the shadow derivation on in all
  three configurations, then runs the analysis over the counter file and
  prints its report to the job log. Criteria (1), (2), (3) and (5) and the
  verdicts below come from run
  [45839926994](https://github.com/Ming-Research/Whitefoot/actions/runs/45839926994)
  on the final commit.
- **The shadow changes no verdict.**
  - `e1_full`: 3,198 cases, 0 failures; 142 programs and `apps/firn`
    accepted.
  - `conformance::adapter::e1_adapter`, the gate's adapter test itself (every
    case built and run) with the shadow on in all three configurations,
    passed and wrote 68,254 counter rows (same run).
- **The shadow changes no ordinary answer.** `conformance::adapter::e1_onoff`
  checks every 60th conformance case (54 cases) and `apps/firn` twice: with
  the shadow off, where no shadow walk runs and ordinary entailment captures
  S7 operand intervals in range participants alone, as today's compiler
  does; and with it on. All 11,848 records have the same ordinary answer and
  the same route both ways, and Firn is accepted both ways. The test also
  hands the comparison a copy with one answer changed, and the comparison
  reports that one difference (same run).
- **The analysis refuses a file missing a row.** Each data run hands the
  analysis a copy of the counter file with one record row dropped; the
  analysis exits 2 with `record count mismatch`
  (`dropped-row check refused: true (exit Some(2))` in the log), then reads
  the real file and reports `record counts consistent over 37878 batches`
  (153,189 rows).

### What the instrument does not pose

The shadow poses every record of these kinds at its site: [OP-4] bounds,
[OP-2] and [OP-6] domains, call requirements [FN-8, OP-14], loop invariants
[INV-1], local invariants and certificates [INV-1, PRF-1], [OP-5] conditions
both ways, and every range-clause obligation the walk owes today. Among the
records ordinary entailment proves and the baseline shadow does not, it did
not pose:

| Kind | Records |
| --- | --- |
| range formations [REF-4] | 3,917 |
| postconditions [FN-9] | 1,266 |
| bounds at sites the walk does not reach | 112 |
| call requirements at sites the walk does not reach, [TYPE-11] ones included | 77 + 8 |
| reference preservation [REF-2] | 30 |
| separations [EFF-5, OP-11, SHARE-2] | 16 |

They are class 6 below, and the claims of this record say nothing about them.
Parallel permission's queries are not records and were not posed.

## Criterion (1): are the eight items the whole difference?

Records that ordinary entailment proves and the baseline shadow does not, in
the order `DESIGN.md` fixed:

| Class | Records |
| --- | --- |
| 1. item 1 or 2, recovered by the remedy | 143 |
| 2. item 7, recovered by the weakest-bound join | 0 |
| 3. item 1 or 2, not recovered (the route rests on an S7 result range) | 179 |
| 4. item 3 or 4 (a quotient product), item 6 | 0 |
| 4. item 5 (an origin step) | 8 |
| 4. item 8 (a written certificate) | 33 |
| 5. walk gap: the goal or a fact is not representable in the walk | 210 |
| 6. not posed (above) | 5,426 |
| ninth kind: a join step the weakest-bound join does not recover | 161 |
| ninth kind: linear routes the walk does not reproduce | 354 |
| ninth kind: other routes | 409 |
| **total** | **6,923** |

- Of the 179 class-3 records, 117 rest on an S7 result range alone; 53 also
  rest on a join step, 8 on an origin step and 1 on a quotient product.
- The ledger has no step of its own for item 3's power atom or item 6's float
  decoding, so the routes cannot name them; their probes below show each
  separately.
- No record is in class 2: the weakest-bound join recovers nothing the
  selector join misses.

The ninth kind was examined by group (the analysis groups rows by kind and
route, with three source positions each):

- **Callee postconditions the walk does not take.** Of the 570 rows with a
  join or other route, 526 rest on a fact a call's postcondition supplied
  (`PostconditionCall`, `PostconditionDirectResult`, `ResultTransport`,
  `ContractCall`): 407 without a join step and 119 with one. [RANGE-2] takes
  from a callee only its range postconditions and its [FN-9] relations whose
  two sides are range terms. It does not take postconditions that the type
  invariants of [TYPE-11] generate (for example
  `type11-pos-shared-state.wf:32`, where `fresh()` returns a `Table` whose
  invariant `next < slots.len` the shared constructor requires), relations
  over a returned value's fields or routes, or call datums.
- **Join steps alone.** The other 44 rows rest on ENT-5 join steps and no
  postcondition (for example
  `blk0-pos-the-none-arm-knows-the-store-was-not-advanced.wf:10` and
  `ent5-pos-nested-statement-joins.wf:35`, each after a branch on a Boolean
  `let`); they were not taken apart one by one.
- **Ordinary invariants are not walk facts.** The largest linear group (50
  rows) rests on a counted binder's bounds and a proved ordinary loop
  invariant (S11 and S16). [RANGE-2]'s four fact sources include range
  invariants only, so the normative worked example's `fill_eight`
  (`ex1-pos-worked-example.wf:28`, `invariant h: r.len == i` before
  `place_back`) is unproved by the shadow.
- **Invariants proved by induction.** 28 loop-invariant rows and 27
  local-invariant rows have routes with no source step: ordinary entailment
  proved them by its loop induction or automatically, and the shadow does not
  (for example `sift_rise` in `run-generic-priority-behavior.wf:63`).
- **Values the walk cannot name.** Struct-typed constants' fields
  (`const2-pos-struct-const.wf:15`), a reference to a measure
  (`ref2-pos-length-reference-after-append.wf:7`) and goals over products of
  two unknowns are fresh unknowns or unrepresentable goals in the walk.
- The other linear groups rest on requirement, branch, copy and length facts
  (S4, S1, S5, S6) that the walk holds in another form or not at all at that
  point; they were not taken apart one by one.

**Verdict on criterion (1): rejected as stated.** The ninth kind is not
empty, and examination does not move it into classes 1 to 6. The difference
beyond the eight items is not a stronger derivation step: it is what
[RANGE-2] lets the walk know (its four fact sources) and name (its range
terms). The redesign's state rules, under which every postcondition and
every invariant becomes a fact and every read is a table lookup, are what
would close it; the eight-item list needs a ninth row for them.

**Lost under the remedy.** 33 records the baseline proves are unproved under
the remedy, where operand intervals come from the derivation's projection
instead of ordinary S7: the walk holds fewer facts than ordinary entailment,
so its projected interval can be wider, and a row relation conditioned on
the interval is then not added (for example `sift_rise` in
`run-generic-priority-behavior`, `decode_dynamic` in the raw_deflate
programs).

### Verdicts per program

Each program's verdict is read from its records (`DESIGN.md`, "Handoff" and
"Derivation alone"); a record the shadow did not pose keeps its ordinary
answer in both. Against each label's real verdict (the declared one for a
case; accepted for a program and for Firn):

| Verdict | accepted cases (1,325) | programs (141) | `apps/firn` | rejected cases (696) |
| --- | --- | --- | --- | --- |
| today's, read from the records alone | 1,289 accepted | 139 accepted | accepted | 680 rejected |
| handoff | 1,325 accepted | 141 accepted | accepted | 646 rejected |
| derivation alone, baseline | 974 accepted | 76 accepted | rejected | 647 rejected |
| derivation alone, remedy or remedy+join | 995 accepted | 76 accepted | rejected | 647 rejected |

The first row is a check on the reading: 36 accepted cases and 2 programs
read as rejected because today's range judgment discharges the records
ordinary entailment leaves open in range participants, and 16 rejected cases
read as accepted because their rejection follows from a rule no record
states. Cases with no record (rejected before entailment, or with no
obligation) are not in the table.

- **Handoff** accepts every label accepted today. Of the 50 rejected cases
  it accepts, 16 are rejected by a rule no record states (as the first row
  shows), such as a redundant certificate [PRF-1]; the other 34 hold records
  the shadow proves and ordinary entailment does not (below).
- **The derivation alone** rejects `apps/firn` and 65 of the 141 programs of
  `tests/programs` that have records, in every configuration. Criterion (1)'s
  classes say why records fail; the programs were not examined one by one.

## Criterion (2): a structural count as N

All three candidates are counted on the root after the theory step, 0 for a
root it refutes. Over the 13,853 today-proved records the shadow poses
(baseline):

| | N1 | N2 | N3 | largest case count |
| --- | --- | --- | --- | --- |
| p50 / p90 / p99 / p99.9 | 0 / 0 / 3 / 10 | 1 / 4 / 24 / 48 | 0 / 0 / 2 / 10 | 0 / 0 / 2 / 4 |
| maximum | 54 | 98,947 | 54 | 5 |
| records above 2 / 4 / 8 / 16 / 32 | 184 / 40 / 18 / 5 / 5 | 2,510 / 1,176 / 566 / 255 / 70 | 91 / 36 / 18 / 5 / 5 | |

- N1 histogram: 0: 13,133; 1: 390; 2: 146; 3: 106; 4: 38; 5 to 13: 35;
  41: 2; 54: 3.
- The records above 13 are range-clause obligations of one function,
  `cascade`, in three cases (`range3-neg-grouping-not-fresh`,
  `range5-neg-parent-read-without-depth`, `range5-pos-level-cascade`): three
  at N1 = 54 and two at 41.
- The worst, at N1 = 54, took 1.53 s to form and judge with the compiler's
  backjumping (688 branches) on the shared runner, and its full case
  analysis, the specification's, took 6.6 s and 3,324 branches. No
  today-proved record reached the instrument's cap of 2^20 branches.
- Time is not N alone. The slowest record any value from 0 to 41 admits is
  `forward` in `range3-pos-aggregate-projections-one-instance`, at N1 = 0
  with 776 atoms: 561 ms to form and judge, with no split at all.

At each value, the today-proved records above it and the slowest record it
admits (baseline):

| Ceiling | Records above (cases or programs) | Slowest admitted record |
| --- | --- | --- |
| N1 <= 8 | 18 (9) | 561 ms, N1 = 0, 776 atoms |
| N1 <= 13, 16 or 32 | 5 (3): `cascade` | 561 ms, N1 = 0, 776 atoms |
| N1 <= 41 | 3 (3): `cascade` | 561 ms, N1 = 0, 776 atoms |
| N1 <= 54 | 0 | 1,532 ms, N1 = 54 |
| N3 at the same values | the same records as N1 | the same |
| product of case counts <= 2^12 or 2^16 (exploratory) | 9 (7): `cascade`, `push_item` in three `range2-pos-helper-append-*` cases, `exercise` in `tests/programs/wfgrep.wf` | 561 ms |

The product of the open items' case counts at the root is not one of the
candidates `DESIGN.md` fixed; it is shown because it bounds the full
analysis's leaves whatever each item's case count, and it is exploratory.
Its covering value is 2^54. Above 2^11 it adds four records at 2^17 whose
N1 is at most 13, so some of their open items have more than two cases.

**Verdict on criterion (2):** by the rule fixed in advance, every candidate
is rejected at its covering value, because three today-proved records take
more than 1 s on the runner: the result is "no usable quantity" for the
three candidates, and it goes to the owner with the data. N2 is unusable in
any case: a syntactic count of read pairs reaches 98,947. N1 and N3 differ
little: N3 drops the open items not connected to the goal, which removes
about half of the records above 2 and none above 8.

## Criterion (3): selector joins against weakest-bound joins

| | selector only (remedy) | plus weakest bound (remedy+join) |
| --- | --- | --- |
| posed records | 25,127 | 25,127 |
| proved by the shadow | 12,902 | 12,902 |
| today-proved records with N1 > 0 | 723 | 718 |
| above 4 / 8 / 16 / 32 | 42 / 20 / 5 / 5 | 42 / 23 / 6 / 5 |
| N1 maximum | 54 | 55 |
| total derivation time (form and judge) | 28.3 s | 57.0 s |
| total shadow walk time | 62.8 s | 119.4 s |

Compared record by record (the criterion compares sets):

| N1 above | selector only | weakest-bound only |
| --- | --- | --- |
| 2 | 5 (four are the probe `item7-join-chain.wf`) | 2 |
| 4 | 3 (all the probe) | 3 |
| 8, 13, 16 | 0 | 3, 2, 1 |
| 32 | 0 | 0 |

The weakest-bound join proves no record the selector join does not, takes
twice the time, and above 8 it is the variant with more records (why was
not examined). On the probe
`item7-join-chain.wf`, whose four `if`s each bump one value, the selector's
N1 at the four successive obligations is 3, 5, 7 and 8, the weakest bound's
0: the growth the conclusion describes is real but linear here (two open
items per join), not a doubling. Outside the probe, one record
(`bump` in `range2-pos-joined-value-bypassed-join-in-range`, N1 = 4 against
0) is above 2 under the selector join alone.

**Verdict on criterion (3):** "selector alone suffices" is not rejected at
any value of 4 or more: no workload record is above it under the selector
join alone, and the selector variant's time is half the other's.

## Criterion (4): build time

Run [45838522416](https://github.com/Ming-Research/Whitefoot/actions/runs/45838522416)
of `tmp-e1-time.yml` on the runner `14900k-2` (Intel Core i9-14900K, 32
logical processors), every build pinned to processor 2 (`taskset -c 2`),
cold, one warmup and five measured rounds in rotating order. The compiler's
processor budget comes from `std::thread::available_parallelism`, which
follows the pinning, so it is one. It ran on the
experiment commit `60850beb8340ceaed7cc4b6c35bed4971fde0148`, an ancestor of
the tagged one; the later commits change the analysis script and add the
counter file's off mode, which only the counter tests turn on, so a build
runs the same compiler code.

| Build, one core | Median (range) of 5 rounds | Median of rounds 3 to 5 |
| --- | --- | --- |
| Redis 7.0.15, `make -j1`, `-O2`, dependencies included | 51.54 s (51.40 to 60.23) | 51.45 s |
| `apps/firn`, selector join | 16.98 s (16.78 to 26.00) | 16.87 s |
| `apps/firn`, weakest-bound join | 22.74 s (22.35 to 40.93) | 22.53 s |
| `apps/firn`, selector join, release profile (reference) | 17.03 s (15.92 to 27.90) | 15.97 s |
| `apps/firn`, main's compiler at `0b8b4ad` (reference) | 16.81 s (11.92 to 21.25) | 12.30 s |

- Rounds 1 and 2 ran while other jobs loaded the host, this work's own data
  run among them (load average 6 to 14); rounds 3 to 5 ran at a load average
  of 2.2 to 7.8. Each row of the job's `times.jsonl` artifact records its
  load.
- A selector-join Firn build: 11.0 s in the front end, of which ordinary
  entailment 3.8 s and the shadow walk and derivation 5.0 s, and 5.9 s in
  LLVM and the link. The weakest-bound join's shadow takes 10.6 s.
- Lines: Firn 36,899 non-blank lines: 17,778 in the 28 `.wf` and `.wfm` files
  of `apps/firn`, 2,030 in the 14 files of the ten `std` modules its graph
  reaches, and 17,091 in the 16 runtime C units the driver compiles
  (`runtime_units` in `compiler/src/bin/whitefootc.rs`, with `heap.c`, since
  the emitted module names the allocator). Redis 199,415: 164,574 in the 173
  `.c` files its objects are built from, and 34,841 in the 247 `.h` files
  under `src/` and `deps/`; one object, `deps/jemalloc/src/jemalloc_cpp.o`,
  has no `.c` file and is not counted.

The verdict quantity, `(Firn wall time - Firn ordinary-entailment time) /
Firn KLOC` divided by `Redis wall time / Redis KLOC`:

| | selector join | weakest-bound join |
| --- | --- | --- |
| derivation-alone estimate | 13.18 s | 18.92 s |
| **verdict ratio per KLOC** | **1.38** | **1.98** |
| over rounds 3 to 5 | 1.37 | 1.97 |
| reference: whole build per KLOC | 1.78 | 2.38 |
| reference: without the per-KLOC division | 0.26 | 0.37 |
| reference: per KLOC of Whitefoot source alone (19,808 lines) | 2.58 | 3.70 |

Main's compiler, whole build per KLOC (reference): 1.76 over five rounds,
1.29 over rounds 3 to 5. On every processor (reference, one round each),
Redis `make -j32` takes 12.54 s, Firn with the experiment compiler 14.28 s
and with main's 9.28 s.

**Profile.** `perf record -F 499` of one one-core selector-join build, self
time by category, as shares of all samples:

| Category | Share |
| --- | --- |
| LLVM and link (`clang`, `ld` processes) | 31.0% |
| algorithm: ordinary entailment | 12.7% |
| algorithm: derivation (`range_judgment`) | 8.6% |
| other compiler phases (syntax, resolution, lowering, emission) | 7.2% |
| overhead: allocation | 14.0% |
| overhead: standard containers and clones (7.3% in the derivation, 2.9% in ordinary entailment, 3.5% elsewhere) | 13.7% |
| overhead: hashing | 3.3% |
| overhead: copying | 2.9% |
| other code in the compiler process | 2.5% |
| samples in report lines the categorizer did not match | 4.2% |

A sample's category comes from the function it was taken in, so allocation
called from the derivation counts as allocation. Within the compiler
process, the overhead categories (33.9% of all samples) exceed both
algorithms together (21.3%). If all of that overhead were removed, the one-core Firn build would
take about 11.2 s instead of 17.0 s, a whole-build ratio per KLOC of about
1.18: an estimate, and an upper bound on the saving, since part of the
allocation and container work is inherent to the algorithms.

**Verdict on criterion (4):** "within ten times" is not rejected for either
join variant: 1.38 for the selector join and 1.98 for the weakest-bound
join.

## Criterion (5): probes

| Probe | Ordinary | Baseline | Remedy | Remedy+join |
| --- | --- | --- | --- | --- |
| `gcd-x-not-two.wf`: `x != 2` gives `2 * x != 4` | unproved (rejected) | proved | proved | proved |
| item 1, bit-or operand intervals | proved | unproved | proved | proved |
| item 2, interval product (the call's bound) | proved | unproved | proved | proved |
| item 3, power atom (the call's bound) | proved | unproved | unproved | unproved |
| item 4, quotient bound (the call's bound) | proved | unproved | unproved | unproved |
| item 5, same written expression | proved | unproved | unproved | unproved |
| item 6, float constant decoding | proved | not representable | not representable | not representable |
| item 7, four-join chain | proved | proved, N1 3/5/7/8 | proved, N1 3/5/7/8 | proved, N1 0 |
| item 8, multiplied certificate | proved | unproved | unproved | unproved |

- The theory step needs no extra rule for greatest common divisors: the
  probe is proved at baseline, where ordinary entailment rejects it.
- Rows 1 to 6 and 8: each probe is unproved at baseline, as the conclusion
  says. Rows 1 and 2 are recovered by the remedy.
- Row 7: by the rule fixed in advance, the conclusion's claim for this row
  is rejected, since its probe is proved at baseline. What the probe shows is
  the cost the row describes, two more open items per join.

## Other findings

- **Conditions the derivation decides.** At baseline the shadow decides 160
  [OP-5] conditions that ordinary entailment leaves undecided (118 true, 42
  false), and 8 conditions in contradictory states both ways. Under the
  derivation alone, the redundant-condition rule would reject each such
  `if`; the per-program verdicts above count them.
- **Records only the shadow proves.** 108 records ordinary entailment leaves
  unproved are proved by the shadow at baseline. Those examined are true
  goals that ENT-2's identity and placement rules or L0's closure keep from
  ordinary entailment, for example:
  - `ent2-neg-range-alias-rebound-before-read.wf:6`, where `q = r` and
    `r.len >= 2` make `q^[1]` in range, but a later `set q = s` makes `q` no
    range alias [ENT-2];
  - `inv1-neg-l0-join-missing.wf:12`, where `2 * x <= 8` and `x != 4` give
    `x <= 3`, which L0 cannot close from a scaled requirement;
  - `ent2-neg-placement-indexed-writable-field.wf:8`, where the field written
    as 1 plus 254 fits a `u8`.

  No examined record was a false goal.

## Limitations

- The derivation measured is today's range walk with its storage versions and
  joins, not the redesign's single value form.
- 5,426 of the 6,923 records of criterion (1) are kinds the shadow does not
  pose; the classification says nothing about them.
- The per-record times come from the fast workflow's runner, which other jobs
  share; they rank records.
- The conformance cases and this repository's programs were written to
  exercise the compiler; `apps/firn` is the one real program. Halo,
  Firn-wf and Snowghost-wf are measured in a later item.

## Recommendations

- **N: the open items at the root, N1, at most 16,** beside [RANGE-3]'s
  ceilings of 4,096 atoms and 256 instances of one fact. N1 is counted after
  the theory step, so no split order changes it, and it bounds every
  branch's depth. N3 excludes the same records as N1 at every value from 8
  up, so its connection rule buys nothing here, and N2 is unusable. At 16,
  every today-proved record but the five of `cascade` is admitted, and the
  slowest admitted record takes 561 ms, for its atoms rather than any split.
  The cost: `range5-pos-level-cascade`, accepted today, is rejected and needs
  another form; and 16 open items still allow 2^16 branches of two cases
  each, more with exclusions, so N1 alone does not bound the worst time.
- **Joins: the selector alone.** The weakest bound proves nothing more,
  doubles the derivation time, makes the Firn build 34% slower (22.7 s
  against 17.0 s) and has more records above 8. What it saves is about two
  open items per join on a chain of joins that each update one value, as in
  the probe; at a ceiling of 16 such a chain reaches the ceiling after about
  eight joins. No workload record is above 4 under the selector join alone.

## The owner's answers

Asked on 2026-11-26 (questions `ceiling-quantity` and `join-approach`);
recorded here once answered.
