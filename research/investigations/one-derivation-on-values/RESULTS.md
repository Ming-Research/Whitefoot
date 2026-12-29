# The one derivation on values: results

What the tests of [README.md](README.md) measured on the derivation of item
#470, with the run that showed each number. Every run is a fast-workflow run of
the project's CI through the agent engine; a commit marked "not for merge" was
made off the work's branch for that one run.

## Question 1: the corpus

Run 47886553833, on the report-only commit 6de827ec0 whose code is the
branch's head cb6f41b0a
(`driver::tests::kernel_corpus::the_derivation_runs_over_every_function_of_the_corpus`
made to print its counts), and run 47886561220 on the head itself, where the
test passes:

| What | Count |
| --- | --- |
| functions whose state forms, each judged twice | 8956 |
| internal failures, and second judgments that differ | 0 |
| joins (blocks two or more reachable edges enter) | 1402 |
| bounds among the facts where a block begins | 7074 |
| blocks whose entry state is contradictory | 25 |
| integer operands of operation rows given an interval [OP-18] | 13836, 13833 bounded on both sides |

So question 1 is answered yes under its criterion.

## Question 2: obligations the active checker refutes

Local invariants (266 in all): 13 proved, 5 refuted, 241 open, 7 not posed (the
new formation formed no plain relation, or the state names no value for a read).
Postconditions: 487 of 814 clauses posed; at the returns, 346 outcomes proved,
6 refuted and 429 open. Call requirements: not posed (`comparison-scope`
option 1; their arguments enter with the call-site contract of #471).

The tripwire, `no_obligation_the_old_checker_refutes_is_proved_by_the_new`,
covers 11 cases the active checker refuses at a refuted local invariant and 22
functions it refuses at a refuted postcondition. The new derivation proves none
of those obligations (run 47886553833; the test passes on the head in run
47886561220), so question 2 is answered no.

Each obligation the new derivation decides, beside the active checker's
verdict on its case (run 47886553833, whose report-only commit also lists
them):

- **Refuted.** The 5 local invariants (`zero` of
  `ent3-neg-integer-earlier-arm-equality`, `selected_zero` of
  `ent3-neg-integer-value-fact-in-else`, `tightened` of `ent4-neg-offset-killed`,
  `bounded` of `inv1-neg-false-target-with-range-fact`, `stale_selection` of
  `range3-neg-integer-selection-after-write`) and the 6 refuted postcondition
  outcomes (`step` of `fn9-neg-propagated-exit-state`, `forward` of
  `fn9-neg-recursive-cross-module-member-return` in its two records, `wipe` of
  `fn9-neg-recursive-field-write`, `second` of
  `fn9-neg-recursive-mutual-member-return`, `pick` of
  `share-neg-postcondition-return-in-block`) are each in a case the active
  checker refuses at that same obligation, [INV-1] or [PRF-1] naming the
  invariant and [FN-9] naming the function. The new derivation refutes nothing
  the active checker accepts.
- **Proved local invariants.** 11 of the 13 are in cases the active checker
  accepts (`ent5-pos-header-correlated-suffix`, four `inv1-pos-*` cases,
  `op10-pos-clear-every-shape`, `range3-pos-integer-selection-gaps`,
  `set1-pos-dead-linear-if-join-continue`, and three invariants of
  `type5-pos-measure-named-source-fields`). `joined` of
  `ent5-neg-header-equality-no-half` is in a case refused at another
  invariant, the loop invariant `sum`. `fits` of `prf1-neg-redundant-range-use`
  (`count <= count`) is refused by the active checker as redundant [PRF-1],
  because automatic derivation already proves it, and the new derivation proves
  it too.

The 346 proved postcondition outcomes are not listed: the tripwire covers the
ones that could differ.

Most posed obligations are open because the state holds no fact the fact
sources of #471 and #474 will give: operation-row results, branch conditions,
entry requirements, measures and invariants. The open counts measure that
absence, not the derivation.

## Question 3: the probes

Every probe of the study gets the verdict its record gives for the chosen rule
([derivation-ceiling RESULTS.md](../derivation-ceiling/RESULTS.md), the table
of the probes), `q-swaps-inv`'s own invariants each proved too, except two:

| Probe | k | Study (prototype) | Here (DER-1 as drafted) |
| --- | --- | --- | --- |
| `q-minsel` | 2, 8 | unproved | proved |

The cause: the goal `m <= a1` names `a1`, and the first join's input condition
`a1 < m0` names it too. [DER-1] counts an input's condition as a fact of that
input when it decides which joins are near, so the first join is near; each
later join records `m <= x0`, and probing the first join's choice refutes both
of its cases. The study's prototype did not count an input's condition toward
nearness, so it never probed that join. The specification decides the verdict;
the tests expect proved, with this reason beside them
(`semantic::tests::kernel_derive::probes`).

## Question 4: the chains

### The criterion and how the work went on

Acceptance version 4, written before the chain runs, required at
k = 64, 128, 256 that "the probes, the theory-step calls of the derivation and
of the joins, and the literals handed to the theory step at 2k are at most 5
times those at k". The literals failed it: on q-flagchain they grow 7.7 times
and on q-guarded 10.2 and 11.7 times per doubling (run 47854143268 on
b9f2bc03e; the head's counts below grow about as much).

The lengths were lowered to 16, 32 and 64 because the larger ones do not run:
q-guarded's joins handed the theory step 28.8 million literals at 64 in that
run, and at the
measured growth that is about 340 million at 128 and 4 billion at 256 (an
extrapolation, not a run). The test needs three lengths to see two doublings.

q-guarded's test runs at 8, 16 and 32. Judged alone at 16, 32 and 64, its
fast-workflow job took 249 s on the 14900K (run 47915916334, against 35 s for
q-flagchain's in run 47914978473), and in the gate the unit shard holding it
took 294.6 s against its 235 s budget (run 47912827588). At 8, 16 and 32 the
job took 26 s (run 47916948143), with probes, theory-step calls and literals
[184, 413, 29488] at 8, growing 4.09 and 4.04 times (probes) and 3.39 and 3.64
times (calls) per doubling. Its counts at 64 are those of the table below.

The owner was asked (`chain-cost`); the work went on by the question's
recommendation, option 1: STATE-4 stays as drafted, the test bounds probes and
theory-step calls at 5 times per doubling, and the literals are reported here.
An item is opened on STATE-4's cost on long chains.

### The counts on the head

Run 47886553833, on the report-only commit 6de827ec0 off the head cb6f41b0a
that makes the chain tests print their counts. Each cell is probes,
theory-step calls, literals; "joins" is the part spent computing join bounds.

| Chain | k | In all | In the joins |
| --- | --- | --- | --- |
| q-chainsym | 16 | 166, 330, 24097 | 132, 278, 18890 |
| q-chainsym | 32 | 342, 666, 91641 | 276, 566, 72810 |
| q-chainsym | 64 | 694, 1338, 356521 | 564, 1142, 285098 |
| q-flagchain | 16 | 768, 1183, 139419 | 720, 1119, 126795 |
| q-flagchain | 32 | 3072, 4415, 1081147 | 2976, 4287, 1031323 |
| q-flagchain | 64 | 12288, 17023, 8517243 | 12096, 16767, 8319291 |
| q-guarded | 16 | 752, 1401, 257930 | 720, 1352, 250212 |
| q-guarded | 32 | 3040, 5105, 2592718 | 2976, 5008, 2553992 |
| q-guarded | 64 | 12224, 19425, 29934230 | 12096, 19232, 29714448 |

Per doubling, probes grow 2.0 times on q-chainsym and 4.0 times on the other
two, theory-step calls 2.0, 3.7 to 3.9 and 3.6 to 3.8 times, and literals 3.8
to 3.9, 7.8 to 7.9 and 10.1 to 11.5 times. The goal of each chain is proved at
every length. The runs of the two causes below were made on code before the
head's join forms and compare with the counts of run 47854143268 on b9f2bc03e.

### Arm forms from a fact every input holds

[STATE-4] takes as an arm form "each comparison other than a disequality that
a remaining input's facts state over values that all exist at the fork". Read
literally, that includes every fact the state already held at the fork, which
every input carries, so each join computes a bound again for every earlier
fact. The head takes no arm form from a fact that every input of the join holds
(`kernel::derive::join`, its arm forms); the state's join keeps such a fact
with no condition. The two readings differ only where every remaining input
derives a tighter bound for that fact's form than the fact states, and there
the head's reading departs from the drafted text.

The literal reading, on the commit c29a3b77b (not for merge), run 47884352619,
at k = 16 and 32 as probes, theory-step calls and literals:

| Chain | k = 16 | k = 32 | Calls, literals per doubling |
| --- | --- | --- | --- |
| q-chainsym | 166, 1144, 51422 | 342, 3832, 299134 | 3.35, 5.82 |
| q-flagchain | 768, 2083, 142959 | 3072, 8259, 1096399 | 3.96, 7.67 |
| q-guarded | 752, 4537, 781026 | 3040, 23153, 11269886 | 5.10, 14.43 |

On q-guarded the theory-step calls grow more than 5 times, so that reading
fails the bound `chain-cost` option 1 keeps on calls; the head's reading meets
it on every chain (the table above).

### The two causes, each removed

1. **STATE-4's input check is a whole derivation.** An input is left out of a
   join when its state is contradictory, which [DER-1] decides over the
   input's whole problem with join choices probed until nothing changes. In a
   consistent input that saturates: in q-flagchain the input condition
   `ok{i-1} >= 1` makes join i-1 near, probing it adds that input's condition,
   which makes join i-2 near, and so on, so join i costs i probes of about i
   literals. Commit ffa98208b changes only this, leaving an input out when the
   theory step alone finds its facts contradictory, as the study's prototype
   did. Run 47854135059: q-flagchain is within 5 times on all three counts, and
   every probe keeps its verdict.
2. **Offered state forms accumulate.** STATE-4 stops offering a state form only
   when its bound passes the constant of the fact it came from. In q-guarded,
   `let next{j} = i + 1` gives `next_j == i_{j-1} + 1`; its state form
   `next_j - i` is bounded by 1 at every later join, equal to the fact's
   constant, so it is offered again there, and join m carries about m such
   forms, each costing one theory call per input over facts that also grow with
   m. No goal needs these bounds. Commit 47a500175 offers no state form taken
   from a join's bound. Run 47861520476: q-guarded's literals grow 7.6 and 7.8
   times, from 10.2 and 11.7, and q-flagchain's counts do not change.

With only cause 1 removed (run 47854135059), q-guarded's literals still grow
9.4 and 11.8 times. With both removed, commit 8301dcfeb (run 47864602425),
every chain is within 4.0 times on every count:

| Chain | k = 16 | k = 32 | k = 64 |
| --- | --- | --- | --- |
| q-chainsym | 34, 262, 14171 | 66, 518, 53915 | 130, 1030, 210203 |
| q-flagchain | 48, 223, 17019 | 96, 447, 67819 | 192, 895, 270795 |
| q-guarded | 32, 289, 16198 | 64, 577, 64134 | 128, 1153, 255238 |

So the two causes together account for the growth past quadratic on these
chains. Neither change is on the branch: each changes a rule of the draft.

The order of probes is not a cause. Before b9f2bc03e the search probed join
choices before the others; q-guarded then spent 18272 probes and 38.6 million
literals at 64 (run 47851308230 on b466ba8f9). [DER-1] states that the order of
splits and probes does not change the outcome, so the branch probes the other
choices first and then the near join choices, newest first.

## Question 5: T2's C3 row

[T2-TARGETS.md](../spec-redesign/T2-TARGETS.md), section 9, lists what the
derivation owes when it merges. Each part the derivation decides alone is a
problem with one answer the draft's text fixes, and a unit test of
`kernel::derive::tests` states it (all passing in run 47886561220):

| T2 entry | The problem | Test |
| --- | --- | --- |
| `rel2-pos-term-product-beyond-i128`, `rel2-neg-term-product-beyond-i128` (#213) | over a `u64` value r with its type's range, `r <= (2^64-1)(2^63-1)` proved and `r >= (2^64-1)(2^63-1)` refuted, the products computed exactly past i128 | `item_213_s_bound_past_the_product_s_i128_is_decided_exactly` |
| `range2-neg-ordinary-disjunction`, its pair `rel6-neg-disjunction-not-derived` | `x != 2` proves `x < 2 \|\| x > 2`; `x != 3` does not | `a_disequality_proves_the_disjunction_of_its_two_sides` |
| `range2-neg-ordinary-variable-product`, `range2-neg-ordinary-signed-division` | a clause `xs[k] == 2` (and `== 1`) instanced at the read `xs[0]` proves `xs[0] == 2` (`== 1`) | `a_range_fact_is_instanced_at_the_read_it_selects` |
| the atoms pair, `rel6-pos-atoms-within-the-ceiling` and `rel6-neg-atoms-past-the-ceiling` | the owed read's problem (one instance of a range fact, one conclusion per element) at 300 elements judged with no ceiling, at 4097 over the atoms' ceiling | `the_fill_fact_pair_is_within_the_atoms_ceiling_at_300_and_over_it_at_4097` |
| `rel6-pos-instances-at-the-ceiling`, `rel6-neg-instances-past-the-ceiling` | 256 instances of one fact judged, 257 over the instances' ceiling | `a_fact_with_257_instances_is_over_the_instances_ceiling` |
| `rel6-pos-instances-of-two-rounds-at-the-ceiling`, `rel6-neg-instances-of-two-rounds-past-the-ceiling` | two rounds of 128 + 128 instances judged, 129 + 129 over | `instances_of_two_rounds_count_together_against_the_ceiling` |

The atoms are counted as README.md's instrument says, a reading the draft's
text does not yet fix; an observation of this item asks for it to be written
into [DER-2].

Left to the item that first gives these cases a whole-case verdict under the
draft's rules: each of these lines as a ledger line, the other lines of groups
A and D (group A's 58 rejections at [REL-6] with C5, #472, on the facts of C4,
#471; group D's `range3-neg-aggregate-atom-ceiling` with C12, #479). A
whole-case verdict needs the fact sources (the fill fact, the call-site
contract) and the rules that pose each obligation, which this item does not
have.

No ledger line moves here. The verdict ledger holds an entry only where the
draft's front end reaches its target for the whole case (decision
`the-ledger-holds-only-targets-the-draft-reaches`), and the derivation alone
gives no whole-case verdict.

## Question 6: the fact sources' questions of contradiction (#796)

This question is not in [README.md](README.md), and its comparison is
exploratory: it was measured after main's chains `q-guarded-goals` and
`q-steps` (`compiler/src/semantic/tests/kernel_derive/probes.rs`) failed their
five-fold bound on #796's branch, where the derivation's tests walk the real
fact sources. Each arm is the branch's commit bbb059a3b, or 5a3f15cee for F,
with a test added that prints each length's counts; the commits are not for
merge. Each cell is probes / theory-step calls / literals handed to the theory
step, the joins' included, and the wall time; the last column is the literals'
growth at each doubling.

| Arm | What asks whether a state is contradictory | Commit | Run |
| --- | --- | --- | --- |
| A | the whole state, before every source publishes and at every proved goal | ed8bf0204 | 48114425776 |
| B | the whole state, before every source publishes | d3fbf3422 | 48114402651 |
| C | the whole state, at every proved goal | 0d3033b79 | 48114434734 |
| E | the whole state, before an operation row publishes | 494a0437d | 48114414861 |
| D | nothing | ed6133459 | 48114408119 |
| F | the theory step with no split, before an operation row publishes | c9209a4ad | 48118624795 |

| Chain | Arm | 16 | 32 | 64 | Growth |
| --- | --- | --- | --- | --- | --- |
| q-guarded-goals | A | 2696 / 3144 / 558112, 1.16 s | 10768 / 11664 / 4177984, 15.12 s | 43040 / 44832 / 32301184, 230.70 s | 7.49, 7.73 |
| | B | 1520 / 1920 / 326392, 0.74 s | 6112 / 6912 / 2417392, 9.05 s | 24512 / 26112 / 18577888, 134.70 s | 7.41, 7.69 |
| | C | 1208 / 1592 / 269608, 0.83 s | 4720 / 5488 / 1910096, 9.79 s | 18656 / 20192 / 14317216, 134.19 s | 7.08, 7.50 |
| | E | 392 / 744 / 106128, 0.37 s | 1552 / 2256 / 701216, 3.26 s | 6176 / 7584 / 5029440, 40.83 s | 6.61, 7.17 |
| | D | 32 / 368 / 37888, 0.25 s | 64 / 736 / 149504, 1.39 s | 128 / 1472 / 593920, 10.21 s | 3.95, 3.97 |
| | F | 32 / 384 / 40008, 0.27 s | 64 / 768 / 158096, 1.50 s | 128 / 1536 / 628512, 11.23 s | 3.95, 3.98 |
| q-steps | A | 1568 / 1856 / 253424, 0.86 s | 6208 / 6784 / 1862112, 11.41 s | 24704 / 25856 / 14257088, 177.52 s | 7.35, 7.66 |
| | B | 800 / 1056 / 135840, 0.53 s | 3136 / 3648 / 966464, 6.40 s | 12416 / 13440 / 7267968, 93.39 s | 7.11, 7.52 |
| | C | 800 / 1056 / 135840, 0.69 s | 3136 / 3648 / 966464, 8.03 s | 12416 / 13440 / 7267968, 119.01 s | 7.11, 7.52 |
| | E | 392 / 632 / 72520, 0.36 s | 1552 / 2032 / 501136, 3.65 s | 6176 / 7136 / 3704608, 50.32 s | 6.91, 7.39 |
| | D | 32 / 256 / 18256, 0.21 s | 64 / 512 / 70816, 1.27 s | 128 / 1024 / 278848, 9.67 s | 3.88, 3.94 |
| | F | 32 / 272 / 19960, 0.23 s | 64 / 544 / 77552, 1.37 s | 128 / 1088 / 305632, 10.70 s | 3.89, 3.94 |

A whole state's question decides its problem with no goal, which probes each
near join, and on these chains every earlier join is near; any one place that
asks it once per step makes the literals grow about k cubed (arms A, B, C, E).
The theory step with no split reads the facts once, and F's counts are D's with
that one call per row added. On F the five-fold tests of the three guarded and
step chains pass under names the fast check runs (same run). The draft's OP-17
had a row ask the whole state; #796 amends it to the theory step with no split
(question `row-contradiction-question` of #796).
