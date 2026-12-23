# Bounded trials in place of the full case split (#1749)

Question: what does DER-1 step 4 cost, and what does it still prove, when each
open item's cases are tried at most k levels deep instead of split in full?
These are counts and profiles of a prototype on 2026-12-22 and 2026-12-23,
never merged, but for the last two sections, which are of the rule as the draft
and the new checker have it. The levels and paths of every program are counted
by #1751; its counts, not these, fix k.

## The prototype

A branch is saturated: the theory step, a near join's choice probed by the
theory step alone, and the facts and instances whose premises are entailed.
At level k each open item is tried case by case, each case's branch settled at
level k - 1, level 0 being saturation. A refuted case is dropped, one case left
is added, none left refutes the branch, and this repeats until nothing
changes. Every decision of the full search was decided again this way, each
with a limit of 1.5 s. A decision past the limit is *late*: its level is
unknown.

Runs: 51279668313 (commit ef47e2743), 51289673072 (4ae63b805, with #1664's
branch and main merged), 51291689457 (99938861d), 51293001857 (6b9ca4107).
The commits are on trial branches of the engine.

## Levels

| Target | Run | Decisions | Refuted with a split | Level 1 | Level 2 | Late |
| --- | --- | --- | --- | --- | --- | --- |
| conformance cases, state corpus | 51279668313 | 121138 | 256 | 176 | 76 | 4 |
| draft ledger | 51289673072 | 18559 | 116 | 74 | 40 | 2 |
| Snowghost | 51289673072 | 34799 | 17 | 13 | 2 | 2 |
| Firn | 51289673072 | 22138 | 0 | 0 | 0 | 0 |
| Halo | 51279668313 | 13611 | 0 | 0 | 0 | 0 |

No decision was found to need three levels. The late ones are one shape:
Snowghost's `level_index` (46 and 47 atoms, 20 instances) and the cases
`range5-pos-level-cascade` and `range5-neg-parent-read-without-depth`
(48 atoms, 20 instances), which the full search refutes with 7 splits. Beside
these, the full search itself passed 1.5 s on 23 decisions in Firn, 17 in Halo
and 1 in Snowghost.

With the conditions of a range fact's instance as an item (some premise fails,
or all hold with the conclusion), the two decisions of
`range5-pos-children-fresh-values` that were open are refuted at level 1 and
level 2, and the one of `der1-pos-a-guarded-range-fact-after-one-arm-writes`
at level 1 (run 51291689457: 83 theory calls, against 44 for the full search,
which leaves it open).

## Cost

Theory calls, all decisions of one target:

| Target | Kind | Full search | k = 1 | k = 2 |
| --- | --- | --- | --- | --- |
| Snowghost | open, trials alone | 337571 | 792958 | 3337661 |
| Snowghost | open, one branch followed first | 337571 | 391388 | 485011 |
| Snowghost | refuted with a split | 4126 | 17120 | 38014 |
| Firn | open, trials alone | 358184 | 791476 | 3095546 |
| Firn | open, one branch followed first | 358184 | 428100 | 565682 |
| draft ledger | refuted with a split | 7834 | 26848 | 56600 |

Rows with late decisions count only the calls made before the limit. Following
one branch of the full search to a leaf with no open item answers an open
decision at once, because no trial refutes a branch the full search leaves
open; it answered 17048 of Snowghost's 17109. Without it k = 2 costs about ten
times the full search on open decisions.

## The program shapes

| Shape | Sizes | Finding |
| --- | --- | --- |
| n integers pairwise unequal over n - 1 values | 3, 4, 5, 6 | full search: 5, 29, 189, 1413 splits. Level 2, level 3, more than 3, more than 3 |
| n groups of `bor` under `band`, assumed | 6, 8, 10, 12, 14 | 67, 259, 1027, 4099, 16387 theory calls: 2^n + 3, the expansion alone |
| the same, owed | 8, 10, 12, 14 | 132, 501, 2483, 12681 ms |
| `bxor` nested n deep in a requirement | 5, 6, 7 | 38, 107, 14849 ms and 34, 44, 2434 MB; 8 was not tried. Formation copies both sides |
| write through one n-level two-way reference, read through another | 1, 2, 3, 4, 5 | atoms 9, 21, 47, 105, 235; items 2, 8, 24, 64, 160 = n 2^n; calls 23, 81, 244, 714, 2019; splits 1 to 5 |
| plain read through an n-level two-way reference | 8, 9, 10 | 4 calls each; 1.3, 2.7, 6.4 ms, as the literals grow 4231, 8343, 16551 |
| 2^n carried invariants, n = 6, 7, 8 | 64, 128, 256 | 55, 158, 611 ms |
| n `if`s in a row, each arm one guarded sum | 16, 32, 64 | 58, 181, 979 ms |

The two-reference shape does not grow by case splits. Its problem doubles
with each level, because the nested struct has 2^n places and each is a read of
its own; the calls grow with the items, about 12 for each. Bounded trials do
not change that. DER-2's ceiling on atoms bounds it. The plain read no
longer grows faster than its problem, after #1764.

## An exclusive or's parity equality

A computed exclusive or `c = bxor(a, b)` also satisfies one equality over the
integers: the tags of a, b and c sum to 2m + 1 for an integer m, `True` being
variant 0. The prototype of commit 1cc6277ff, changed only in its test by
d949076fd, adds that equality, with m a fresh atom, where the full search opens
the definition. The program computes one exclusive or of n `Bool`s in two
associations and owes a false bound where the first is true and the second is
not, so accepting it means refuting that state. One run, 51305202309, prints
the splits and probes of the refuted problem:

| n | without the equality: splits, probes | with it: splits, probes |
| --- | --- | --- |
| 3 | 3, 72 | 0, 0 |
| 4 | 7, 256 | 0, 0 |
| 6 | 31, 1744 | not run |
| 8 | 127, 8128 | 0, 0 |
| 16, 32 | not run | 0, 0 |

With the equality, the same program whose second association leaves one `Bool`
out is still rejected at n = 3, 4 and 6. The equality was tried only on
computed `Bool`s, not on the combinations a contract writes, and neither the
corpus nor the ledger was judged with it.

## Where the slow cases spend their time

Profiles of the `gate` build with ThinLTO off, run 51293001857:

| Program | In the corpus test's audit | Under the draft check |
| --- | --- | --- |
| `rel6-pos-instances-at-the-ceiling` | 33.7 s | 1.9 s |
| `rel6-pos-instances-of-two-rounds-at-the-ceiling` | over 200 s | 6.1 s |
| `wfgrep.wf` | 45.2 s | 1.6 s (release build, run 51291689457) |

In the audit 86%, 99.9% and 91% of the time is in the question whether a whole
state is contradictory, which `Vacuity::Asked` puts after every proved goal. A
production build asks it of a goal nowhere (`analysis_form/mod.rs`,
`DRAFT_VACUITY`), so this cost is the tests' own. In the two-round case 92% is
the check of each pair of reads; in `wfgrep.wf` 70% is elimination.

A type with 256 carried invariants, formed once and passed on, takes 1.6 s
under the draft check. 92% is one judgment for each invariant: forming the
problem anew 31% of the whole, and copying the point's facts 25%, most of it
(17%) looking for a fact in the list of all of them. Both grow with invariants times facts, so this is
quadratic; the 434 GB of #1105 at 1024 invariants fits that and was not
profiled itself.

## The rule as built, against the prototype

The draft's DER-1 differs from the prototype in four ways.

- Every disjunction, every conjunction nested in one and every exclusive or is
  one truth value of the problem, so a contract's combinations are never
  multiplied out. The conjunction of n `bor` groups and the `bxor` nested n
  deep now grow with n; the count tests in
  `compiler/src/semantic/tests/kernel_derive/combinations.rs` hold them, and
  an equality of two truth values with them.
- A `bxor` states its parity wherever it stands, computed or in a contract.
- Every conclusion of every instance is an item, not only a range fact's.
- Settling asks the theory step of each case of a definition as well, where the
  prototype dropped one only where the solutions fix one of its literals false.

The last was chosen by counts over the conformance cases and state corpus, run
51328810395 (commit bcbe6ff58), 140210 problems with the same outcomes both
ways:

| Dropping a definition's case | By the solutions | By the theory step |
| --- | --- | --- |
| theory calls | 1026428 | 622292 |
| literals read | 31330142 | 15005618 |
| cases tried | 30014 | 12398 |
| cases asked of the theory step at settling | 68154 | 211020 |
| refuted at level 0, 1, 2 | 43204, 3254, 16 | 46210, 258, 6 |
| theory calls of the largest decision | 194959 | 33485 |

Asking at settling costs calls and saves more: most trials only found out what
one theory step finds. It moves no work bound, since each case is asked once in
each round of settling, and it takes three thousand problems from level 1 to
level 0.

## What answers sooner, checked against what it leaves out

Following one branch down first, leaving out an item one of whose cases holds,
and adding literals to a solved set in place of solving all of them again are
each only a faster way to the same answer. Run 51345047732 (commit eb330b1b1)
decided each problem of at most 30 atoms and 16 choices and rules again without
the first, and without the first two, and solved every set of at most 30 atoms
again whole: over the corpus, 165612 of 168000 decisions and 650394 sets, 66578
of the decisions refuted, with no difference.

The integer point the plan put before the trials is not built. It would only
answer open problems sooner, and in the prototype following one branch down
already answered 17048 of Snowghost's 17109; the trials decide the rest.

## What each part of the rule changes

Run 51347016190 (commit 2d997a5b4) decided every refuted problem of the
conformance corpus and the draft ledger again with one part left out: without
the parity equalities, and without the instances as items. Both walks passed
with the whole rule. Two problems of the corpus and 580 of the ledger, those
over 200 atoms, were not decided again.

| Walk | Problems | Refuted at level 0, 1, 2 |
| --- | --- | --- |
| conformance corpus | 141500 | 46406, 258, 6 |
| draft ledger | 30500 | 27876, 119, 5 |

Every problem whose level changes is of a case written for the part or named as
its target; no other verdict or level moves.

| Case | Whole rule | Without parity | Without instances as items |
| --- | --- | --- | --- |
| `range5-pos-children-fresh-values`, two problems | 1 | 1 | open |
| `der1-pos-a-guarded-range-fact-after-one-arm-writes` | 1 | 1 | open |
| `der1-pos-a-routed-postcondition-of-each-variant` | 1 | 1 | open |
| `der1-pos-an-exclusive-or-of-eight-in-two-associations` | 0 | open | 0 |
| `der1-pos-an-exclusive-or-requirement-in-two-associations` | 0 | 1 | 0 |

Naming combinations cannot be left out of the checker as built. Both walks
judge with it and no ledger entry or case changed its verdict because of it;
the prototype multiplied combinations out and found the same greatest level, 2.
