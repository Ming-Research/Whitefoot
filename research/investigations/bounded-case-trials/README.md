# Bounded trials in place of the full case split (#1749)

Question: what does DER-1 step 4 cost, and what does it still prove, when each
open item's cases are tried at most k levels deep instead of split in full?
These are counts and profiles of a prototype on 2026-12-22 and 2026-12-23,
never merged, but for the last sections, from *The rule as built* on, which are
of the rule as the draft and the new checker have it. The levels and paths of
every program were first counted by #1751
([checker-case-counts](../checker-case-counts/README.md)); the count that fixes
k is in [Levels and work under the rule as
built](#levels-and-work-under-the-rule-as-built).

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
  An equality of two `Bool`s is about their exclusive or: computed, or as a
  side of a `bxor`, it is that truth value or its negation, and a computed
  `bnot` is one equality with its operand. Opened by two cases each instead, a
  chain in two associations stayed open from six `Bool`s for `==` (run
  51533673430) and from eight for `bnot` of `bxor` (run 51533679387), where
  main proved both (run 51533675466).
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

## What the theory step of the basis reads of a combination

The theory step DER-3's basis asks opens no definition, and reads a combination
as the variant of its one truth value. By that step alone three answers changed
for targets that nest a combination, from main at 90ff58f84 (run 51525066516) to
the rule as built (run 51520480085):

| Facts | Asked | Main | Built |
| --- | --- | --- | --- |
| `band(bor(a, b), c)` | the same | not decided | decided |
| `bxor(a, b)` | the same | not decided | decided |
| `a`, `c` | `band(bor(a, b), c)` | decided | not decided |

Main multiplied the target's negation out into all its ways to hold, so it read
the members, and left out every fact with more than one way to hold. The
members of a truth value are its definition, so that step says nothing from
them, and a disjunction asked at the top is decided by neither from the same
fact, since its negation is its members' negations.

DER-3 therefore also decides a relation a fact states and a conjunction or a
disjunction by its members, each judged alone (#1956). With that the last row
is decided again, as is a disjunction the facts state, and the first two stay
as built. The derivation proves all of them.

## What answers sooner, checked against what it leaves out

Following one branch down first, leaving out an item one of whose cases holds,
and adding literals to a solved set in place of solving all of them again are
each only a faster way to the same answer. Run 51345047732 (commit eb330b1b1)
decided each problem of at most 30 atoms and 16 choices and rules again without
the first, and without the first two, and solved every set of at most 30 atoms
again whole: over the corpus, 165612 of 168000 decisions and 650394 sets, 66578
of the decisions refuted, with no difference.

Integer points answer sooner too. A branch keeps up to eight points at which
every literal it holds is true and equal subscripts read equal values. The
theory step finds no set contradictory that such a point satisfies, so a
premise or a case true at one of them is not asked of it. A point a new
literal makes false is moved by one atom, and where that fails one is read off
the elimination that left the set consistent. Every premise left open was
asked again in each trial before: in
`range5-pos-level-cascade` 62227 theory calls became 6042. The answers of each
function of the six targets below are the same with and without the points
(runs 51366262283, 51384919476 and 51392969063), and the tests in
`compiler/src/semantic/kernel/derive/tests/levels.rs` decide random problems
both ways.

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

## The program shapes and slow cases, before and after

Each program is checked once with every judgment of the new checker recorded:
the state, its fact sources three times over, the redundancy judgments and the
permission. *Main* is main at 33ee89e5d, run 51351774860; *built* is
run 51355358619 of commit 3acc1b9a6; *not asked* is run 51359911646 of commit
90f4c574e, which leaves out the question whether the whole state is
contradictory, a question only test builds ask after each proved goal. A
literal counts once in each theory call. Times are single runs on GitHub's
runners, which differ among themselves by a third or more, so only the large
differences among them mean anything.

| Program | Main: calls, literals, time | Built | Not asked |
| --- | --- | --- | --- |
| 32 `if`s in a row, each arm one sum | 9244, 1414165, 1.3 s | 9308, 769607, 1.4 s | 5276, 244021, 0.6 s |
| 64 | 26716, 10172789, 9.4 s | 26844, 5017031, 10.4 s | 10588, 945077, 3.1 s |
| 128 | 86236, 76985397, 91.1 s | 86492, 35740871, 109.5 s | 21212, 3717301, 18.4 s |
| 64 sums in a row | 1542, 125824, 0.2 s | 2054, 141120, 0.2 s | 1926, 128640, 0.2 s |
| 128 | 3078, 497408, 0.6 s | 4102, 552576, 0.8 s | 3846, 503040, 0.5 s |
| 64 carried invariants | 392, 82816, 1.2 s | 266, 42496, 0.1 s | 264, 41856, 0.1 s |
| 128 | 776, 329472, 9.4 s | 522, 166912, 0.3 s | 520, 165632, 0.2 s |
| 256 | 1544, 1314304, 79.2 s | 1034, 661504, 1.0 s | 1032, 658944, 0.6 s |
| 1024 | not run | 8, 0, 0.05 s | 8, 0, 0.05 s |
| write through one 3-level reference, read through another | 2792, 317866, 0.2 s | 2460, 31696, 0.1 s | the same |
| 4 levels | 6972, 1841530, 0.9 s | 6464, 85974, 0.3 s | the same |
| 5 levels | 17928, 10733666, 5.4 s | 17204, 224244, 1.0 s | the same |
| `wfgrep.wf` | 113773, 24484574, 36.4 s | 114015, 1208718, 5.5 s | 47429, 637420, 3.0 s |
| `rel6-pos-instances-at-the-ceiling` | 72474, 42833326, 25.6 s | 6166, 2811266, 6.4 s | 5142, 2352764, 3.4 s |
| `rel6-neg-instances-past-the-ceiling` | 71448, 41973794, 24.5 s | 6168, 2826024, 5.7 s | 5144, 2367522, 3.0 s |
| `rel6-pos-instances-of-two-rounds-at-the-ceiling` | not run; not done in 35 minutes (O6021) | 15773982, 48516306, 420 s | 4638, 729478, 4.3 s |
| `rel6-neg-instances-of-two-rounds-past-the-ceiling` | not run; not done in 35 minutes (O6021) | 15777568, 48534474, 418 s | 2588, 730680, 1.7 s |

Under the draft's rules as the ledger judges them, the two `pos` ceiling cases
take 1.2 s and 3.6 s (run 51355352654).

Two shapes were counted by themselves, on main at 13a4dfc17 and on this work's
branch with main 2a1f9754b merged in.

A plain read through one n-level two-way reference, one judgment that stays
open (O5890's second example, run 51518077835). Both sides grow as the
problem does, about twice for each level:

| Levels | Main: calls, literals, ms | Built |
| --- | --- | --- |
| 8 | 24, 20079, 12.5 | 6, 3170, 4.5 |
| 9 | 24, 39611, 24.3 | 6, 6254, 8.4 |
| 10 | 24, 78599, 50.1 | 6, 12410, 16.7 |

The problems of Snowghost's three loops with a separation certificate, with the
facts at both accesses (O5927, run 51516996743, Snowghost at the commit
`.github/measure-programs.pin` names). Each loop is judged twice, as the
permission's recording does, and every problem is proved on both sides:

| Loop in | Problems | Main: calls, literals | Built |
| --- | --- | --- | --- |
| `inherit_level` | 52 | 3012, 722518 | 1008, 113818 |
| `inherit_pseudos` | 52 | 52, 6772 | 52, 6772 |
| `cascade_level` | 4 | 148, 15608 | 102, 3252 |
| all | 108 | 3212, 744898 | 1162, 123842 |

O5927 read 5068 calls and 1168178 literals for its 108 problems, on an earlier
main and another commit of Snowghost.

What each came from:

- **Carried invariants (O5890's neighbour, 434 GB at 1024).** Two causes. Each
  obligation formed the point's problem again and searched its facts in a
  list; obligations at one point now share both. And one elimination went over
  all inequalities for each unknown, though the invariants share none; each
  part that shares no unknown with the rest is now eliminated by itself, which
  brought 256 invariants from 44.1 s (run 51351773286) to 1.0 s. More than 256
  are over DER-2's ceiling on the instances of one fact, so 1024 ends at once.
  The 434 GB itself was not reproduced.
- **`if`s in a row (O2917).** Not the joins' bounds, as was guessed: every join
  bounds the same four forms, whatever its place in the row. The literals grow 5.7 to
  7.1 times per doubling as built and at most 4 times with the question about
  the whole state left out, which probes every join before the point at every
  proved goal. A production build does not ask it. What remains is each
  point's facts read once for each of its operations.
- **Intervals (O2900).** Their number grows with the operations and not faster:
  1692, 3420, 6876, 13788 for the rows of `if`s. Each still reads every fact at
  its point, over the problem the point's obligations share; reading only the
  connected ones would need one answer for each point on whether the rest is
  contradictory. That was not built.
- **The facts copied for each query (O2901).** Taken once for each point and
  state, held by the count tests in `kernel_derive/shared_facts.rs`.
- **Two-round instances.** All but 4.3 s of the 420 s is the same question
  about the whole state: at each of its goals, tens of thousands of pairs of
  reads are found compatible one at a time.
- **Sums in a row** take a third more calls and about a tenth more literals
  than on main. A goal with two ways to fail now solves its facts once and adds each way,
  three calls, where main solved the facts with each way, two; this reading of the
  difference is from the code, not a measurement.

## Levels and work under the rule as built

Counted by #1751's study over the rule as built (run 51366262283, commit
1045103c9). The level of a problem is the least number of nested trials that
proves it. A unit is a case, a program or a downstream graph, by the greatest
level of its problems. No level is unknown.

| Target | Units at level 0, 1, 2, 3 |
| --- | --- |
| conformance | 1506, 49, 3, 0 |
| draft cases and ledger | 1364, 51, 4, 1 |
| `tests/programs` | 136, 2, 0, 0 |
| Firn, Halo | every problem at 0 |
| Snowghost | 17 problems at 1, the rest at 0 |

The one unit at level 3 is
`der1-neg-four-distinct-values-in-three-need-a-third-trial`, written to be
rejected at two. So k = 2 loses no existing program, and against main no
function has fewer proofs.

With only range facts' instances tried, and not a function result's `when`
clause, every level is the same but one:
`der1-pos-a-routed-postcondition-of-each-variant`, written for that clause, is
at level 1 with all conditional facts and not proved with range facts alone.
Trying them all costs no existing program a level.

A near join's choice nested as well would prove one more function, Halo's
`move_results` (`lib/halo/vm/calls.wf`, lines 55 and 58), which Firn builds
too; #1751 found the same one.

Counted again over the rule in its present form, with main 9b3946593 merged in
(run 51709042114, commit c88040c6b). These are problems, not units; no level is
unknown. They are more than in the earlier counts because the judgment of
permission now also judges what overlapped statements' members owe:

| Target | Proved at level 0, 1, 2, 3 |
| --- | --- |
| conformance | 25119, 183, 9, 0 |
| draft cases and ledger, the ceiling cases included | 36741, 235, 11, 1 |
| `tests/programs`, `wfgrep.wf` included | 20287, 9, 0, 0 |
| Firn | 30746, 0, 0, 0 |
| Halo | 19953, 0, 0, 0 |
| Snowghost | 50923, 44, 0, 0 |

The one at level 3 is the same case. In an earlier count (run 51505071516,
commit 320443f96) nested join choices would prove `move_results` in Firn and
Halo as before, and one relation in each of two
cases that came with main 96b61c460, `state4-neg-a-payload-below-a-joined-count` and
`state4-neg-a-payload-below-another-field-read-back`. The ledger's target for
both is a rejection, which they get.

No elimination that began with 50 inequalities or more grew beyond its own
number; the most held at once was 212 (run 51505071516).

### Work

One judgment of each function's fact sources and permission, both sides in run
51709042114 over the same programs and cases: main is the compiler of commit
9b3946593, built that of commit c88040c6b. The ceiling cases and `wfgrep.wf`
are left out, since an earlier main did not finish the two-round ones in
3000 s.

| Target | Main: calls, literals | Built |
| --- | --- | --- |
| conformance | 97401, 4021930 | 109105, 1788016 |
| draft cases and ledger | 146239, 6661174 | 128295, 2044174 |
| `tests/programs` | 40092, 926959 | 33441, 537029 |
| Firn | 75602, 6580014 | 45792, 460382 |
| Halo | 41558, 2956724 | 30514, 324851 |
| Snowghost | 128339, 8286132 | 113001, 2406061 |

Without the judgment of permission, conformance makes 38844 calls on main and
41328 built, and every other target fewer than on main.

The answers of 14636 units, each a function's sources or a program's
permission, are the same as on main but for four functions' goals. The built
rule proves one or two goals more in `mark` of
`range5-pos-children-fresh-values`, which both suites hold, in
`der1-pos-a-guarded-range-fact-after-one-arm-writes` and in
`der1-pos-a-routed-postcondition-of-each-variant`. It leaves open the one goal of
`der1-neg-four-distinct-values-in-three-need-a-third-trial`, written to be
rejected at two levels. No answer about whether two steps meet differs.

Calls grow on the conformance cases, by 12%, and literals fall everywhere.
The growth is in `cascade` of two cases, which both suites hold, where the
judgment of permission judges its obligations again:

| Case | Sources, main -> built | Permission |
| --- | --- | --- |
| `range5-pos-level-cascade` | 1936 -> 5814 | 4295 -> 11941 |
| `range5-neg-parent-read-without-depth` | 1880 -> 5730 | 4245 -> 11700 |

Without these two cases' units conformance makes fewer calls than main. In the
first most of it is one goal (run 51383599938): the trials ask each of its 96
open items at the root, and those of each trial again, before a case is left
alone, where main followed one path of splits and jumped back. Snowghost's
`level_index`, two functions, has the same shape: 3845 calls on main and 10016
built for the two together. Smaller growth in calls is in the permission of
`par1-pos-outer-certificate-rests-on-an-inner-loops-invariant` (1059, 1940), of
`par3-pos-an-inner-invariant-separates-outer-iterations` (714, 2249) and of
`range1-pos-aggregate-symbolic-array` (239, 757).

The overseer accepted this growth for the owner on 2026-12-23, when it was 8% on
conformance and on the draft cases, before permission judged the obligations
again: the calls come from the rule, which tries each open item, the literals
read fall, and no suite takes longer.

The targets take no longer. On one machine, alternating the two builds four
times (run 51388474564, commit 1e0efca53, before the last change of the
settling), the medians were 38.7 s on main and 38.6 s built for conformance,
31.9 s and 31.6 s for the draft's cases, 6.8 s and 6.7 s for the programs, the
check of each program with the current checker included.
