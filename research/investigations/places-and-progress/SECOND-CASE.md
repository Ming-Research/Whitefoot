# The second whole program in Lean: research

[Overview](DESIGN.md) · [The first concurrent case](FIRST-CASE.md) · [The first overlap case](OVERLAP-CASE.md)

This record belongs to item #1222. The item asks for a second whole program
with one strand, with a loop, array subscripts, a reference and a call with a
requirement. It is carried from the acceptance judgment through the machine
to its top-level conclusions, as [FIRST-CASE.md](FIRST-CASE.md) did for the
first concurrent program. Its point is to try the interfaces between part L4
(ownership, chapter 7) and part L8 (the state table, chapter 11) on one
program. The research was done on 2026-12-15 against main `863a62d5e`,
after #494 merged (PR787). Each line says whether it was run in CI, read from
the source, or inferred.

## What the two parts give each other today

Read from the source unless marked.

1. **Ownership asks questions that nothing answers from a state.** Part L4's
   judgment asks the state questions (`Query`: two captured values distinct
   or ordered, an index below or at most a base's `len`, a variant, two
   places apart; `proof/Whitefoot/Places.lean`). It reads the answers as a
   parameter, `pr : Nat → Nat → Query Ty → Bool`. Every statement about runs
   takes `ProvesHolds` (`Realizes.lean`): each answer `pr` gives at a frame's
   node holds in the store. Its doc says parts L8 and L9 discharge it. No
   definition or theorem on main builds `pr` or `ProvesHolds` from part L8's
   states; `ProvesHolds` appears only as a premise (`RunPremises`,
   `OwnProofs/Interface.lean`). `NoHoleObserved` (`OwnStatements.lean`)
   reads the subscript bound through `pr` (`boundedIn`), so it is exactly
   where the two parts meet.
2. **The state table owes no subscript bound and checks no requirement at a
   call.** Part L8's obligations (`Obligation`, `Contract.lean`) have no form
   for an index bound or an operation's domain; the bound exists only as
   L4's `Query.ltLen`/`leLen`. At a call, `callContinuation`
   (`StateCall.lean`) adds the callee's postconditions to the caller's
   state, and the callee's entry state assumes its requirements
   (`StateSources.lean`). Nothing walks a source's symbolic code and checks
   that each call's requirement is derived in the caller's state:
   `owedAtCall` is used only in part L7's statements (`OwedInstancesHold`,
   proved, and `RelSubstitution.lean`).
3. **Part L7 already has the interface shape a bridge can reuse.**
   `Derivation σ` (`Contract.lean`) is a derivation with its states,
   `derives` and `models`. `DerivationSound` says a derived obligation holds
   in every frame the state models. `OwedInstancesHold` (L7, proved) carries
   a derived requirement from the caller's state to the callee's entry
   frame.
4. **Chapter 7's bodies are hand transcriptions.** `Body`
   (`Ownership.lean`) has no requirement, no loop invariant, and no
   comparison or arithmetic: a source is a leaf or an aggregate of leaves
   (`Src`, `Ownership.lean:42-44`). The fixtures' lowering writes a leaf's
   value or an aggregate of its operands' values (`srcValue`,
   `Fixtures/Lowering.lean:351`), lays values out by its own type table
   (`cells`, `Fixtures/Lowering.lean:137`), and takes `pr` from a list of
   facts per function that ignores the node (`Lowered.pr`). Its loops end
   on a `bool` binding set to a literal, or through a patched row
   (`Fixtures/OwnershipTesting.lean:760-772`).
   `lake exe runs` compares a transcription's verdict with the manifest, not
   its bodies with the source (`Runs.lean`, `checkOwnershipCases`).
5. **No code is proved to realize a program.** No theorem on main states
   `RealizesProgram` of a concrete code (grep of `proof/`). Item #1224 is
   proving it, in progress, for `OwnFixture.firstAtomic`, the first case
   transcribed by hand and run through the fixtures' lowering. Its walk with
   the realization test is split into 102 subtree theorems, about 124 s of
   kernel time for 4765 machines (#1224's plan, run 49685903553). Item #1221
   found that the construct table's code meets the relation for no program,
   for reasons unrelated to concurrency (observation O4231); item #1225 owns
   that, not started.
6. **The state table's symbolic code of a source** (`srcCode`,
   `StateSourceCode.lean`) gives no edge past a form it does not read. Per a
   read-only survey, it does not read range formation (a subscript with
   `range_tail`), a measure such as `xs^.len`, or a named constant, and
   reads a subscript through a reference only for a reference parameter or
   an atomic binding (`StateSource.lean`, `StateSources.lean`).

## Candidate programs

A temporary probe (`proof/Fixtures/Tmp1222Probe.lean`, commit `f833533e1`,
`proof` check of fast workflow run 49699234633, then removed) did three
things for each candidate:
- judged its bytes with the model's syntax judgment;
- ran its one execution on the construct rows under the provisional
  parameters (`Fixtures/Provisional.lean`);
- counted the points of part L8's symbolic code under the fragment's setting
  (`Fixtures/SourceStates.lean`), and how many of them get a state.

| Candidate | Derived | The rows' run | Symbolic points, with a state |
| --- | --- | --- | --- |
| [ipv4_checksum.wf](../../../tests/programs/ipv4_checksum.wf) | yes | stops at once, `main [0]`: "the name ipv4_header is not in scope" (a named constant) | 4, 4 |
| [heap_run.wf](../../../tests/programs/heap_run.wf) | yes | stops at once, `main [0]`: "the callee box_slots_new is outside the provisional resolution" | 4, 4 |
| [grayscale_pixels.wf](../../../tests/programs/grayscale_pixels.wf) | yes | 1 step, then `main [1]`: "a run of elements waits for part L4" (range formation) | 17, 17 |
| W2: the written program below, with the array passed as a range reference | yes | 1 step, then `main [1]`: the same range formation | 5, 5 |
| W: the written program below | yes | 44 steps, ends with status 0 | 20, 20 |

Some symbolic counts are low because the symbolic code stops at the first
form it does not read: ipv4_checksum gets 4 points and W2 gets 5.

Every program under `tests/programs/` that writes a `requires` was checked
(grep). Every one also uses a prelude window, a range reference, a host
module, a shared object or a named constant. The only one with none of the
first four is grayscale_pixels.wf, and it forms ranges from a named constant.

W, written for this item:

```
alias ExitStatus = std::process::ExitStatus;
alias exit_status = std::process::exit_status;

fn fill(values: &Array<u64, 4>, count: u64, base: u64) -> result: unit writes(values) contract {
  requires count <= 4_u64;
} {
  for (i in 0_u64..count) {
    let v = base +wrap i;
    set values^[i] = v;
  }
  return unit;
}

fn total(values: &Array<u64, 4>) -> sum: u64 reads(values) {
  let sum = 0_u64;
  for (i in 0_u64..4_u64) {
    let v = values^[i];
    set sum = sum +wrap v;
  }
  return sum;
}

fn main() -> status: ExitStatus pure {
  let values = array_filled::<u64, 4>(value: 0_u64);
  fill(values: &values, count: 4_u64, base: 3_u64);
  let sum = total(values: &values);
  if sum == 18_u64 {
    return exit_status(code: 0_u8);
  }
  return exit_status(code: 1_u8);
}
```

The subscript in `fill` is in bounds only through the requirement: `i < count`
from the loop, `count <= 4` from the requirement, and `len == 4` from the
type. So the subscript bound part L4 asks for needs part L8's state at the
callee's entry, and part L8 needs the requirement checked at the call site
(`4 <= 4`). The one stand-in it needs is the prelude's `array_filled`, which
the provisional rows already give as an operation (owner #766). Fast run
49706028297 on `20f40ea1a` passed the new conformance case
`op4-pos-subscript-bound-by-caller-requirement`. The compiler accepted W
and its native execution exited with status 0. The extra build and run
exercise a bound that needs both a caller's proof and a loop edge in a
callee that writes through a reference.

What a real program would first need, in each of three readings (inferred
from the probe and from the survey above):

| | ipv4_checksum.wf | heap_run.wf |
| --- | --- | --- |
| Rows | named constants in scope; range formation; `.len` through a range reference; `slots_new`, `place_back` | `box_slots_new`, `place_back`; the field `.inner` |
| State table | constants, range formation, measures | fields and measures |
| Chapter 7 lowering | a measure through a range | heap release of a box |

## Cost of the walks

Inferred:
- The first case's walk passed 2595 machines.
- The overlap case's walks passed 11 and 46.
- W's one execution under the empty environment takes 44 steps (run above).
  A single strand gives one machine per step.
- #1224 measured about 24 ms of kernel time per machine for the realization
  test (3764 ms on a subtree of 154 machines). At that rate, a walk of W's
  lowered code with the realization test takes a few seconds, far under the
  first case's.

None of this is measured. The first proof part times its walks before it
relies on them.

## Design

**One source, three readings.**
- The construct rows' code (`SourceCodeK`) runs it.
- Part L8's symbolic code gives its states.
- A chapter 7 transcription with its own lowered code is what part L4
  judges and what `RealizesProgram` can be proved of, as for the first case
  (decision `l4-first-concurrent-instance-is-a-hand-transcription`).

The rows' code cannot carry the ownership statements until #1225, so W has
two codes. The rows and states read the same tree. The transcription is
written by hand from it. The native runs compare the sum and exit status.
Part 3 is to prove that the states cover the rows' arrivals. Coverage of
the lowered transcription belongs to part 4 and needs a common array layout.

**How the transcription gets its values.** Chapter 7 has no operation, so a
transcribed `let v = base +wrap i` reads its operands and writes its result
with no sum. As lowered, W's loops would not end and its stores would not
hold what part L8's facts say. So each computing node does two things:
1. It lists its operands as an aggregate's parts. The analysis then sees
   their reads (`References.lean:179`).
2. The lowered code's row at that node is patched with `patchRow f id`
   (`Fixtures/Lowering.lean:239`). Here `f` turns the aggregate it writes
   into the operation's value.

W has nine such nodes. Each loop tests once on entry and once on the
backedge. The other five compute the two increments, the two sums and
`sum == 18`. Where the patch leaves the accesses alone, `stepActs` judges
the patched row as it judges the unpatched one, since it compares accesses
and control, not values. `stepLeaves` adds that every value written fits its
type (`fitsAfter`, `Realizes.lean:2118`). The realization relation does
not check the arithmetic. Part 1 compares the sum with 18 on both runs
and changes one addition to check that a wrong result changes the status.

Two other ways were weighed:
- **An operation parameter on `Lowered`.** It reads more plainly. But it
  changes the lowering's row functions and their proofs in
  `Fixtures/LoweringWalks.lean`, which #1224 is changing.
- **An operation source in chapter 7's `Src`.** It changes a library type
  that every block of part L4 matches on.

Patched rows have one more cost. `lowering_creationsWalkTheirType` assumes
no patch, so part 4 needs either its form for value-only patches or a
direct proof, since W shares nothing.

The lowering lays values out by its own `cells`. The library cannot import
fixtures, so W's statements take a library table, `secondCaseCells`, for
`u64`, `bool`, `unit`, the status and the array. A native guard shows that
each function's analysis is the same under both tables and under both
`pr`s, the lowering's list of facts and the bridge's.

**The bridge.**
- `pr` at a node is part L7's `Derivation.derives` of the obligation the
  question translates to, in part L8's state at the point the node maps to.
- `ProvesHolds` follows from three things: part L8's coverage at that point,
  which gives the derivation's `models`; `DerivationSound`; and the
  translation's agreement with `Query.holds` under the run's valuation.

The translation from a question to an obligation is by rule, with no
per-node map:
- a captured symbol becomes the source name of the binding `Body.syms`
  names, turned back through the state's `names`;
- a resolved place becomes its root and steps.

Whether an obligation that holds gives a question that holds is
`QueryAgrees`, a premise. It is checked natively at each machine of the
lowered code, in both directions, over the questions in the lowering's
list of facts. It has no meaning on the rows' code, whose points map to no
chapter 7 node, so that code is checked for coverage only.

**The state table's acceptance over a source.** A decider walks the
symbolic code and checks each call's `owedAtCall` in the caller's state with
part L7's `firstUnderived`.

**The two proof goals.**
- By a kernel walk of the rows' code: no stuck strand or race, every end
  status 0, every arrival covered.
- By composition: for any code that realizes W's transcription and whose
  arrivals the states cover, the named statements of part L4
  (`NoHoleObserved`, `ConsumedNotReused`, `ValidReferenceExists`) and the
  bridge give W's ownership conclusions. The intended instance is the
  lowered code. The gaps below prevent applying this statement today.

**Stand-ins in part 1.** Source positions are in brackets. In a node
pair the first number names the function, 0 for `main`, 1 for `fill`
and 2 for `total`. Owners give the parts or items that supply these inputs.

| Stand-in | Rule and use | Owner |
| --- | --- | --- |
| `secondCaseParams.callee`, `secondCaseDeclared` | MOD-4, FN-1. Resolve aliases and the names used by `main`. The source declarations supply contracts through L7's reader. | L13, L6, #762 |
| `arrayFilledRow`, `cZeros` | PRE-1, appendix A, WIN-1. At `main [0]` the provisional row builds a flat array of four zeros. Node (0, 0) uses the storage below. | #766, L4 |
| `secondCaseParams.operation`, `exitStatusValue` | HOST-1, appendix B. Both returns of `main` construct the status from a byte. The other operations use L5's table with canonical NaNs. | Host interface, #762 |
| `secondCaseParams.release`, `step`, `outcome` | STOR-3, TYPE-2, ERR-3. No scope exit has release work, checked for the array at `main [3]`. No field or propagation occurs. | L4, L6, #762 |
| `secondCaseTyping`, `secondCaseStateParams` | TYPE-5, TYPE-12, WAIT-3. Declarations and initializers give parameter, result, binding and expression types throughout W. Chapter 12 sees no starts or atomic statements. | L3, #762 |
| `secondCaseRelSetting`, `secondCaseCells` | TYPE-12, WIN-1. The state reads integer ranges and flat arrays with type-fixed length. The ownership analysis and realization checks use the fixture's cell rows for every binding. | L3, #762 |
| `secondCaseStateSetting` | EFF-1, STATE-6. At `main [1]` the write covers the whole referent. At `main [2]` the row only reads it. Each function forms one component. There are no carried clauses or written invariants. | L6, L11, #762 |
| `Whitefoot/IntervalTheory.lean` | DER-1. One provisional derivation computes the states and answers the call and both subscript obligations. | L9, #1205 |
| `secondCaseProg`, `secondCasePointOf` | GRAM-13, OWN-7. Hand transcription and source position for each node. `localName` keeps hidden loop captures out of the machine's reserved names. | #762, #1225 |
| `secondCaseFacts` | OP-4, OWN-7. The lowering lists both the written and resolved bases for the questions at (1, 3) and (2, 3). | #762, #1225 |
| `secondCasePatches` | OP-17, GRAM-13. Equality at (0, 3), loop tests at (1, 0), (1, 5), (2, 1), (2, 6), sums at (1, 2), (2, 4), increments at (1, 4), (2, 5). | #762, #1225 |

## Parts L4 and L7/L8 lay an array out differently

The implementation of part 1 found this; it was confirmed by reading, and no
run has shown it yet.

The model uses two layouts for an array's elements:
- **WIN-1's storage layout.** Parts L4 and L5 put the elements under part
  `Layout.slots` (3), beside the `len`, `cap` and `head` words
  (`TypeCells.lean:76-90`, marked WIN-1).
  - A subscript resolves to `q.below [Layout.slots, slot]`
    (`Places.lean:563`).
  - Part L5's window rows take a layout per type, the machine's being
    `[Layout.slots]` (`OpLayout.lean:40-49`).
  - The fixtures' lowering builds arrays as such storage
    (`Fixtures/OwnershipCases.lean:63`).
- **A flat value.** Parts L7 and L8 select element `z` as one part, the
  index `RelSetting.slot` gives (`RelSetting.lean:79`, `RelMeaning.lean:223`,
  `State.lean:229`). The construct rows' subscript appends `[i]` to the path
  (`Rows.lean:891`). `array_filled`'s row builds a flat aggregate.

So:
- the rows' code of W runs, and part L8's states can cover it;
- a code that realizes W's transcription, whose accesses part L4 judges at
  `[3, i]`, holds a storage that part L8's flat contents cannot cover.

`SecondCaseOwnership`'s premises, realization and coverage of the same
code, therefore hold of no code today. No one setting repairs this, since
`slot` gives one index and cannot name `[3, i]`. This is a gap between the
interfaces of chapters 7 and 11 that W exists to find. Repairing it changes:
- `slot`, into a path, as part L5's layouts are;
- or the storage layout of an array of constant length;

and with either, the rows' subscript and `array_filled`. That is an item of
its own. Part 1 writes the statement and records that it has no instance
until then. Part 4 waits for that item as well as #1224.

## Part 1: the probe of the lowered transcription

Written before the probe ran. The transcription is
`proof/Whitefoot/SecondCaseBodies.lean`, and its lowering with the value
patches is in `proof/Fixtures/SecondCase.lean`. One `proof` check runs:
- `accepted` under the facts list and under part L8's answers;
- `checkRun` of the lowered code under `secondCaseCells`: its findings and
  its final status;
- the comparison of each function's analysis under the two tables and the
  two `pr`s.

The criterion:
- **Go on:** no finding, and status 0.
- **Fix and run again:** a finding caused by a binder name, a patch
  function or a missing fact.
- **Stop and return to the owner with the numbers:** the analysis or
  `stepRealizes` refuses the aggregate form of an operation, or a patched
  value does not fit its type. The option is then an operation source in
  chapter 7's `Src`.

### Results of the probe

The criterion above was committed in `a47b14c8f`. In fast run
[49711620716](https://github.com/Ming-Research/Whitefoot/actions/runs/49711620716)
on `7c398beb8`, both judgments accepted, the analyses agreed and the
lowered run ended with status 0 and no finding. The value patches passed
the criterion. Three other checks exposed problems. The hidden names
used a reserved prefix, the written path through the reference lacked a
translation and the rows' coverage check found wrong contents after all
four indexed writes and after the calls.

Fast run
[49713629799](https://github.com/Ming-Research/Whitefoot/actions/runs/49713629799)
on `a7cc66ba8` repeated the probe after the following changes.

- The transcription gives the hidden captures local names. The translation
  reads the written dereference as well as the resolved parameter root.
  `fixedLen` reads the unconditional equality for the result of a type's
  Measures cell, using a fresh term and no sample array. Here it gives 4.
- The state uses the same captured offset in the indexed write and the
  place it updates. The arrival lists a call's new version of a directly
  borrowed root. The monitor reads the result of the returning row.

The rows' run passed coverage. Both runs gave `sum = 18` and status 0.
The lowered run again had no finding. Both analyses agreed on inputs,
outputs and rejections for all three functions. The questions on both
forms of the base agreed with their translations in both directions at
all eight visits to the subscript nodes. This compares scalar reads and
does not test coverage of the lowered code. The fragment monitor kept
its recorded totals. The build still failed four guards in
`Fixtures/SecondCase.lean`, at lines 255, 256, 261 and 324.

| Control | Observations in the two runs |
| --- | --- |
| 1. Delete the requirement | Both runs lost the bound at `fill` node 3 and retained it at `total` node 3. L4 still accepted and gave no rejection at the write. |
| 2. Answer no to every question | L4 still accepted in both runs. |
| 3. Pass 5 | The flipped expectations of no rejection and an ordinary end failed in 49711620716. In 49713629799 the only rejection named requirement 0 at `[1].0 call`. The rows stopped writing element 4 at `fill [0, 0, 1]`. |
| 4. Delete the entry fact | In 49713629799 the first arrival at `fill` had three facts before deletion and two after. Both checks had zero problems. In a separate probe changing the bound to 3, the expectation of no problems failed in 49711620716. Run 49713629799 located the false fact at `fill [0]`, phase 0, entry requirement 0. |
| 5. Add one extra in `fill` | The expectations of 18 and status 0 both failed in 49711620716. The guards for 22 and status 1 passed in 49713629799. |
| 6. Drop one bound for `fill` from the list | The first run dropped the resolved form and the second dropped the written form. Both still found equal L4 analyses. |

### What the statements cover

Part 1 adds `SecondCaseParses` for the literal bytes and tree and
`SecondCaseAccepted` for parsing, GIVE-1, the chapter 12 views, ownership
and call requirements. The separate `SecondCaseRequirementNeeded` states
that L4 refuses the variant in control 1. The two runs contradict this
statement as written. Reading `References.lean` explains controls 1, 2
and 6. The ownership pass checks validity and liveness on an ordinary
read or assignment. It does not ask for that access's OP-4 bound.
`NoHoleObserved` takes `boundedIn` as a separate premise. L5 has the
subscript judgment in `OpJudgments.lean` (`judgeOp4`).

`SecondCaseSafe`, `SecondCaseEnds` and `SecondCaseCovered` quantify over
environments for the construct rows. Removing one entry from `State.facts`
while leaving the state otherwise intact preserves coverage. In
`State.lean`, `FactsHold` asks for each remaining fact, and `evalAll` reads
the nodes independently of the fact list. Only the changed bound in the
second probe of control 4 makes the actual count of 4 contradict a fact.

`ProvesHoldsOfCover` and `SecondCaseOwnership` are conditional. The
array layout is one impediment to their intended application. There is a
second issue in the soundness premise, inferred from the definitions.
For any covered arrival, the same valuation witnesses `Models` of a frame
with the arrival's stores and history and empty roots and bound names.
`ModelsUnder` checks only the roots the frame lists. The proof of
`contradictoryHasNoArrival` in `StateStatements.lean` uses precisely this
frame. At the write in `fill`, the derivation answers yes to the
obligation with no premises and goal `i < 4`. In the empty frame,
`evalVal` cannot find `i` and W's setting supplies no constant.
`Holds` therefore fails (`RelMeaning.lean`). `DerivationSound` in
`Contract.lean` requires the obligation in every modeled frame, including
that one. A derivation giving this answer at a covered state cannot meet
the premise, even if the layouts agree.

The lowered point map also needs review before a coverage proof. This
follows from reading `secondCaseNodePos` and the counted loop in
`Rows.lean`. Node 5 of `total` follows the addition to `sum`. It maps
to the start of the loop at `[1]`, phase 0, where `sum` still has its
initial value. The rows use phase 3 for the advance and phase 2 for the
header. In addition, the transcription splits scope exit from return.
Its return nodes can have already released bindings at a source point
whose state still names them. The scalar comparisons at the two
subscript nodes exercise neither situation.

## The split

1. **The program, its readings, the interfaces and the statements.**
   - W in the corpus;
   - the three readings;
   - the bridge and the state table's acceptance over a source;
   - every statement as an open row of `theorems.txt` with a native run;
   - the stand-ins listed.
2. **Acceptance.** The kernel evaluates:
   - the parse and GIVE-1;
   - chapter 12's views;
   - part L4's `accepted` under the bridge's `pr`;
   - the state table's acceptance.

   A control without the requirement must be refused.
3. **The rows' code.** One kernel walk gives safety, the end with status 0,
   and coverage of every arrival.
4. **The lowered transcription.** It waits for #1224's bridge and the
   array layout repair.
   - its `RealizesProgram`, by a walk;
   - coverage of its arrivals;
   - `ProvesHolds`, both by the walk and through the bridge;
   - the composed ownership statement applied to it.

After the four parts, W's conclusions are proved on main. Its ownership
conclusions are proved from named premises: the general statements of part
L4, the soundness of the derivation that replaces the stand-in (#1205), and
typing (#762). Part 4 proves the bridge's own statement, which is logic over
definitions already on main. The release rule of 12-15 lets the items that
prove the named statements start.

## What the owner chose

On 2026-12-16 the architect answered this item's questions for the
owner with the recommended options.

- **The program.** Question `program`, option 1: W, written for this item
  and added to the corpus. The real candidates are refused because the model
  stops on each at its first or second statement (the probe above). Range
  references, named constants, prelude windows and heap release are left to
  the third whole program.
- **The split.** Question `split`, option 1: the four parts above, joined
  only by their statements.
  - This item does part 1.
  - Parts 2 and 3 run in parallel once it merges.
  - Part 4 also waits for #1224.
  - Part 4 states W's ownership conclusions of the lowered transcription.
    That code and the rows' code are tied only by the coverage of both
    codes' arrivals and by the same end. They become one code once #1225
    makes the construct table's code meet the realization relation.
- **The array layout.** Question `layout`, option 1. Part 1 records the
  conditional ownership statement. A separate item brings the rows,
  `array_filled` and the element selections in L7 and L8 to one layout.
  Part 4 also waits for that item.
