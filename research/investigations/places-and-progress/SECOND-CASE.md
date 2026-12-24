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

## What the two parts gave each other at `863a62d5e`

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
   call.** Part L8's obligations (`Obligation`, `Contract.lean`) have no
   dedicated form for an index bound. L5's `boundsObligation` gives the
   comparison and L4's `boundedIn` asks for it as `Query.ltLen` at an
   index step. At a call, `callContinuation`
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
type. The OP-4 judgment needs the fact from the callee's entry in part L8's
state at the write. Part L8 needs the requirement checked at the call site
(`4 <= 4`). The one stand-in it needs is the rows' resolution of the
prelude's `array_filled` by name as a value operation, whose value is the
prelude model's `Prelude.arrayFilled`. Fast run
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
  judges and what `RealizesProgram` is proved of, as it was for the first
  case when this was designed. The first case's proof has since moved to the
  code the construct table gives
  (decision `l4-first-concurrent-instance-is-the-generated-code`).

No theorem says that W's rows realize its bodies (#1225), so W has two codes. The rows and states read the same tree. The transcription is
written by hand from it. The native runs compare the sum and exit status.
Part 3 proves that the states cover the rows' arrivals. Part 4 proves
coverage for the lowered transcription. Both codes use the array layout
from #1358.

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
no patch. Part 4 checks directly that no running row creates a shared object.

The lowering lays values out by its own `cells`. The library cannot import
fixtures, so W's statements take a library table, `secondCaseCells`, for
`u64`, `bool`, `unit`, the status and the array. A native guard shows that
each function's analysis is the same under both tables and under both
`pr`s, the lowering's list of facts and the bridge's.

**The bridge.** Each bound the transcription
needs is translated and derived in the state at the access. The run
statement needs coverage of the actual arrival, soundness of the answers
on its named frame and agreement of the translation with `Query.holds`
under the run's valuation. The scope of each premise matters, as the
[composition below](#composition-after-the-probes) shows.

The translation from a question to an obligation is by rule, with no
per-node map:
- a symbol formed in the first event becomes the source name of the
  binding `Body.syms` names, read through the state's `names`. The state
  cannot supply an earlier capture from the current binding.
- a resolved place becomes its root and steps.

The native comparison at the two lowered subscript nodes checks agreement
in both directions. The construct rows have no map to chapter 7 nodes.
Their own check is coverage.

**The state table's acceptance over a source.** The source check first
checks incoming control flow, matches calls against the symbolic code's
calls and checks the formation of the arguments. The decider walks the
ordinary calls' continuations and the starts of `spawn` and checks each
call's `owedAtCall` in the caller's state with part L7's `firstUnderived`.

**The two proof goals.**
- By a kernel walk of the rows' code: no stuck strand or race, every end
  status 0, every arrival covered.
- By composition: for any code that realizes W's transcription and whose
  arrivals the states cover, the named statements of part L4
  (`NoHoleObserved`, `ConsumedNotReused`, `ValidReferenceExists`) and the
  bridge give W's ownership conclusions. Part 4 supplies the lowered
  code as the instance.

**Stand-ins in part 1.** Source positions are in brackets. In a node
pair the first number names the function, 0 for `main`, 1 for `fill`
and 2 for `total`. Owners give the parts or items that supply these inputs.

| Stand-in | Rule and use | Owner |
| --- | --- | --- |
| `secondCaseParams.callee`, `secondCaseDeclared` | MOD-4, FN-1. Resolve aliases and the names used by `main`. The source declarations supply contracts through L7's reader. | L13, L6, #762 |
| `arrayFilledRow`, `cZeros` | PRE-1, appendix A, WIN-1. The row at `main [0]` and node (0, 0) both build four zeros with the prelude model's `Prelude.arrayFilled`. The rows reach `array_filled` by name as a value operation, not through its supplied entry. | L13, L4, #762 |
| `secondCaseParams.operation`, `exitStatusValue` | HOST-1, appendix B. Both returns of `main` construct the status from a byte. The other operations use L5's table with canonical NaNs. | Host interface, #762 |
| `secondCaseParams.release`, `step`, `outcome` | STOR-3, TYPE-2, ERR-3. No scope exit has release work, checked for the array at `main [3]`. No field or propagation occurs. | L4, L6, #762 |
| `secondCaseTyping`, `secondCaseStateParams` | TYPE-5, TYPE-12, WAIT-3. Declarations and initializers give parameter, result, binding and expression types throughout W. Chapter 12 sees no starts or atomic statements. | L3, #762 |
| `secondCaseRelSetting`, `secondCaseCells`, `secondCaseParams.subscript` | TYPE-12, WIN-1. An array's type fixes its length. The rows and ownership cells use the same direct subscript. State and relation reads use the machine slot path. | L3, #762 |
| `secondCaseStateSetting` | EFF-1, STATE-6. At `main [1]` the write covers the whole referent. At `main [2]` the row only reads it. Each function forms one component. There are no carried clauses or written invariants. | L6, L11, #762 |
| `Whitefoot/IntervalTheory.lean` | DER-1. One provisional derivation computes the states and answers the call and both subscript obligations. | L9, #1205 |
| `secondCaseProg`, `secondCasePointOf` | GRAM-13, OWN-7. Hand transcription and source position for each node. `localName` keeps hidden loop captures out of the machine's reserved names. | #762, #1225 |
| `secondCaseFacts` | OP-4, OWN-7. The lowering lists both the written and resolved bases for the questions at (1, 3) and (2, 3). | #762, #1225 |
| `secondCasePatches` | OP-17, GRAM-13. Equality at (0, 3), loop tests at (1, 0), (1, 5), (2, 1), (2, 6), sums at (1, 2), (2, 4), increments at (1, 4), (2, 5). | #762, #1225 |

## One array layout for the three readings

Inspection at `8b9a85d17` found a mismatch. Part L4 selected
`[Layout.slots, i]` in `Places.lean:563`, with the slots beside the
`len`, `cap` and `head` words. The construct rows used `[i]`
(`Rows.lean:891`), as did L7 and L8 (`RelMeaning.lean:223`,
`State.lean:229`). This prevented the states from describing the intended
lowered execution after the first array binding. It implied nothing about
code that stops before reaching that binding.

Item #1358, merged in `6fcc83c08`, supplied the common representation.
`Value.lean` defines `Owned.fullArray` and `Owned.arraySlots`. For W,
`withSlot` in `Rows.lean` and the ownership cells take the direct
physical slot. The state and relation settings select the
same element under `Layout.slots`. The fixture uses a two-element array
to distinguish its length from the four outer parts of the machine value,
and checks that a flat aggregate of four integers fails the array type
check. The shared layout alone does not establish `RunningCovered`.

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
| 1. Delete the requirement | Both runs lost the resolved bound at `fill` node 3 and retained it at `total` node 3. In 49713629799 the written form gave the same results. L4 still accepted and gave no rejection at the write. |
| 2. Answer no to every question | L4 still accepted in both runs. |
| 3. Pass 5 | The flipped expectations of no rejection and an ordinary end failed in 49711620716. In 49713629799 the only rejection named requirement 0 at `[1].0 call`. The rows stopped writing element 4 at `fill [0, 0, 1]`. |
| 4. Delete the entry fact | In 49713629799 the first arrival at `fill` had three facts before deletion and two after. Both checks had zero problems. In a separate probe changing the bound to 3, the expectation of no problems failed in 49711620716. Run 49713629799 located the false fact at `fill [0]`, phase 0, entry requirement 0. |
| 5. Add one extra in `fill` | The expectations of 18 and status 0 both failed in 49711620716. The guards for 22 and status 1 passed in 49713629799. |
| 6. Drop one bound for `fill` from the list | The first run dropped the resolved form and the second dropped the written form. Both still found equal L4 analyses. |

### What the statements cover

At `a7cc66ba8`, part 1 added `SecondCaseParses` for the literal bytes and tree and
`SecondCaseAccepted` for parsing, GIVE-1, the chapter 12 views, ownership
and call requirements. The original `SecondCaseRequirementNeeded` said
that L4 refused the variant in control 1. The two runs contradicted that
statement. Reading `References.lean` explains controls 1, 2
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

`ProvesHoldsOfCover` and `SecondCaseOwnership` are conditional. Besides
the array layout, the old soundness premise posed a problem. At
`a7cc66ba8`, `ModelsUnder` checked only the roots the frame listed.
`contradictoryHasNoArrival` used an empty-root frame for a covered arrival.
At the write in `fill` the derivation gave `i < 4`, but `evalVal` could
not find `i` in that frame. `DerivationSound` in `Contract.lean` required
the obligation to hold there too. The point-frame changes in item 510
and the second case's local premise are described below.

The old lowered point map, `secondCaseNodePos`, also lost an update.
Node 5 of `total` follows the addition to `sum`. It mapped
to the start of the loop at `[1]`, phase 0, where `sum` still has its
initial value. The rows use phase 3 for the advance and phase 2 for the
header. In addition, the transcription splits scope exit from return.
Its return nodes can have already released bindings at a source point
whose state still names them. The scalar comparisons at the two
subscript nodes exercise neither situation.

## Composition after the probes

The observations above led to the following composition. The corrected
statements are in `Whitefoot/SecondCaseStatements.lean`. Part 1 left
them open along with `ProvesHoldsOfCover` in `StateAnswers.lean`.

### What must be accepted

Draft OP-4 gives an assignment target the same logical bound as a read.
In `References.lean`, `Ev.places` includes the target of an assignment and
the operands of an initializer. Walking the indexed prefixes gives two
sites in `secondCaseProg`, the write at (1, 3) and the read at (2, 3).
Both occur in the first event, and the right side of the write copies a
local, so the state on entry supplies both bounds. A projection for later
events would have to account for preceding writes [SET-1].

`IndexUse.project` forms L5's `SubscriptSite` from the base and offset
types in the state and the translated terms. Both spellings must give
`boundsObligation`, and `judgeOp4` receives their answer.
`SecondCaseAccepted` combines parsing, GIVE-1, the chapter 12 views, L4
acceptance, OP-4 and REL-6 at calls. `SecondCaseRequirementNeeded` now
requires the variant to parse and lose only the write's OP-4 proof.

Control 4 keeps the execution with a count of 4 and changes the symbolic
entry requirement to `count <= 3`. The first violation must name the
entry fact at `fill [0]`, phase 0.
Run 49711620716 had other coverage failures, so its empty-problems
guard alone could not isolate this fault. Run 49713629799 identified
the false fact and found no problem on the unchanged execution.

The written prefix is the one `boundedIn` needs for `NoHoleObserved`.
Resolution through the reference parameter gives the second spelling
of the same bound. The fixture compares both spellings independently of
the two ownership analyses. The sites come from the events even if the
fixture loses an answer.
Otherwise control 6 could remove the question as well as its answer.

### Which frame the proof needs

At `a7cc66ba8`, `QueryAgrees` could choose an arbitrary covered arrival.
`ArrivalReading.aligned` reads the execution from its start with
`arrivalRecords` and `arrivalRead`, at the machine's index, for its strand
and activation. `placesAt` resolves roots with the hidden names renamed
and referents at the targets of their references. `RunningCovered`,
`LocalDerivationSound` and `QueryAgrees` use that same arrival. Coverage
is owed even where the node asks no question. For every `RunningFrame`,
`RunningCovered` requires an execution prefix reaching its machine.
`Execution` in `StateCode.lean` used `stepBy`, whereas `Reaches` in
`Interpreter.lean` used `stepAt`, which also admits host steps, and W's
walk established that every reachable running frame had such a prefix.
Since item 1211 `Execution` chains `stepAt` too, so every machine `Reaches`
reaches is the newest of an execution (`execution_of_reaches`).

`ProvesHolds` in `Realizes.lean` quantifies over **every** yes answer.
The eight visits only test a finite set. `secondCasePrIn` limits the
answers to bounds generated at the node, with every yes derived by
`prOfStates`. The fixture's function-wide facts remain independent input.
Showing equal analyses alone cannot transfer a universal statement about
those facts.

For a generated question, local soundness requires that the derived
obligation hold in the named frame whenever the state models that frame.
`ArrivalAt.models_of_covers` supplies the model. This is an instance of
what `DerivationSound` would give. Part 4 proves it on the walk by
evaluating the obligation in the named frame, independently of the
machine's answer. Translation then gives the machine's answer.

The merge of `f04b26040` (item 510) changes `ModelsUnder`. A name with
content must appear in the frame. The empty-root argument above no longer
applies to a covered write with a live `i`. `ArrivalAt.models_of_covers`
now uses `StateProof.coversUnder_models` after identifying every store
entry for a source name with L8's `pointEntry`. For general states,
consumed bindings can still lack content. L8's `DerivesSound` asks for
`frameReads` as well. The second case retains its local obligation checks.
The merge also supplies `SPath.canonical` for captured offsets and checks
the names that `IntervalTheory` reads. At the call, `State.termOf` reads
the integer argument's literal directly from the evaluated value. The
whole write to `values` uses L8's whole `RowRegion` with no path or suffix.

### Caller facts and contract reading

The review regressions in `fdb625361` failed four guards in
[proof run 49727557105](https://github.com/Ming-Research/Whitefoot/actions/runs/49727557105/job/153185633517).
The caller had `n <= 4_u64`. Passing `n` or `&n` to a parameter named
`count` lost the bound. Passing the value also lost it when a later act
changed `n` to 5. The fourth guard found the combined judgment accepting
a variant with an unreadable contract on `total`.

For REL-6, `callArgView` gives each nonliteral argument a temporary
binding to its evaluated value. This lets `State.valuesFor` recover the
same value that the caller's facts name. A reference selects its target
after the argument acts and before the callee's writes. The guards also
require rejection without the caller's bound and for the reference after
the change to 5.

The variant's `requires 5_u64 <= 4_u64;` precedes `ensures unit == unit;`.
The grammar admits the block, but the relation reader cannot read the
unit literal. `secondCaseChecks` checks every declaration before judging
the symbolic code. The guard requires it to name `total` and verifies that
neither the function entry nor the call receives an empty contract.

### Captured endpoints and calls through local references

In [proof run 49768347932](https://github.com/Ming-Research/Whitefoot/actions/runs/49768347932/job/153320434469)
on `7f7dfd1ce`, five guards failed. The state retained the reads of
`i` as 3 and 1, but translating both occurrences through the current
binding proved the old endpoint at most the new one. `rangesApart`
therefore separated [0, 3) and [1, 4), contrary to REF-1 and OWN-7.
Both sources passing `p^` after `let p = &n;` parsed. Neither had any
continuations or rejections, and the combined judgment accepted 5.

`symTerm` now requires the occurrence in the first event's written
operands. Range formation contributes both endpoints. Substituted call
writes contribute none. An older endpoint needs the value it captured,
and a later event needs the acts leading to it. Neither can be inferred
from the node's entering state alone.

In [proof run 49772323329](https://github.com/Ming-Research/Whitefoot/actions/runs/49772323329/job/153333963517)
on `e2d3c19ae`, all five guards passed. The current endpoint still
compared with itself. Both calls to `fill` appeared at `[3].0 call`,
with requirement 0 rejected only for 5. `localReferent` resolves a
whole binding at the borrow's declaration when the reference is never
reassigned. The only failing guard rebound `p` from a binding holding
4 to one holding 5. The projection had no calls and acceptance still
succeeded.

`missingCalls` compares each statement's calls with the calls
`callRejections` checks, which are the ordinary calls' continuations and
the starts of `spawn`, using the caller, source position and callee.
It covers source functions and operations whose declarations require
proofs. Before projection supported reads through rebound references, the
rebinding guard required an incomplete projection naming `fill` at
`main [5]`. That source received no REL-6 verdict.

[Fast proof run 50556573325](https://github.com/Ming-Research/Whitefoot/actions/runs/50556573325/job/155997227557)
on `50fd6cace` checked the rebound-count source through the fixture's
ordinary symbolic projection. The regression expected a `fill`
continuation at `main [5]` and a semantic rejection of requirement 0 at
`[5].0 call`. It found no `fill` continuation and no rejection, and
`missingCalls` identified both `fill` at `main [5]` and the following
`total` at `main [6]`. The call edge requires the acts for every actual
argument. For `p^`, `placeActs` asks `referentAt` for a root, and that
lookup declines any holder assigned anywhere in the function. The
argument therefore has no acts and the call edge is absent, which also
cuts off the following statement. The check of the callee's requirement
has no continuation to visit.

The symbolic argument read now follows the reference value captured at the
read, and uses the current version of its selected root. After a join, one
symbolic value pairs each remaining target's condition with its read. The
valuation supplies one selected read, and the fixture's interval theory
uses the common bounds from the read alternatives for its REL-6 query.
The function still has one call continuation at the source position.

[Fast proof run 50560654352](https://github.com/Ming-Research/Whitefoot/actions/runs/50560654352/job/156010225752)
on `dfd77d52b` passed the rebound-count checks. At `main [5]`, passing
4→5 rejects requirement 0 and 5→4 proves it. Rebinding to a target
holding 4 and storing 5 there before the call reads 5 at `main [6]` and
rejects requirement 0. The call at `relay [5]` reads the selected value
on each of its two live inputs and proves the bound for 2 or 4, while
the variant that can read 5 rejects it. Each case checks that the caller
state exists and that contract and flow diagnostics are empty before
judging the requirement. Removing a continuation from the symbolic
order separately checks the exact occurrence reported by `missingCalls`.

[Fast proof run 50570454884](https://github.com/Ming-Research/Whitefoot/actions/runs/50570454884/job/156040946455)
on `dc8c8e9ca` checked two joined-reference cases. Both had a complete
call projection and rejected requirement 0. The guard `p^ <= 4_u64`
bounded the first read, and the call used a fresh value for the same
read. In the alias case the call already read 2 or 4 on its incoming
edges, and the interval theory could not open the versions produced by
`set q^ = 4_u64`.

Repeated joined reads now share a value when their selectors, versions
and paths agree. Each publishes the type facts at its own point, so a
read after a join can reuse a value first read on one input. For each
target, interval derivation follows a conditional
version when the target determines its input and obtains a written value
at the same path. The fixture checks both calls and the corresponding
rejections after storing 5. Each rejection checks that a bound on
earlier contents supplies no bound on the later read.

[Fast proof run 50572634398](https://github.com/Ming-Research/Whitefoot/actions/runs/50572634398/job/156047863375)
on `43e63eac6` confirmed the same gap for a single unconditional target.
The fully projected call at `main [7]` read 4 after the alias write and
rejected requirement 0. An ordinary read now uses the same version
resolution as a joined read. The fixture checks that writing 4 proves
the requirement and writing 5 loses it at the same call site.

[Fast proof run 50586672629](https://github.com/Ming-Research/Whitefoot/actions/runs/50586672629/job/156091352181)
on `84dc2db8b` found two more lost bounds with a single rebound target.
The call at `relay [8]` read 4 on both incoming edges and rejected
requirement 0. Its read reused the value from one branch, whose type
facts were conditional. A reused read now publishes its type facts at
the point of the later read [STATE-2].

The call at `main [8]` read 4 after a write copied the result of an
earlier read back to the target, and rejected the same requirement. The
interval theory now visits reads in dependency order, so a read of the
new version can use the bound it just derived for the copied value.
Both guards check the full projection, actual argument and requirement.
The controls that read 5 at the same call sites must still reject.

[Fast proof run 50587220562](https://github.com/Ming-Research/Whitefoot/actions/runs/50587220562/job/156093050879)
on `2fc8adbec` passed the fixture guards. Publishing type facts at
ordinary reads that reuse a value raised the state monitor's type-fact
total from 3,507 to 4,872 over its 91 cases. All other monitor totals
agreed with the record. The runner records the new type-fact total and
compares the full list on each run.

[Fast proof run 50590886090](https://github.com/Ming-Research/Whitefoot/actions/runs/50590886090/job/156104362905)
on `bdae1d819` started with the projected `relay` state where `p` can
reach `n` or `m`. It then added symbolic joins that kept the reference
on one edge and copied it on the other. At depths 0, 1 and 3, the old
argument read produced 2, 4 and 16 alternatives for the same two
origins. The extra joins were assembled in Lean since a bare reference
on the right of a rebinding is excluded by TYPE-7.

A by-value read now records each reachable join and its input edges
once. At an arrival, those edges choose the reference's origin, and the
read uses that target's current storage version. Bounds use the
conditions common to all routes to an origin. The regression requires
two alternatives through twelve copy joins, checks both original target
values, and checks the REL-6 rejection when one target holds 5.

### Control flow and the targets of call writes

In [proof run 49778117870](https://github.com/Ming-Research/Whitefoot/actions/runs/49778117870/job/153353980401)
on `a93c7c96d`, six guards failed. All four variants parsed and the
combined check accepted each one. The extra control passing an unchanged
reference parameter's referent also passed.

| Input | What the run showed | What the fixture checks |
| --- | --- | --- |
| A branch rebinds a reference and copies 5 through it into the count. The other branch keeps 4. | The call at `main [5]` was present and passed even though one incoming write was absent. | The complete projection rejects requirement 0. When the last write's outgoing edge is removed, `incompleteFlow` names `main [4, 0, 1]` and `missingCalls` stays empty. |
| The parameter `p` with `p^ <= 4_u64` is rebound to a local holding 5. | The call at `relay [4]` passed with no rejection. | The call at `relay [4]` reads 5 and rejects requirement 0. The unchanged parameter's bound still passes. |
| A call passes a bare reference `p` and writes an element. A second call uses the element as its count. | The first call listed no reference argument and failed `argumentsFormed`. The second call reused the earlier bound. | The formal type selects the argument mode. The first call writes the array's new version and its arrival names the root holding that version. Only the second call loses requirement 0. |
| An owned array is passed to a reference parameter. | `argumentsFormed` failed but acceptance succeeded. | `unformedCalls` identifies `fill` at `main [1]` before requirement checking. |

Every function entry and every destination recorded by the reachable
edges needs a state. Each non-return point needs an outgoing edge and a
test needs both outcomes. These checks cover an input lost before a join,
even when another input still reaches the same call.

The [proof job on `df4b138b8`](https://github.com/Ming-Research/Whitefoot/actions/runs/49782460667/job/153368941393)
passed these controls before integration with #1358.

Further checks in `Fixtures/SecondCase.lean` follow writes through
references to the calls that depend on them.

- For `let p = &a` and `let q = p`, the write through `q` needs the
  contents of `a` on return [REF-1, STATE-3]. `referentAt` follows each
  stable alias in the scope of its initializer. `writesRecorded` checks
  the root and version on every outgoing edge against the targets of
  the evaluated arguments. Removing the record alone must prevent
  acceptance. The source witness can supply an unconditional whole root.
  Other writes that need a different witness leave the projection
  incomplete.
- A call inside a counted loop writes 5 into an element previously
  bounded by 4. The next call, after the loop, needs that bound for
  its count [REL-6]. `continuingReferenceWrites` follows the body's edges
  backwards from the header and collects writes through references
  on paths reaching it [STATE-5]. The second call must
  lose the bound. When the write leads only to a `break`, the header
  must keep its entering version.
- For `p = &n` and `q = p`, the loop calls `fill` with count `n` before
  assigning 5 through `q`. A following `break` leaves the entering
  value 4 available at the call. A following `continue` makes the
  header supply a new version of `n`, so the requirement on the count
  needs a new proof. The fixture compares the versions before the loop,
  at the header and at the call. `SymEdge.referenceWrites` resolves
  the assignment and call targets before the same reachability check.

[Run 49799403284](https://github.com/Ming-Research/Whitefoot/actions/runs/49799403284/job/153427325201)
on `859f838b2` failed six assertions covering the two cases, including
the missing record and reassignment controls. The unchanged alias call
passed acceptance and the path ending in `break` left the header unchanged.
[Run 49799407763](https://github.com/Ming-Research/Whitefoot/actions/runs/49799407763/job/153427348605)
on `b85fc1ee4` passed those assertions. That revision also changed
how ordinary assignments were collected. The state monitor reported
210 header comparisons against 232 recorded.
[Run 49802767514](https://github.com/Ming-Research/Whitefoot/actions/runs/49802767514/job/153438950032)
on `a88c88cb7` restored the recorded totals with the original assignment
collection, which walked the whole body of the loop, so an assignment
that returns or leaves the loop was still listed at the header.

`writesIn` now lists a direct assignment only when an edge from its
statement reaches the loop's next header, by the same backward walk
(`headerReach`) that `continuingReferenceWrites` uses. The resolution of
the assigned place (scope, subscript wildcards, references left to their
edges) is the one it had. The symbolic code has no edge into a `match`
arm, so an assignment in one has no path to follow and is listed at the
header, as before. Probes in `Fixtures/SecondCase.lean` (with
references) and `Runs.lean` (the fragment's setting, on the bytes of
`ent5-pos-break-free-inner-return-kill`) pin the header's writes for an
assignment followed by `return`, by `break` out of an inner loop that the
outer loop survives, by the end of the body, by `continue`, in a counted
loop, and in one arm of a conditional whose other arm leaves. On the
previous collection, [run 50751354133](https://github.com/Ming-Research/Whitefoot/actions/runs/50751354133/job/156608812271)
failed seven of them (the return, the inner `break`, the counted loop
with `return`, the arm that leaves, the call and alias write followed by
`return`, and the conditional with an alias write). The state monitor's totals with the
change are 210 header comparisons against 232, 519 binding comparisons
against 498, 9999993 repeated arrivals against 9999992, 4874 value-type
facts against 4872 and 148 loop-header facts against 149. Counting per
case on the previous collection and on the new one
([run 50752099198](https://github.com/Ming-Research/Whitefoot/actions/runs/50752099198/job/156611137167),
[run 50752095059](https://github.com/Ming-Research/Whitefoot/actions/runs/50752095059/job/156611121582))
shows that three of the 91 cases differ, and no other count differs:

| Case | Header writes before, after | Counts before, after |
| --- | --- | --- |
| `ent5-pos-break-free-inner-return-kill` | `x` at both headers, none | header 3, binding 4; header 0, binding 7: `x` is compared as the `let`'s version at the three arrivals that compared the header's |
| `gram4-pos-nested-ordinary-label-break` | `total_skips` at all three headers, none: its only assignment is followed by `break @outer` | header 66, binding 51, value-type facts 651; header 48, binding 69, facts 657: 18 comparisons of `total_skips` move from header to binding; each of the points `[3]`, `[4]` and `[5]` after the loop holds two more facts (the entry value's two type facts, [run 50753306051](https://github.com/Ming-Research/Whitefoot/actions/runs/50753306051/job/156614971085) against [run 50753308091](https://github.com/Ming-Research/Whitefoot/actions/runs/50753308091/job/156614975114)), and the run visits all three |
| `inv1-pos-break-free-inner-continue-outer` | `x` at the inner header, none: its assignment is followed by `continue @outer` | header 5, repeats 9999992, value-type facts 34, loop-header facts 7; header 4, repeats 9999993, facts 30 and 6: the inner header's state now has the outer header's version of `x`, so one more arrival repeats the roots' contents of the last one decided there, and its one root comparison and five facts are not decided again |

The STATE-1 checks report no failure at any arrival, so the stored
values still agree with the states the model derives.

The rows' run uses the shared `FactsStep` checks and arrival records.
`returnedWitness` supplies the result of the callee's returning row before
the caller's witness advances. This includes the discarded result of
`fill`, which the caller's store does not have to keep.

### Points of the lowered run

The correspondence is by the store **on entry**. The node
numbers come from `SecondCaseBodies.lean`, the phases from `Rows.lean`
and `StateSourceEdges.lean`. Positions without a phase have phase 0.

| Function | Lowered nodes | Source positions in the same order |
| --- | --- | --- |
| `main` | 0, 1, 2, 3, 4 | [0], [1], [2], [3], [3] |
| `main` | 5, 6, 7, 8 | [3, 0, 0], [3, 0, 0] after cleanup, [4], [4] after cleanup |
| `fill` | 0, 1, 2, 3 | [0], [0] phase 2, [0, 0, 0], [0, 0, 1] |
| `fill` | 4, 5, 6, 7 | [0] phase 3, [0] phase 2, [1], [1] after cleanup |
| `total` | 0, 1, 2, 3, 4 | [0], [1], [1] phase 2, [1, 0, 0], [1, 0, 1] |
| `total` | 5, 6, 7, 8 | [1] phase 3, [1] phase 2, [2], [2] after cleanup |

The header receives the new iteration's values once, even when two
lowered nodes use that header. A compiler temporary or a binding still
awaiting cleanup may occupy extra storage. Every root the state names
still has to match. On the edge to a return after a separate scope exit,
`secondCaseStateIn` applies `State.leave` to the roots whose scope ended, as recorded
by the predecessor. It retains facts about prior values. In particular
`total` retains its result. Even a release with no handle work consumes
the value (`edgeReleases` in `Release.lean`, `release` in `Objects.lean`).
The fixture tests the phase, scalar values and surviving names.

### Native checks of the corrected statements

Fast run [49719530784](https://github.com/Ming-Research/Whitefoot/actions/runs/49719530784)
on `d2969d7e1` failed the build at exactly 13 reversed guards in
`Fixtures/SecondCase.lean`. Coverage, the theorem inventory, conformance,
runs and syntax passed. Fast run
[49720746747](https://github.com/Ming-Research/Whitefoot/actions/runs/49720746747)
on `eed4588df` passed the full `proof` check with the expectations restored.
These runs preceded the merge of item 510.

| Reversed lines in `d2969d7e1` | What the restored guards check |
| --- | --- |
| 32, 33 | Every machine passes the stuck-strand and recorded-trace checks below. |
| 315, 318 | The preheader fails the advance check for `total`. Omitting cleanup leaves exited parameters in `fill`'s return state. |
| 365, 366 | With `i` missing and the captured offset set to 4, the two readers agree on false and the obligation fails. A missing activation record fails even at the start. |
| 377, 378 | Control 1 loses exactly the OP-4 target at (1, 3). Ownership, the read and the other checks pass. |
| 385, 386 | Control 2 loses both OP-4 bounds in order, (1, 3) then (2, 3), with the other judgments still passing. |
| 396 | Control 3 fails `noneStuck` on the last count-5 machine at the undefined write, with offset 4. The call owes requirement 0 at `[1].0 call`. |
| 427 | Control 4 finds false entry requirement 0 first at `fill [0]`, phase 0. Every problem names that fact in `fill`, and the original walk has none. |
| 444 | Control 6 finds only the missing written bound at (1, 3), despite equal analyses. |

Control 5's opposite expectations failed in 49711620716 as recorded
above. The altered sum remained 22 with status 1. Both original executions
gave 18 and status 0, and the lowered realization checks had no findings.
The walk read both spellings of `i < 4` at four visits per site with
offsets 0 through 3. Each translated obligation held and agreed with the
machine answer in both directions.

For `SecondCaseSafe` the fixture reuses `secondMachines` from the start
through the terminal machine. It checks `noneStuck` under the unordered
empty environment at each machine. Each machine records its trace and
every event has the root strand ID `[]`. A conflict requires distinct
strand IDs in `Execution.lean`, so this excludes a race on this execution.
The status guard also requires the walk to reach its end. Part 3 proves
the general statements for the rows in `Whitefoot/SecondCaseWalk.lean`.

### Part 4. Ownership on the lowered execution

`Fixtures/SecondCaseWalk.lean` checks the patched lowering from its start
through a normal end with status 0. Only the root strand appears in the
trace. Each running frame passes the step test from #1224 with the offset
read from its own activation. The valuation can change between visits.
No surviving reference target mentions a captured symbol, no valid
holder is rebound at a loop header, and waiting callers have no captures.
These checks give `RealizesProgram` in `Fixtures/SecondCaseRealizes.lean`.

`SecondCasePrefixes.lean` follows the strand steps of each given execution
in the walk. Opening its orders and using that the code reads no inputs
keeps the same machines. A host termination precludes a running frame.
At each index the accumulated records are precisely that execution's
`arrivalRecords`. The witness keeps versions per activation, including the
actual result supplied by a returning row even when the caller discards it.
Every running frame must pass the cover check, including nodes that ask
no questions. In [the phase and cleanup probe](https://github.com/Ming-Research/Whitefoot/actions/runs/50556669512),
using the preheader at (2, 5) lost the updated `sum` on all four visits.
Before cleanup at (1, 7), the state still required `count` and `base`.

`SecondCaseAnswers.lean` checks the machine answers directly and also
derives them from the translated obligations. Each affirmative answer uses
the named frame of that very prefix. The proof establishes `frameReads`
and the truth of the obligation locally. It assumes no soundness result
for the provisional interval theory. With the index missing at the first
write, the [read check](https://github.com/Ming-Research/Whitefoot/actions/runs/50556311622)
and the obligation both fail even though the state still derives the bound.
At the second write, [substituting 0 for 1](https://github.com/Ming-Research/Whitefoot/actions/runs/50557229593)
leaves both comparisons true. The operand check detects the change.
For both the written and resolved bases the proof transports `i < 4`
using equality to the captured index and the length in the store.

`Whitefoot/SecondCaseOwnership.lean` combines coverage, local soundness
and agreement for the same prefix. The fixture instance uses that bridge
and `secondCaseAccepted` from `Whitefoot/SecondCaseProof/Acceptance.lean`.
Only `NoHoleObserved`, `ConsumedNotReused` and `ValidReferenceExists`
remain as chapter 7 premises. Coverage and status 0 on both executions
do not establish realization of the construct rows, which
[the comparison below](#the-tables-code-against-the-realization-1942)
judges on one execution.

The rows take a call statement's discarded result and the exit of a counted
loop in steps of their own, for which the lowered bodies have no node. The
lowered walk's witness follows the source's edges through those points
(`sourcePath` in `Fixtures/SecondCaseWalk.lean`).

## The table's code against the realization (#1942)

`Fixtures/SecondCaseRows.lean` judges `secondCaseCode`, the construct table's
code of the program, row by row on its one execution, as
`Fixtures/RowsAgainstRealization.lean` judges the first case's. The bodies
there are written by hand, node for node with the rows and with the table's
names. `SecondCaseBodies.lean` keeps a Bool for each loop's test, which the
table does not make.

The pinned list of differences is empty, so no difference is left for
another item. The same comparison with the assignments' releases left out
names exactly the four assignments. The execution takes 86 steps.

What the comparison does not give, and who owes it:

| Missing | Owner |
| --- | --- |
| A theorem. It judges one execution and proves no `RealizesProgram` of `secondCaseCode` | #1225 |
| Answers from the states. The bodies ask whether each subscript is below its array's `len`, and the fixture answers yes. Part L8's states answer at the nodes of `SecondCaseBodies.lean`, and nothing carries the answers to these nodes | #1877 |
| Bodies read off the source | #762 |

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
   - OP-4 for both indexed accesses and REL-6 at calls.

   A control without the requirement must be refused.
3. **The rows' code.** One kernel walk gives safety, the end with status 0,
   and coverage of every arrival.
4. **The lowered transcription.** It uses #1224's walk infrastructure
   and #1358's array layout to prove
   - its `RealizesProgram`, by a walk;
   - coverage of its arrivals;
   - `ProvesHolds`, both by the walk and through the bridge;
   - the composed ownership statement applied to it.

The goal for part 4 is to prove the bridge and discharge the case's
premises from its walk, leaving the general L4 statements named.
Replacing the provisional derivation (#1205) and typing (#762) remains
separate work.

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
  - Part 4 depends on #1224, since merged in `652b0155b`.
  - Part 4 states W's ownership conclusions of the lowered transcription.
    That code and the rows' code are tied only by the coverage of both
    codes' arrivals and by the same end. They become one code once #1225
    makes the construct table's code meet the realization relation.
- **The array layout.** Question `layout`, option 1. Part 1 records the
  conditional ownership statement. The separate prerequisite for part 4,
  #1358, brought the rows, `array_filled` and the element selections in
  L7 and L8 to one layout.
