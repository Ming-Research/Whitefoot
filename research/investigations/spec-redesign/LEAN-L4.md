# Part L4 of the Lean model: the blocks of its proofs and the frame invariant

Item 492 (L4) models chapter 7 of `spec/next/kernel-spec.md`, places,
ownership, release and references, and states its 21 statements in
`proof/Whitefoot/OwnStatements.lean`. Item 506 split their proofs into nine
blocks, one item each, and did the first: it corrected the statements and
the realization relation where a one-step instance showed them false, wrote
the lemmas the blocks share, stated the invariant thirteen statements rest on
(`FramesAgree`) and proved it from one obligation per kind of step. Block H's
item, 821, corrected `ReleasedExactlyOnce` and the shared definitions it rests
on before any block had proved against them, and merged without block H's
proofs (item 821's `land-shared-first`, option 1), so that blocks D, E and F
prove against the corrected statements from their start. Item 942 gives
block H its trace proof and the statements joining its four parts. Item 1038
proves the handle count under the row, walk and frame premises below. This note
gives each block what it proves, what it may take as a premise and where it
writes, and records the corrections and their instances. It is a design
record of the day it names; it is deleted with `spec/next/` at the switch
(C13).

## The blocks

Each block writes its proofs in its own file under `proof/Whitefoot/OwnProofs/`,
each a theorem of namespace `Kernel` whose type is the statement, and changes
only its own group of `proof/Whitefoot/theorems.txt`, whose comment names the
item and the file. A block takes another block's statement as a premise by
taking it as a hypothesis of its theorem (`theorem rowEventsAgree (hB :
OverlapSound) : RowEventsAgree`), so the blocks are proved at once, each
without waiting for another's merge; item 814 applies the theorems to each
other.

| Block | Item | File | Statements | Premises it may take |
| --- | --- | --- | --- | --- |
| A | 506 | `Store.lean`, `Common.lean`, `Interface.lean` | the shared lemmas, `allAgree_of_reached` and `framesAgree_of_obligations` | none |
| B | 815 | `Overlap.lean` | `OverlapSound`, `SameOrDisjointSound`, `CoverSound`, `ContentWriteKeepsValidity`, `WindowPartsSound` | none |
| C | 916 | `Static.lean` | `HeaderSummaryConverges`, `ReleaseTraversalTerminates`, `NodropNeverReleased` | none |
| D | [Block D's parts](#block-ds-parts), starting with 817 | `RowSteps.lean` and one file per part | `RowEventsAgree`, `GotoStepAgrees`, `CreateStepAgrees`, with `RowEventsAgree`'s text as item 821 changed it (below) | B's; `GotoStepAgrees` and `CreateStepAgrees` also `RowEventsAgree`, E's `EdgeKeepsAgreement` and F's `SuspendedFramesAgree`, and `CreateStepAgrees` F's `CreateKeepsSuspended` |
| E | 818 and 927 corrected the model, 926 proves the joins and start, 1070 and 1072 cover history and pending work, 1071 supplies the scope exit correction and three statements for four parallel proofs | `Joins.lean` and the parts in [Block E's proofs](#block-es-proofs) | `StartAgrees`, `EdgeKeepsAgreement` (926), the origins of recorded references and pending work (1070), `ScopeExitStepAgrees` (part 5 of [the scope exit work](#scope-exit-with-other-strands-1071)), `OwedStepAgrees` (1072) | B's and C's, the origins for the last two, and for `ScopeExitStepAgrees` also D's `RowEventsAgreeShared`, E's `EdgeKeepsAgreement`, F's `SuspendedFramesAgree` and agreement of the other strands |
| F | 819, 929, 930, 931, the waiting and aliasing parts below, grouped in 928 for 814 | See "Block F's parts" below | `SuspendedFramesAgree`, `CreateKeepsSuspended` (stated by item 920), `CallEntryAgrees`, `ReturnAgrees`, `OtherStepsAgree`, `HostStepsAgree`, `WritesUnderRow`, `EffectCover`, `CallAliasing` | See "Block F's parts" below. `EffectCover` reads each function's declared row (`Body.row`) and `CallAliasing` each call's written paths, both through `RealizesProgram`'s premises `rowsCover` and `writesFromRows`, which follow from EFF-1's, EFF-2's and EFF-5's judgments (part L6's) once #762 reads chapter 7's and chapter 9's views from one program |
| G | 820, 933 and [the seven parts starting with 934](#the-remaining-parts-of-block-g) | `Consequences.lean`, `NodeAcceptance.lean` and one file per follow-up | `ConsumedNotReused`, `ValidReferenceExists`, `HeaderSummaryCovers`, `StaticValidityIsRefValid`, `ResolveAgreesWithConcretize`, `NoHoleObserved`, `RangeLenIsDifference`, `NoReferenceInValues`, `ReleaseFixedPerEdge`, `ReleaseWalkOrder` | `FramesAgree` and B's, with the internal dependencies below |
| H | 942, 1037, 1038 and 1039, grouped in 1036 | [Block H's parts](#block-hs-parts) | `ReleasedExactlyOnce` (C2 only at the root's return) and the count for `StepsFaithful.counted` | `ReachableFrames`, D's `RowEventsAgree`, E's `EdgeKeepsAgreement`, F's `SuspendedFramesAgree` for the count and part L1's `ReachableWellFormed` (item 777) |
| Z | 814 | a closing file of its own | `FramesAgree`, then every statement above unconditionally | all of the above |

Item 816 first held block C. Its research found the pass over a body and
`NodropNeverReleased` wrong, corrected them ("Block C's corrections" below)
and merged the corrections alone, so that the other blocks prove against
them; item 916 proves the block's three statements.

The premises have no cycle. The waiting proofs can use `RowEventsAgree`
and the order of activations. Neither needs `FramesAgree` or the step
obligations that use waiting frames. The row, edge and waiting proofs
can use `WritesUnderRow`, which takes nothing from them.
`WritesUnderRow` and `EffectCover` follow directly
from the same lemma about a realized step (`stepWriteCover` in
`OwnProofs/Cover.lean`). Item 814 can use B, C, `WritesUnderRow`,
`RowEventsAgree` and `EdgeKeepsAgreement` before `SuspendedFramesAgree`
and `CreateKeepsSuspended`, then the step obligations. Applying `allAgree_of_reached` to the
nine obligations gives `Realized.ReachableFrames` for H, which also needs
part L1's `ReachableWellFormed` (item 777). The same obligations give
`FramesAgree` by `framesAgree_of_obligations` for the statements of G that
use it and for `CallAliasing`.

A block that finds a statement it shares with another block wrong commits, in
its own work, the instance in `proof/Fixtures/OwnershipCounterexamples.lean`
with the same form as the sections there, makes the smallest correction,
records it under "Corrections before the proofs" below, and asks the owner in
a question, since the other blocks prove against the statement it changes. A
defect of a rule of `spec/next/` itself is amended there as a draft rule is.

### Block D's parts

Item 817 estimated about four thousand lines of Lean from its count of
lemmas. Each constructor of `Ev` in `proof/Whitefoot/Ownership.lean` is judged
against every conjunct of the invariant. The three statements were false as
written at six places ("Block D's instances" below). The proof plan has thirty-five
parts. Part 4b spans two items, part 4c three, part 4d four and part 5c4e two.
Parts 2 and 3a follow part 1. Parts 4a, 4b, 5a and 6a
follow part 2, parts 4c and 4d follow 4a, parts 3b and 3c follow 3a, parts 6b
and 6c1 follow 6a, and parts 6c2a and 6c3 follow 6c1. Parts 6c2b to 6c2d
follow 6c2a independently.
Parts 5b and 5c1 follow 5a, parts 5c2 and 5c3 follow 5c1, and part 5c4a
follows 5c3. Parts 5c4b, 5c4c1 and the corrections of 5c4d follow 5c4a.
Parts 5c4c2 through 5c4c4 follow 5c4c1 in parallel. Part 5c4c5 joins
their proofs with 5c4c1. The three proofs of 5c4d can start together
once its corrections merge. Part 5c4e uses 5c4b, 5c4c5 and the results of 5c4d.
The architect split it in two for the owner (item 1334's question `split`,
option 1): the node induction first, then the call projection (item 1612),
which also follows item 930.
Part 5c5 follows once parts 5c2 and 5c4e,
the items of block E's scope exit and block F's calls and waiting frames,
and the proofs of `StartStepAgrees`, `JoinStepAgrees` and
`OtherStepsAgree` have merged. Part 3 was one item, 920, until its research found the self
transfer's step false under the shared definitions ("The handoff at a self
transfer and the two writes of a creation (#920)" below); the owner split it
in three (item 920's question `split`, option 1), so that its corrections
reach main first. Part 6 was one item, 923, until its research found
`RowSelectionKept`, and with it `RowEventsAgree`, false under the shared
definitions ("What one access preserves (#923)" below); the architect split
it in three for the owner (item 923's question `split`, option 1), so that
its corrections reach main first and its two proofs are written at once.
Part 5 was one item, 922, until its research found `RowInvalidationSound`
false under the shared definitions ("Block D's part 5: the corrections of
`RowInvalidationSound`'s instances (#922)" below); the architect split it in
three for the owner (item 922's question `split`, option 1), so that its
corrections reach main first, and the fact about a shared target identity
its proof lacks is given the invariant beside that proof. Part 5c was one
item, 1140, until its research found the fact larger than block D was
estimated, and a subscript past a length below a cover admitted by every
premise ("Block D's part 5c" below); the architect split it in five for the
owner (item 1140's question `split`, option 1), so that the correction and
the statements reach main first and three of the proofs are written at once,
and the owner placed the fact beside the frame invariant as a second
invariant of the same induction (question `placement`, option 1). The
architect split the row proof, part 5c4, in five for the owner (item 1236's
question `split`, option 1). The examples in "What a row has to carry"
below affect both the input to the comparison and the induction over a
row. Publishing the corrected definitions and statements first lets the
three local proofs proceed independently. The architect split the prefix
proof, part 5c4c, in five for the owner (item 1336's question `split`,
option 1). The two corrections and the access positions in "Which records
fix a prefix?" reach all three proofs before they start. The architect split
part 5c4d in four for the owner (item 1337's question `split`, option 1). The
binding and edit both depend on the type of the chosen location
("Which addresses need a type at one edit?" below). One change to their
shared condition and its existing proofs lets the binding, walk and
access proofs use the same witness. Part 4 was one item, 921, until its
research found two shared premises that admit a row after which
`RowOwnersLive` or `RowEntriesTyped` is false ("Block D's new bindings and
owners after a row (#921)" below); the architect split it in four for the
owner (item 921's question `split`, option 1), so that the corrections reach
main first and three of its proofs are written at once. Item 1013 had
already proved 4b's `RowOwnersLive`. The architect split 4d in four for the
owner (item 1517, `split` version 3, option 1). Items 1572 to 1574 follow
1517 independently. Part 6c was one item, 1137, until its
research found `RowHeldFit` false under the shared definitions ("What the
end of a row cannot give, on main (#1137)" below); the architect split it in
four for the owner (item 1137's question `split`, option 1), so that its
corrections reach main first. Three of the four are parts 6c1 to 6c3. The
fourth, the proof of `RowBindingOccupied`, belongs to part 4c with
`RowLastBinding`. The architect split 4c into three items for the owner
(item 1516's question `split`, version 3, option 1). The common premises
and the two instance proofs reach main first. The local proofs can then
proceed independently. The shared state example in “A state containing a
reached target (#1518)” led to a further split of 6c2. The architect chose
the correction first, then the two occupancy proofs and their composition in
parallel (item 1518's question `split`, option 1). Item 1611's research found
`RowFormedPlacesPresent` and `RowOccupied.EntryInnerFilled` false as stated
("Existence at a formation and entry occupancy: what the probes found
(#1611)" below); the architect split it in four for the owner (item 1611's
question `split`, version 1, option 1): the typing correction and the
statements reach main first, and the entry-slot, shape and existence proofs
(items 1636 to 1638) are written at once. A part uses a merged part's lemmas
and takes a parallel part's statement as a premise.

| Part | File | What it does | Premises it may take |
| --- | --- | --- | --- |
| 1 (item 817) | `Realizes.lean`, `References.lean`, `OwnProofs/Interface.lean`, `OwnProofs/Common.lean` | the six corrections of "Block D's instances", and the shared lemmas: a frame's agreement is the same under the valuations before and after a step of a realized run (`frameAgrees_of_capturesKept`), and the agreement of a frame and of the frames that wait depends on a machine only through its store, its trace and the frames' valuations | none |
| 2, the skeleton | `OwnProofs/RowSteps.lean` | Proves `HeldFitsWithHoles` and derives `RowEventsAgreeShared`, `RowEventsAgree` with the running frame's map of its target identities as a hypothesis, from the twelve statements below, `RowHeldFit` among them, by `rowEventsAgree_of_obligations`; `RowEventsAgree` follows at reached machines (`rowEventsAgree_of_shared`) | parts 4a to 6c3 |
| 3a (item 920), the steps' corrections | `Realizes.lean`, `OwnStatements.lean`, `OwnProofs/Interface.lean`, `OwnProofs/RowNext.lean` | the five corrections of the handoff (item 920's section below), the statement `CreateKeepsSuspended`, and the lemmas parts 3b and 3c share | none |
| 3b (item 1084), a step to a node of its function | `OwnProofs/RowNext.lean`, `OwnProofs/Joins.lean`, `Realizes.lean` | `gotoStepAgrees_of_obligations` derives `GotoStepAgrees`, including the transfer to node 0 | `RowEventsAgreeShared`, E's `EdgeKeepsAgreement`, F's `SuspendedFramesAgree` |
| 3c, a creation | `OwnProofs/RowCreate.lean` | `CreateStepAgrees` | `RowEventsAgreeShared`, E's `EdgeKeepsAgreement`, F's `SuspendedFramesAgree` and `CreateKeepsSuspended`, part L1's `ReachableWellFormed` |
| 4a (item 921), the corrections and the fits | `Realizes.lean`, `OwnStatements.lean`, `OwnProofs/Interface.lean`, `OwnProofs/Common.lean`, `OwnProofs/RowEstablished.lean`, `Fixtures/Lowering.lean`, the affected proofs and fixtures | the four corrections of "Block D's new bindings and owners after a row (#921)" below, the harness's check of each of part 4's statements, `RowLiveFit`, `RowEntryTargetsFit` and `RowTemporariesFit` from `fitsAfter`, and `RowHeldWellFormed` (conjunct 9) from `RowPrefixReferences` | part 5c4c3's `RowPrefixReferences` |
| 4b (items 1013 and 1515), owners and entry holders | `OwnProofs/RowOwners.lean`, `OwnProofs/LiveTargets.lean`, `OwnProofs/RowEntryHolder.lean`, `OwnProofs/RowPrefixBindings.lean`, `References.lean`, `Realizes.lean` | `rowOwnersLive` covers the binding roots and pending destination (#1013). `rowEntryHolder` recovers the same valid holder on entry when the row has no binding record for it (#1515). | 4a, B's lemmas and part 5c4c2's `RowPrefixBindings` |
| 4c (items 1516, 1579 and 1580), the last binding | `Realizes.lean`, `WalkRealizes.lean`, `OwnProofs/Interface.lean`, their consumers and fixtures | Item 1516 supplies the shared state premises, both statements and the instance proofs. Item 1579 proves `RowLastBinding` conditionally, from `RowSharingInduction` and `RowFormedPlacesPresent` ("Block D's last binding of a valid holder (#1579)" below); item 1611 drops its `FramesDistinct` premise, which main proves. Item 1580 proves occupancy at a binding from the occupancy of each event boundary (`RowOccupied.occupied_of_boundary`, `rowBindingOccupied_of_boundaries`); `RowBindingOccupied` stays open until the boundary statement is proved. | Both proofs follow item 1516 and can use 4a and part 5c4c2's `RowPrefixBindings` independently. |
| 4c, written values and the boundary statements (item 1611) | `Ownership.lean`, `Realizes.lean`, `SecondCaseBodies.lean`, `OwnProofs/Common.lean`, `OwnProofs/RowOccupied.lean`, `OwnProofs/RowFormed.lean`, `OwnProofs/RowLastBinding.lean`, `OwnProofs/Interface.lean`, `Fixtures/Lowering.lean`, the fixtures | Event typing types the values an initialization, an assignment and a creation write (`srcTyped`), and realization checks that the code writes the source's value (`writesMatchSources`), an operation chapter 7 does not model (`Src.op`) a value of its result type; `EntryInnerFilled` speaks of reached parameters; the open statements below and `RowFormed.rowFormedPlacesPresent_of_boundaries`; `RowLastBinding.rowLastBinding_at` per access, with `FramesDistinct` proved | 4c's merged proofs |
| 4c, entry occupancy (item 1636) | `OwnProofs/EntryOccupancy.lean` | `entryOccupancyKept` proves `EntryOccupancyKept`; `entryInnerFilled` gives the narrowed `EntryInnerFilled` at every event boundary of a row, from the same equality and the entry's fits ("Entry occupancy: the proof (#1636)" below) | none; it uses `rowsApartHeld` on entry, 5c4d's access facts and 5c4e's witnesses, all merged |
| 4c, the shape at each boundary (item 1637) | `Realizes.lean`, `OwnProofs/FitEdit.lean`, `OwnProofs/RowWrites.lean`, `OwnProofs/RowReads.lean`, `OwnProofs/RowKeeps.lean`, `OwnProofs/RowShape.lean`, `OwnProofs/RowFormed.lean`, affected proofs and fixtures | `rowShapeStep` proves `RowShapeStep` (`BoundaryShaped`: live own-mode bindings, reached entry targets and the open state); `rowShapeStart_of_openState` proves `RowShapeStart` from the open `OpenStateShapedOnEntry`; realization compares every value a step writes with what its event gives it ("The shape at each event boundary (#1637)" below) | item 1611's statements, `BoundarySelected` and `BoundaryOccupied` at the boundary as premises, `openStateRootTyped` (#1620) |
| 4c, existence at a formation (item 1638) | `OwnProofs/FormedFit.lean`, `OwnProofs/RowFormedStep.lean`, `OwnProofs/RowFormed.lean`, `Fixtures/Lowering.lean`, `Fixtures/OwnershipHeldFit.lean` | `rowFormedStep` proves `RowFormedStep`; the boundary clauses exempt the pending destination only after the node's last event ("Existence at a formation (#1638)" below) | item 1611's statements, `BoundaryShaped` and `BoundarySelected` at the event's start as premises, `openStateRootTyped` (#1620) |
| 4d, shared corrections (item 1517) | `Realizes.lean`, `OwnProofs/Interface.lean`, `OwnProofs/RowEntries.lean`, affected proofs and fixtures | actual row selection, ancestor protection, atomic sources, `FramesDistinct`, the boundary projection and both uses of the new argument statement | `RowSharingInduction` and `RowPopShares` for the boundary, `RowTailSelections` in the two applications |
| 4d, arguments (item 1572) | `OwnProofs/RowTailSelections.lean`, `Fixtures/TailSelections.lean`, `Fixtures/Lowering.lean` | `rowTailSelections` proves `RowTailSelections`, and the harness checks the statement at every self-tail call it reaches | 4d's corrections and merged prefix proofs |
| 4d, typed positions (item 1573) | `OwnProofs/RowEntriesTyped.lean`, `OwnProofs/Cover.lean` | `rowEntriesTyped_of_tails` derives `RowEntriesTyped` from `RowTailSelections` | 4d's corrections, 4a and `RowTailSelections` |
| 4d, separation (item 1574) | `OwnProofs/` | `RowEntriesApart` | 4d's corrections, `RowTailSelections` and `RowBoundaryWitnesses` |
| 5a (item 922), the judgment's corrections | `Places.lean`, `References.lean`, `OwnProofs/Overlap.lean`, `OwnProofs/Joins.lean` | the two corrections of "Block D's part 5" below: `.apart` speaks of a range's base, and a header takes a delivered cover of a new root as its holder's own | none |
| 5b (item 1139), the judgment's soundness | `OwnProofs/RowInvalidation.lean` | `RowInvalidationSound`, with no premise: an access after a reference's last binding keeps every selection of it (`RowAccess.Keeps`), the words that selection's own location reads included | part 5c4e's witnesses (`RowShares.walk`, `carried_of_unwritten`), 5c4d's access facts (`RowEditAccess.Case`, `RowPop.window_noProper_known`) and the walk of a known path (`RowEdit.rowEditKnown`) |
| 5c1 (item 1140), the access bound and the statements | `Realizes.lean`, `Places.lean`, `OwnProofs/Interface.lean`, `OwnProofs/RowSteps.lean`, `OwnProofs/RowNext.lean`, `OwnProofs/RowCreate.lean`, `Fixtures/OwnershipTargets.lean` | the bound on each written step of an access ("Block D's part 5c" below); the second invariant, what each target identity of a frame stands for (`targetsShared`, `Realized.AllShare`), beside the frame invariant; `RowEventsAgreeShared`; the statements of parts 5c2 to 5c5; the induction of both invariants (`allAgree_of_reached`); and the harness's checks of them | none |
| 5c2 (item 1238), heads and edges | `OwnProofs/TargetIdentities.lean`, `OwnProofs/Joins.lean` | `TargetIdentitiesOwn`, then `EdgeKeepsSharing` over the two valuations related by `CapturesCarried` as in `EdgeKeepsAgreement` (#1149), and `StartShares` | E's lemmas, including #1149's `locHolds_atHeader` and `Retains.atHeader` |
| 5c3 (item 1237), suffixes from one selection | `OwnProofs/SuffixOverlap.lean`, `OwnProofs/Overlap.lean` | `SuffixJudgmentSound` | B's walk from a common selection (`ov_walkFrom`) |
| 5c4a (item 1236), the shared corrections and statements | `Places.lean`, `Realizes.lean`, `OwnStatements.lean`, `OwnProofs/Interface.lean`, the affected proofs and fixtures | Bounds, shape at selection, depth of resolved paths and the statements for 5c4b to 5c4e | none of the later parts |
| 5c4b, comparison at an access | `OwnProofs/RowComparison.lean` | `RowComparisonSound` for paths, covers and mixed pairs, including range bases, and `SharedTargetsApart` | B's walks and 5c3's suffix comparison |
| 5c4c1 (item 1336), access positions | `Realizes.lean`, `OwnProofs/Common.lean`, `OwnProofs/Interface.lean`, `OwnProofs/RowSteps.lean`, `OwnProofs/RowPrefixPositions.lean`, `Fixtures/OwnershipTargets.lean`, `Fixtures/Lowering.lean` | The two selection checks and controls, `RowPrefixPositions` and the statements for 5c4c2 through 5c4c4 | part 2's prefix and matching lemmas |
| 5c4c2, source records | `OwnProofs/RowPrefixBindings.lean` | `RowPrefixBindings` gives source record positions, lookup agreement and formations | 5c4c1 |
| 5c4c3, references before each access | `OwnProofs/RowPrefixReferences.lean` | `RowPrefixReferences` gives stable entry selections and `heldWellFormed` | 5c4c1 and the source record facts of 5c4c2 |
| 5c4c4, window and covering selections | `OwnProofs/RowPrefixWindows.lean` | `RowPrefixWindows` gives `endTake` at each pop and `RowComparisons` before every access and at the finish | 5c4c1 |
| 5c4c5, execution prefixes | `OwnProofs/RowPrefixes.lean` | `RowPrefixCorrespondence` gives the event, access, store, operands and covering comparisons at a cut | 5c4c1 through 5c4c4, all merged |
| 5c4d, conditions and statements (item 1337) | `Realizes.lean`, `OwnProofs/Interface.lean`, `OwnProofs/RowEdit.lean`, the affected proofs and fixtures | Distinct binders per selection, payload checks at each new selection, a single typed witness on both walks, and the three statements below | none of the three proofs |
| 5c4d, one binding | `OwnProofs/` | `RowBindingShares` extends the incoming witness at one event | the two event boundaries and formation facts |
| 5c4d, one walk | `OwnProofs/` | `RowEditWalk` derives the observations and transports the witness, with a known-path result for 5b and 6b | the edit and local protection conditions |
| 5c4d, the accesses | `OwnProofs/` | `RowEditShares` and `RowPopShares` derive the protection conditions for `RowEditWalk`. The latter covers consumption of the last slot and the length write in `RowPop.lean`. | the comparison and access facts |
| 5c4e, the node induction (item 1334) | `OwnProofs/RowShares.lean` | `RowBoundaryWitnesses`, `RowKeepsSharing` and `RowCoversApart`, with the atomic begin; part 5b reads the witnesses and the carrying of a reference across an event | parts 5c4b, 5c4c5 and 5c4d |
| 5c4e, the call projection (item 1612) | `OwnProofs/CallSteps.lean` | `RowCallApart` for 5c5, and `RowSharingInduction` assembled | the node induction and item 930's call-entry lemmas |
| 5c5, the other steps | `OwnProofs/StepShares.lean` | the nine obligations from `OwedStepShares` to `JoinStepShares` | parts 5c2 and 5c4e, the lemmas of the items of block E's scope exit and block F's calls and waiting frames, and the proofs of `StartStepAgrees`, `JoinStepAgrees` and `OtherStepsAgree` (a strand that joins), once merged |
| 6a (item 923), the row parts' corrections | `Realizes.lean`, `Places.lean`, `OwnProofs/Interface.lean`, `OwnProofs/RowSteps.lean` | the five corrections of "What one access preserves (#923)" below, the statement `RowHeldFit`, and the harness's checks of parts 4a to 6c (`rowFindings`) | none |
| 6b (item 1136), what an access keeps | `OwnProofs/RowKept.lean` | `RowSelectionKept` transports the same reference and location across an access | part 5b supplies `RowAccess.Keeps` at each use |
| 6c1 (item 1137), the shape's corrections and statements | `Realizes.lean`, `OwnProofs/Resolution.lean`, `OwnProofs/Interface.lean`, `Fixtures/Lowering.lean`, `Fixtures/OwnershipCounterexamples.lean` | the two corrections of "What the end of a row cannot give, on main (#1137)" below, a formation's root judged as a slot path's (`slotRootTyped`) and the descriptor words of a slot a cover selects kept (`slotWordsKept`, a conjunct of `keepsAccess` beside `wordsKept`); the statements `RowBindingOccupied` (part 4c) and `ValidRootsLive` and the harness's checks of both | none |
| 6c2a (item 1518), state sources and occupancy statements | `Realizes.lean`, `OwnProofs/Common.lean`, `OwnProofs/RowSteps.lean`, `OwnProofs/Interface.lean`, `Fixtures/OwnershipHeldFit.lean` | The state source check shared with 4d, its projections and the two occupancy statements | none |
| 6c2b (item 1575), occupancy at a selected place | `OwnProofs/` | `RowSelectedOccupied` for projection from a binding, a reached target or the state of an open statement, and `RowBoundarySelected`, the selection and occupancy of each holder valid at an event boundary, which the call proof (#930) reads before the call's event | 4b's proved `rowEntryHolder`, 4c's `RowLastBinding` and `RowBindingOccupied`, 5b's `RowInvalidationSound` and 6b's `RowSelectionKept` |
| 6c2c (item 1576), occupancy at an outermost entry | `OwnProofs/RowOuterEntry.lean` | `RowOuterEntryOccupied` for restoring the shape of a containing value | 4b's proved `rowEntryHolder`, 5c4c2's `RowPrefixBindings`, 5c4c3's `RowPrefixReferences`, and, for the slot from the row's entry to its end, 4c's entry occupancy (item 1636) |
| 6c2d (item 1577), the shape at the row's end | `OwnProofs/RowHeldFit.lean` | `rowHeldFit_of_occupied` gives `RowHeldFit`, the shape of what a valid holder selects at the row's end, from the premises listed here with 4a's fits, 6c3's `validRootsLive` and the constants' fit; `rowEventsAgreeShared_of_open` passes it to `rowEventsAgree_of_obligations` | The statements of 6c2b and 6c2c, 4d's `RowEntriesTyped`, and `OpenStateRootTyped` (proved by item #1620); `RowOwners.dest_holds` keeps the holes clear of a storage's slots component (#1647) |
| 6c3 (item 1519), live roots | `OwnProofs/ValidRootsLive.lean` | `ValidRootsLive`: a valid reference variable's location rooted at an own-mode binding has that binding live, in every state of the analysis's pass | none |

Part 2 packages precisely the hypotheses of `RowEventsAgree` in
`RowContext`. Each `RowAccess` carries a path from the actual start and the
execution from the next instruction to the given finish. The access index
counts the accesses in the prefix, so an accompanying reference binding
does not shift the index. `RowAccess.matched` identifies the static event
and offset, with the valuation and store on entry used for matching.
The constructor `Row.consume` takes the place, continuation and an optional
update mark (default `false`). Ordinary rows still use `.consume p k`.
Patterns that handle both kinds of consumption use `.consume p k mark`.

For each valid output holder, `rowSelected_at_finish` follows those prefixes
whose suffix contains no binding of the holder. On entry, part 4b gives
membership in the input holders and the input agreement gives the selection.
At a last binding, part 4c supplies a new selection. At each later access the
proof passes part 5b's result (`RowAccess.Keeps`, `keepsAccess`) to part 6b.
`RowSelected` (`selectedIn`) keeps the same held value, targets, range base
and static location, with bounds and existence in the current store,
validity in the trace so far and the typed position at every prefix, and,
where the targets and a range's base lie outside the activation, their fit
except at the places in `selectionHoles`. These are the pending destination,
the entry targets of the parameters the row reaches, the state of the
statement open on entry and, for the new binder only, the state it awaits.
The entry targets cover writes to bindings of other activations. A reached
target in object state needs the separate argument below. Part 6c2d
(`RowHeldFit`) asks for fit at the end with only the pending destination
and the new binder's waiting state exempt. A row may write part of a value
before the rest (`wholeDuringTake`). On entry the selection's fit follows
from the entry fit with the holes exempt.
`heldFitsWithHoles` proves this relaxation by induction on the
fuel of `fitsF`, including fields, variant payloads and occupied window
slots. The implication leaves `RowEventsAgree` open until all its premises
are proved.

What parts 3b and 3c need beside their premises, part 3a proves in
`OwnProofs/RowNext.lean` ("The shared lemmas" below): the machine after a
`goto` or a creation in terms of `Machine.afterRow`, with its one strand, its
store, trace and record; that no strand redirects a place, so a creation's
handle lands on its node's binding; the state at the next node from the step
clause at the machine reached; what does not change when the running frame
moves within its function; and the valuations across the step.

In part 3b an ordinary successor or backedge uses the row's output and
`EdgeKeepsAgreement`. A self transfer has no such edge. Its row consumes
the arguments and rebinds the parameters. The temporary, parameter and
entry copy of each reference agree by `transferLeaves` and `entryHeld`.
Each temporary supplies the targets' shapes and typed positions, even for
a parameter absent from the effect row. The targets and range bases lie
outside the activation, so the transfer's accesses preserve them. The
induction for `reached_noRedirect_roots` also proves that populated roots
exist, which turns a successful read into evidence of place existence.
The corrected claim check below ensures the trace records the parameter's
new binding. Together these facts establish agreement at `entryState`.
`Joins.entry_transfer` carries it to the analysis's recorded input even
when node 0 heads a loop. Both paths use the waiting-frame premise and
transport the valuations to the machine reached. The theorem table leaves
`GotoStepAgrees` open until the implication's premises are discharged.

### What one access preserves (#923)

Can typing a mutation's written path suffice for `RowSelectionKept`? In
`proof/Fixtures/OwnershipCounterexamples.lean`, `headAsField` changes just
the spelling of `headSwap`'s first operand. The event lists both operands
in `Ev.places`, but `stepsTyped` checks prefixes only on paths containing
a slot step. The field and the measure select the same part in `selStep`.
The comparison tests the need for [TYPE-2] at an exchange [OP-11].

The other comparisons use executable rows. The test for a missing premise
requires a successful row, entry agreement and the fixture checks of the
program and execution premises. A failed control or an earlier failed
premise does not establish that the row obligation is false.

- `coveredElement` holds the program fixed. The two formations of the loop
  cursor select different elements of a ring. Compare the ordinary store
  through that cursor with code that redirects just its write to the head.
  If both pass and the latter loses the selection of a separate reference
  to slot zero, written-path typing alone cannot distinguish the runs.
  Repeat with a second write restoring the head. A failed selection after
  the first assignment and agreement on exit rule out checking just the
  final store. `Row.beforeAccess` executes through the first write.
- `armThenRead` keeps the binding and the final read fixed and changes
  the variant the scrutinee holds. If the last read has a valid selection
  on entry and `fitsIn` holds on exit but `heldFits` or `holderTyped` fails,
  the missing information precedes the read. The selected arm needs its
  actual variant [OWN-13, REF-1].
- `wholeDuringTake` checks the whole window after the slot consumption
  and after the length write. Failure of fit only between these operations
  on a successful run rules out requiring full fit at every instruction
  [OP-10]. `updateUnderRef` separately checks the outstanding destination
  of an in-place update [OP-12].

The `proof` check of commit `fb1de974b` (run 48995404221, 2026-12-12) gave
these results. Every `#guard` of the four sections held, so each run below
meets the fixture's program and execution premises, realizes every step
and agrees on entry to the node named.

| Instance | What the run showed | What it shows of the statements |
| --- | --- | --- |
| `headAsField` | `premisesHold` holds and `RowEventsAgree` fails at function 0 node 2 | `callsTyped` judges the steps of a place only where it has a slot step, so a field step at a ring's `head` word is an event place; the exchange writes the word and `measuresKept` does not see it |
| `coveredElement true false` | the step realizes its node, the trace keeps `s` valid after the redirected write, the location of `s` no longer selects its target, and `RowEventsAgree` fails at function 0 node 7 | `accessMatches` asks only that an access lies in a static location, and a cover selects every place under its anchor, the descriptor words included; `RowAccess.Keeps` holds at the write, so `RowSelectionKept` is false there |
| `coveredElement true true` | the selection of `s` is lost after the first write and back after the second, and `RowEventsAgree` holds at the node | a check of the final store alone does not refuse the run |
| `armThenRead eitherWord` | the selection holds before the last read, `fitsIn` holds after the row, and `heldFits` and `holderTyped` fail; `RowEventsAgree` fails at function 0 node 2 | `RowSelected.shapes` speaks only at the last record, so the read that ends the row is asked for a type its binding never had; item 921's research found the same selection with no access after it |
| `wholeDuringTake` | the reference to the whole window fits after the take and not between its slot's consumption and the write of `len` | no fit can be asked at every instruction |

The harness reports `RowEventsAgree` for a step whether or not it realizes
its node (`frameChecks` in `proof/Fixtures/Lowering.lean`), so the
expectations that read that finding are restated by the corrections: of
`headAsField` as the program premise it misses, of the two redirected
`coveredElement` runs as "the step realizes no node" (`firstUnrealized`),
the form the sections of items 921 and 922 use, and of `armThenRead
eitherWord` as the finding of `RowLastBinding` the harness's check of the
row statements gives.

What one access can change of a selection is read from the definitions.
`locHolds` reads the store at the binding a location's root is read from
(`rootSel`), and, at each element, range, page or part step, at the three
descriptor words of the storage before it (`descriptor`). A write or a
consumption changes one of these only at the word itself or at a place that
covers the storage. The second is a proper prefix of the target, which
`RowAccess.Keeps` excludes. The first is no prefix of any target: `w.head`
and `w.slots.0` are siblings. So the tests of `invalidates` over
`machineRel` do not give that the selection is kept, and no fact about the
holder alone gives it either: the word is written through another reference
or path, whose place the holder's facts do not type.

`typedAt` did not tell a descriptor word from a part: `typeAtPath` gave
`tc.word` at a storage's first three machine indices, so a reference of the
word type at `w.head` was at a typed position. The elements of
`coveredElement`'s ring are of the word type.

The corrections item 923 made. The architect answered its three questions
for the owner on 2026-12-12: `split`, option 1, item 923 makes the
corrections and merges first, and items 1136 (`RowSelectionKept`) and 1137
(`RowHeldFit`) prove the two statements beside each other once it has;
`who-proves-words`, option 1, part 5 (item 922, since split: part 5b, item
1139) proves the new clause of
`RowAccess.Keeps`; `descriptor-words`, option 1, a reference to a
descriptor word is outside the model.

1. Every step of a place an event names is of the layout its base's type
   has (`layoutTyped`, a conjunct of `callsTyped`): a field step at a
   struct and a payload step at an enum, each declared (`fieldStepTyped`),
   and a measure, as the last step, at a storage (`measureStepTyped`, which
   `slotStepTyped` reads too). `headAsField` then fails `callsTyped`. Item
   930's branch states the same of reference arguments
   (`argumentLayoutTyped`, `argumentMeasuresTyped`).
2. Each static access carries the written place it is at (`SAccess.place`,
   `none` for an access of a whole binding), and an access a step makes is
   at that place as the step resolves it then (`accessHeld`, a conjunct of
   `stepActs` and of `RowAccess.Matched`). For a reference variable,
   `resolvePlaceWith` (introduced for bindings and reference arguments in
   item 931) uses its last binding in the row's earlier records (`boundSoFar`).
   To look up a reference variable with no such binding and to take the
   remaining path steps, item 923 used the store at step entry. Item 1142
   uses the store just before the access (see part 5c below).
   `RowAccess.matched` proves the new conjunct from the step's realization.
   The redirected rows of `coveredElement` realize no node, and item 922's
   `writeCoverAnchor` is the same gap.
3. `RowAccess.Keeps h w` is `keepsAccess`: REF-2's tests (`keepsTests`),
   and the access writes neither the holder's binding nor a place its
   selection is read at in the store it is made in (`wordsKept`,
   `selectionReads`): the binding its location's root is read from, the
   descriptor words of each storage a step of the location's known prefix
   reads, and a reference a referent step reads. Part 5b proves it with the
   rest of the judgment's soundness, [TYPE-2]'s measures and [OP-10]'s end
   take included: among a node's events only an end take writes a
   descriptor word, and it ends every reference into its window
   (`popStep`). A node event that places a value at a window's end would
   write a `len` that keeps every live subscript below it, and the clause
   would then admit it; `keepsAccess`'s doc says so. Part 6b becomes a
   statement about stores alone.
4. `RowSelected` is `selectedIn`, one definition over plain data that the
   harness also reads: the typed position at every prefix, which a
   non-invalidating access keeps, and the fit outside the activation but at
   the row's holes (`rowHoles`); `shapes` is gone. The fit at the row's end is
   a statement of its own, `RowHeldFit`, the twelfth premise of
   `rowEventsAgree_of_obligations`, and the skeleton reads conjunct 8 from
   `RowSelected`'s typed position.
5. A reference to a descriptor word is outside the model: `typeAtPath`
   gives no type at a storage's descriptor words, so a typed position is a
   part, and `measuresKept` takes no reference argument through a measure,
   whatever the callee's row says of its parameter, as it takes no
   reference variable bound at one. A program that passes `&w.len` to a
   parameter its callee only reads is left out (`lenRead`). The two ways
   that leave no program out, a conjunct of the invariant for the
   references a frame may write through and a statement with an induction
   of its own, were not taken. Item 930's branch types a measure a call
   borrows (`argumentMeasuresTyped`), which this removes. With it the frames
   of `lenRef` and `summarizedMeasure`, which hold such a reference, do not
   agree from the step after the reference is bound or passed (function 1
   node 0 and function 0 node 4), before the write each section shows.

The harness checks the three statements on a row's accesses at every step
that realizes its node and agrees on entry (`rowFindings` in
`proof/Fixtures/Lowering.lean`), each access with the stores and records
`execRow` gives of the row stopped before and after it (`rowAccesses`,
`Row.beforeAccess`), with the definitions the statements read: `RowLastBinding`
where no location of a valid holder selects what the access whose records
bind it last leaves; and at each later access, for a selection had before
it, `RowInvalidationSound` where `keepsAccess` does not keep it and
`RowSelectionKept` where it does and the selection is not had after it.
Each of the three is computed, so that a false premise handed to items 921
and 922 shows as a finding. The accepted cases' runs (`unclean`) and the
clean runs of `OwnershipTesting.lean` read them among their findings, and
`rowStatementRuns` names seven more: `coveredElement false false`, both
`armThenRead`s, `pageLocal (B "w") "Paged<u64>" pageTake`,
`updateUnderRef`, `updateAfterInit` and `emptyWindows`. Of the other fixture
runs no claim is made: their expectations read other kinds of finding.

The `proof` check of commit `bf1bab76e` (run 49005759684, 2026-12-12), which
added the definitions of 3 and 4, the harness's checks and the restated
expectations before the corrections, failed exactly the three expectations
the corrections are for: `premisesHold headAsField` held, both redirected
`coveredElement` runs realized every step, and `lenRead` met `measuresKept`.
The expectations computed by the final definitions held there already: the
only finding of the three kinds over `rowStatementRuns` is `RowLastBinding`
at `armThenRead eitherWord`'s selection (function 0 node 2), whose arm binds
`r` to a payload of the variant the scrutinee does not hold, a step that
realization now refuses (`armThenRead eitherWord` does not realize function 0
node 2, decision `l4-realization-judges-each-access-in-the-store-before-it`); and at the redirected write of `coveredElement
true false`, `rowFindings` with REF-2's tests alone (`keepsTests`) reports
`RowSelectionKept`, the statement as first written false there, and with
`keepsAccess` reports `RowInvalidationSound` and not `RowSelectionKept`.
The `proof` check of commit `83d89f728` (run 49006659248, 2026-12-12), with
the corrections, held every expectation: `headAsField` misses `callsTyped`
alone, both redirected `coveredElement` runs first fail to realize function
0 node 7, `lenRead` misses `measuresKept` alone, `typeAtPath` gives no type
at a `len` word, and the findings of the three kinds are those above.

Parts 4 and 5 need more than the skeleton's hypothesis gives them. A
binding formed through another reference, and the soundness of a write
through one, read the selection of that other reference where the access is
made, and the skeleton follows only the holders valid after the row. This
is inferred from the definitions and tested by no run; items 921 and 922
own those statements.

### Does the final selection suffice for fit? (#1137)

Test `RowHeldFit` on the unmodified lowering in
`proof/Fixtures/OwnershipCounterexamples.lean` (`slotAfterTake`). Two
fields of one owner are windows. A loop rebinds a reference from the
first to the second, giving it a cover. Take the last element of the
second window, then in a separate node form a reference through the
cursor. This separates the question from #921's `bindAfterPop` (a
formation in the same node) and `indexThroughCover` (no slot at that
address). Compare offsets 0 and 1. Both are below capacity. Only 0
is below the length when the reference is formed [OP-4, WIN-1].
Repeat with the owner passed to a parameter reached by the effect row,
so that the selection lies under an entry target in `rowHoles`.

The proposed deduction from the existing premises fails if the program
meets the program checks, the run realizes every step and agrees on entry,
and a valid output holder passes `selectedIn`, `fitsIn` and even
`entriesTyped`, yet fails `heldFits` with just the pending destination
exempt. The occupied control must pass the same checks including fit.
A missing premise or a loss of selection would fail to show this defect.
In particular, the check must distinguish a failed `RowLastBinding` from
failure only at the end. There are no proved queries, variable symbols,
creations or other strands in these programs. The test uses the fixture
table's identity and ring slot maps and no segmented types.

On `729099397`, [proof run 49020039114](https://github.com/Ming-Research/Whitefoot/actions/runs/49020039114/job/150779233139)
failed only the two expectations that formation at offset 1 would
fail realization at node 6. Both lists of unrealized steps were empty.
For both roots, `slotAfterTakeFit` gave occupancy and fit at offset 0 and
neither at offset 1, with all the preceding tests true. The other three
row statements checked by `rowFindings` reported nothing. This distinguishes
the example from a failure to establish the selection at the binding.
These are executable instances of the premises, not Lean proofs of
`RealizesProgram` for arbitrary executions.

Try just the index clause of #921's proposed `formationStep` correction
(`8e7e667e9` in that work): compare the offset with the actual descriptor's
length at a single-place base. Reject that explanation if either vacant
case still realizes the node, the control loses realization, or the
lowering or final selection changes. This comparison tests no range step.

There is a separate question about the proof. Can we simply remove the
entry targets from `rowHoles` using their output types and shapes? Test
the reverse containment with a holder of a window and a reached target
of its slot. Keep the slot full and vary only the length between 1 and
0. If the relaxed fit and both typed positions hold in both stores but
full fit holds only at length 1, such a lemma needs more evidence. These
stores test an implication about the output alone, not reachability.

Can a formation select an empty slot without an index, even with the
index bound? Use `paramUnderParam` and bind a new reference to the
second parameter's entry target, which the row does not reach. Vary
only the offset passed by the caller. In both runs the variable loses
validity after the other parameter writes the window. The entry copy
still names a slot. #921's `directEntryTarget` (with its row in `a9810e912`) instead
changes the enclosing variant, so its target no longer exists. If
either run already fails a premise or loses the selection, or the
second slot still fits, this pair does not establish the need to
check the root in a formation without a subscript.

On `e7be39b9e`, [proof run 49020977166](https://github.com/Ming-Research/Whitefoot/actions/runs/49020977166/job/150782284616)
failed only the last expectation for `slotAtEntry`. Both lists of missed
premises were empty. Both steps had the final selection. The reference to
the retained slot fit and the one to the other slot did not. The four
`slotAfterTake` runs now matched the expectations, including failure of
realization only at the two vacant formations. `windowAboveEntry` also
gave the predicted difference. The intermediate run 49020517361 had a
syntax error in that probe, corrected in `0789290de`.

Try applying the existing root check for slot paths, `slotRootTyped`,
to reference formation even with no slot step. A direct parameter target
must be reached by the row. The two `slotAtEntry` programs should now
miss only `callsTyped`, with unchanged machines and selections. A check
that also bars the ordinary formation through a valid holder in
`slotAfterTake` would fail the control.

For range kind, bind an empty slice and then its alias in the same
node. Keep the element type fixed. Replace either the first declaration
or both declarations with a window type, and separately replace just the
alias declaration. If an ill-kinded alias passes `callsTyped` despite
the checked formation and assignment, checking the root and the bound
will not suffice. Compare the actual fit with the typed position even
on these failing programs. The callee takes its array by value so all
its nodes enter with the array present for the bound query.

**Result.** [Proof run 49021510195](https://github.com/Ming-Research/Whitefoot/actions/runs/49021510195/job/150784013593)
passed on `56a9e20e3` with both changes. The ordinary formations at
offset 0 still realize their nodes. Those at offset 1 fail realization
at node 6 for both roots. Both direct uses of the unreached parameter's
entry copy miss exactly `callsTyped`, even when the old slot still holds
a value. The latter pair uses an explicit machine write of the expected
selection because the lowering has no source form for that root.
These examples concern the Lean model of the draft. They give no
compiler verdict.

In all four `emptyAliasFit` runs, the facts held, the row realized the
node, the input agreed, and both `selectedIn` and `fitsIn` held.
Only two range declarations together passed `callsTyped`. Fit for the
alias held exactly when its own declaration was a range. A typed
position alone therefore gives too little even for zero elements.
The experiment found no missing range-kind check in these formations.
`tyAgrees` checks the kind for an explicit slice. An alias through a
referent inherits its type, so its proof needs the original selection's
kind. A bound on a storage slice is a separate question from its kind.

**Scope of the repairs.** `formationStep` checks the length at the base
used by the actual selection, even below a cover [REF-1, OP-4]. Moving
that test to `placeExists` would conflate an address with an initialized
element and lose the distinction during an atomic update [OP-12].
Applying `slotRootTyped` in `evTyped` for `formRef` and `selectRef` also
checks roots without a subscript. The implicit slice in `formRange`
already goes through `stepsTyped`. The trial admits a direct target of a
reached parameter. The proposal in #921 (`09d6766b4`) goes further,
reserving entry targets for resolved paths and requiring written paths
to go through the variable. Both exclude the observed bypass. Use one
check shared with that work. Its ordering of formations before storage
edits and bound for a storage slice are outside this comparison.

**Proof route to check in Lean.** In `OwnProofs/Interface.lean`,
`RowSelected` has a typed position and the outside fit relaxed at
`rowHoles`. Neither it nor `fitsIn` provides the following history.

1. For the actual final binding obtain `heldFits` with no exemptions in
   the node's input store. Use `frameAgrees` when it is inherited. For a
   new binding, follow `formedRefs` through earlier bindings, using the
   actual captured selection and the typed formation lemma needed by
   #921. Prove the full initial fit here, including local selections.
   `RowLastBinding` as stated gives only the relaxed conclusion. The
   input store is appropriate only with the ordering condition above.
2. Extend the induction of `rowSelected_at_finish` in `RowSteps.lean`
   from that point. Keep presence for each selected place unless the
   pending destination covers it. `keepsTests` rules out an unmarked
   consumption of the place or an ancestor and any proper-prefix write.
   A marked take is at the destination by `accessMatches`. An ordinary
   write puts a value there or changes a descendant or a disjoint place.
   A claim returning nothing keeps the store (`RowAdvance.claim`).
   Presence suffices for the last slot of a path. Full fit at each
   intermediate store would fail on `wholeDuringTake`.
3. Project the final fit down from a live local owner or a reached
   entry target using the typed suffix and presence. Require the
   static fact that a valid local path has a live owner. For entries
   show that the saved bindings are unchanged and use `RowEntriesTyped`
   from the same composition as `RowEntryTargetsFit`. `fitsIn` supplies
   shapes alone. The separate typing result aligns the two walks from
   the common root. The counterexamples pass even this extra test.
4. Where an external selection contains a reached target, use the
   initial fit and `writesUnderRow` to preserve the surrounding shape.
   Descend through unchanged tags, part counts and window descriptors
   until reaching an outermost entry target. Use its final fit there,
   leaving only the pending destination exempt. At a slot that is itself
   an entry target, its initial presence follows from entry agreement,
   hence the unchanged descriptor counts it as filled. This is exactly
   the information missing in `windowAboveEntry`. Disjoint subtrees
   and constants retain their input values. Handle targets per element
   and the kind separately, including the empty list.

These are proposed lemmas. The intended conclusion is the existing
`RowHeldFit`. The proof can take parallel statements as implications
until the join. No run premise should test the conclusion, and no use
of `FramesAgree` is available to prove one of its own steps.

#### Does an entry variant fact follow a rebinding under a cover?

The order proposed in #921 would still allow two bindings at the start
of a node. For a payload step below a cover, `payloadRejection` asks
about the written base. `ProvesHolds` interprets it on node entry.
`resolveFormation` instead follows the bindings made so far. Does that
distinction affect the fit even with the two repairs above?

In `choiceAfterRebind` the first field holds a linear window whose
slot 0 is full. The second holds a ring whose slot 1 is full. Both have
length 1 and capacity 2. Vary only whether the loop moves the cursor
to the second field. At node 5 the old reference names the first field.
Alias the cursor, then form a reference through that alias using the
first variant's subscript cell at logical offset 0. Supply the variant
fact only at node 5 when checking the program and the run.

The distinction matters for `RowHeldFit` if the two programs meet the
decidable premises, the variant fact holds at node entry, both runs
realize their rows, both final selections and output shapes hold, and
only the second reference names a vacant slot. A failed premise, a lost
selection or a failed control would rule out this example. Test the
proposed correction by requiring failure of realization only at the
second formation that selects the wrong variant.

**Result.** With main's definitions (the `proof` check of `f1cbec5c7`,
[run 50484942994](https://github.com/Ming-Research/Whitefoot/actions/runs/50484942994),
2026-12-19), both runs meet the premises the section names, the final
selection and the output shapes hold at node 5 in both, and the reference
of the moved cursor names a vacant slot. Only that run's step at node 5
fails realization (`choiceMissed`). The formation's checks in the store
before it [REF-1, OP-4] exclude it, and no fact at the row's end does.

#### What the end of a row cannot give, on main (#1137)

Main changed since the probes above. Realization now judges each access,
formation and reference argument in the store the step's earlier accesses
leave (decision `l4-realization-judges-each-access-in-the-store-before-it`),
and `formationStep` checks each subscript against the actual base's `len`,
below a cover too. A formation may therefore follow a write in its node.
So the "input store" of the proof route's step 1 above is not the store a
binding's fit can be stated in. The binding's own store is.

The `proof` check of `f1cbec5c7` (run 50484942994) held every expectation of
the sections "A window passed to a parameter the row does not reach, over a
reached slot" and "Facts proposed beside `RowSelected`, over runs" of
`proof/Fixtures/OwnershipCounterexamples.lean`. Runs 50482459701,
50484028337 and 50484533355 failed only at expectations of the probe's own
form. The node of its write first lacked the scope exit an assignment's
node ends with (`controlMatches`).

1. `RowHeldFit` is false on main. In `slotAtEntry 1` the callee shortens the
   window through `p`. Then its row forms `s` directly at the entry target
   of `r`, which its row does not reach. The run meets every premise
   (`premisesMissed` is empty), realizes every step and agrees on entry to
   function 1 node 1. `RowSelected` and `fitsIn` hold at the row's end, and
   the target of `s` is vacant. `rowHoles` exempts it, since it lies under
   `p`'s reached target. The formation has no subscript, so
   `formationStep` checks nothing. The trial of `82b0f6ead` above applied
   `slotRootTyped` to formation roots, and that judgment refuses the run
   (`formationRootsTyped`). No accepted case of `labeled` fails it on main
   ("accepted cases either clause refuses").
2. A reference can lie outside the activation, under no reached entry
   target, and contain one the row writes. In `windowOverSlot`, the caller
   passes `&w` to `p`, which the row does not name, and `&w[1]` to `s`,
   which it writes. The callee forms `r = &p^` and writes `s^`, in one node
   or two. Both runs meet the premises, realize every step and have no
   finding. The step's only row hole is `w`'s slot 1, and `r`'s final
   selection fits. Forming a reference is not an access [EFF-2], so the
   row need not name `p`. Together with `windowAboveEntry`, this shows the
   proof must read how `w`'s length counted the slot before the row's end.
3. Four facts hold in every step that realizes its node, does not transfer
   and agrees on entry, over the accepted cases' runs, the seven runs of the
   row statements and this section's runs. Each is reported where it fails
   (`rowFitFindings`, `deadRooted`):
   - at the last binding of a valid output holder, its selection fits with
     no place exempt in the store the binding leaves. This fails only at
     `slotAtEntry 1`, function 1 node 1;
   - after each later access, or from the row's start, each selected place
     holds a value or lies under the pending destination. This never fails;
   - after each access, each target a reached reference parameter was passed
     holds a value or lies under the pending destination. This never fails;
   - in no state of any function's pass does a valid reference variable
     have a location rooted at an own-mode binding the state holds dead.

   The selection's fit in the store on entry to the node fails only at
   `slotAtEntry 1` as well. Since a formation may follow a write, these runs
   do not make it a fact.

**Occupancy, on `38f1cbd8e`.** The `proof` check of `38f1cbd8e`
([run 50486432490](https://github.com/Ming-Research/Whitefoot/actions/runs/50486432490),
2026-12-19) held three more expectations of `rowFitFindings` over the same
runs:

- at the last binding of a valid output holder, each selected place that is a
  window's slot is among the slots its storage's `len`, `head` and `cap`
  count filled (`slotFilled`) in the store the binding leaves
  (`RowBindingOccupied`);
- at the row's end each such place is counted filled or lies under the
  pending destination (`RowEndOccupied`). Both fail only at
  `slotAtEntry 1`, function 1 node 1, so the check fires on the
  counterexample and nowhere else;
- with `keepsAccess` strengthened to refuse a write of a descriptor word of a
  storage the selection holds a slot of, or of a range's base (`slotWords`),
  `rowFindings` finds no `RowInvalidationSound` (`KeepsSlotWords`). No run
  writes such a word while such a selection is held, so this shows only that
  the stronger test refuses no run, not that it catches one.

**A binding's fit is not the fact to state.** `evTyped` judges no value that
an assignment or initialization writes (its last case), and realization
judges shapes only at the step's end (`fitsAfter`). A node may therefore
write a value not of its type's shape and overwrite it before its end, and a
formation between the two sees it. The first fact of the list above holds
over the runs, but no premise makes it hold (inferred from the definitions;
no run shows it). What a formation does establish is each subscript's bound
against its actual base's `len` (`formationStep`), so the descriptor counts
the slot filled. Occupancy, not fit, is the robust fact at a binding.

**What a proof of `RowHeldFit` reads.** For each place `q` a valid holder
selects at the end, where no pending destination covers `q`:

- in the activation, `q` lies in an own-mode binding `x`. `x` is live in the
  output state: no valid reference variable has a location rooted at a dead
  own-mode binding (the fourth fact, a static fact of the pass). `q`'s fit
  is projected from `x`'s (`RowLiveFit`) along `q`'s typed position
  (`Held.qualified`, `Loc.knownTyped`). A typed position needs every slot
  above its last one present (`RowEdit.route`). Where the last position is a
  slot, the window has its shape and the descriptor counts the slot filled,
  so it holds a value;
- under a reached entry target `e` not rooted at a constant, the same
  projection from `e`'s fit (`RowEntryTargetsFit`), with the two typed
  positions composed from the common root (`RowEntriesTyped`,
  `holderTyped`);
- otherwise, for a binding of another activation, every write there lies
  under a reached `writes` entry (`writesUnderRow`, proved). A constant is
  never written. For object state the same coverage does not follow from
  that theorem. Even the type at the root can change. See “A state
  containing a reached target (#1518)” below for the counterexample and
  the proposed argument for the outermost targets inside `q`.

Occupancy at the end comes from occupancy at the last binding. For a holder
the row does not bind, it comes from entry (`RowEntryHolder` and frame
agreement). Each later access keeps it if `RowAccess.Keeps` excludes writes
of the descriptor words of each storage the selection holds a slot of, and of
a range's base. `selectionReads` today has the words along the location's
known prefix only. It leaves out a slot below a cover's known prefix and the
target of a reference reached through a dereference. The facts the proof
then takes are occupancy at the last binding, a statement beside
`RowLastBinding`, and live roots, a static statement. It also takes the
statements of parts 4 and 5. The second and third facts of the list above
become lemmas of the proof, not statements.

Most selected slots are already counted filled by `RowSelected`. For a
location that is a path, `locSelects` requires its one target to be the
slot that `concretize` gives from the stored `head` and `cap`. `Loc.boundedAt`
holds each subscript of the known prefix below its base's `len`, both in
the store of the prefix (`Realizes.lean`, `Places.lean`). That this bound
makes `filledEnd` count the slot is inferred for each storage kind. So
`RowLastBinding`, `RowSelectionKept` and `rowSelected_at_finish` already
carry occupancy to the end for such a slot. A cover is bounded only along
its anchor, so a slot below a cover's known prefix needs
`RowBindingOccupied` and the descriptor words that `slotWordsKept` keeps. A
slot that is itself an entry target needs no occupancy.

That test is a conjunct of `keepsAccess` of its own, and `wordsKept` stays as
it is. Part 5c4d's walk concludes `wordsKept` for every location, covers
included, from what it observes along the known prefix (`rowEditKnown`,
`words_of_known` in `OwnProofs/RowEdit.lean`). It observes nothing below a
cover's anchor, so a `wordsKept` widened to those words would no longer follow
from it. Part 6b's `RowKept.preserve` reads `keepsAccess` as its two tests
and is the one merged proof the third conjunct changes.

The test takes a target's last two steps as a slot only where the place
above them has a storage type in the store before the access
(`RowEdit.storageAt`, as `slotFilled` reads it). A record's fields can sit at
the offsets of a storage's words and slots. In `joinedRecord`
(`Fixtures/OwnershipTargets.lean`, "A joined location that reads a field as
a length"), the cover `y` selects `x.2.3.0` while the program writes
`x.2.0`, and `y` stays valid. An untyped test would read `x.2.0` as the
length of a storage and refuse that write, and `RowInvalidationSound` would
be false of a run that meets every premise. Part 5c4d's `RowEditShares`
concludes `RowAccess.Keeps` for every holder that survives its event, so the
third conjunct reaches that statement too. For a pop, its own clause that a
surviving holder does not overlap the window's filled part gives the
conjunct (inferred).

Live roots are needed on entry as well as at the end. A holder the row does
not bind has its slot counted filled on entry from its window's shape,
which frame conjunct 1 gives only for a binding live in the input state.
The probe `deadRooted` checked every state of each function's pass, the
input states included, so `ValidRootsLive` is stated over all of them
(`Realized.stateAt` and `Realized.outAt`).

**Applied, in part 6c1.** Part 6c1 makes both corrections and states the
two facts; the fixtures are in `proof/Fixtures/OwnershipCounterexamples.lean`'s
section "What a valid holder selects at the row's end (#1137)".

- C1: `evTyped` judges the place of a formation and of a selection through a
  reference by `slotRootTyped`. `callsTyped` refuses both `slotAtEntry`
  programs: "direct entry target, premises missed" reads `[[], []]` on the
  corrections' parent
  ([run 50492963224](https://github.com/Ming-Research/Whitefoot/actions/runs/50492963224),
  a trial commit on `00b02925a` that only aligns one fixture's store) and
  `[["callsTyped"], ["callsTyped"]]` with them (`4cfe50651`,
  [run 50494215257](https://github.com/Ming-Research/Whitefoot/actions/runs/50494215257)).
  The control `slotAtReachedEntry` forms `s` at the entry target of `p`,
  which its row writes, and meets every premise, runs to status 0 with no
  finding, and its final selection fits (same run). C1 also refuses the two
  formations of `coverWritesBinding` rooted at the reference variable `pair`
  with no referent step, which node formation already refuses.
- C2: `keepsAccess` takes the roots' declared types and adds `slotWordsKept`
  beside `wordsKept`. In "a window's len written under a cover's slot and
  range", REF-2's tests, `wordsKept` and `keepsAccess` read `[true, true,
  true]` for both selections on the parent (run 50492963224) and `[true, true,
  false]` with C2 (run 50494215257). In `coveredElement true false`, a step
  that realizes no node, `keepsAccess` now refuses the redirected write of the
  ring's head word for the cover `r` as well as for `s`. With the storage type
  test dropped (a trial commit on `4cfe50651`,
  [run 50494213398](https://github.com/Ming-Research/Whitefoot/actions/runs/50494213398)),
  `joinedRecord`'s "record field write, run findings" reports
  `RowInvalidationSound` at `y` and the map expectation's `keepsAccess`
  entries turn false; with it both hold (run 50494215257).
- The statements: `RowBindingOccupied`, with `RowLastBinding`'s quantifiers,
  for the slots of a storage in the activation or strictly under a reached
  parameter's entry target, and `ValidRootsLive` over every state of the
  pass. `slotFilled` passes a place under a record at a slot's offsets,
  which the probe's form counted unfilled. The harness reports
  `RowBindingOccupied` at `slotAtEntry 1`'s function 1 node 1 and in no other
  run of the harness, and `rootFaults` finds no dead root in the accepted
  cases, the accepted and formed cursor programs, the run programs and the
  row statements' runs, while it reports a constructed state that holds one
  (run 50494215257). The probe's `rowFitFindings`, `fitRunFindings`,
  `deadRooted`, `paramTargetRootFree` and `formationRootsTyped` are removed;
  their results stay above.

### A state containing a reached target (#1518)

The last case of “What a proof of `RowHeldFit` reads” needs a separate
argument for object state. `OutsideActivation` in `OwnStatements.lean`
requires a binding of another activation. `outsideAct`, used in
`selectedIn`, also includes state. So `WritesUnderRow` does not give the
claimed coverage for that case. Even without a write to the object, can
the type of its state change in the row?

`RowRun.result` in `OwnProofs/Interface.lean` asks for the result of
`execRow`. A second atomic begin writes the new binding there, before
`applyControl` in `Interpreter.lean` stops a nested statement.
`Body.atomicsFormed` checks one body. The draft's [SHARE-2] excludes a
call that may wait inside a statement, so this is a question about the
domain of the Lean statement, not a source program. In `Realizes.lean`,
`argsTyped` checks the mode of an owned argument and `argsMatch` checks
its shape. `fitsF` in `Places.lean` accepts a handle at any handle type.
`stackRootTy` reads the first matching atomic binding on the stack.

The probe `stateOverField` in `Fixtures/OwnershipHeldFit.lean` passes the
handle and a reference to a record field at the offsets of slot zero. The
callee begins a statement with a handle declared to have a window as its
state. The field is the one reached entry target. Compare length zero with
length one, then keep zero and give the callee the caller's state type.
Reject the proposed counterexample if the program or walk misses a
realization premise, if the second begin is unreachable, if the input frame,
target map, output selection, fits or other row obligations fail there,
or if removing the exemption for the field does not lose fit precisely
in the length-zero window. The control must stop for nesting in all three.

**Result.** [Proof run 50580560797](https://github.com/Ming-Research/Whitefoot/actions/runs/50580560797)
on `272bfb5f4` passed. These are executable checks of the judgments, not
a theorem negating the statement. `staticPremises`, `noReboundHolders`,
`insAgree`, the initial constants check and the walk with `realizedTest`
pass in all three runs. These are the data used by `realizes_of_walk`
in `WalkRealizes.lean` with `cells_lawful` and the unpatched lowering's
creation walk. The facts lists are empty, so no positive answer needs
justification. The walk tests realization at every machine, including the
one with the stopped control. It does not demand progress.

At function 1 node 0 the running frame agrees and shares targets with
the empty map. The entry target lies at `[Layout.slots, 0]`. The input
state type is `WindowRecord`. The row leaves the state itself unchanged,
the entry typed, the new binding valid and its selection at the whole
state. `finalFit` checks `RowSelected` and `fitsIn` with no pending
destination. `rowFindings` and `rootFaults` report nothing.

| Callee's state type after the row | First word | `heldFits` | `RowEventsAgree` finding |
| --- | --- | --- | --- |
| `Slots<u64>` | 0 | false | function 1 node 0 |
| `Slots<u64>` | 1 | true | none |
| `WindowRecord` | 0 | true | none |

In the first row `windowShapedExcept` skips slot zero because its path
is exempt. Restoring the slot's value and type gives no evidence that
`len` counts it filled [WIN-1]. The two controls isolate that missing
fact. In particular, no write through a state root is needed.

**Comparison to make.** Can the model separate the two origins of a
state without excluding a reference to a handle or a write through a
reference to state? Compare requiring an empty holding list at an atomic
begin with requiring the following separation. When an entry target of a
parameter the row reaches is rooted at an object state, no atomic binding
of this activation names that same state in the input or output store.
The latter test uses only the stores, body and activation of the row.
Include a range's base for an empty range. Reject a candidate if it
admits the conflicting begin in any of the three runs, or if it refuses
an ordinary callee writing the state, a callee beginning a statement on a
handle passed by reference, a repeated statement or the containing window
with only a slot written, in a binding and in state. The second test
should distinguish entry from exit at the conflicting begin.

[Proof run 50581415099](https://github.com/Ming-Research/Whitefoot/actions/runs/50581415099)
on `71ef1fd9c` passed both comparisons in `Fixtures/OwnershipHeldFit.lean`.
At the second begin, the holding list was nonempty, separation held on
input and failed on output, in all three variants. The walk accepted
both tests at every running frame of `calleeWritesState`,
`statementThroughRefParam`, `statementInLoop`, `stateOverSlot` and both
forms of `windowOverSlot`. In `stateOverSlot` the caller holds the state.
The callee forms a reference to the whole window through a parameter its
row does not reach and writes the slot through one it reaches. The slot
is the sole exemption. It changes from 2 to 9, the whole window fits and
the program exits with status 0 without a finding. So a check ruling out
all parameters into state, or every state write outside an activation,
would lose a working case.

**Separate question about the last binding.** Remove the caller's
statement and reference argument. Pass just a handle to a word as an
owned argument. Does interpreting that handle as one to a window on
the first begin already break `RowLastBinding`? Compare the same code
with the callee declaring a handle to a word. Reject this explanation
if either version misses a realization or input premise, fails either
candidate check or fails to terminate normally, or the last binding
does not fail only for the mismatched declaration.

[Proof run 50582026734](https://github.com/Ming-Research/Whitefoot/actions/runs/50582026734)
on `fa0f15d60` passed. Both variants of `handleAtCall` meet the program,
walk, input frame and target map checks and both candidate checks. Both
exit with status 0. The sole finding at the first begin is
`RowLastBinding` for `w` at function 1 node 0 when the callee expects
`Shared<Slots<u64>>` and the state is the word 7. With the matching
declaration there is no finding. This is a separate problem for #1516.
The selection needed for `RowHeldFit` is missing here. The comparison
functions and this pair of runs are in that commit's
`Fixtures/OwnershipHeldFit.lean`. The maintained cases below exercise the
shared realization check directly.

**Scope of the correction.** The architect chose to separate the origins
at both boundaries (item 1518's question `state-origins`, option 1).
At both ends of a successful row, compare the objects named by the
same saved input selections of reached reference parameters with the
current activation's statement bindings. A reference to a binding holding
a handle is still a reference to that binding. A statement in a caller
can still supply the state. This is a local consequence to require of
the correspondence with [SHARE-2]. It does not enforce the full rule on
waiting calls. Stored bindings matter even outside the corresponding
source scope because `stackRootTy` reads them. A proof of correspondence
will have to account for them. Checking just the holding list at a begin
would catch nesting directly. To use it at an arbitrary later row one
would also have to connect saved targets and stored statement bindings
to continuous holding across calls, transfers and exits.

**Proof obligations after that choice.** Put `D = ctl.pendingDest` and
`E = rowHoles entry b act []`. The three statements below are open in
`OwnProofs/Interface.lean`. The executable comparisons do not prove them.

1. `RowSelectedOccupied`. For a selected place in the activation, strictly
   below a member of `E` or strictly below the state of a statement open
   on entry (together #1516's `rowEntryTargets`, through `Body.openState`),
   none of those places itself and uncovered by `D`, show presence or
   `slotFilled` at the end. A present value suffices for projection.
   A vacant final slot contradicts membership in the filled offsets of
   its fitting parent. Follow the suffix from the last binding or the
   input frame as in `rowSelected_at_finish`. A cover needs the words
   protected by `slotWordsKept`. An offset into an already captured
   range need not read a descriptor (`RowEdit.slotBase`). For a path
   with no fresh slot step, check separately that a surviving selection
   cannot lose the slot at an end take (`RowEditAccess.pop_survives`).
2. `RowOuterEntryOccupied`. For a selected external nonconstant place with
   no member of `E` above it or equal to it, only the outermost members of `E` below
   it need repair. Show `slotFilled` for each of those left uncovered
   by `D`. A covering member at the same place, even from a different
   parameter, leaves the target outermost. Presence alone fails the
   length-zero comparison. Follow
   the formation back to a fitting input selection containing the place.
   The input entry target holds a value there. Show the descriptor
   counted it. For state, exclude a local statement at this object
   using separation and `RowBinding.state_root_at`. Derive coverage for
   writes via resolved parameter paths. Keep the input root types fixed
   in the proof of preservation below. Compare the relevant root lookup
   only at the two ends of the row.
3. `RowHeldFit`. Project the final fits of live owners, open states and
   reached targets, aligning the typed paths at their common root.
   For constants use the declared
   root, since `typedAt` accepts every constant path. Elsewhere start
   from the final fit except at the holes `RowSelected` supplies
   (`selectionHoles`: `D`, `E`, the open state and the new binder's
   waiting state). The open state's whole fit is `openStateFit`.
   At each outermost exemption from `E` use its final fit and the second
   lemma for a slot. Retain the exemptions from `D` both above and
   below a projection (`exemptUnder`). Do this per selected element,
   keeping the range type check even for an empty range.

**Result for item 3 (#1577).** `OwnProofs/RowHeldFit.lean` proves
`rowHeldFit_of_occupied : RowSelectedOccupied → RowOuterEntryOccupied →
RowEntriesTyped → OpenStateRootTyped → RowHeldFit`. At #1577 it also took
`RowDestsNoSlots`
([proof run 50748569405](https://github.com/Ming-Research/Whitefoot/actions/runs/50748569405)
on `d7ddb7a36`), which #1647 removed (below). Each selected place is exempt by the holes at the row's
end; or lies in the activation, where a live own-mode binding's fit is
projected down (the binding is live by `validRootsLive`, and the holder's
location is rooted there because entry targets lie outside, by
`passedRefsOutside`); or lies under a named constant, whose declared fit
the row keeps (`execRow_consts`); or is a member of `E` or the open state,
or strictly below one, whose fit is projected; or lies above every member
of `E` it holds, whose outermost members are restored, each counted filled
by `RowOuterEntryOccupied`. #1577 added two open statements to
`OwnProofs/Interface.lean`:

* `OpenStateRootTyped`: at the row's end, the stack gives the open
  statement's object that statement binding's declared type. A row-local
  proof was thought likely (inferred, not tried) from two lemmas, with no
  induction over the run. The first: the open binder is a valid holder of
  the input state, an argument over the analysis's final pass
  (`opensOnEntry`, the begin's binding in `evStep`); the entry agreement
  `d.agrees` then types the state in the entry store. The second: the
  activation's statement-binding records are unchanged over the row.
  The lemma #1573 had then gave that only for a state that no
  statement binding of the activation holds, and a statement binding holds
  the open state; `atomicSources_holder` refuses a begin while the open
  binder is valid, and no other event writes a binder record. The work
  follows option 1 of question `open-state-type`: the statement is a
  premise, for a later item to prove by these two lemmas (item #1648 did
  the second and the combination, and found the first false in general;
  item #1620 proved the statement from a run invariant instead; see
  "Result for item #1648" and "Result for item #1620" below).
* `RowDestsNoSlots`: no pending destination is a storage's slots
  component. `fitsF` exempts a storage's slots one offset at a time, so a
  hole at the component itself exempts no slot, while `holdsFitExcept`
  and the occupancy statements exempt every place under it. With such a
  destination over an entry target that is a slot of a storage the
  selection holds, the row's fits give nothing about that slot, and the
  restored fit still checks it. Call, creation, share and join
  destinations are bindings. Only an update's resolved target could be
  such a component, and no merged fact excludes it for a copying update,
  whose access is a read that `RowEdit.editTyped` did not type then. No run
  has shown such a destination: it is a gap in what the premises state,
  not a counterexample. The work follows option 1 of question
  `slots-destination`: an open statement, for a later item to prove from
  the typing of an update's resolved target.

**Result for `RowDestsNoSlots` (#1647).** The statement is gone, and no
premise replaces it. The two exemptions differ only at a hole that is a
storage's whole slots component. `Fixtures/OwnershipTesting.lean` shows
this: such a hole exempts no slot from `fitsTyExcept`, while
`holdsFitExcept` exempts the slot place under it. In the draft no place is
such a component. A resolved place is a root and field, payload, index,
range and page steps ([OWN-7], `spec/next/kernel-spec.md` line 1222). A
reference's path has the same steps ([REF-1], line 1349). An update's
target is a place named by such a path ([OP-12], line 1634). So the
draft's text needs no change.

The restoration now excludes such a hole by what the hole holds, not by its
type. `restore_core`'s premise `slotsH` asks that no hole under the place
holds an aggregate at a storage's slots component. The storage's own fit
requires that component to hold one. `RowOwners.dest_holds` states what a
pending destination holds at the row's end, from facts `rowOwnersLive`'s
proof already read:

* A call's, creation's, share's or join's destination is a whole binding
  (`pending_shape`).
* A consuming update's target is vacant (`update_vacant`, `vacant_run`).
* A copying update's target has a primitive type (`land_update`, from
  `resultsLandDead`), and what it holds fits that type (`fit_update`, from
  `pendingFit`).

`fitsF` keeps its definition; its docstring now states the convention.

Routes weighed. Each was not taken for the reason given:

* Proving the statement from the typing of an update's resolved target.
  It needs two things. First, that the accesses after the target's read
  keep the parent's address type. Second, for a copying update through a
  reference variable, that the variable's selection is typed where it is
  read, which reads an open statement. Its size was guessed at about 1000
  lines.
* Changing `fitsF` so that a hole at the slots component exempts every
  slot. This changes a definition every merged fit proof reads, and works
  in progress read it too. It would also give the model a case no program
  can form.
* Adding a typing check of the destination to the realization. This would
  turn a fact the model can prove into an assumption about the
  implementation.

No counterexample to `RowHeldFit` was found, and no probe was run.
The general lemmas the proof reads are each proved once beside the merged
special case: `fitsF_mono` and `holdsFit_mono` in `OwnProofs/RowSteps.lean`,
of which `fitsF_with_holes` and `holdsFitExcept_with_holes` are the cases
with nothing exempt; `partsFitF_at` and
`slotsFitF_at` in `OwnProofs/Consequences.lean`, of which `part_fit` and
`slot_fit` are those cases; and `ov_get_path` in `OwnProofs/Overlap.lean`,
of which `ov_get_below` is the case of one index.

**Result for item #1648.** `OwnProofs/OpenStateRootTyped.lean` proves
`OpenStateRootTyped.open_state_type_of_valid_entry` ([proof run
50813307118](https://github.com/Ming-Research/Whitefoot/actions/runs/50813307118)
on `b0c4830b5`): if the analysis's state on entry to a row's node holds a
valid reference variable `x` of the row's body whose binding holds a whole
state `q` in the store the row starts from, and `x` is declared as a
reference to type `t`, then at the row's end the stack gives `q`'s root the
declared type `t`. Its parts: the entry agreement types the state in the
store the row starts from (`entry_type`); the holder is a valid input holder
naming a state, so `atomicSources_holder` excludes a begin from the node
(`no_begin`); no access the row makes that writes or consumes is a whole
statement binding of any frame (`RowShares.placed_roots`: a whole-binding
write is a bound reference, a begin, an own-mode binding or an undeclared
name, and a write of a place is at a typed address of an own-mode root), so
the stack's search for the binding that names the object finds the same
binding (`RowShares.boundary_types`, which #1636 proved for every event
boundary in place of this item's lemmas for the row's end). It is a theorem of one
row with the holder as a hypothesis, not a replacement of the open
statement.

The first lemma, that the statement open on entry is a valid holder of the
state on entry, is false of some accepted, formed bodies.
`Fixtures/OpenBinderDeadPredecessor.lean` has a function with one reference
parameter and no own-mode binding: node 0 begins the statement, node 1 has
no predecessor, and node 2, inside the statement, has nodes 0 and 1 as
predecessors. `opensOnEntry` labels node 2 open and node 1 not reached, the
body is accepted, `atomicsFormed` and `programFormed` (`atomicsClosed`
admits a predecessor the label does not reach, and the function has no scope
that `scopesClosed` could compare); `passStep` still gives node 1 a state,
with no binding of the statement, and `joinHolders` makes the binding invalid
on entry to node 2 (`unboundOnEdge`), so `staticValid` is false there. The
control, with the edge from node 0 to node 1, has it valid. A row at
node 2 takes the analysis's state on entry as its input, so for the first
body the input holds the binding invalid and the theorem's hypothesis
fails there, though the machine reaches node 2 only through node 0. This
shows that `OpenStateRootTyped` is not derived row-locally for such a body;
it does not show the statement false. A row-local proof of it needs either
the clause "every forward predecessor of a node the label opens is reached
by the label" in `Body.atomicsFormed`, or the same hypothesis in the
statement. The rest of the first lemma, for a body
with no such predecessor, is an induction over the analysis (events that
leave the binding valid, the join, the rounds of the loop headers'
summaries, and the label's correspondence to the analysis); the size is
guessed at 1,500 to 3,000 lines. Item #1620 proved `OpenStateRootTyped`
by another route and removed `open_state_type_of_valid_entry`, `entry_type`,
`no_begin` and `rootTy_of_typedAt`, which nothing else used.

**Result for item #1666, corrected by #1705.** #1666 asked whether the binding
of the statement open on entry to a node is always a valid reference variable of
the analysis's state on entry (`staticValid`) when every node is forward
reachable, and answered no with `Fixtures/OpenBinderWriteThroughParam.lean`
([run 50835301874](https://github.com/Ming-Research/Whitefoot/actions/runs/50835301874)
on `91d24e0f7`). The body has two reference parameters, `p` (a handle) and `q` (a
`Box<u64>`): node 0 begins the statement on `*p`, node 1 writes `q^` whole, and
node 2 is empty and inside the statement. The model then ended the binding at
node 1, because no judgment separated a reference parameter from an object's
state.

That was a gap of the draft and the model, not a property of the language. A
statement begins only where its strand holds no state [SHARE-2, WAIT-1], so no
reference parameter names a state the function opens. OWN-7 now says that places
of different roots do not overlap, and that each reference parameter's referent
and each opened state is a root of its own. At node 2 of that body the binding is
valid. So the counterexample is withdrawn, and with it the claim that no proof
through validity can exist for forward reachable bodies. No proof of the
statement for such bodies has been given either: `openStateRootTyped` does not
need one. The dead-predecessor body of #1648 still shows that the statement is
false of bodies the program form admits.

In the model:

- The answer is `Query.apart`'s. `rootsApart` still leaves the pair undecided,
  since it reads no body: separating it there would give every proof that reads
  `rootsApart` the statement's premise to carry. `apartGround` accepts the pair of a reference parameter
  of the body and the state of one of its statements with no row entry, and part
  L6's `rowApart` answers it so, for the same pairs (`besideOpened`).
- The ground is checked of each realized step. `atomicSources` and
  `Body.refsOutsideState` read every reference parameter, where they read only
  those the row reaches. A function that passes on a parameter its row does not
  name needs this: `stateWrittenWhole` in `Fixtures/DraftReferenceGaps.lean`
  writes its state whole and then passes such a parameter to a function with an
  empty row.
- `ParameterStateApart` (`OwnProofs/StatesApart.lean`) says that the answer holds
  in the store a step starts from. Its proof reads `atomicSources` and no answer
  of the judgment. `StatesApart.at_access` and `at_boundary` give the same ground
  in the stores inside a row: a row that begins no statement binds no statement
  binding (`binder_kept`).
- `RowComparisons` has a second alternative for this pair, whose roots select
  different storage (`RootsBeside`). No row entry covers it.

What stays conservative: two reference parameters, one of which no row entry
names, still overlap for the judgment, since no caller compared them.

**The other gaps #1705 closed.**

- *A write through a loop's cursor* (O5636). `mayProperPrefix` took a write below
  a cover `R.**` to be a possible proper ancestor of every path under `R`'s root.
  Each place under a cover is at or below its anchor, so it is no proper ancestor
  of a path at or above the anchor. `mayPrefixOrSelf`, which judges a consumption,
  needs the path to lie strictly above the anchor by selection depth, because a
  range and its elements are at one level and a parameter may start at captured
  elements.
- *A loop entered with two covers of one root* (O5677). A header's description
  gives each root one cover with the longest common prefix [REF-1].
  `Holder.joinCovers` contributes each entering cover to the paths by
  `contribute`, after `Holder.atHeader` and before the summary joins, in both
  branches of `passInput`.
- *A row at operands of one value* (O5683). `ScalarRow.singleFacts` publishes the
  row's integer result where each operand's interval is one value [OP-17], read
  from `row.eval` for every row alike (part L5's `Singles.lean`).

**The form of an atomic statement in a body (O5637).** A body has one form for
every statement: its own binding, which only its begin binds, and, where the
source rebinds the name in the block, a reference variable formed from that
binding at the block's start, which carries the source's name.
`Body.atomicsFormed` refuses a body that rebinds the statement's own binding,
since `rootSel` reads the opened state from it. `reboundBinding` and
`reboundAlias` in `Fixtures/DraftReferenceGaps.lean` are the two forms. The
relation of a source body to this form is #762's. The machine's row for an atomic
statement (`Rows.lean`) binds only the source's name today, so realizing the form
from source also needs that row to bind the statement's own binding.

**Forward reachability (O5529).** The program form does not require every node to
be forward reachable [FN-11]. So it admits bodies the draft excludes, such as the
dead-predecessor body, and the analysis can hold invalid there a reference that is
valid in every source program. This is left out by choice: a theorem over the
larger set of bodies holds of the source programs in it, and the one statement
that needed the restriction was proved without it.

Background item 3 (O5548), the compiler's verdict on an unreachable statement
inside an atomic statement. The compiler binary built at `91d24e0f7`, run with
`--check` ([workflow run 50835300787](https://github.com/Ming-Research/Whitefoot/actions/runs/50835300787),
a temporary workflow since removed), gave these verdicts. A `main` whose atomic
block holds `if byte^ != 9_u8 { return ...; let missed = 0_u64; }` is refused
with `FN-1 UnreachableStatement` at `let missed = 0_u64;`; the same statement
after a `return` in an `if` outside any atomic statement is refused the same
way; the atomic program without that statement is accepted (exit 0). So the
compiler's own check refuses such a statement inside an atomic block before the
analysis runs, and the dead-predecessor shape does not reach it from source.
The compiler is unchanged.

Item #1620 proved `OpenStateRootTyped` by a route that does not read the
analysis's validity (below).

**Result for item #1620.** `OpenStateRootTyped` is proved: the theorem
`openStateRootTyped` in `OwnProofs/OpenStateRootTyped.lean`
([proof run 50843972277](https://github.com/Ming-Research/Whitefoot/actions/runs/50843972277)
on `3550eed6d`, every stage passing, the theorem table and Lean's three
standard axioms included). Because of the fixture of #1648, the
route takes the type at the row's start from a fact of the whole run rather
than from the entry agreement. `OwnProofs/StatementBindingsTyped.lean` proves
`StatementBindings.bindersTyped_reached`: at every machine a realized run
reaches, each statement binding of a frame (`BinderSet.Binder`, from which
`BR` is now built) that holds a reference to the whole state of an object is
declared a reference to a type the object was created at (`CreatedAs`), and
two such bindings that name one object are declared alike. The induction is
over the run's steps (`reaches_invariant`), following the step cases of
`hold_step`:

* the start's store holds only constants;
* a step leaves each frame's activation at a node of the same function, or
  pushes a frame whose activation no store root had (a call's next count, by
  `PlaceFrame.Bounds.number`; a start's child, by `Bounds.child`) and whose
  statement bindings are no argument names (`Body.boundNames` is the
  parameters and their entry names, which `Guards.binder_not_param` and
  `binder_not_machine` exclude);
* a row keeps the root of every statement binding but the one its node's
  last event begins (`BinderSet.row_keeps`, with a begin only last by
  `RowFacts.steps`);
* the controls and owed steps other than a begin write only values that hold
  no reference (`StackOrder.Plain`: a return, creation, further handle,
  release, end of life or join), keep the store, or bind arguments only in
  the new activation;
* at a begin, `SharedStates` checks every binding of the strand that names
  the object, in the store the row leaves, against each type the object was
  created at (`beginAtType`). The type is the one an older binding naming
  the object has, or else the creation that `WalkOrder.objects` recovers
  from the machine's walks.

The invariant's hypotheses are `R.Reached m` and machine facts only, with no
frame agreement or open statement. `openStateRootTyped` combines it with
`RowShares.boundary_types` (#1636, in place of #1648's lemma for the row's
end): the node is inside the statement, so by
`Guards.open_label` it begins none, and the stack's type at the row's end is
its type at the row's start. There the search stops at the running frame,
whose open binding names the object, at the first binding naming it, which
the invariant declares as the open binding.

The change is 708 lines of new module, with the `OpenStateRootTyped.lean`
rewrite removing the conditional theorem. Stage times on that run were all
within budget: `proof-build-cached` 15.0 s of 86 s, `proof-runs` 22.4 s of
30 s, and the others under 4 s each of 10 s. `RowHeldFit` stays open while
`RowSelectedOccupied` and `RowEntriesTyped` are.

#### What the atomic source check already supplies (#1517 and #1518)

At #1517's `65c4af094`, `Held.namesState` inspects the base as well as
the targets, so an empty range rooted in state counts. Its answer forgets
the object identity. The first clause of `atomicSources` excludes any
valid input holder naming state at a begin. The second looks up each
row parameter's saved entry selection. If one names state, the node
cannot begin a statement and no access can have a local state location.
`Body.inRow` is membership by parameter name, and `rowsOnRefParams`
gives the reference mode. Thus the second clause already excludes a
local state write in the coverage argument above. There is no need to
derive that exclusion by reconstructing all the holder locations.

Neither clause compares a particular object's identity with the local
binding records used by `stackRootTy`. The check takes only the input
store. Test the two boundary comparisons separately against the same
saved input selections, without short circuiting on #1517. For the three
`stateOverField` and two `shadowStateType` runs, expect no earlier
conflict, then a refusal by #1517 and by the output comparison alone
of the two new comparisons. Also vary just the stores at a parameter
read to separate input from output, the two objects, activations and
the base of an empty range. These last inputs test logical implication
between local checks, not reachability in a program.

At #1516's `205b41fa3`, `stateReopen` ends a statement and the scope
of its binding before another begin. `scopeExit` records a scope end
without necessarily clearing the stored reference. `reopenedType` checks
that the holding list is empty while the old record is still present.
Require both source checks and both comparisons to allow the matching
declaration. A mismatched declaration should still expose the separate
last-binding failure. Reject a rule that infers a live statement from a
record alone. Retain normal calls through a parameter, a handle passed
by reference, repeated statements and the containing-window controls.

**Result.** [Proof run 50585209685](https://github.com/Ming-Research/Whitefoot/actions/runs/50585209685)
on `a3989e800` passed the comparisons in
`Fixtures/OwnershipHeldFit.lean`. The relation at that revision still
accepted all five second begins. The table gives the three independent
results at their only conflicting node (function 1 node 0), and on
modified inputs to an ordinary parameter read there. The first column
of results combines the two clauses at `65c4af094`. The last two compare
the object named on entry with local whole-state bindings in the
indicated store.

| Input | Begin and access rules | Entry | Exit |
| --- | --- | --- | --- |
| Three field and two whole-state runs | fail | pass | fail |
| Parameter read, binding only on entry | pass | fail | pass |
| Parameter read, binding only on exit | pass | pass | fail |
| Parameter read, binding at both ends | pass | fail | fail |
| Empty input range, entry reference removed on exit, binding only on exit | pass | pass | fail |
| Different object, different activation, reference to a field instead of the whole state, or parameter absent from the row | pass | pass | pass |

Removing just the holders or just the row at the second begin still
failed the first column. Removing both passed. A local state access
without a begin failed that column with the reached parameter. The
three raw field fits stayed false, true and true. All seven ordinary
controls, including `readPassedState`, exited with status 0 and had no
source conflict.

Both `stateReopen` variants passed all three columns and exited with
status 0. At function 0 node 6 the holding list was empty. With matching
declarations removing the old record from type lookup made no difference.
With the ring declaration it changed the result from `u64` to
`Ring<Shared>` and restored the typed position. Only this run reported
`RowLastBinding` there. Neither run has a reached parameter into that
state. These examples distinguish lookup from holding. General evidence
that a lowered program satisfies the source restriction, including for
closed scopes and transfers, remains due from #1225.

**Use in the proofs.** The shared `atomicSources` of parts 4d and 6c2a
checks both boundaries with `Held.allStates` and `Body.stateApart`.
`stepRealizes_atomicSources` extracts it from a successful row.
`atomicSources_holder` rules out a valid holder naming state at a begin.
`atomicSources_entry` projects both comparisons for an entry target or
base. `atomicSources_noLocalState` excludes a begin and a local state
location, as needed with `matchedNodeWrite`. `RowRun.entry_state` gives
the entry and access facts for a member of `E` rooted in state.
The boundary comparisons alone say nothing about intermediate stores.

Item 1516's state obligations (see the investigation at `c8baab9a1`)
separate type correspondence at begin from contents before a guard,
on exit from a row editing the state and at handback. A begin can wait
while another strand is editing. No occupancy argument may read the new
state then. For an already open statement, use the captured object of
the binding identified by `Body.opensOnEntry`. Its whole state gets
the exit fit, and strict descendants need the same projection argument
as a local owner, starting with part 4c's binding occupancy. This does
not add the state to the parameter targets `E`. For the state supplied
by a caller, use the entry targets as in `stateOverSlot`.

**After #1516's shared state checks merged.** Two of #1516's checks
change the observations at the second begin. Its creation type check
(`beginAtType`) also refuses the begin in both window views of
`stateOverField` and in the mismatched `shadowStateType`. Its creation
type and guard state checks refuse the ring declaration of `stateReopen`
at function 0 node 6, and its open state check at node 7.
The source check still passes both `stateReopen` variants. The begin
row's agreement now leaves the new binder's state unchecked until its
guard reads it (`Control.waitingBinder`). So the harness reports no
`RowEventsAgree` finding in the length-zero view. `finalFit` still
shows the window losing its fit without exemptions. The source check
remains the only check that refuses the nested begin in the view at the
created type. With every whole-state declaration checked against the
creation, the stack lookup of a state root gives one type whichever
binding it finds. That fact may serve obligation 2's boundary type
argument instead of the separation (guess, not yet proved).

**After #1517's begin restriction merged.** The merged `atomicSources`
also refuses a begin while the running frame's reached entries or
argument temporaries, or any frame below it, hold a reference into state
(`Body.refsOutsideState`, `callersOutsideState`). The first column of the
table above was measured against #1517's `65c4af094`, which checked only
valid holders. The row comparisons and the access restriction are
unchanged. The unit inputs in `Fixtures/OwnershipHeldFit.lean` give the
frames below as holding no state, except for one whole-relation check.
At the second begin of `stateOverField`, the caller's open statement
binding names the state, so the whole relation refuses that begin even
when the running frame's holders are all invalid (`holderOrigins`).
`atomicSources_holder` now reads the holder clause from
`refsOutsideState`. Since #1705 both clauses read every reference parameter, not
only those the row reaches, so removing the row leaves them as they are
(`isolate`, `stateSourceInputs`).

Item 1518 supplies the shared conditions and the two statements.
Items 1575 and 1576 prove obligations 1 and 2 above. Item 1577 uses
their statements for obligation 3. All three can proceed independently
after the statements merge. The comparisons establish no general
occupancy or fit theorem.

#### Preserving an outermost entry slot with the input root types (#1576)

The second half below, from the start of the row to its end, no longer has a
proof of its own: #1636 proves the same equality at every event boundary and
for every reached entry slot, outermost or not ("Entry occupancy: the proof
(#1636)" below), and `rowOuterEntryOccupied` reads it at the row's last
boundary. The argument here excludes a write of a descriptor word because it
would lie under an entry target that is no strict ancestor of the slot. For a
slot under another entry target that ancestor exists, so it does not carry
over. The count on entry is still proved as described.

Proposed proof for obligation 2. Fix `rt = RowKept.startTy d` and an
outermost entry target `e` on an external nonconstant root. Separate
the proof that the descriptor initially counts the slot from the proof
that `slotFilled` gives the same answer at the end. Only the former
needs the history of the containing reference.

For the latter, consider a path ending in `[Layout.slots, j]` under
`p`. Every write to this root lies under some `z` in `E`. For a binding
of another activation use `writesUnderRow`. For state use the access
restriction above and the parameter path in `matchedNodeWrite`.
No write can cover `p`, since then `z` would be a strict ancestor of
`e`. Thus `RowEdit.storageAt_put` (`OwnProofs/RowEdit.lean`)
applies with the same `rt` at each edit, including edits to `e` itself.
If `p` has no storage type at entry the test stays vacuous.

Otherwise no write can cover any of the three descriptor words.
The covering `z` would either cover `p` or be the word itself.
`RowKept.entry_typed` gives `typedAt` for `z` in the input store.
`storageAt` uses `RowEdit.route`, while `typedAt` here uses
`RowKept.walk` by `walk_root`. The bridge needed is only

```text
RowEdit.route tc s a t path = some u  and  tc.elem u = some v
  imply  RowKept.walk tc s a t (path ++ [i]) = none.
```

Induct on the successful route. At a field, `walk_field` uses the same
parent and field type. At a slot, `walk_slot` either fails or continues
after the same two components. At the storage itself `walk_short`
excludes the one remaining component. This rules out the word as a
typed entry target without assuming both walks coincide at vacant
places. Apply `RowKept.edit_of_advance` and `Edit.head` to each word.
Their `SameHead` result preserves `wordAt` even for an edit below the
word, so the descriptor stays equal.

Finally `storageAt` at `p` reads only `rt p.root`. The lookup of a
binding's type is independent of the store. A row that reaches a state
target begins no statement (`atomicSources_noLocalState`), and such a row
writes no statement binding of any frame (`RowShares.boundary_types`), so
the records consulted for the object stay unchanged at each event boundary.
`EntriesTyped.rootTy_kept` states it for an entry target.

**Where the initial count comes from, through a parameter the row does
not reach.** In `windowOverSlot` and `stateOverSlot` the callee forms
`r` through `p`, which its row does not name, and `fitsIn` checks only
the entry targets of reached parameters (`entryTargetsFit`). Does the
frame on entry to the node still give the shape of the window `r`
selects? Read from the definitions at `b6d975ec2`; no run was made.

- `entryState` (`References.lean`) binds every reference parameter `x`
  as a reference variable with location `.path ⟨.refParam x, []⟩`. Its
  own binding is a holder like any other.
- The probes form `r` through `via "p"`, the binding `p` followed by a
  referent step (`Fixtures/Lowering.lean`). A formation rooted at
  `.refParam y` itself needs `b.inRow y` (`slotRootTyped`, checked for
  every event by `callsTyped`), so it lies under a member of `E`.
- `formationRejection` refuses a formation through `p^` unless the
  state before its event holds `p` valid (`accessRejection`). If no
  earlier event of the node binds `p`, the static steps of
  `RowEntryHolder.lean` give `p` valid on entry to the node.
- `RowContext.agrees` has no holes, so its last conjunct gives each
  valid holder's binding `heldFits` with no place exempt, and `refsTyped`
  gives its typed position. The window `p` holds thus has its whole
  shape when the row starts, and the slot `s` was passed, present by
  `entryTargetsFit`, is among the slots its descriptor counts.

So no premise is missing for this case. The proposed source argument
covers every binding the row makes. The selection a valid output holder
has at the end is the one its binding held at the start
(`RowPrefix.reference_origin` with no record of it), or one a record
gives. Every record of this activation is a source binding, a transfer
copy or a statement's binding (`sourceRecords`). A source binding's
selection is the resolution of its formed place (`RowRun.formations`).
That place starts at an earlier record of the node, at the binding of a
holder valid on entry, at a reached parameter's entry target, at an own
binding or at a constant. Only the second applies to a selected place
outside the activation that no member of `E` covers and that is not
rooted at a constant. A formation adds no referent step after the first
(`freshStep`), so the place lies under a target of that holder's start
binding. The proof of preservation above then applies unchanged. A
write to a state root comes through a reached parameter: when the entry
target names state, `atomicSources_noLocalState` excludes any location
rooted at a statement of this activation. The record of a caller's
statement binding stays as it was, since `callsTyped` declares every
atomic binder in reference mode, so no typed entry target is rooted
there (`RowKept.Covered`). These steps are inferred from the
definitions. Item 1576 proves them.

**Result.** `OwnProofs/RowOuterEntry.lean` proves
`rowOuterEntryOccupied : RowOuterEntryOccupied` with no premise, and
`theorems.txt` lists the statement as proved. On `0f4a7e903`,
[proof run 50754619646](https://github.com/Ming-Research/Whitefoot/actions/runs/50754619646)
passed, with `StandardAxioms` in its build and the theorem stage checking
the table. It changes no definition; it
makes `RowEdit.storageAt_put`, `RowOccupied.declared_user` and
`RowOccupied.atomic_shape` public. The proof follows the two halves above
with these differences:

- The source argument (`records_traced`) is an induction over the row's
  records, read in the order they are made. A record's formation starts at
  an earlier record, at a holder valid on entry (`reference_origin` and
  `EntryHolder.earlier_of_unbound`), at a reached parameter's entry target,
  at a binding of this activation, at a constant, or, when the node begins
  an atomic statement, at the state it binds. `fresh_under` keeps every
  later step of the formation under the place it starts from.
- The slot stays counted from the row's start to its end by
  `EntryOccupancy.occupancy_kept` at the last boundary, which #1636 put in
  place of this item's own induction over the row's writes.
- The count on entry projects the holder's fit to the window
  (`fit_project`) and reads a present slot as filled from its shape with no
  exempt slot (`filled_of_fit`), as `OccupiedSlots.storage_fit` does.
- The premise that no pending destination covers `e` and the output fit are
  not needed, nor, since #1636, the premise that `e` is outermost.

### A binding between writes to shared state (#1516)

Does the shape outside the activation that `RowSelected` requires hold
between writes? In the probes now in `proof/Fixtures/OwnershipState.lean`,
`stateAtBinding` creates a shared word, enters an atomic statement and
writes its state through the statement's binding `v`. It forms `r` through
`v` and writes a word through `v` again in the same node. Only the first
write varies, a word or an empty aggregate. These are chapter 7 graphs
and their lowered rows. The aggregate is not a source value of type `u64`.

On 2026-12-19 the expectation of two clean runs failed
([5532520b2, proof run 50575609881](https://github.com/Ming-Research/Whitefoot/actions/runs/50575609881)).
Both runs passed the program checks, realized each step and exited with
status 0. Only the aggregate gave findings, all at function 0 node 2:
`RowLastBinding` for `r`, `RowSelectionKept` for `v` and `RowsKeepHandles`.
The last is a premise for release, absent from `RowContext`.

`stateBindingChecks` checked both entry invariants and the binding record
([b6e8538e4, proof run 50576207600](https://github.com/Ming-Research/Whitefoot/actions/runs/50576207600)).
The shared state is outside the activation and the row has no holes.
At the binding, `heldFits` and the selection both hold for the word and
both fail for the aggregate. Exempting only the selected place in the
probe makes the selection hold in both runs. The final write restores
the word before `fitsAfter` reads the store. This isolates the shape
clause at the binding. It does not establish that exempting the state
would suffice to recover its shape at the end of the node.

#### Which store must hold the state?

`fitsAfter` does **not** check the state of the open statement. In
`Whitefoot/Realizes.lean` it calls `fitsIn`, which checks live owners,
reached entry targets and argument temporaries. A state root is outside
the activation for `selectedIn` and is no parameter's entry target just
because a statement holds it. `WritesUnderRow` concerns bindings of
other activations. Adding an effect on the state would contradict
[SHARE-2]. The following checks distinguish the consequences.

In the same fixture file the clean-run expectations failed
([740604e22, proof run 50576961260](https://github.com/Ming-Research/Whitefoot/actions/runs/50576961260)).
All seven graphs passed the executable program and row checks and exited
with status 0. None gave a handle-count finding.

| Graph | What changes | Findings |
| --- | --- | --- |
| `stateExchange` | Initialize a local, swap with the whole state, bind through the statement reference, optionally swap back, end the local's scope. No assignment displaces a temporary. | Both word controls are clean. With an empty aggregate both swaps into the state give the same failures for `r` and `v` as above. Leaving it there also fails `RowEventsAgree` at 0:2 and frame checks downstream. |
| `stateBegin` | Move a handle to a shared word to a binding declared with the same type or with the handle type of a ring. Begin on that binding. | The word case is clean. The ring case fails `RowLastBinding` for the statement reference itself and `RowEventsAgree` at 0:2, then `FrameAgrees` at 0:3. No write to the state is needed. Handle fit tests the representation, and the static begin check reads the declared handle type. |
| `stateTake` | Pop the last element of a shared ring of two handles with head 1. | Only `RowSelectionKept` for the whole ring fails, at 0:6. Between the consume and the length write the descriptor still counts the vacated slot. |

`stateShape` checks entry agreement, target sharing and the actual cut.
Exempting just that state from value fit recovers the selection after
the begin and between the two parts of the pop. `stateAtExit` looks up
the statement open on entry (`Body.opensOnEntry`), its binding in the
entry store and its declared type. It tests `holdsFitExcept` on the whole
state in the final store with just `ctl.pendingDest` exempt. Both restored
values and the completed pop pass. The unrestored aggregate fails.

There is a separate timing problem even with two handles of the right
type. In `stateDuringUpdate` the parent holds the object while it passes
the ring to an identity function by an in-place update [OP-12]. The child
begins a statement before or after the function returns, in both cases
before the parent ends its statement. The clean expectation failed
([ceac9027a, proof run 50577536882](https://github.com/Ming-Research/Whitefoot/actions/runs/50577536882)).
The child's begin writes the correct reference in both cases. Only before
the return is the state absent, with `RowLastBinding` for `w` and
`RowEventsAgree` failing at 1:0. In both schedules the child cannot
advance past the wait until the parent ends the statement. The state then
fits and the child holds the object at 1:1 with no frame finding.
`Interpreter.atomicStep` tests for a competing holder before evaluating
the state guard, after any independent word reads [SHARE-3].

[b2ba06e5f, proof run 50577931743](https://github.com/Ming-Research/Whitefoot/actions/runs/50577931743)
passed with the diagnostic expectations, including the two scheduled
prefixes in `waitingBegin`. This run checks the failures above. It does
not prove the quantified premises of `RealizesProgram` or exhibit a source
program that stores a malformed value. In particular the schedules use
`stepBy` and the child's `frameChecks`, not an exhaustive walk.

#### Consequences for the statements

Checking every write to a state misses acquisition. Requiring the whole
state to fit after each physical edit loses the pop. Checking a value
written by a single store also says nothing about a consume. Requiring
the state at every begin loses the first schedule. Conversely, exempting
every state throughout would hide the unrestored aggregate and the bad
handle. The construct rows for an atomic statement read the handle and
write a reference to its object's whole state. They can supply that
identity at begin independently of the contents. They do not read a
complete state on that step.

Item 1516 splits the shape obligation at three points.

* In `RowSelected` allow the one state of the open statement at intermediate
  cuts, like storage the row may edit. Keep selection, typed position,
  existence, bounds and trace validity throughout. Use the declared
  binding and captured object, never all state references left in the
  store. Require the whole state at row exit as in `stateAtExit`, including
  before handback. A restored intermediate value is treated like a local
  one. A stricter check after each completed state-changing event would
  catch it too, but would need the intermediate store and the outstanding
  destinations at each such boundary.
* For a begin, postpone only the new binding's content fit through the
  waiting interval. Keep the frame judged at the begin's input while it
  waits. Require the state at the actual target and declared type before
  any guard can examine it, even for a false guard. Keep pending control
  destinations and release work unchanged. The two whole-state checks
  are typed execution obligations. They read no selection
  witness. Deriving them instead needs an invariant connecting creation,
  all handles, exclusive edits and handback across strands.
* At ordinary row exit `RowHeldFit` needs to project from the state as
  from a writable root, using typed positions and filled slots.
  Include strict descendants of this state in the occupancy lemma,
  in addition to the present cases. `slotWordsKept` protects the
  descriptor on the suffix. The new probes gave no further
  `RowBindingOccupied` finding under the old test. That test omitted
  the new case. The earlier `slotAtEntry 1` fails
  `callsTyped` after #1137. `rowSelectionKept_of_sequential` excludes
  atomic statements, so it cannot settle the concurrent case.

There was an independent failure of `RowEntryHolder` on a second begin
that reuses a stale reference without a binding record. The same name
and object can survive in the store after the first scope ends.
`atomicBindMatches` on existing records alone cannot show a record was
made. Work #1515 added the `atomicTwice` and `atomicClaim` pair
and a proof in [`3185f0230`, proof run 50581590741](https://github.com/Ming-Research/Whitefoot/actions/runs/50581590741)
using the record for each begin,
`RowRun.binds_of_refWrites` and `EntryHolder.earlier_of_unbound`.
Part 4b now includes that proof and its original statement. `rowSelected_at_finish`
uses it when the row has no binding and `RowLastBinding` when it has one.

#### Can a completed statement still supply the root type?

The two declarations of the same state might disagree even in one
activation with no caller and no nested statement. `stackRootTy` searches
the stored statement bindings in order. A scope exit emits a trace event
and queues releases (`Interpreter.lean`, `applyControl`). It need not
clear a reference. Compare `stateBegin` with `stateReopen`, which first
opens the same object at its original type, completes the statement and
ends the binding's scope. Retain the word and ring alternatives for the
second declaration. Check the type lookup again with just the first
binding removed from the lookup store, leaving the row and trace alone.

Reject this explanation if the executable premises or incoming frame
fail, if the two declarations agree and the selection fails, or if the
second binding to the ring type still has a selection with the state
exempt. To distinguish the type failure from the shape failure, require
the typed position alone to fail in the latter case and to hold after
removing the first binding from the lookup. The control without an
earlier statement must still have a selection with the state exempt.

[Proof run 50583426684](https://github.com/Ming-Research/Whitefoot/actions/runs/50583426684)
on `205b41fa3` confirmed this distinction. Both executions passed the
program and step checks and exited with status 0. At 0:6 neither held
the object yet. With matching declarations both lookups gave `u64`.
With the second declaration naming a ring, the selection still failed
with the state exempt. Removing only the earlier binding from the lookup
changed the root type from `u64` to `Ring<Shared>` and restored the typed
position. It left the wrong contents untouched.

In contrast, `stateBegin` moves the handle locally and has no earlier
statement. The first begin already fails on shape. Passing the handle
by value has the same problem without any state parameter. In #1518's
`handleAtCall` at `fa0f15d60`
([proof run 50582026734](https://github.com/Ming-Research/Whitefoot/actions/runs/50582026734)),
only the window declaration for a handle to a word failed
`RowLastBinding` at 1:0. Neither exclusion of nesting caught it.
These comparisons concern lowered graphs.

#### Evidence for the state obligations

Item 1516's `state-evidence` answer (version 1, option 1) puts these
obligations in realization. `SharedStates` checks the captured object at
begin and the store at guard evaluation. `stepLeaves` checks
`openStateFit` when a row finishes. None takes a holder's selection or
frame agreement as input.

* `firstAtomic_realizes` uses the subtree walk to check the object key
  and declarations at begin, the state at guard attempts, the open
  state at row exit and full fit at handback. The kernel checks that
  the list of creation types in `firstMain` and `firstWait` is exactly
  `["u64"]`. Every creation witness names a node in that list's
  construction (`CreatedAs.declared`).
* `SecondCaseRuns.LoweredWalk.realizes` uses its walk to rule out
  creation controls, begins and waiting statements. Its running rows
  pass the strengthened exit check. Neither instance takes a new
  hypothesis or uses the theorem about recorded walks below.

Item 1225, part 3, still owes the general derivation from translation
and execution. It must connect creation to the handle read by the
statement through value transfers [EXEC-2, TYPE-4, TYPE-5, FN-1, SHARE-2],
establish restoration from the operations [SET-1, OP-10 through OP-12],
and obtain guard fit from initialization or the last handback and
exclusive access [SHARE-2, SHARE-3].

[Proof run 50589814033](https://github.com/Ming-Research/Whitefoot/actions/runs/50589814033/job/156101065665)
failed eleven expectations in `Fixtures/OwnershipState.lean` with the
old premises. [Proof run 50591221094](https://github.com/Ming-Research/Whitefoot/actions/runs/50591221094/job/156105400823)
passed those comparisons, both instance proofs and the theorem checks.
These comparisons use lowered graphs, scheduled prefixes and isolated
changes to stores or declarations. They establish no source program
that a full checker accepts with a malformed state.

#### Recovering the creation of a captured object

For every `(o, w)` in a reached machine's `walks`, `WalkOrder.objects`
now gives a type `t`, a successful creation of `o` declared at `t`
(`CreatedAs`), and `w = releaseWalk tc t`. The creation starts at a
reachable running frame with a matching `share` event. Its strand
steps under the same environment and the successor reaches this machine.
`control_walks` and `Machine.afterRow_counts` identify the new key by the
frame's origin and its creation count before the step. A new record
has an empty continuation. For old records `Reaches.tail` extends the
continuation. Projecting the equality gives the original object clause
of `ReleaseWalkOrder`.

A begin requires the captured key and agreement with every such
creation. Checking the key prevents vacuous agreement when there is no
record. The witness theorem assumes realization, so the instance proofs
establish the premise independently. The declared handle type, the new
binder and every stored binding that can supply the object's type to
`stackRootTy` must agree. Only the statement open on entry supplies the
state a row may edit.

The three mismatches after a move, a by-value call and a completed
statement pass the entry and source checks but fail the creation type
check. Only the last still fails the raw selection with contents
deferred. The matched controls pass. In the isolated second begin of
`stateReopen false`, replacing the captured key by a different one
fails. Keeping the key and changing only the closed binding `earlier`
from `u64` to `u8` also fails. Both references still name the same
object. The stored integer fits both types and both release walks
return the empty list. Changing just the current handle or just the
binder fails too.

#### How much of an open state may be vacant?

Both `stateDuringUpdate` schedules allow a child to begin waiting. Its
frame is judged at the input to the begin. A competing holder or an
outstanding word read keeps the guard from inspecting the state.
`guardStateFit` requires full fit before `evalTest`, including a false
test, an attempt with a changed claim count and the attempt after the
word is read again. A restored exchange and a completed end take pass.
The exchange that leaves an aggregate in a word fails at row exit and
at handback. The separate `RowsKeepHandles` finding for the assignment
in `stateAtBinding` remains.

`openStateFit` reads the captured reference from the entry store and
checks the whole state in the final store. Only the call destination
of a consuming update [OP-12] may still await its result. In `Outer`
field 0 has type `Inner`, which lacks copy, and field 1 has type `u64`.
The same field positions give the following results with field 0 as
the update destination and with no pending destination at handback.

| Field 0 | Field 1 | Update row exit | Handback |
| --- | --- | --- | --- |
| Vacant or malformed | Integer | Pass | Fail |
| Vacant | Vacant or malformed | Fail | Fail |
| Restored | Vacant or malformed | Fail | Fail |
| Restored | Integer | Pass | Pass |

#### Where the binding and final fit proofs meet

Both local statements stay open. Immediately after the individual
binding access, with the trace through that access, #1579 must exhibit
a selection for the surviving holder (`RowLastBinding`). At that same
point #1580 takes **any** such selection and proves occupancy for each
qualifying target (`RowBindingOccupied`). It needs no witness from
#1579. Slots in the activation and strict descendants of reached entry
targets or the captured open state qualify. A waiting begin adds no
state to that test. The descriptor must count the slot as filled even
when a value is physically present beyond the filled offsets. The
comparison with only offset 0 filled distinguishes offsets 0 and 1.

The source comparison in #1517 (`7eaabbd4c`) reads a range's base and
elements using the saved entry reference. In #1518's
[proof run 50585209685](https://github.com/Ming-Research/Whitefoot/actions/runs/50585209685)
an empty range on entry still exposed a conflict after the parameter
reference was removed from the exit store. Both `stateReopen` variants
passed the source comparisons. Here `Held.qualified` distinguishes
the base types of an empty range independently of its empty target
list. In `stateOverSlot` the callee changes element 1 from 2 to 9 through
a reached parameter, with just that slot in the ordinary row holes.
The final window fits. These controls are available for the later
merge with #1577's proof of `RowHeldFit`, including restoration before
handback.

### Occupancy at a binding (#1580)

**Question.** After the access that last binds a reference variable, does the
store's descriptor count each qualifying slot its selection holds as filled
(`slotFilled`)? The binding selects a slot in one of three ways. A checked step
of the written place selects it: the formation compared the subscript, range
end, page or segment with the descriptor of the event's incoming snapshot, so
the slot is filled there (`SlotFilled.fresh`, `SlotFilled.single` and the
lemmas beneath it, one per kind of step). A reference parameter's entry target
supplies it, as a range's element does. Or it is a place of a reference variable the written
place starts through, as in `r2 = &r1^`, which the event only reads.

**What decides the proof's source.** For the third kind the formation checks
nothing: whether the slot is filled depends on what `r1` held when the event
began. For an exact path location the statement's own clauses already bound
every known step (`Loc.boundedAt` in `RowSelected`), so the slot is filled
whatever `r1` held. For a cover the known prefix stops above the slot and
nothing bounds what lies below it, so the occupancy of `r1`'s slot in the
incoming snapshot is a premise. That is the boundary clause of #930's
`RowBoundarySelected`, which #1575 proves, and #1575 uses the binding case to
carry it from one event to the next. Taking it as the premise of this proof
and proving `RowBindingOccupied` outright would be circular; the architect chose
to prove the step from the boundary clause (question `occupancy-source`,
option 1) instead of weakening the statement (option 2) or carrying the
occupancy through every later access here (option 3, which repeats most of
#1575's induction and waits for #930).

**What the proof does.** `RowOccupied.formed_filled` proves each qualifying
place of a binder's formation filled in the event's incoming snapshot, by
`SlotFilled.fresh`, whose premise on the valid holders is that each holds a
reference in the store. #930's `CallPosition.update` reads the same lemma for an
update's destination, and gets that premise from the holders' shared targets
(`Joins.Good`, `targetsShared`).
`occupied_of_boundary` finds the event from the binding record
(`sourceRecords`: a transfer's record is excluded by the declared name, and an
atomic statement's record names an object's whole state, which is no slot), and carries the result to the store after the binding, because the
event's accesses are reads and writes of its own binders, which are no
declared roots (`binding_untyped`, `root_types_kept`, `slotFilled_eq`).
`rowBindingOccupied_of_boundaries` reads the three together. The premises are
`BoundaryOccupied` (each valid holder's qualifying slots are filled at the
boundary) and `EntryInnerFilled`, below.

**What is not proved here.**
- `EntryInnerFilled`, which #1636 has since proved over the parameters the row
  reaches (`entryInnerFilled`; "Entry occupancy: the proof (#1636)" below).
  As this item left it: a place strictly under another reached reference
  parameter's entry target, which a reference parameter's own target supplies
  (`SlotFilled.fresh`'s second case), is filled at entry by the frame's
  agreement (`fitsIn`) and by `occupied_slot` (a slot holding a value in a
  window-shaped storage is counted filled). To keep it to the event's incoming
  snapshot the proof would carry the entry fit through every earlier access of
  the row, using `WritesUnderRow` and `rowsApartHeld` to keep each earlier
  write off the storage's descriptor words. That is an induction over the row's
  accesses of the kind `RowPrefixReferences` is for roots, and #1575's for
  holders. This item has none, and the descriptor-word gap that
  `rowsApartHeld` leaves (it compares the storage each path selects and the
  strict ancestors of range elements, which a descriptor word is neither of)
  was not examined. So the clause is a second premise of
  `rowBindingOccupied_of_boundaries`.
- The boundary clause itself, and the composition of the three for #1577.

**Controls** (`Fixtures/OwnershipState.lean`): the last filled slot and the
first vacant slot of a wrapping ring, a paged storage and a run of segments,
whose count is its element total; the occupancy check at a slot in the
activation, strictly under a reached entry target, at the entry target itself
and elsewhere (`bindingSlotOk`); and the cover `r2 = &r1^`, where the slot is
the last filled offset and where it is the first vacant one. In the second
case `r1`'s occupancy and `r2`'s fail while `r2`'s `locHolds` still passes, and
the same slot reached by the path `w[1]` fails `locHolds` itself: only the
cover leaves the slot to the earlier event.

**Differences from the plan.** The copy of `fresh` restricts `roots` to the
case where the place starts at a reference parameter, because a boundary may
have no access after it whose `before` store is the incoming snapshot;
`RowRun.entry_root_agrees` gives that case directly. `occupied_slot` is not
copied: only the entry-target proof would use it. The hookup takes no
`Matched` or `SurvivesTo` premise, as none is used: the declared name of the
holder (`Held.qualified`) excludes a transfer's record. `framesDistinct`
(RowEntries) is a merged theorem and is used as one.

## The frame invariant

`frameAgrees` (`OwnProofs/Interface.lean`) says that one frame of an activation
agrees with the analysis's state at its node, but at two lists of places,
`holes` and `releasing`, given the declared types of the roots its references
select (`rootTy`; `Realized.rootTy` reads them from the own-mode bindings of
the strand's frames, `stackRootTy`):

1. each own-mode binding the state holds live holds a value that fits its
   declared type (`fitsTy`);
2. each reference variable the state holds valid holds a reference that one
   of its locations selects in the store, with each subscript of the
   location's known prefix below its base's `len` and each range's end at
   most it, by the values its captured symbols have (`locHolds`,
   `Loc.boundedAt`), to places that exist, valid by the trace (`refValid`);
3. each argument temporary `$arg i` of a self-tail call holds an owned value
   that fits parameter `i`'s type, or a reference to places holding values
   that fit the parameter's referent or element type;
4. the target each reference parameter the body's row reaches (`Body.inRow`)
   was passed on entry is a place, or elements, holding values that fit its
   referent or element type;
5. the places two different reference parameters' row entries select are
   apart where one entry writes (`rowsApartHeld`): each `writes` entry of one
   parameter, read below the target it was passed on entry, against each entry
   of another, read below its own; and, between a self-tail call and its
   transfer, the same of the targets the `$arg` temporaries hold, against the
   function's own row;
6. each reference variable the state holds valid holds a reference whose
   place, or each of whose elements, holds a value that fits the variable's
   declared referent or element type (`heldFits`, through `selFitsExcept`,
   which conjuncts 3 and 4 read too). Only in a begin row's conclusion
   may the new binder await guard evaluation for the fit of its state.
   A type supporting window parts,
   pages or segments requires one storage place [TYPE-7, REF-4];
7. a value whose release does work (`Held.releaseWork`) is held in the
   activation only where the frame owns it: by an own-mode binding the state
   holds live, by an argument temporary of a self-tail call (`tempName "arg"
   i`, a name the body does not declare), which its transfer consumes, or at
   the root of a place of `releasing`; and no place of `holes` in the
   activation holds one (`ownersLive`). Item 821 added it, the owner's answer
   to its question `own-liveness-invariant` (option 2), so that a binding the
   analysis holds dead owns nothing, which `ReleasedExactlyOnce`'s clauses on
   scope exits and returns read;
8. each place a reference of the frame selects, the entry target of each
   reached reference parameter, the target each argument temporary of a
   reference parameter holds and the target of each reference variable the
   state holds valid (a range's elements at its element type), is the part of
   the reference's type in the root it lies under, read through the root's
   declared type (`typeUnder`, `typeAtPath`), or is rooted at a named
   constant (`refsTyped`, `typedAt`). Item 819 added it, the owner's answer
   to its question `typed-positions-fact` (option 1): a value of one type's
   shape may be of another's too (a window with no element is of every window
   type's shape), so conjuncts 4 and 6 do not give that a value of the
   reference's type written at the place keeps the values that contain it of
   their types' shapes, which the proofs of a waiting frame need (below). A
   root itself is read for no value, since while the callee of an atomic
   update of a whole binding runs the binding holds none (`updateWhole`); a
   constant's place asks nothing, since no step writes a constant and the
   constants premise gives its fit;
9. the targets each reference parameter of the activation was passed on
   entry, which `$in x` holds, and those each argument temporary `$arg i`
   passes the function's entry, lie outside the activation, and so does a
   range's base where either holds a range (`passedRefsOutside`); and every
   range reference the store holds holds distinct slots of its base
   (`rangesWellFormed`); together `heldWellFormed`
   (`proof/Whitefoot/OwnStatements.lean`), which `OverlapSound` and
   `SameOrDisjointSound` take. Item 815 added it, the owner's answer to its
   question `held-references-fact` (option 1); "Block B's corrections" below
   gives what keeps it. Item 920 widened it to the argument temporaries and
   the bases (`entryTargetsOutside` before), the owner's answer to its
   question `handoff-corrections` (option 1): a transfer makes each temporary
   an entry binding, so without it the entry's clause does not follow from the
   frame's agreement at the transfer's node.

Conjuncts 1, 3 and 4 are `fitsIn` (`proof/Whitefoot/Realizes.lean`), which a
realized step's `fitsAfter` also reads. A check at a place `q` reads the holes
at or under `q` as paths relative to it (`exemptUnder`) and judges the value
by `fitsTyExcept`: the part at a hole may hold anything or nothing, and every
other part is still judged, so a sibling of a pending target that does not
fit fails. A place under a hole is accepted whole.

The holes of a frame are the destinations of every frame above it in its
strand (`Frame.dests`). Their returns write to those places, which are
result bindings or an update's target. In `RowEventsAgree` and
`SuspendedFramesAgree` each pending destination of the running step's
control (`Control.pendingDest`) is a hole too. `StackAgrees` and
`SuspendedAgree` thread the list down the stack, so the frame that owns an
update's target is exempt at it however many frames above it the update runs.
Conjunct 7 reads the holes the other way: a place a control writes later must
hold no owner, since the write replaces what it holds.

`releasing` is read by conjunct 7 alone. The running frame's are the places of
the releases its strand owes (`pendingPlaces`, which `AllAgree` passes to
`StackAgrees`), which a scope exit's step leaves dead and still holding their
values; in `RowEventsAgree` they are the places the step's control releases
(`Control.releasedPlaces`). A waiting frame's are none.

### What conjunct 7 rests on

Its first clause rests on the program's form having scopes agree where edges
meet (`scopesClosed` in `programFormed`): `joinLive` and `loopAgreement`
(`proof/Whitefoot/Ownership.lean`) agree liveness only for the bindings in
scope in every predecessor of a join and in the scope that enters a loop, and
a self transfer rejects nothing, so a binding in scope on one path only, a
body's binding live on a backedge, or a local live at a transfer would hold an
owner the state holds dead. Its second clause rests on the three parts of
`resultsLandDead` in `programFormed` together with ownership during the row
and the check of what the step leaves. A `.share` binder or a non-tail
call's destination is dead before the event or has primitive type. An
update takes its target as the first argument or copies a primitive.
The take leaves the target vacant. Where the graph relies on primitive
type, `pendingFit` checks the shape of any value remaining there. The
entry fit alone cannot justify an earlier write in the same row.
A callee writes no hole of its caller
(block F's `WritesUnderRow`, `CallAliasing` and `waitsHeld`, as for the fit
conjunct). Both clauses are the owner's answer to item 821's question
`scope-agreement` (option 1): the facts are of the graph, which part L2's
construct table gives, and the analysis does not reject their absence.

A waiting frame `g` also covers, and keeps its references and dead bindings
apart from, what the frame `above` it may write (`WaitsHeldAt`, `waitsHeld`),
its references only from the structural writes, those whose path's declared
type is not primitive (`Body.structural`):
`g`'s function has a node whose last event calls `above`'s function, or
updates through it, and whose step goes on at `g`'s resume node, and each
place a `writes` entry of `above`'s row selects below the targets `above`'s
entry bindings (`$in k`) and argument temporaries (`$arg k`) hold
(`writeEntryPlaces`) is a place of `g`'s activation, is rooted at no binding,
or lies under such a place of `g`'s own row (`coverHeld`); and, where it is a
place of `g`'s activation, is rooted at a binding `g` holds live there
(`liveHeld`). A place of a structural entry is also covered by `g`'s
structural entries alone (`coverHeld`), and is no proper prefix of a place a
reference `g` holds valid at its resume node selects, nor covers such a
range's base (`protectHeld`). "The call projection" below says why a
primitive write is left out. A place
rooted at no binding, a named constant's or an object's state, is written by
no step of a realized run (`Access.admitted`). The clause reads only the
references the frames hold, none of `g`'s arguments, which a frame above may
have written since the call. Item 819 put it in place of the clause as first
written (`argsHeld`: each target `above` was passed lies under a place some
argument of the call selects in the current store), the owner's answer to its
question `waiting-frame-clause` (option 1): that clause was false of a
parameter the row does not reach (`unreachedBelow`) and gave none of the facts
the waiting frames' proofs need. Since a frame records only its resume point,
the call node is searched among the function's nodes.

### The entry targets

A path rooted at a reference parameter's target, `SRoot.refParam x`, names
what the caller passed, and an assignment to `x` rebinds only the reference
variable [REF-1]. So each reference parameter `x` has a binding of its own,
`$in x` (`entryName`), that keeps its entry target: a call binds the
parameters and then, for each reference parameter, `$in x` with the same
reference (`Body.boundNames`; `controlMatches` checks the names and
`callArgsMatch` the values, `entryArgsMatch`), a self transfer writes `$in x`
beside `x` (`evAccesses`'s `.transfer`), and a realized transfer leaves the
two holding one reference (`entryHeld` in `stepLeaves`). `rootSel` reads
`.refParam x` from `$in x`. The machine binds whatever list a call gives, so
it is unchanged.

### The rows and `.apart`

`Body.row` is the function's declared effect row [EFF-1], a fact of its
signature: entries `reads` or `writes` of a `RowPath`, a reference parameter
and a list of `RowStep`s, each a field, a payload field or a descriptor word.
`RowPath.place` is the path as a place rooted at `.refParam`, and
`RowPath.below` its fixed machine path. A declared path with an index, a
range or a window part is written cut before that step: it widens to the
place before, as EFF-5 widens a position it does not keep, and keeping
positions rests on requirements [EFF-5] this part does not model. Two calls
are therefore outside the statements, since the cut row makes them fail
`refArgsApart`, and are handed to item 814 and part L6:

- a caller that passes `&v` twice to a callee whose row is
  `writes(p^[i]), reads(r^[j])`, with `i != j` required: EFF-5 keeps both
  positions and separates them, and the cut row compares `v` against `v`;
- a caller that passes `&w` to an appending callee whose row writes the
  window's `next` part, and `&w[0]` to a parameter it reads: WIN-2 separates
  a filled slot from `next`, and the cut row compares `w` against `w[0]`.

A parameter is reached when the row has an entry for it, and invariant
conjunct 4 speaks of the reached parameters only. `paramUnderParam` shows
why: `f(&w, &w[1])`, where `f`'s row writes `p^` and has no entry for `r`,
assigns a window of length 1 through `p^`, leaving `r`'s target holding no
value. EFF-5 compares only the paths the row names, so the call is accepted,
and nothing reaches `r` afterwards. The analysis ends `r` at the assignment:
two reference parameters' targets lie at depths of a caller's storage the
body does not know, so below two different roots one of which is a reference
parameter a write may be a proper prefix of every place it is not judged
disjoint from (`depthsUnknown`, `mayProperPrefix`, `mayPrefixOrSelf`), the
conservative judgment [REF-2] asks for. `ContentWriteKeepsValidity` speaks of
a write and a reference on one root.

The overlap judgment's question `Query.apart p q` and `judge`'s case for two
different roots that `rootsApart` does not separate are copied from item
494's branch (`work-494-26e0fade` at `c7ca51221`) byte for byte, following
the owner's answer to that item's question `two-reference-parameters`.
`Query.holds`' case was copied too, and item 922 added two conjuncts to it:
no place one side selects covers the base of a range the other selects
(item 922's question `apart-base`, option 1; "Block D's part 5" below). Item
494's branch takes them when it merges main, and its `RowApartSound` owes
that stronger meaning. Part L6 answers `.apart` at a node of a function
by `rowApart` (item 494's `Whitefoot/Calls.lean`), and `ProvesHolds`' `.apart`
case is true by item 494's `RowApartSound`. That statement's premise
`EntryReferentsApart` holds vacuously here, since the entry takes no
parameter (`entryTakesNothing`). The fixtures' `pr` answers `.apart` from a
finite list per function, and `apartOffRow` checks each listed pair names
places under entries of two different parameters of the function's row, one
of them a `writes` entry, the only pairs every caller compared. The same
answer keeps a reference valid across a write below another reference
parameter: `writeThenRead`'s read of `r^.0` after its call writes `p^` needs
the pair its row gives, and is refused [REF-2] without it.

`rootsApart` beside EFF-5's clause 1: the clause counts "different roots" as
proof of disjointness. `rootsApart` separates a reference parameter's target
from the body's own bindings, but not two reference parameters' targets,
which may be one caller's storage, nor a parameter's target from an object's
state. A parameter's target and a state the function opens are answered apart by
`.apart` with no row entry (#1705, above). Two parameters' targets are separated
only by `.apart`, whose
ground is the function's row: each place its reference parameters' targets
hold is known only along the paths the row names [STATE-6], and every caller
judged those paths, substituted with its arguments, disjoint where one writes
(`refArgsApart`). So the model admits "different roots" of two reference
parameters exactly where the rows make them so, and of a parameter and an opened
state always, and treats every other pair of different roots as `rootsApart`
does.

### Why block F can keep the invariant

The clause for waiting frames and conjunct 8 are established at a call and
kept by each step of a frame above; "Block F's parts" below gives the
argument of each part. A call gives the cover from `callArgsMatch`,
`writesFromRows` and `rowsCover`, the protection from the judgment that ended
every reference its written paths may be a proper prefix of (`callStep`), the
liveness from the analysis refusing an argument rooted at a binding it holds
dead, and conjunct 8 of the callee's references from `callsTyped` and the
caller's own conjunct 8. A self transfer in `above` passes a reference on
through a `$arg` temporary and its parameter; `tailArgsFromParams` roots every
such argument at `above`'s own reference parameters, so the cover is kept by
`rowsCover`, and conjunct 8 by `callsTyped` of the tail call in `above`'s own
function. A callee's write through its parameter then writes a value of the
parameter's type at a part of that type of the caller's binding (conjunct 8),
which keeps the binding's fit.

`rowsApartHeld` is established at a call's or an update's step:
`refArgsApart` at the caller's node judged each substituted pair disjoint;
`OverlapSound` of the running caller, whose `.apart` case is `ProvesHolds`,
makes the places the pair selects disjoint; and `callArgsMatch` binds `$in k`
to what argument `k` selects. At a tail call's step the same gives the `$arg`
form, and `entryHeld` carries it to `$in` at the transfer. No frame above
writes a waiting frame's `$in` or `$arg` binding.

It is used to keep a waiting frame `g`'s reached parameters fitting. A write
by a frame above lies under a place a `writes` entry of its row selects below
an entry target (`WritesUnderRow`), which lies in `g`'s activation or under a
place of a `writes` entry of `g`'s row (`coverHeld`); and `rowsApartHeld`
keeps that entry's places apart from `g`'s other parameters' entries, so a
reached parameter of `g` still fits, or is under the written entry itself,
whose fit the writer keeps. A callee's reached parameter is reached in its
caller, since its substituted entries lie under the caller's (`rowsCover`):
so a callee's entry target holds a value fitting its type whenever its
caller's reached parameter's does, with conjunct 8 giving the position and
`callsTyped` the type.

### Why blocks D, E and F can keep conjunct 6

Item 820 added conjunct 6 (the owner's answer to its question
`no-hole-scope`), so that `NoHoleObserved` speaks of every place a node reads,
through a reference variable too. A holder's fit is carried by the conjunct
itself from where it is established; it is not derived at each node from
conjuncts 1 and 4.

- At a formation or a selection through a reference it is established from
  the formation's type premise (`callsTyped`, `evTyped`'s `.formRef`,
  `.formRange` and `.selectRef`) and the fit of the place the location
  selects, which lies under a live own-mode binding (conjunct 1), a reached
  parameter's entry target (conjunct 4), a named constant (`constantsHeld`) or
  another valid holder's selection (this conjunct). The step obligations read
  `constantsHeld` through `Reached`, which states it of the store the
  execution starts with, as `RunPremises` does, and `constantsHeld_reached`
  (`OwnProofs/ConstantsKept.lean`) gives it at every machine the run reaches
  (the owner's answer to item 819's question `constants-premise`, option 1).
  Since item 1116 the machine's start binds each constant to the value the
  code gives it (`Code.consts`), the premise holds of the start exactly when
  those values fit the declared types (`constantsHeld_start`), and the lemma
  is proved by one walk over every kind of step, which writes no constant's
  root.
- At a call's entry, for each reference parameter's own holder, reached by the
  row or not, it is established from the caller's argument (`callArgsMatch`,
  `callsTyped`) and the caller's fit at the argument's location (F's
  `CallEntryAgrees`).
- It is kept because every write that could change the type or the emptiness
  of a selected place ends the holder [REF-2]: a move or release of an
  ancestor, a structural write of a proper ancestor, a window operation that
  destroys the selection, and, below another reference parameter, every write
  not judged disjoint (`depthsUnknown`).
- Content writes at or below the target write values of the target's type,
  which is block D's, through `fitsAfter` and the writes' own typing.

`FramesAgree` says that on every machine of a realized run whose execution
has not ended, every frame of every strand agrees.

`allAgree_of_reached` proves agreement from eleven obligations by
induction on the run (`reaches_invariant`). A step is a step of the host
(`HostStepsAgree`), a step the strand owes after a scope exit
(`OwedStepAgrees`), a row step that ends with one of the five controls a
realized step of a program that starts and joins no strand can end with
(`goto`, `scopeExit`, `call`, `ret`, the creation of a shared object), a row
step that starts a strand (`StartStepAgrees`) or joins (`JoinStepAgrees`),
or any other step of a strand (`OtherStepsAgree`); the start is
`StartAgrees`. Lean checks that the cases are every step: a row step's
control is one of those (`stepRealizes_controls`). The host's
steps are part L6's (#494): the host produces the outcome of a strand's
waiting host call or terminates the execution [HOST-2]. A realized run makes
no host call, so the host produces nothing in it, and after the termination
the invariant asks only that the machine keep its trace: item 494 proves it
so (`hostStepsAgree`, `OwnProofs/Calls.lean`, beside part 1's
`otherStepsAgree_of_sequential`), from the shape of the strands
(`reached_strands`, `OwnProofs/Strands.lean`), which it extends to the
host's steps. An execution the
host terminates ends with its handles as they are [HOST-2], so
`ReleasedExactlyOnce`'s end clause speaks only of a trace with no
`hostTermination` event, an execution the root's return ended, and so does
the fixtures' reading `Report.releasedOnce`. The section "An execution the
host terminates" of `proof/Fixtures/OwnershipCounterexamples.lean` shows why:
a realized run the host terminates after a creation ends with one handle
given and none ended.

A realized run of a program that starts and joins no strand has one
strand. At its nodes `controlMatches` admits only the five controls, so no
step starts, joins or overlaps a context, and none reaches a host or atomic
statement. `OtherStepsAgree` is about the steps a realized run
does not take, or a step of a strand with no frame or a row that is not
defined, which gives no machine; F's "other strands" says nothing more until
a work extends `controlMatches` to the controls of chapters 11 and 12. Item
819 proves it (`otherStepsAgree`, `OwnProofs/Calls.lean`) from a fact of the
run's shape (`reached_shape`, `OwnProofs/Strands.lean`): every machine a
realized run of such a program reaches has one strand, in mode `run`, each of
whose frames is at a point of a node.

The invariant is checked on runs before it is proved: `checkRun`
(`proof/Fixtures/Lowering.lean`, `stackChecks`) checks `frameAgrees` and
`waitsHeld` at every step of every transcribed accepted run of
`proof/Fixtures/OwnershipCases.lean`, of every frame of the strand. The
accepted case `updateThroughParam` runs an update through a reference
parameter, consuming its target, so that three frames are on the stack while
the target holds no value. `#guard`s there check a frame that agrees and the
same frame with a state that breaks one conjunct, which does not: a reference
rewritten to a place its location does not select (2); an owned `$arg`
rewritten to a value its parameter's type does not take (3); a caller's
binding a reference parameter selects rewritten to another shape (4); a
callee's range parameter rewritten to the whole of its caller's array, a
place of no `Range<u8>` (8); `paramUnderParam`'s callee, its row removed so that no
other conjunct reads `r`, with the slot its valid `r` selects rewritten to a
struct (6); and, while `updateThroughParam`'s update runs, a value of
another shape at the pending target, which every frame still agrees with,
against one at its sibling, which breaks `bump`'s frame and `main`'s. The
counterexample of a struct written as `()` reports the invariant broken at the
next node. The runs include calls that pass references on:
`rebindParam`, `paramUnderParam`, `exchangeTransfer` (row
`writes(src^), writes(dst^)`), `delegatePair`, `writeThenRead`,
`fieldBeside` and `narrowRowDelegate`. For conjunct 5, `delegatePair`'s `f`
with `r` and its entry target rewritten to `x`, which `p`'s `writes` entry
selects, does not agree, and agrees with its row removed. For conjunct 7,
`selfTransfer`'s frame with its dead `spare` rewritten to hold a box does not
agree and with it holding a `u64` does, and `loopRestores`'s waiting frame
with its call's destination `taken` rewritten to hold a handle does not. The
runs also check the invariant at each step a strand owes (finding kind
`FrameAgrees owed`), and `RowEventsAgree`'s conclusion after each row that is
not a transfer's (`frameChecks`, finding kind `RowEventsAgree`), which
`selfTransfer`'s transfer row would break.

## What the code of a program owes: the interface to part L2

`RealizesProgram` (`proof/Whitefoot/Realizes.lean`) is what part L2's
construct table must give of the code it lowers a program to, and what the
statements read of code:

- each step of a running frame makes its node's accesses. A claim [SHARE-3]
  cannot write a reference into any place. Even if it leaves the old value
  untouched, it cannot bind a reference formed by this node or capture or
  hand off a self-tail reference argument. Each access is at a place a
  location of the node's access selects with each subscript below its base's
  `len` and each range's end at most it (`accessesMatch`, `Loc.boundedAt`),
  and an update's marked consumption is at its destination [OP-12].
  The step ends with its node's control (`stepActs`) and leaves what its node
  gives (`stepLeaves`); every reference it holds or passes is selected with
  the same bound (`locHolds`). The bound is [OP-4]'s and [REF-4]'s, which the
  part that models OP-4 gives where the state's facts hold (`ProvesHolds`):
  - every reference written into a whole root belongs to the step's own
    activation. Each source binding requires one record in order, including
    bindings overwritten in the same node (`refBindsMatch`). Its selection
    must match both a static location computed just after the event and
    the exact place or range captured by the event (`nodeCaptures`). Both
    checks read the descriptor and bounds in the store just before the
    event (`rowStoreBefore`). A static parameter root keeps its entry
    target (`formationStore`). For each page step written in a binding or
    call operand, the length read must come from the selected base just
    after evaluation of the page index (`pageLenReads`, `pageReadsMatch`)
    [REF-4]. Passing a previously captured page reads no new length.
    The other records are self-tail argument temporaries selected by
    resolved locations with bounds checked at the call, unchanged copies
    at a transfer of references read or consumed in the step
    (`transferBindMatches`), or an atomic begin's binding of the object's
    state (`atomicBindMatches`).
  - each preparation of self-tail arguments holds its own exact reference
    selections, read after the operands and before the temporary writes
    (`preparedRefsMatch`). A take writes the new length to the address
    where it read the old length (`eventSelectionsMatch`, see #1336
    below) [REF-1, REF-4, FN-10, OP-10].
  - a self-tail call's argument temporary of a reference argument holds
    exactly what the run-time resolution of the argument's place selects in
    the store the step leaves (`tailArgsHeld`, `resolveFormation`) [REF-1,
    REF-4, FN-10]: a location may be one a join gave for an edge the run did not
    take, so it alone does not fix the reference, as for a formation;
  - each reference variable bound in the node still holds its last
    capture after the step (`boundRefsHeld`). A loop head's cover admits
    every place under its anchor and fixes no length, so the comparison
    includes the capture's base and ordered elements.
  - an ordinary call or update must enter its callee before resuming
    (`callArgsMatch`, `controlMatches`). An update writes back to the
    place selected at the call. The first argument is the value taken
    from that place at the marked access or copied from it at the first
    operand's read (`updateMatches`) [OP-12].
  - a call's or an update's argument values are owned values that fit their
    parameters' types for its owned arguments, an update's target fitting the
    callee's first parameter, and references that match both a resolved,
    bounded static location and the place or ordered range selected at the call,
    each reference parameter's entry target bound to the reference it
    takes (`callArgsMatch`, `argsMatch`). Even when a cover includes
    both storage and its elements, `argsMatch` checks whether the
    parameter admits a range;
  - a self transfer leaves each reference parameter and its entry target
    holding one reference (`entryHeld`), each value parameter holding a value
    of its declared type and each reference parameter the reference its
    argument temporary held before the step (`transferLeaves`) [FN-10];
  - after the step the activation's values fit their types as conjuncts 1, 3
    and 4 of the invariant say (`fitsAfter`, `fitsIn`), but at the place the
    step's control writes later (`Control.pendingDest`);
  - a return carries a value exactly where its node's return has one
    (`controlMatches`), and the value fits the function's declared result
    type (`Body.result`, `retFits`);
- every creation carries the derived walk of its type as a function
  (`CreationsWalkTheirType`), which the fixtures' lowering is proved to meet
  (`lowering_creationsWalkTheirType` in `proof/Fixtures/LoweringWalks.lean`,
  through `RowFinishes`: every control a row can finish with);
- the entry takes no parameter (`entryTakesNothing`);
- each step carries the captured symbols of a frame's valid references
  (`CapturesKept`). A frame waiting throughout keeps every symbol. For a
  first frame or a caller newly waiting, `CapturesCarried` relates the
  valuations as described in [the account of loop heads](#header-identities-of-rebound-references-1149).
  The valuation comes with the code, and
  parts L8 and L9, which give it, discharge this as they do `ProvesHolds`,
  given that the lowering gives each formation its own symbols
  (`recaptureLoop`). It is a conjunct of `RealizesProgram`, not one beside
  `ProvesHolds` in `RunPremises` and `Reached`, so that one definition changes
  and every statement has it, as the cells' premise of item 815, part L3's to
  discharge, is; `StartAgrees` then takes it and does not read it.

Five premises of `RealizesProgram` judge the program, as `programArgsApart`
does. Each is this part's reading, over chapter 7's view, of rules of calls
that other parts' judgments state, and follows from those judgments once #762
reads chapter 7's and chapter 9's views from one program; each item names
them:

- `callsTyped`: each call passes one argument per parameter, of the
  parameter's mode. A reference argument forming a range
  (`RPlace.formsRange`) requires a parameter admitting selected elements
  of the same element type. Other reference arguments name places of the
  parameter's type (`tyAgrees`, TYPE-8). A call's destination
  has the callee's result type; an update's target has the callee's result
  type and first parameter's type, and its other arguments are the callee's
  parameters from the second on; a self-tail call and its transfer name the
  function itself, and the transfer moves every parameter; and a function that
  declares a result returns a value at every return [FN-1, FN-6, FN-10,
  OP-12]. A function that declares none may still return a value, which a call
  with no destination drops. A formation agrees with its reference
  variable's type by the same rule (`tyAgrees`), and each binder a
  selection through a reference binds is declared the payload field's type
  (`evTyped`'s `.formRef`, `.formRange` and `.selectRef`, added by item 820
  for invariant conjunct 6, the owner's answer to its question
  `formation-typed`). A creation's binding is of a type that holds a handle
  (`evTyped`'s `.share`, added by item 817) [EXEC-2]. One argument per
  parameter follows from GRAM-8 (part L2's `namesFailures`); the modes and
  types, slot path types, the types of destinations, formations, selections and a
  creation's binding from TYPE-5 and TYPE-8 (part L3's `checkArgs`, `callTy`
  and its typing of a binding); an update's target from that typing with
  OP-12 (part L5's `judgeOp12`); and a return's value and a self transfer from
  FN-1 and FN-10 (part L6's `returnCheck` and `fn10Check`).
- `tailArgsFromParams`: every reference argument of a self-tail call names, in
  the state before it, only places under the function's own reference
  parameters, FN-10's second condition. The transfer that follows ends the
  storage the activation owns. It follows from part L6's `fn10Check`.
- `rowsCover` [EFF-1, EFF-2]: every access location of a node rooted at a
  reference parameter lies under an entry of that parameter, a `writes` entry
  for a write or a consumption; every entry of a callee's row, substituted
  with its argument's path at a call, a self-tail call or an update (whose
  argument `i` is the callee's parameter `i + 1`), lies under an entry of the
  caller's row of the same or a wider category; and an update's target lies
  under a `writes` entry. A written path whose declared type is not primitive
  lies under a `writes` entry of such a type wherever it resolves
  (`structuralWritesCovered`, added by item 1612). This excludes no program
  the language accepts: a primitive has no parts [TYPE-12], so an entry at one
  covers no other place. #762 derives it from the types the two views give one
  place. "Lies under" is judged as the removed `RowCovers`
  judged it: the entry's place is the location's known prefix of its length,
  judged one place. The path or cover anchor must also have no referent
  step left [REF-1], as explained in "Block F's cover". Applying part L6's
  `eff1Check` and `eff2Check` here requires #762 to identify the resolved
  accesses in both views.
- `writesFromRows` [EFF-5]: each call's, self-tail call's and update's written
  paths are, as a set, the callee's `writes` entries substituted with their
  arguments' paths. `CallAliasing` reads the written paths, so this is among
  its premises. It follows from part L6's `eff5Check`.
- `refArgsApart` [EFF-5]: at each call and update, each `writes` entry of a
  callee's parameter and each entry of another parameter, both substituted
  with their arguments' paths, are judged disjoint by `judge` in the state
  before the event, `.apart` included. Entries one argument supplies are not
  compared. `wholeArgsApart`, a comparison of whole arguments kept in the
  fixtures, refuses `fieldBeside` and `narrowRowDelegate`, which EFF-5
  accepts. It follows from part L6's `eff5Check`.

A return carries a value (`Control.ret`'s `Option Owned`): REF-3 makes a
result a value, so no code can be written that returns a reference.

`programFormed` also requires that every binding the analysis holds live on
entry to a node is an own-mode binding the body declares (`nodeFormed`,
`Body.isOwn`). The analysis makes a name live at its initialization whatever
its declaration (`AState.bind`), and invariant conjunct 1 fits only declared
own-mode bindings, so `ConsumedNotReused`'s proof reads this. The construct
table meets it, since a name it binds is one the source declares; no instance
of a live name holding no value was built, since a consumption rooted in a
binding not declared own is refused [OWN-1]. The body must also declare
every binding an event writes whole with a value as an own-mode binding
(`nodeFormed`, `Ev.valueWrites`). This checks a name introduced on a return
row even though it has no successor. A reference variable holds no storage
[REF-1], and TYPE-7 refuses an assignment of a value to one. The construct
table writes a reference variable's binding only by a
formation, a selection through a reference and a transfer, so it meets this
with `programNodesFormed`'s other clauses, part L2's. And a self transfer is
its node's only event (`nodeFormed`, `Ev.isTransfer`) [FN-10], since item 920:
the releases of the scopes a tail call leaves come before the handover, so a
scope exit ends the node before it, and no event of the transfer's node leaves
a value or an owner behind for the next activation's entry. The construct
table gives the transfer a node of its own, part L2's to show.
The node that captures the arguments may hold several self-tail calls,
each checked at its own writes
([one self-tail capture per node](#one-self-tail-capture-per-node)
records the withdrawn limit).

Since item 821 the check of the nodes' form is
`programNodesFormed`, and `programFormed` is it together with two facts of
the graph that invariant conjunct 7 rests on, which the construct table
gives and the analysis does not judge:

- `scopesClosed`: the forward predecessors of a node have one scope, as sets;
  each backedge's state after its node has the scope of the loop head's state
  on entry; and after a self transfer's events only primitive own-mode
  bindings are live.
- `resultsLandDead`: a `.share` event's binder and a non-tail call's
  destination are not live before the event, or are of a primitive type; and
  an update's target is consumed by its first argument (`targetConsumed`), or
  is of a primitive type.

Since item 920 it also holds a fact of the rows: every entry of a function's
effect row names one of its reference parameters (`rowsOnRefParams`) [EFF-1],
which the rows' check, part L6's, gives. An entry is read below the target
its parameter was passed (`entryName`), and a parameter of another mode has
none, so a transfer's entry agrees on every row entry only with it.

The construct table owes `ReleasedExactlyOnce` three premises outside
`RealizesProgram` (item 821's `handle-premise` and `release-premises-more`,
both option 1). The independent count `Realized.CountHandles` also takes
the first two. Part L2 must supply both before race freedom is available.
The `droppedHandle` and `misfitAtExit` instances below lose a handle in a
row and in an exit walk respectively.

- `RowsKeepHandles`: a row neither makes nor drops a handle (the store's
  handles after it, with those its control carries, are those before it, as
  a multiset, counted by `Held.handleList`), and an owned value it leaves in a
  temporary its node releases fits that release's type.
  For a consuming arm or destructuring, the proof can read `callsTyped_at`
  at the event to recover distinct binder indices, their types and the
  covered fields as the complement of the bound fields. L3's typing relates
  the fields checked by L2's [GRAM-8] judgment to these indices [OWN-13].
  The L2 construct-row correspondence must show that the lowered cover list
  writes each omitted field once and that each write carries the value at
  its index. `releaseEventsFormed` separately checks for distinct indices
  in the release inputs.
- `ExitsWalkTheirType`: a scope exit's `k`th release carries the derived walk
  of its node's `k`th release's type, as a function, and that walk ends
  exactly the handles of the value it meets, the value its place holds after
  the exit's earlier releases (`Store.releasedBefore`).
- `programReleasesOwners`: after a return's events no own-mode binding of a
  type that is not primitive is live; after a self-tail call only scope exits
  follow in its node, which goes on only to transfers
  (`tailCallsTransfer`); and a scope exit lists only declared bindings
  (`scopesNameDeclared`).

`RunPremises` also takes that the store holds each named constant a body
declares, with a value of its declared type's shape (`constantsHeld`): a path
may be rooted at a named constant [REF-1], and `NoHoleObserved`'s proof reads
the fit of a constant's slots, which no invariant conjunct gives. The
machine's start (`Machine.start`) binds each constant to the value the code
gives it (item 1116), so the premise holds of the start exactly when those
values fit the declared types (`constantsHeld_start`), the owner's answer to
item 820's question `constant-fit`.

## Corrections before the proofs

Each section of `proof/Fixtures/OwnershipCounterexamples.lean` holds one
accepted program and code that departs from the transcribed lowering
(`Lowered.patch`), whose run met every hypothesis of a statement as
first written at one step while its conclusion failed: the `#guard`s check the
decidable hypotheses and the failing conclusion, and each section's comment
argues the rest. On commit `1943b61b3`, before any correction, the `proof`
check ran every section's `#guard`s green (GitHub Actions run 47975197421).
The run that has ended (`returnsMoved`) was found after the corrections: its
guards check the hypotheses as first written directly, at the machine the run
ends with (the frame at its node, its step realizing the node, the binding
live by the judgment and holding no value), and that the execution has ended,
which `RunningFrame` now excludes.
The instances of the second table were found by the plan's review after
those corrections. On commit `a89d968ca`, before their corrections, the
`proof` check (GitHub Actions run 47996942257) ran the guards of `retNone`,
`holeArg`, `wrongRefType` and `headMovedInLoop` green. Two of the table's
rows are no instance of a statement as first written, and their sections say
so. On that commit `misfitTailArg` did not realize every step: the old
`fitsAfter` refuses the transfer, which leaves `left` live holding a `u64`
(the node is read from that clause, not reported by the run). And
`ownArgThroughTail`'s run reported no `ValidReferenceExists` finding: the
released `x`'s root still exists, holding no value, so the place `r` selects
exists, and the read through `r` is not defined. Each is kept as a check of
what the frame invariant needs and no statement as first written did: the
clause on argument temporaries where the tail call writes them, and the
premise `tailArgsFromParams`. Without the premise, every step of
`ownArgThroughTail` before the transfer realizes its node, and after the
release of `x` the frame at the transfer's node does not agree; only the
transfer's step, which leaves `r` and its entry target selecting the released
place, does not realize its node. The obligations prove the invariant one step at a time, so
the one for the release of `x` needs a premise that excludes it.
Each section now checks that the corrected relation or statement excludes its
instance. No correction changes `spec/next/`; each makes the model say what a
rule already says.

| Instance | Statement it broke | Why | Correction |
| --- | --- | --- | --- |
| `wrongRef`: `r = &x` writes a reference to `y.5` | `ValidReferenceExists`, `StaticValidityIsRefValid`, `ResolveAgreesWithConcretize` | a step was judged only by its accesses and its control, so it could write any reference | `refBindsMatch` [REF-1] |
| `shortRange`: `&values[0..2]` writes one element | `RangeLenIsDifference` | as above | `refBindsMatch`, a range's elements in order [REF-4] |
| `escapeThroughParam`: a callee writes a reference to its own parameter into its caller's binding | `NoReferenceInValues` | as above; the execution ended with a reference | `refBindsMatch`'s own-activation clause; the statement now says every reference a realized step writes is in a root of its own activation [REF-3] |
| `returnsRef` (commit `1943b61b3` only): a row returns a reference to its binding | `NoReferenceInValues` | `Control.ret` carried any `Held` | `Control.ret` carries `Option Owned`; the instance can no longer be written and was removed with the type |
| `unitStruct`: a struct initialized to `()`, then `&x.0` | `ValidReferenceExists` | no clause compared a written value with its type | `fitsTy`, `fitsAfter` [EXEC-1] |
| `missingField`: a struct of one part where its type has two, then a field move | `ReleaseFixedPerEdge` | as above; the scope exit released a place holding no value | `fitsAfter` |
| `windowRead holeBelowLen`: a slot below `len` holding no value | `NoHoleObserved` | as above | `fitsAfter`; `NoHoleObserved` no longer waits for chapter 8 |
| `windowRead lenPastCap`: `len` 5 of capacity 2, every slot full | `NoHoleObserved` | `windowShaped` did not bound `len` by the capacity | `windowShaped` requires `len <= cap`, as WIN-1's "exactly `len` of the `cap` slots" and appendix B's `injective` cell say |
| `entryParam`: the entry takes a parameter | `ConsumedNotReused` | `Machine.start` binds no binding, only named constants' roots (item 1116), so the parameter the judgment holds live held no value | `RealizesProgram` takes an entry with no parameter (`entryTakesNothing`); an entry that takes arguments [PROG-3] is covered once the machine's start binds them |
| `returnsMoved`: the frame the ending return leaves behind | `ConsumedNotReused` | the return that ends the execution leaves its frame at the return's node, where the judgment holds the moved binding live | a running frame is one of an execution that has not ended (`RunningFrame`) |
| `narrowWalk`: a creation's walk equal to the derived walk at the created value only | `ReleaseWalkOrder` | `controlMatches` compared the walk at one value | `CreationsWalkTheirType`, a conjunct of `RealizesProgram` [STOR-3] |
| `ringFrame`: ring offsets `0` and `cap`, ranges `[0,1)` and `[cap,cap+1)`, and offsets below a `len` past the capacity | `OverlapSound` | the slot map `(head + i) mod cap` sends an offset past `len` to the slot of an offset below it, and the judgment separates on order facts alone | `OverlapSound` reads lawful subscript cells (`LawfulSubscripts`, the form of part L3's `SlotMapInjective`, now within `LawfulCells`, a conjunct of `RealizesProgram`) and speaks of places whose subscripts and ranges are within their bases' `len` in the store, under the run's values of their symbols (`boundsHold`, which item 815 put in place of the state's answers, `boundedIn`, at the owner's word), through storage of WIN-1's shape (`shapedAlong`) |

| Instance | Statement it broke | Why | Correction |
| --- | --- | --- | --- |
| `retNone`: a callee's row returns nothing where its node returns a `Token` | `ConsumedNotReused` | `controlMatches` accepted a return whatever it carried | a return carries a value exactly where its node's does (`controlMatches`), of the declared result type (`retFits`), and a call's destination has the callee's result type (`callsTyped`) |
| `holeArg`: a call passes a window with a vacant slot below `len` | `NoHoleObserved` | `argsMatch` asked of an owned argument only that it is owned | an owned argument fits its parameter's type (`callArgsMatch`) |
| `misfitTailArg`: a self-tail call writes a `u64` to the temporary of a `Box<u64>` parameter | none as first written, which refused the transfer after it; the invariant's clause on temporaries at the transfer's node | a temporary has no declaration, so no clause judged its value where the tail call writes it | `fitsAfter` reads the temporaries against the parameters (`fitsIn`) |
| `wrongRefType`: `&x` with `x: Token` passed for `r: &u64` | `CallEntryAgrees`, as the invariant is now written | nothing typed a reference argument | `callsTyped` |
| `ownArgThroughTail`: a self-tail call passes `&x` of its own local, which its scope exit releases | none as first written; the invariant at the transfer's node, after the release of `x`, every step before it realized | FN-10's second condition was in no premise, and a released root still exists, so the read through `r` is not defined while `ValidReferenceExists` holds | `tailArgsFromParams` |
| `headMovedInLoop`: `r = &w[0]` on a ring, then a loop that sets `w` to a ring of another `head` | `HeaderSummaryCovers` | the statement spoke of every holder, and one the loop's body ended still holds the slot it was formed with | the statement speaks of the holders valid at the header, as `ValidReferenceExists` does |

`boundsHold` excludes a place with a segment step. `LawfulCells` bounds
each successful `TypeCells.segmentExtent` on a shaped run by its element
total (`storedTotal`, the `cap` word; the `len` word counts segments since
#1068). Neither that bound nor stability under element edits implies
disjointness of distinct segments. Part 5c3 added ordered extents to
`LawfulCells` for suffixes, leaving `OverlapSound`'s path bounds unchanged.
The bounds used by `locHolds` and `accessesMatch` apply to a
location's known prefix. A cover can have a segment in its suffix, as in
"A segment selected after a loop summary" below.

`SameOrDisjointSound` is unchanged: its conclusion is that each pair of
selected places is equal or does not overlap, and two offsets the slot map
sends to one slot select one place, so the wrapping instance meets it.

The third table's instances were found by the plan's review after the second
table's corrections. On commit `12c7d6ad5`, before their corrections, the
`proof` check (GitHub Actions run 48024295086) ran the first three as each
row's "statement it broke" says.
The fourth was found by the run of `paramUnderParam` after the row's
correction (commit `78d7af67b`, GitHub Actions run 48025562662, where the run
was reported not clean); on commit `64340fea0`, before its correction, the
`proof` check (run 48028038239) ran its section's guards green: the premises hold, every step
realizes its node, the analysis holds `r` valid at `f`'s return, and the
first reference valid by the analysis and not by the trace is `r` there.
The fifth was found by the review of the code; on commit `7ac8921cd`, before
its correction, the `proof` check (run 48036917239) ran its section's guards
green: the
premises hold, `callsTyped` among them, the first unrealized step is `f`'s
first, after the call's, and the first frame that does not agree is `f`'s at
its entry.

| Instance | Statement it broke | Why | Correction |
| --- | --- | --- | --- |
| `rebindParam`: a callee forms `s = &r^.0`, then rebinds `r = &local` | `FramesAgree`: every step realized its node, and the frames that did not agree were the callee's after the rebinding and, by the argument clause, the caller's | `rootSel` read `.refParam r` from `r`'s current binding | each reference parameter keeps its entry target in `$in r` (`entryName`), which `rootSel` reads; a call binds it, a self transfer writes it, and `entryHeld` checks the transfer |
| `paramUnderParam`: `f(&w, &w[1])`, where `f` writes `p^` and never reaches `r` | `FramesAgree`, by `fitsAfter`: the assignment's step was not realized, since `r`'s target held no value | the parameter conjunct spoke of every valid reference parameter, while EFF-5 compares only the paths the row names | the conjunct speaks of the parameters the row reaches (`Body.row`, `Body.inRow`); `rowsCover`, `writesFromRows` and `refArgsApart` are premises |
| `exchangeTransfer`: `step(more, src, dst)` transfers to `step(false, &dst^, &src^)` | `FramesAgree`, by `argsHeld`: `main`'s frame did not hold what it passed after the transfer | the clause asked for parameter `k`'s reference under argument `k` | the reference is under some reference argument of the call |
| `paramUnderParam`, after the row's correction | `StaticValidityIsRefValid` and `FramesAgree`: after the assignment the analysis held `r` valid, which the trace had ended | `mayProperPrefix` compared the depths of `p^` and `r^` below their own roots, which say nothing of where a caller's two targets lie | below two different roots one of which is a reference parameter, a write may be a proper prefix of every place it is not judged disjoint from (`depthsUnknown`) [REF-2]; `ContentWriteKeepsValidity` takes one root |
| `slotsAsArray`: `f(&s)` with `s: Slots<u64>` of length 1 and capacity 2, and `f(a: &Array<u64>)` | `FramesAgree`, through `CallEntryAgrees`: the call's step realized its node, and at `f`'s entry `a` selected a window `Array<u64>` does not take | `callsTyped` (`tyAgrees`) compared element types for every reference argument | element types are compared only for an argument that forms a range [TYPE-8] |

Checks of the new clauses and premises, not instances: `crossedEntry`
(`delegatePair`'s call binding `f`'s `$in r` to `x` beside `r` bound to `y`,
whose step is the first not realized, `callArgsMatch`), `swappedEntry`
(`exchangeTransfer`'s transfer writing `dst`'s reference into `$in src`, whose
step is the first not realized, `entryHeld`), `writeThroughCall`
(`!refArgsApart`, and `f`'s frame does not agree from its entry on; with
`f`'s row reading `p^`, `!rowsCover`), `unlistedWrites` (a call recording no
written path: `!writesFromRows`, and the run reads a reference the analysis
kept valid and the trace did not), `passedOnRead` (`!rowsCover`; with `f`'s
row reading `r^` too, `!refArgsApart`) and `paramUnderParamRead`
(`!refArgsApart`). Where such a check's `f` reads `r^` after a write below
`p^`, its nodes answer that the two are apart, as its row does; `passedOnRead`
passes `&r^` on before its assignment, which would otherwise end `r`.

The conservative judgment compares a write below one reference parameter with
the whole target of another parameter's holder, `.refParam r` with no steps,
not with the parts of it the row names. `rowApart` answers `.apart` only for
places under compared paths, and a whole target lies under no entry
`reads(r^.0)`. So a body that writes structurally below one parameter (an
aggregate or window assignment, a call whose written path is no primitive, an
update's commit) and then reads another, whose row names only parts of it, is
refused [REF-2], as the draft states REF-2 (`spec/next/kernel-spec.md`, REF-2:
a proper prefix of the selected path, judged by OWN-7 conservatively).
`narrowRowRead` is its check: `writeThenRead` with `f`'s row
`writes(p^), reads(r^.0)` and the pair that row gives meets every premise and
is refused at `f`'s node 1. Its row must name the parameter's whole referent
for the read to be accepted. Whether REF-2 should instead keep `r` valid when
every row entry of its parameter at or below its target is apart from the
write is a rule of the draft, handed to item 494, which owns `rowApart` and
its reading by part L4, and to part L6, beside the calls the cut rows leave
out. If it is so decided, `narrowRowRead`'s guard becomes an accepted run.

### Block C's corrections: the header summaries and the releases of a node

The fourth table's instances were found by item 816's research, in the
analysis's pass over a body and in `NodropNeverReleased`. On commit
`7e0749dfe`, the model as it stood with the sections of `afterLoop`,
`insideLoop` and `shellOfLinear`, the `proof` check (GitHub Actions run
48115155775) ran their guards green: each program meets every premise that
judges a program (`premisesHold`); `afterLoop`'s run reads a slot holding no
value and is stuck, after the analysis held `r` valid at the second loop's
head and the trace did not; `insideLoop`'s inner head holds the one root `a`
and the first frame that does not agree is at that head; `shellOfLinear`'s
run is clean and its node 1 releases one place, of type `Guard`. On commit
`3e7c5cb34`, with the first three corrected and the entry node as it stood,
the check (run 48116604179) ran `entryLoop`'s green: its premises hold, the
state on entry to `walk`'s node 0 gives `p` the one root `^p`, and the first
frame that does not agree is there. The corrected model's guards ran green on
`f342e1883` (run 48115149298) and `7e073cb07` (run 48116611854), with every
transcribed case's verdict and run unchanged. The plan's review then showed
that the header fold of those commits refused an ordinary program, and the
fold was corrected again ("What a header's summary holds" below); the guards
of the four instances and every transcribed case's verdict and run are
unchanged under it (`6b3a9aced`, run 48128800228).

| Instance | Statement it broke | Why | Correction |
| --- | --- | --- | --- |
| `afterLoop`: `r = &w[1]`, a loop that takes `w`'s last element, then a loop whose head reads `r^` | `StaticValidityIsRefValid` and `FramesAgree`; the read is not defined | from the second round on, a loop head's state held the first round's summary in place of its entering edges' description (`overrideHolders`), so the validity the first loop's summary ended never reached the second loop | `enterHolders`: a head's state reads its entering edges' description in every round, validity meeting over them and the backedges, and joins with it what the header's backedges added [REF-1] |
| `insideLoop`: `r = &a`, an outer loop holding an inner loop that reads `r^`, then `r = &b` | `FramesAgree` and `HeaderSummaryCovers`, at the inner head | as above: the root `b` the outer summary gained never reached the inner head | as above |
| `entryLoop`: `walk(p, q)` branches on `p^` at node 0, and its body rebinds `p = &q^` and returns to node 0 | `FramesAgree`, at node 0 | the state on entry to node 0 was the entry state alone, whatever returned to it | the entry state's reference variables are joined with the summary of a header at node 0 as any header's entering description is |
| `shellOfLinear`: `b = move g.0` with `g: Guard`, a type that lacks drop whose one field has it | `NodropNeverReleased` | `siblingReleases` lists the owner's remaining node last, with the owner's type, and [PROV-7] judges only the parts a consumption leaves; [WIN-3] makes the consumption out of a field the consumption of the whole owner | the first correction excepted the last release of a field move because the rules then admitted the program |

In #816 the architect chose for the owner to refuse a field move through
an explicitly declared `nodrop` owner. The amendment in #936 checks every
proper prefix of the consumed place [PROV-7, WIN-3]. The declaration check
is independent of the parts left behind. For a nonempty path the root is
checked even when the last step cannot be typed. The statement ranges over
the ownership judgment alone, and `siblingReleases` records the root in
that case too.

The remaining owner keeps its original type. In `shellOfKeeper`, the
program moves a `Ticket` out of a `Keeper` and destructures the ticket.
The run is clean and node 1 releases the box followed by the remaining
`Keeper` (commit `59d01483f`, run 48135538006). The type lacks drop through
the ticket alone. Requiring drop for every record would still rule out
this legal move. The architect chose for the owner to retain the release
representation and exclude declared `nodrop` even for that last record.
`TypeCells.dropStatus` distinguishes this declaration from lack of drop
through an owned part [TYPE-12].

With the old consumption judgment the strengthened predicate failed for
`shellOfLinear`, `shellOfParcel` and `unresolvedGuard` (commit `61b04f936`,
run 48972330334). Those three and `nestedGuard` were accepted on
`528d240f9` (run 48972965054). With the prefix check all four give PROV-7
at node 1 and then PROV-6 for the binding still live at node 2, while
`shellOfKeeper` keeps its run, release order and strengthened predicate
(`5b8cbe4a8`, proof job of run 48972962754).

What a header's summary holds, and `summaryFuel`, changed with the first
correction; neither change has an instance among the statements.

What a header's summary holds. The first form of the correction kept a head's
whole description as its summary and joined into it what entered the head in
every later round. A reference variable the loop does not rebind was then
seeded with what entered in the first round, and took a cover of that head
once an earlier or an enclosing loop's summary changed what entered. Two
covers of different headers may be each other's proper prefix
(`mayProperPrefix`), so a write beside a reference derived from the same
cursor ended it. The plan's review traced this on a program REF-1 accepts,
and two probes of `proof/Fixtures/OwnershipProbes.lean` hold it:
`probeInnerKeeps` (`r = &root^`; an outer loop that forms `k = &r^.key`, holds
an inner loop that replaces `r^.val` and reads `k^`, and then descends
`r = &r^.next^`) and `probeLaterKeeps` (the descending loop, then
`k = &r^.key`, then the loop that writes and reads). On commit `5a0433fb7`
(run 48128794453) the model refused each at the read, with REF-2 alone.
REF-1 gives a header a description only of a holder a continuing path of its
body may rebind, and seeds it with the entering paths. So a summary now holds
only what the backedges add: `headerHolders` joins into it the locations a
backedge delivers that the head's description of that round does not hold,
and the validity a backedge ends of a variable the head holds valid, and
`enterHolders` reads the entering description anew in every round and joins
the summary's locations into it. A variable the loop does not rebind is
delivered as the head holds it, adds nothing, and holds at the head what
enters; both probes are accepted (`6b3a9aced`, run 48128800228). A summary
still only grows (`keepHolders` keeps what it held of a variable the round's
head did not hold), as REF-1's "a reset can add a root or shorten an anchor,
and does not narrow the settled header" says. The rounds are therefore
bounded by the summaries' growth. A fold that settles each loop again from
its seed whenever an earlier or an enclosing loop's summary changes holds
nothing of an earlier round, and nothing bounds its rounds but a product over
the loops around a head, exponential in their depth (decision
checking-work-never-grows-exponentially). What a summary keeps of an earlier
round is a location a backedge delivered then, or the holder's own cover
that location became.

Before item 922 that changed a verdict against settling each loop from its
seed. `staleKey` (`proof/Fixtures/OwnershipHeaderTesting.lean`, the testing of
item 816): `r = &root^`; an outer loop whose body forms `k = &x` and holds
an inner loop that replaces `r^.val`, reads `k^` and rebinds `k = &r^.key`,
and then descends `r = &r^.next^`. In the first round the outer head holds
`r` as the static shape `root^`, so the inner backedge delivers `k` as
`root^.key`, and the inner summary keeps it; from the second round on the
outer head holds the cover `root^.**`, and the inner backedge delivers the
key of the cover's current target. The two join into a cover of the inner
header's own, below which the write of `r^.val` may be a proper prefix of
`k`'s target, and the read of `k^` is refused [REF-2]. With the settled
summaries and the inner header's emptied, settling again gave a fixed point
of the same fold that kept only the later location, as delivered under the
outer head's identity for `r`, and refused nothing. The `proof` check passed
on commit `753dd7159` (run 48143222509) and on `8674e6305` (run
48513279561), which build the guards that the model's rejections are exactly
`REF-2 at node 5`, and that the summaries settled again from the emptied
inner header differ and give no rejection. Item 922 changed `contribute` to
take a delivered cover of a root the description does not hold as the
holder's own ("Block D's part 5: the corrections of `RowInvalidationSound`'s
instances (#922)" below): the pass settled again from the emptied inner
header now refuses `REF-2 at node 5` too, and its summaries equal the
settled ones (runs 49021937656 and 49529357481), so `staleKey` no longer
tells the fold that only grows from settling each loop from its seed.
Whether any program still tells the two apart was not examined. The model
as it was before item 816 accepted `staleKey`: on main at `1421498f9` with the
same file (commit `31c19c73c`, run 48513862924) the build failed with the
model's rejections of `staleKey` empty. Its inner head took the first round's
summary in place of what entered, which is the defect `afterLoop` shows.
REF-1 says a summary "does not narrow the settled header" and does not say
whether a location an earlier round delivered stays, so the draft does not
decide `staleKey`. The same file's `chainEnd`, a validity one loop ends
carried through a loop whose summary holds it valid, was accepted by the
model as it was (its rejections empty in the same run 48513862924) and is
refused now, its run stuck at the emptied slot (runs 48143222509 and
48513279561), an instance of `afterLoop`'s defect. The file's other three
bodies, `nestedEnd`, `regainLoop` and `deepCursor`, hold their guards on both
models.

`summaryFuel` was a product of the body's declared bindings and written
steps; an event binds a reference variable whether or not the body declares
it, and a formation's steps are counted once though a location carried
through a summary is extended again, so the product bounds neither the names
nor the lengths for an arbitrary `Body`, which `HeaderSummaryConverges`
speaks of. It is now computed from the events (`Ev.refBounds`): the names
they can bind, the roots their locations can have, and the steps they can
add. Whether some body exceeds the bound as first written was not examined.

Before #916 there was no proof that the rounds settle within `summaryFuel`.
A case's verdict reads the rejections alone, so the fixtures check it of the bodies
they hold: every function of every transcribed case, accepted or rejected
(`unsettled`, `proof/Fixtures/OwnershipCases.lean`), of every probe
(`expectSettled`, `proof/Fixtures/OwnershipProbes.lean`) and of `afterLoop`;
the accepted programs of the counterexample sections are checked through
`premisesHold`, whose `accepted` asks it. On commit `7a02b2419`, whose
`summaryFuel` is 1, the check of the cases failed the build and named cases
with loops, `3 continue-neg-carried-owner` the first (run 48122730283); on
`7709336c9`, the bound as it is, it passed (run 48122739184).

What the other blocks read of the pass after the corrections: the state on
entry to a loop head `h`, node 0 included, has for its reference variables
`enterHolders h enter summary`, where `enter` is the joined description of
the forward predecessors in that pass (the entry state's at node 0) and
`summary` what `settle`'s rounds gave `h`. Where the summaries settled,
`headerHolders` of the summary, that state and the backedges' states is the
summary again. So each location an entering edge or a backedge delivers is in
the head's description, or the description's one location of its root is a
cover of `h` whose prefix is a prefix of the location's known steps
(`contribute`): an entering location is in the description as it entered,
and a backedge's location the description does not hold leaves the summary
as it is, whose location of that root is joined into the description: the
delivered path, a cover of `h` at a delivered cover's anchor with no suffix,
or the cover of a common prefix. A variable
the head holds valid is valid on every entering edge and every backedge.

### Block C's proofs (#916)

`proof/Whitefoot/OwnProofs/Static.lean` proves all three statements
without premises from other blocks. With just the three theorem table
requirements, the `proof` check reported all three theorems missing
(`774938de6`, run 50571019005). With the proofs it passed, including the
exact types and standard axiom check (`668c6b712`, run 50573767291).

`ReleaseTraversalTerminates`: for every fuel, worklist and list of types
read, where the list has no duplicate, both lie in `univ`, each owned part
type of a type read is read or on the worklist, and the fuel is at least the
worklist's length plus the owned part types of the types of `univ` not yet
read, `typeTraversal` gives a list with no duplicate that holds the types
read and the worklist's and is closed under owned part types. A step that
reads a type of `univ` lowers the second sum by at least what it adds to the
worklist. `traversalFuel` meets the premise at the worklist `[t]`.

`NodropNeverReleased`: `event_not_rejected` in `OwnProofs/NodeAcceptance.lean`
gives each event's successful check in the state its prefix left. Then, one
event at a time along `nodeReleases`: an edge's release is of a live own-mode
binding, whose type has drop where `scopeExitRejections` gives nothing
[PROV-6]; a displaced value's type has drop wherever `targetJudgment` says
`displaces` [WIN-4]; a covered field's where `coveredRejection` gives nothing
[PROV-7]; and for a consumed operand `useLeaf` gives no rejection only where
`consumeRejection` gives none, so every type of `leftBehind` has drop, the
types `siblingReleases` lists before its last are members of `leftBehind`,
in an order that can differ for nested fields (see #927 below), and its
last is the remaining owner's node. For that last node use
`consumeRejection_noDeclaredNodrop`. For every release with drop use
`TypeCells.declaredNodrop_excludes_drop` to exclude a nodrop declaration.

`HeaderSummaryConverges` holds even for bodies that fail a check.
Let `N`, `R` and `G` be the counts of names, roots and steps in
`summaryFuel`, `H` the node count, `T = H * N * R` and `K = G * (T + 1)`.
Starting with summaries of at most `m` known steps per location, the proof
keeps every populated entry of both pass tables within `m` plus the growth
of the events processed so far, at most `m + G`. Each node reads only
accumulated outputs and the summaries. The holder names in each state
are distinct and drawn from the `N`, and the roots come from the `R`.
These inventories count reference parameters and the events themselves,
including an atomic statement's binding and state root. Replacing selectors
at a header preserves the known length. A header's summary holds at
most `N` descriptions and each at most `R` roots; call a description's
locations of one root a slot. A slot is absent, holds one path a backedge
delivered, or is the header's one cover; `contribute` leaves a description as
it is, fills an absent slot with the contributed location (a path as
delivered, a cover as the header's own at the delivered anchor with no
suffix), turns a slot into the cover of a common prefix, or shortens the
cover's prefix, and changes no other slot. The summaries'
locations have at most `G` times the number of filled slots known steps: a
longer location than before fills a slot that was absent, and a cover's
prefix is a prefix of a location its slot held or, where it filled an absent
slot, of the delivered location. So every prefix is at most
`K`. An absent description or slot scores zero. A present description
scores one if valid and two if invalid. Each of its slots adds one for a
path or `K + 2` minus the prefix length for a cover. After the first round
installs the list of heads, every change increases this sum. The proof
shows equality of the ordered lists when the score stays fixed, including
retention of the first invalidation reason. The sum is at most
`2 * H * N + T * (K + 2)`. Adding the first round and the final equality
check gives exactly `summaryFuel`.

### Release work at constant capacity zero (#1568)

The [proof check on `a329dcbda`](https://github.com/Ming-Research/Whitefoot/actions/runs/50578398061/job/156065882311)
ran the L4 type-level release judgment with L3's actual TYPE-12 table
projection and a list checked to be closed under owned parts. The three
zero-capacity forms, `Array`, `Slots` and `Ring` of `Box<u8>`, all reported
release work. A struct field of type `Array<Option<Box<u8>>, N - 1>` also
reported work at `N = 1`. The projected field type had capacity zero.

The controls passed. The three positive-capacity forms and the struct at
`N = 2` reported work, as did a struct that could also hold the option in
a second field. A runtime-capacity array of boxes and a box owning an
inline zero-capacity array reported work. An array of bytes reported no
work, and the zero-capacity array of `ReadFile` retained its owned element
type and lacked drop.

The failing judgment reached the box through the element link retained
by `ownedPartTypes` even when the capacity excluded all elements. TYPE-12
uses that link for drop eligibility. It uses the parts a value can hold
for release work. `ReleaseTraversalTerminates` in `3516dbe8e` proves closure
over all owned types, including the element link, which has to remain
available for that theorem. A search for release work has to exclude the
link before taking it so it cannot reach an action deeper in the element.
A path to the same action through a field that can hold it still counts.
The reproduced defect is in the type-level judgment. The model's
program decisions do not call it at the reproduced revision.

The correction shares the constant-zero test with L3's `holdingStepTys`.
The L4 judgment uses the element projection for both the traversal and its
fuel. The full owned-part list remains closed under this projection because
the projection only removes element links. The
[proof check on `71fc2ea4e`](https://github.com/Ming-Research/Whitefoot/actions/runs/50579189709/job/156068305097)
passed all four formerly failing guards, the controls and #916's proof.
The [proof check on `5ab91330e`](https://github.com/Ming-Research/Whitefoot/actions/runs/50580218179/job/156071493117)
passed again after merging main, including the check for Lean's three
standard axioms.

### Block G's corrections

The fifth table's instances were found by item 820 (block G) before its
proofs. On commit `75c9012e7`, before any of their corrections, the `proof`
check (GitHub Actions run 48111297657) ran the first two sections' guards
green: in `rangeAsValue` every step realized its node, `view` held no range
after node 1 and the first frame that did not agree was at node 2; in
`ringHeadOne` the subscript `w[a]` stepped as a `Slots<u64>` subscript
selected the empty slot 0 of a `Ring<u64>` whose `head` is 1. On commit
`ebbc29482`, which adds invariant conjunct 6 without the formation typing
premise, the check (run 48117728517) ran `mistypedFormation`'s guards green:
the premises hold, every step realizes its node, and the first frame that
does not agree is at node 2, after the formation; on `93175aaf1` (run
48117713411) the premises do not hold. On commit `38dcb06b8`, before the
temporaries were numbered, the check (run 48119626280) ran
`twoDisplacements` and `twoCovers` with every step realized and each node's
scope exit releasing `$old0`, and `$cov0`, twice. On commit `d8d170c9f` the
guard that a frame breaking conjunct 6 alone does not agree failed (run
48117745500), since the conjunct was not yet written; it passes from
`ebbc29482` on. On commit `89e4be1ef` the check (run 48124251244) ran
`rangeThroughCover`'s guards green: the premises hold, the head's
description of `cur` at the formation's node is a cover alone, every step
realizes its node, and `view` holds no element after the formation, where
`hi - lo` is 1. On commit `268bc512b` the check (run 48126217940) ran
`rangeOutsideCover`'s guards green: the same formation writing a range of
slot 7 of the four-slot `values`, which does not exist, every step realizes
its node, and the first frame that does not agree is at node 5, after the
formation. Their correction follows the recommendation of item 820's question
`cover-formation` (option 1), to correct it before the work merges.

| Instance | Statement it broke | Why | Correction |
| --- | --- | --- | --- |
| `rangeAsValue`: the formation `view = &values[0..2]` writes the value `0` in place of the range | `RangeLenIsDifference`, and `FramesAgree` through `RowEventsAgree` | a value write records no reference (`RowEvent.ofWrite`), `refBindsMatch` then judged only the references recorded, and `fitsIn` judged own-mode bindings only | each reference variable a node binds holds, after the step, a reference one of its locations selects (`boundRefsHeld` in `stepLeaves`) [REF-1], the owner's answer to `bound-reference-written` |
| `ringHeadOne`: `w[a]` on a `Ring<u64>` of `head` 1, stepped as a `Slots<u64>` subscript | `NoHoleObserved` | a subscript step selects by its own type's subscript cell, which need not be the storage's, and the statement spoke of every place a resolution selects | the statement speaks of the subscripts a node's first event names (`resolvePlace`), where the state bounds every subscript and range (`boundedIn`), proves each payload step's variant (`variantsProved`), each step names its storage's type (`stepsTyped`) and no window part is named; invariant conjunct 6 fits what a reference variable selects (`no-hole-scope`, option 2), and `constantsHeld` a constant's (`constant-fit`, option 1) |
| `mistypedFormation`: `r: &u64` formed to `x: Token` | `FramesAgree`, by conjunct 6 | no premise typed a formation, while a call's reference argument was typed | `callsTyped` types `.formRef`, `.formRange` and `.selectRef` (`formation-typed`, option 1) |
| `twoDisplacements`, `twoCovers`: two displacing assignments, or two destructurings each covering field 0, in one node | `ReleaseFixedPerEdge`: the scope exit released one place twice, and `ReleasedExactlyOnce` a value no release reached | the temporaries were named by their kind and field alone, so the second event's overwrote the first's | each temporary is named by its event's index in the node as well (`tempName "old" k`, `coverName k i`) [WIN-4, OWN-13] |
| `rangeThroughCover`, `rangeOutsideCover`: `view = &cur^[0..1]` in a loop where `cur`'s description at the head is the cover `values.**`, writing a range of no element, or of a place under `values` that does not exist | `RangeLenIsDifference`; `RowEventsAgree`, and through it `FramesAgree` and `ValidReferenceExists`: the frame did not agree after the formation | a cover selects every place under its anchor and no length, and `boundRefsHeld` and `refBindMatches` judged a formation by its location alone (`locHolds`) | a reference variable a formation or a selection through a reference binds holds exactly what the formed place selected at binding time (`boundRefsHeld`, `resolveFormation`, `nodeCaptures`) [REF-1] |

### Block H's corrections

The sixth table's instances were found by item 821 (block H) before its
proofs. On commit `9e0d6554f`, before any of their corrections, the `proof`
check (GitHub Actions run 48120417961) ran the guards of the first three rows
green: every step realizes its node and the premises then taken hold, each
run ends with a status that holds no handle, and the first object's handle is
never ended, or, in `returnLiveBox`, the return's step leaves an owner in its
activation. The next four rows were found after the first corrections. Their
sections' guards evaluate the premises each instance was written against
themselves: `firstPremisesHold` reads the program's form as `programNodesFormed`,
before the graph facts, and `programReleasesOwners` as the return clause
alone; `returnsAndTransfers` is `programReleasesOwners` before
`scopesNameDeclared`. So every run of the check shows each instance meeting
them while its conclusion fails, beside the clause that now excludes it
failing; on commit `7898802ff` the check (run 48132191352) ran them green.
`misfitAtExit` meets `ExitsWalkTheirType`'s first clause, since its patch
leaves the lowering's control, which carries the derived walks, unchanged; the
premise check (`premiseFindings`) reports its exit for the clause item 821
added. The last row is an accepted case against `RowEventsAgree` as item 821
first wrote it with conjunct 7: on commit `34795eb4d` the check (run
48130332887) failed with the transfer row's `RowEventsAgree` finding, and the
guard `!afterRowAgreesAt selfTransfer (1, 5)` now shows it.

| Instance | Statement it broke | Why | Correction |
| --- | --- | --- | --- |
| `droppedHandle`: a ring's initialization writes a ring of `len` 1 holding only the second handle | `ReleasedExactlyOnce`, the count at the end | realization judges a step's accesses and the shapes of the values it leaves, not which values it writes | `RowsKeepHandles` |
| `returnLiveBox`, `returnLiveHandle`: the entry returns with a box or a handle live | `ReleasedExactlyOnce`, no owner at a return and the count at the end | the analysis rejects nothing about live bindings at a return; the construct table puts the scope exits before it | `programReleasesOwners`'s return clause |
| `overwrittenHandle`, `overwrittenByCall`: a second sharing, or a callee's return, writes over the live binding holding the first handle | `ReleasedExactlyOnce`, the count at the end; `FramesAgree` with conjunct 7 | `AState.bind` keeps a live binder live, and a `.share` or a call's destination rejects nothing | `resultsLandDead` in `programFormed` (`scope-agreement`, option 1) |
| `joinScope`, `backedgeScope`, `transferLocal`: a box in scope on one arm of a join, live on a backedge, or live at a self transfer | `ReleasedExactlyOnce`, no owner left by a scope exit or a return; `FramesAgree` with conjunct 7 | `joinLive` and `loopAgreement` agree only the bindings in scope in every predecessor or where the loop is entered, and a transfer rejects nothing | `scopesClosed` in `programFormed` (`scope-agreement`, option 1) |
| `argAtReturn`: a self-tail call's node returns in place of its transfer | `ReleasedExactlyOnce`, no owner at a return | the argument temporary holds the box the call passes, and no field of the state marks the nodes between a tail call and its transfer | `tailCallsTransfer` in `programReleasesOwners` |
| `misfitAtExit`: one node initializes a ring and ends its scope; its row writes `len` 1 with the first handle outside the window | `ReleasedExactlyOnce`, the count at the end | the binding has left scope after the node, so no fit clause judges what the row leaves, and the walk of `Ring<Shared>` visits the window's slots only | `ExitsWalkTheirType`: each release ends exactly the handles of the value it meets |
| `tempInScopeExit`: a self-tail call's scope exit lists `$arg1` | `ReleasedExactlyOnce`, no owner left by a scope exit | a scope exit releases only declared bindings | `scopesNameDeclared` in `programReleasesOwners` |
| `selfTransfer` (accepted): a self transfer writes the owned parameters | `RowEventsAgree` with conjunct 7 | `evStep`'s `.transfer` changes nothing, so the state after the transfer's node holds the parameters dead | `RowEventsAgree` leaves a transfer's node out; `GotoStepAgrees` judges that step against the state on entry to the body |

A check of a premise, not an instance: `walkOnShell`, whose scope exit carries
a walk equal to the derived walk at the value the row leaves only, so its step
realizes its node (`releasesMatch` compares the walk there), and at the
emptied node the release meets it ends the handle of an object no value gave
up; `ExitsWalkTheirType`'s first clause excludes it. Each instance's
correction is the construct table's to give; none changes `spec/next/`.

### Block F's cover (#929)

Can a resolved write change roots in a realized run? [REF-1] replaces the
referent step with the path the variable names before [EFF-2] attributes the
access. In the model, `resolve` keeps the step in a binding's path when no
holder has that name. At a whole binding `selStep` can then follow a stored
reference. The question is whether that binding can hold such a reference
when the machine reaches a write and the running frame agrees.

`unresolvedWrite` in `proof/Fixtures/OwnershipCounterexamples.lean` tries a
call with one read entry. The machine copies the reference it reads to a
binding that leaves scope in that node, then writes through the binding in
the next node. The comparison is between the step's recorded access and the
declared row. Discard this instance if any program premise fails, any step
fails to realize its node, the frame disagrees before the write, the run
does not finish or the caller's binding is not written. A write there with
those premises and no write entry would refute the shared statement for
this model. The event graph is not an example of Whitefoot source.

On `2100347f1`, [the proof check](https://github.com/Ming-Research/Whitefoot/actions/runs/48963371790)
failed only at the expectation that `rowsCover` would exclude the instance.
The list of missed premises was empty. The guards checked the entry, the
program judgments, step realization through exit with status 0, agreement
of the running frame at the assignment, the trace and the write to the
caller's `x` from 1 to 7 with no `writes` entry. The remaining premises
follow by inspection as in the fixture. This is executable evidence against
`WritesUnderRow` and `EffectCover`, not a Lean proof of their negations.

The graph needs no join. The read through `p` reads the binding as well
as its target. The former `refBindMatches` admitted a copy of the first
read into `z`.
The graph declares no `z`, and its scope ends in the node that initializes
it. Thus `edgeReleases` gives no release and the next state has no live
`z` or holder for it. `holderOf` sees no declared reference, so the
assignment does not ask for a valid holder. `evAccesses` gives the write
the location `z^`. Its static root is local and `accessesMatch` selects
the caller's binding there. The two patches supply the copy and that write.

The trial checks `!l.known.hasDeref` before `underRow` reads the root.
The known path is precisely what `concretizesB` follows, the whole path
or a cover's anchor. [TYPE-7] permits a referent step only through a
reference and [REF-1] replaces it before [EFF-2] attributes an access.
This tests the result of resolution at the existing row premise, including
substitution at calls and the target of an update. The source may still
use a referent step. The trial fails if the graph misses any premise other
than `rowsCover`, if any run guard changes, or if an existing resolved
access loses coverage.

On `19c30bf07`, [the proof check](https://github.com/Ming-Research/Whitefoot/actions/runs/48963786849)
passed. The instance now misses exactly `rowsCover`. Its step still
realizes the node and changes the caller's value. The controls in
`proof/Fixtures/OwnershipTesting.lean` include `rebindToOther`, which
writes through a rebound parameter under the right entry, and
`rebindWriteUnderReads`, whose row writes the original target instead.
The first passes and the second misses `rowsCover`.

Block D's declaration check in `nodeFormed` also excludes this graph.
On `b9b719e8b`, [the proof check](https://github.com/Ming-Research/Whitefoot/actions/runs/48972424996)
failed at `judgedPremisesHold unresolvedWrite`. The initialization of `z`
writes a whole binding with no own-mode declaration. The fixture keeps
the original execution and checks the unformed node separately from the
missing row coverage. A second check adds just the declaration of `z`
and asks whether `rowsCover` alone excludes that graph. This comparison
is between program premises. With the declaration, `edgeReleases` gives
the scope exit a release of `z`, which consumes the copy before the next
node can follow it.

An alternative is to constrain the places written in every event, as in
block E's trial on `bd369b423`, then prove the property through formations,
joins, loop summaries and substitution. That would also catch undeclared
names at their source in the graph. Checking here requires no second
traversal of the graph and gives part L6 exactly the resolution fact to
discharge at each effect. It does not establish that every name in a graph
is in scope. Changing how `selStep` follows a reference would also change
the meaning of a written place used in a query (see `derefAlias` in
"Block B's corrections"). The correction leaves that meaning intact.

Item 920 restricted copying a reference read by the step to a transfer's
node (now checked by `transferBindMatches`, see "The handoff at a self
transfer and the two writes of a creation (#920)" below). This also refuses
`unresolvedWrite`'s copy into `z`: its run is no longer realized from node 0
of `f` (`firstUnrealized`), beside `nodeFormed`'s refusal of the undeclared
`z` and `rowsCover`'s of the declared variant.

### Block D's instances: captured symbols, the self transfer and what a node's events write

Found by item 817's research into `RowEventsAgree`, `GotoStepAgrees` and
`CreateStepAgrees`. The `proof` check ran each section's guards green on the
model as it stands: `heldIndex`, `staleCapture`, `recaptureLoop` and
`misfitTransfer` on commit `d0207aee7` (GitHub Actions run 48113710053);
`reinit`, `valueIntoRefVar`, `pastLen` and `shareIntoWord` on commit
`555b41ac2` (run 48116961867); `initIntoRefVar`, `popIntoRefVar`,
`destructureIntoRefVar` and `swapRefVars` on commit `338856cea` (run
48129556411). In each, the program meets every premise that
judges a program (`premisesHold`) and every step of the run realizes its
node. On commit `61c5ce4ba`, the merge of main with block G's corrections
(run 48132605543), every section's guards ran green again but those of
`initIntoRefVar`, `popIntoRefVar` and `destructureIntoRefVar`, which were
changed to what main's `nodeFormed` gives: the three programs are not formed
(next table, the row of the four). Item 817 then committed instances of three
more forms: `crossedTransfer`, `destructureReinit`, and the reached nodes
`nodeFormed` refused (`unformedNodes`) of `selectIntoRefVar`,
`updateIntoRefVar` and `shareIntoRefVar` beside the four above. On commit
`ce97ed281` (run 48138294440) the first form of `crossedTransfer`, crossing a
`&Pair` and a `&Box<u64>`, was already unrealized at its transfer: `fitsIn`
reads each reference parameter's entry target, which then held a value of the
other type's shape. On commit `f75888b7a`, the same with the two parameters a
`&u64` and a `&u8`, every section's guards ran green (run 48139735900). It
made each correction of the last column on commit `6084a2086`, and finished
one lemma's proof and `crossedTransfer`'s second form on `80c4180c7`, where
each section checks that the corrected relation or premise excludes its
instance (run 48139745494). The merge of main with block E's corrections
(commit `00befaaff`, run 48513365357) added to block E's sections of
`recaptured`, `capturedThenOwed` and `staleAlias` the check that
`CapturesKept` is false of each run, which those sections had left to the
work adding the premise, and every section's guards ran green.

| Instance | Statement it broke | Why | Correction |
| --- | --- | --- | --- |
| `heldIndex` under `driftVal`: `r = &a[1]`, then a node that names no symbol, where the valuation gives the symbol `1` the value 0 | `RowEventsAgree`, `SuspendedFramesAgree`, `GotoStepAgrees`, `CreateStepAgrees` and `FramesAgree`: the step at the node realizes it and the frame does not agree | `Realized.val` is any function of the machine and the frame; `RealizesProgram` and `ProvesHolds` read it only at a running frame's own node, through that node's accesses and facts, and `RowEventsAgree` and `SuspendedFramesAgree` conclude under the valuation of `Machine.afterRow`, a machine no run reaches | a conjunct of `RealizesProgram`, `CapturesKept`: across one step, a frame that waits keeps every symbol's value, and the first frame of a strand keeps each symbol a reference valid on entry to its node names in a location's known prefix [OWN-7, REF-1]; the two statements conclude under the valuation of the step's machine |
| `staleCapture`: `r = &a[200].0` with `k` 0, `k = 1`, a read of `a[200].0`, then `a[201] = …` with `j` 0 and the fact that 200 and 201 differ | `StaticValidityIsRefValid` and `FramesAgree`, under the valuation `checkRun` keeps | one symbol read twice has two values, so the location of `r` selects another slot than `r` holds, and a fact about the symbol's second value separates a write from the first | as above: the second read moves a symbol a valid reference names, so the run no longer meets the premises |
| `recaptureLoop 200`: `r = &a[200]` before a loop whose body forms `r = &a[200]` and writes the binding 200 is read from | `FramesAgree`, at the body's formation on its second arrival | the head keeps the shape `a[200]` [REF-1], and the symbol is read again while `r` is valid | as above. With two symbols (`recaptureLoop 100`) the head's description is the cover `a.**`, which names no symbol, and the run is clean: a lowering gives each formation its own symbols |
| `misfitTransfer`: a self transfer writes a `u64` into the parameter `left: Box<u64>` | `GotoStepAgrees` and `FramesAgree`, at the entry after the transfer | the state after a transfer's node holds no parameter live, so `fitsAfter` reads none, and no clause says what a transfer writes into a value parameter | a clause of `stepLeaves`, `transferLeaves`: after a transfer's step each value parameter holds a value of its declared type, and each reference parameter the reference its argument temporary held before the step, as `entryHeld` says of the entry targets [FN-10] |
| `crossedTransfer`: a self transfer writes into `p: &u64` the reference `q`'s argument temporary held, a `u8`'s, and into `q: &u8` `p`'s | `GotoStepAgrees` and `FramesAgree`, at the entry after the transfer: `main`'s frame does not hold what it passed (`argsHeld`); since item 819's clause for waiting frames, `f`'s own frame does not agree there (conjunct 8) | `transferBindMatches` admits a reference the step consumed, written unchanged, `entryHeld` compares a parameter with its own entry target alone, and `fitsIn` asks only that the entry target fit, which a word of either type does | `transferLeaves`' clause on reference parameters |
| `reinit`: `init x`, `r = &x.0`, `init x` again; `destructureReinit`: `r = &x.0`, then a destructuring that binds `x` again | `RowEventsAgree` and `StaticValidityIsRefValid` | an event that initializes a binding (`init`, a binder, a call's destination, `pop`'s result, `share`) ends no reference in `evStep`, and its write of the whole binding ends by the trace every reference below it | `evStep` gives each binding an event initializes a write of the whole binding (`writeEffect`) before it makes it live, which ends the references below it, as REF-2 says of a structural write of a proper ancestor; no transcribed case's verdict or run changed (`disagreeing`, `unclean`), since a binding a lowering initializes is not live |
| `valueIntoRefVar`: `r = &x`, then `.assign (B "r") …` | `RowEventsAgree` | the model has no rejection of an assignment whose target is a reference variable and whose right side forms no reference [TYPE-7], so the step writes a value into `r`'s binding and the analysis holds `r` valid | the clause of the next row, which an assignment's target is one case of |
| `initIntoRefVar`, `popIntoRefVar`, `destructureIntoRefVar`: `r = &x`, then `r` initialized, given a window's removed element, or bound by a destructuring; `swapRefVars`: `r = &x`, `s = &y`, then `.swap (B "r") (B "s")` | `RowEventsAgree`: the frame does not agree after the event's node | `nodeFormed` asks only that no operand is a reference variable (`namesRefAsValue`), and says nothing of the bindings an event writes; `evStep` gives an initialized binding `bind` alone, and an exchange a write of each place, which ends no reference rooted elsewhere; the exchange's row writes each reference unchanged from what it read, which `refBindMatches` then admitted | a clause of `nodeFormed` over every event: a binding an event writes whole with a value (`.init`'s, `.share`'s and `.pop`'s `x`, a binder of `.select` or `.destructure`, a call's destination, and a target of `.assign`, `.swap` or `.update` written with no step) is no reference variable, since a reference variable is not storage [REF-1, TYPE-7] and only a formation, a selection through a reference and a transfer write its binding. `evTyped` already asks it of a call's destination. Main's `nodeFormed` (block G) refuses a node entered with a live binding that is no own-mode binding, which is the node after an initialization, a removal or a destructuring into `r`, so those three programs are not formed; the exchange, like `valueIntoRefVar`'s assignment, makes no binding live and meets every premise. The clause is still stated of the event: block D's parts 4 and 6 follow the row of the event that writes, and a node that writes `r` and then returns is entered by no state that holds `r` live (read from the definitions; the fixtures compare a frame on entry to a node only) |
| `pastLen`: `r = &a[5]` on an array of three | `RowEventsAgree` and `ValidReferenceExists` | chapter 7's judgments ask no bound of a subscript, which [OP-4] and [REF-4] owe, and no premise states it | a reference one of its locations selects (`locHolds`), and a place an access is made at (`accessesMatch`), is selected with each subscript below its base's `len` and each range's end at most it, by the values the symbols have (`boundedIn` over `Query.holds`), so the formation's step does not realize its node and each reference the invariant holds valid is bounded; what the part that models OP-4 proves of a subscript gives it where the state's facts hold (`ProvesHolds`) |
| `selectIntoRefVar`, `updateIntoRefVar`, `shareIntoRefVar`: `r` bound by an own-place selection, `r` written with no step as an update's target, and a creation's handle bound to `r` | none was run: they are checks of the clause of the row of the four | as that row: before the clause `nodeFormed` refused only the node after the selection and after the creation, where `r` is live, and nothing of the update (`unformedNodes`) | the clause of that row, which refuses the node of each writing event |
| `shareIntoWord`: a shared object's handle bound to `x: u64` | `CreateStepAgrees` | `evTyped` says nothing of a creation, and the place a creation's control writes is exempt from what its step leaves | `evTyped` of `.share x _ t`: `x`'s declared type holds a handle (`TypeCells.handle`) [EXEC-2]; that `x` is no reference variable is the clause of the row of the four |

Item 923's research into `RowSelectionKept` found three more, each a run
that meets the program premises, realizes every step and agrees on entry
(commit `fb1de974b`, run 48995404221); "What one access preserves (#923)"
above gives the runs and the corrections in full.

| Instance | Statement it broke | Why | Correction |
| --- | --- | --- | --- |
| `headAsField`: `headSwap`'s exchange of a ring's `head` word with a local, the word named by a field step | `RowEventsAgree` | `callsTyped` judged the steps of a place only where it has a slot step, so the exchange wrote the word, which `measuresKept` did not see | `layoutTyped`: each step of an event's place is of its base type's layout [TYPE-2] |
| `coveredElement true false`: the code writes the head word in place of the element a loop-carried reference `r` holds, through a cover anchored at the ring | `RowSelectionKept`, and with it `RowEventsAgree` | `accessMatches` asked only that the access lie in a location, and a cover selects every place under its anchor; REF-2's tests keep `s = &w[0]`, whose selection the head word decides | `accessHeld` [REF-1], and `RowAccess.Keeps` also asks that no place the selection is read at be written (`keepsAccess`) |
| `armThenRead eitherWord`: `r` bound through `p` to the payload of the variant the scrutinee does not hold, then a read | `RowEventsAgree`, by `RowSelected.shapes` at the last record | the typed position of a payload selection was asked only at the row's end | `RowSelected` holds the typed position at every prefix, so `RowLastBinding` is false at the selection, a step realization now refuses ("Block D's new bindings and owners after a row (#921)") |

`reinit` also overwrites a box that no step releases, which is
`ReleasedExactlyOnce`'s, block H's.

The fixtures' lowering gives an exchange of reference bindings no row (`evRow` in
`proof/Fixtures/Lowering.lean`), and a step that is not defined realizes its
node (`stepRealizes`), so the run of the exchange as lowered stops at its node
with no finding (`swapRefVarsUnlowered`; on commit `febbd6099`, run
48128038907, the guard that expected a frame not to agree failed for this
reason). `swapRefVars` gives the node the row that reads both bindings and
writes each with what the other held. The mirror form, a formation bound to
an own-mode binding, is refused by main's typing of formations (`evTyped`,
`formIntoOwn`).

With `pastLen`'s correction the invariant's conjunct 2 asks of each valid
reference that the location selecting what it holds is bounded in the store
as it stands, so blocks E and F keep the bound on their steps, an owed
release and a callee's write below a waiting frame's reference among them,
as block D does on a row's. The bound cannot be read back from the place a
reference holds: a ring's slot map sends an offset past the capacity to the
slot of an offset below it (`ringFrame`).

`boundedIn` answers no at a segment step in the path it checks.
`Loc.boundedAt` supplies the entire path for an exact location and the
anchor for a cover. Thus `pastLen`'s correction leaves open the case of a
segment appended to a cover, demonstrated by `SegmentCall` below.
Changing the answer to yes for an exact path would leave block D's part
5 without the `OverlapSound` result it uses to keep a reference through
a write. Item 1083 leaves that answer unchanged.

Who discharges what the corrections add. `CapturesKept` constrains the
valuation, which parts L8 and L9 supply, and they discharge it as they do
`ProvesHolds`, given that the lowering gives each formation its own symbols
(`recaptureLoop`). It is a conjunct of `RealizesProgram`, not one beside
`ProvesHolds` in `RunPremises` and `Reached`, so that one definition changes
and every statement has it, as the cells' premise of item 815, part L3's to
discharge, is; `StartAgrees` then takes it and does not read it. The
transfer's clause is part of what a step leaves (`stepLeaves`) and the clause
on the bindings an event writes is `programFormed`'s, both part L2's. The
type of a creation's binding is `callsTyped`'s, discharged with its other
clauses. The bounds are the step's, which the part that models OP-4 gives
where the state's facts hold (`ProvesHolds`).

The probe `capturesMoved` (commit `c60d2b779`, run 48118929063) checks the
proposed premise at every step of a run under the valuation `checkRun` keeps:
every accepted case's run (`acceptedRuns`) and the clean runs `heldIndex`,
`recaptureLoop 100` and `releasingTransfer` keep the symbols; `staleCapture`
and `recaptureLoop 200` move the symbol 200 at node 3, the step whose frame is
the first that does not agree.

Two other corrections of the valuation were compared and not taken. A
valuation that changes only on the symbols the next node names
(`nodeSyms`) is what `checkRun` already keeps, and `staleCapture` meets it.
A valuation read from the store at the bindings `Body.syms` names gives a
reference another slot when its index binding is written, which REF-1 says it
keeps (`capturedBody`, `proof/Fixtures/Interface.lean`), and the trace
records no value. Ending a reference when the binding its index was read
from is written would change REF-1.

Item 819's research committed, on its own branch, instances of the same two
defects of the valuation and the bound (a valuation that changes between two
steps, a slot past `len` passed to a call).

`OverlapSound` asks that the state at the node of the judgment prove each
subscript of both places below its base's `len` (`boundedIn (R.pr fn j)`). A
reference formed at an earlier node is compared with a write at a later one,
where the state need not prove the bounds of the reference's subscripts any
more, though their values are still below `len`. Block D's proofs need the
statement with the bounds read from the store (`boundedIn` over
`Query.holds`), which the statement as written follows from where the state's
facts hold; this is read from the definitions and has no instance.

### The handoff at a self transfer and the two writes of a creation (#920)

Item 920's research, before the proofs of `GotoStepAgrees` and
`CreateStepAgrees`. The questions, the comparison that answers each either
way and the result that would reject a correction were written before the
`proof` check ran the sections; the results follow them.

The questions. Whether the premises tell FN-10's handoff of the parameters
from a step that also leaves an owner behind, passes another reference or
records no binding of the reference it passes; whether a type the cells call
both primitive and a handle's leaves an owner at a transfer; and whether a
creation's two writes, the state's root and the handle's binding, keep every
frame's agreement where a caller holds a reference.

The comparison, on sections of
`proof/Fixtures/OwnershipCounterexamples.lean` that each meet every premise,
realize every step, agree at every frame up to the transfer and do not agree
at the entry after it:

* `transferExtraOwner` and `transferCover`, whose transfer's node holds
  events before the transfer, against three conditions on the graph: a
  declaration for each name live after a transfer; an own-mode declaration
  for each name an event writes with a value (`Ev.valueWrites`); and the
  transfer as its node's only event, as `Fixtures/Lowering.lean` lowers
  every transcribed case and as `tailCallsTransfer` asks of a tail call's
  successors. A condition fails where it admits either section, or refuses
  `releasingTransfer`, `twoKindsTransfer` or a transcribed case.
* `claimedTransfer`, whose transfer writes `p` by a claim [SHARE-3], against
  the same step with the write.
* `copiedTailRef` and `copiedTailRange`, whose tail call writes into an
  argument temporary a reference the step read from a local reference
  variable, against the unpatched `ownParamTransfer` and `pageTransfer`.
* `liveHandleTransfer` under cells that make the handle's type primitive,
  against the fixtures' cells.
* `createBelowCaller`, a creation in a callee whose caller holds a
  reference: a clean run shows only that the instance agrees.

A section whose guards do not run as written is no instance, and the
correction it was to support is not made on its ground.

The results. The `proof` check ran the sections on commit `06563931a`
(GitHub Actions run 48965035428), on the model with block B's and block C's
corrections, and, with two sections changed, on commit `ea5f2d1fd` (run
48965923557), where every guard is green. On the first run two guards did not
run as written. `structArm`'s frame also disagrees after the row of node 2,
and the expectation now names both rows. `copiedTailRef`'s scope exit on the
branch that returns ended `k`, the binding `p`'s entry target named after
the transfer, and a later step did not realize its node, so the section was
no instance; with `k` in scope to the return every step realizes its node
and the section is one.

| Instance | What the run shows | What follows |
| --- | --- | --- |
| `transferExtraOwner`, `transferCover` | every premise that judges a program holds, `programFormed` included, every step realizes its node, the frames agree up to the transfer's node and `f`'s does not at the entry after it: a box is left in a binding the body does not declare, or in a cover temporary | of the three conditions, the first two refuse `transferExtraOwner` and admit `transferCover`; the third refuses both and holds of `releasingTransfer`, `twoKindsTransfer` and every transcribed case, of which at least one transfers. A transfer is its node's only event [FN-10]: the releases run before the handoff, a scope exit ends its node's step, and nothing comes between them and the handoff |
| `claimedTransfer` | every premise holds, every step realizes its node, the parameter and its entry binding hold one reference after the transfer (`entryHeld`), and at the entry `p` is not valid by the trace: the claim recorded no binding | a claim that writes a reference realizes no node. Block D's part 2 reached the same from a formation and a release (its branches, not on main at `ab97bd961`), and its correction is the one to take |
| `copiedTailRef`, `copiedTailRange` | the unpatched programs run clean; with the tail call writing into `p`'s argument temporary the reference it read from a local reference variable, every step realizes its node, the frames agree up to the transfer's node, and at the entry `p`'s entry target is a binding of its own activation, or `p` is a range whose base the transfer then writes and the trace ends | `transferBindMatches` admits a reference the step read, written unchanged, only at a transfer's node, where the step reads the argument temporaries alone; a tail call's temporary takes a reference only by the clause on its own argument |
| `liveHandleTransfer` | under cells that call the handle's type primitive the program is accepted and formed, every step realizes its node, and the entry after the transfer holds a live handle no binding owns; under the fixtures' cells `scopesClosed` refuses it | the cells are lawful only where a type that holds a handle is not primitive [TYPE-1]: `scopesClosed` and `resultsLandDead` read a primitive type as one that owns nothing |
| `createBelowCaller` | a clean run: both frames agree at the creation's step and after it | nothing; no instance against `CreateStepAgrees` was found |
| `structArm` | every premise holds, every step realizes its node, and the frame does not agree after the rows of nodes 1 and 2 | an instance against `RowEventsAgree`, part 2's: a selection that consumes a struct, which has no variant, writes a covered field to its temporary and the node owes it no release (`evTempReleases` reads the variant's fields) |

What the two proofs need that no instance shows, read from the definitions
before the corrections below and to be confirmed by the proofs:

* The transfer's step writes each reference parameter and its entry binding
  with what the argument temporary held (`transferLeaves`, `entryHeld`). The
  invariant says that entry targets lie outside the activation
  (`entryTargetsOutside`) and says it of no argument temporary and of no
  range's base, so from the frame's agreement at the transfer's node the
  entry's cannot be shown: not that the new entry targets lie outside, and
  not that the transfer's own later writes of the parameters leave the
  reference valid by the trace. With the correction of `copiedTailRef` a
  tail call's temporary is selected by a location under a reference
  parameter (`tailArgsFromParams`), whose places are under that parameter's
  entry target, so the clause holds of the temporaries where it holds of the
  entry bindings and of a range's base with them.
* `rowsApartHeld` compares, entry by entry, the entry bindings of two
  parameters and their argument temporaries. After a transfer the entry
  bindings are what the temporaries were, which gives the clause where both
  entries name reference parameters; of an entry that names another name
  the invariant says nothing, and no premise says a row names reference
  parameters only [EFF-1].
* Node 0's state is the entry state with its reference parameters'
  descriptions joined with the header's summary (`enterHolders`), so the
  entry after a transfer needs that the bare path of a parameter's target
  is held by the joined description, as an entering edge's is.
* A creation's control writes the new object's state root and the handle's
  binding after its row. `RowEventsAgree` and `SuspendedFramesAgree` leave
  the handle's binding exempt. For the running frame the exemption is
  removed from what the invariant holds: the binding's declared type holds a
  handle (`evTyped`), the references rooted at the binding were ended by the
  creation's event, and its entry targets lie outside its activation. For a
  frame that waits the invariant does not say that no reference it holds
  lies in the activation above, nor where a range of no element has its
  base, which the trace reads (`rangePathEnds`); and that the new state root
  is no root of the store is a fact of the run, not of the invariant
  (`ReachableWellFormed` bounds the identities of the objects, not the
  store's roots).

Item 931's research compared a transfer whose node writes through a
parameter first and reached the clause on a transfer's node on its own
branch (not on main at `ab97bd961`).

A further comparison, written before its run. The question: with a
reference the step read no longer admitted at a tail call, does the clause
left for a tail call's temporary, that one of its argument's locations
selects the reference (`transferBindMatches`), still admit a reference the
argument does not name? The comparison: `joinedTailRef`, whose tail call
passes a reference variable a join left with two locations, against
`otherBranchTemporary`, the same with the temporary written with the place
of the edge the run did not take. If every step of `otherBranchTemporary`
realizes its node, the location test alone does not fix what a tail call
passes, as it does not fix a formation (`boundRefsHeld`), and the temporary
needs the comparison with the run-time resolution of the argument's place
(`resolvePlace`, `Held.selects`). If its tail call's step does not realize
its node, the clause already refuses it and this instance supports no
change.

The result, on commit `cf7a63b19` (run 48968985911, green): `joinedTailRef`
meets every premise and runs clean; every step of `otherBranchTemporary`
realizes its node, every frame agrees at every step, and after the transfer
`p` holds `main`'s `y`. So the location test alone does not fix what a tail
call passes, and the temporary takes the comparison with the run-time
resolution of the argument's place in the store the row leaves, the
comparison item 930's branch gives a call's argument (not on main at
`6d30eb809`) and item 931's research asked of the temporary. No statement
about the frames' agreement is false of the run: the premises judge every
location of the argument (`tailArgsFromParams`, `rowsCover`,
`refArgsApart`). The clause is owed to REF-1, which has an argument pass the
reference its place names, as `boundRefsHeld` is for a formation.

The corrections, the owner's answers to item 920's questions `split`,
`handoff-corrections` and `create-waiting-frames` (option 1 each). Item 920
makes the five corrections of the handoff and states the waiting frames'
part of a creation; the two steps' proofs are two items after it, with
`GotoStepAgrees` in `OwnProofs/RowNext.lean` and `CreateStepAgrees` in
`OwnProofs/RowCreate.lean` ("Block D's parts" above). Item 931 leaves the
first two to item 920 and keeps the exact match of a call's arguments.
Item 1010's correction of a claim (`stepActs` refuses a claim that writes a
reference, "Block D's entry holders and live owners" below) is on main, so
`claimedTransfer`'s transfer step is now the first not to realize its node
(function 1 node 2), as its section predicted.

1. A self transfer is its node's only event (`nodeFormed`, `Ev.isTransfer`):
   `transferExtraOwner` and `transferCover` are no longer formed, each at
   node 3 of `f` (`unformedNodes`), and every transcribed case stays formed
   (the `unformed` check of `proof/Fixtures/OwnershipCases.lean`), at least
   one of them with a transfer.
2. A step writes unchanged a reference it read only at a transfer's node
   (`transferBindMatches`'s `copied`): the first step of `copiedTailRef` and of
   `copiedTailRange` not realized is the tail call's, what node 2 of `f`
   leaves; at the entry after it the temporary's reference already broke the
   invariant's conjunct 9 (below), so their frames now disagree first at
   node 3. The same clause refuses three instances other premises already
   refuse, whose steps now realize no node: `valueIntoRefVar`'s assignment,
   which keeps the reference it displaces in a temporary (`$old`), and
   `swapRefVars`' exchange, both not formed, and `unresolvedWrite`'s copy,
   refused by `nodeFormed` and `rowsCover` (item 929's, "Block F's cover"
   above). No
   transcribed case's run changed (`unclean`): a value holds no reference
   [EXEC-1], so the value a formed node's assignment displaces or exchange
   moves records none, and the clause is not asked of it.
3. A self-tail reference temporary holds exactly what the argument's place
   selects at capture (`refBindMatches` and `tailArgsHeld` in `stepLeaves`).
   The first unrealized step of `otherBranchTemporary` is the tail call at
   node 4 of `f`, and `joinedTailRef` still runs clean.
4. Conjunct 9 of the invariant holds the argument temporaries' targets and a
   range's base outside the activation as it holds the entry targets
   (`passedRefsOutside`): the stores of `proof/Fixtures/Interface.lean` that
   pass a binding of the callee's own activation fail `heldWellFormed`, by a
   temporary's reference and by an entry range's base, and those that pass
   the caller's hold it. No instance runs against it: the step's proof
   needs it, since a transfer makes each temporary an entry binding.
5. Cells are lawful only where no primitive type is a handle
   (`LawfulCells`) [TYPE-1]: `liveHandleTransfer`'s cells are proved not
   lawful. Item 942 added the same clause for `returnLiveHandle`'s cells,
   and the two merged as one.
6. Every row entry names a reference parameter (`rowsOnRefParams` in
   `programFormed`) [EFF-1]: `ownRowEntry`, a row entry on an own-mode
   parameter, meets every other part of the program's form and is not
   formed. No instance runs against it: the transfer's step needs it to
   compare the entries of two parameters (`rowsApartHeld`).

Of these the first is narrower than the clause `ReleasedExactlyOnce` keeps,
that only scope exits follow a tail call in its node and the node goes on only
to transfers (`programReleasesOwners`): it says nothing of where a tail call
goes, only that a transfer's node does nothing else. The first and the
second are part L2's to give, the fifth part L3's and the sixth part L6's;
the third is part L2's construct table with REF-1's resolution of a place,
and the fourth follows from the frame's agreement at the tail call with
`tailArgsFromParams`, the step's proof to show.

`CreateKeepsSuspended` (`OwnProofs/Interface.lean`), a statement the blocks
take from each other (13 before it, 14 with it) and none of the chapter's 21
in `OwnStatements.lean`, states what a creation keeps of the frames that
wait: their agreement after the row, with the destination exempt, holds
after the creation's two writes with the creation's exemption removed.
`createKeepsSuspended` (`OwnProofs/WaitingCreate.lean`, item 1145) proves
it of every program and `CreateStepAgrees` takes it.
`createKeepsCallers` checks the instance `createBelowCaller`: the frame that
waits agrees at the creation's step with its call's destination exempt.

### A transfer that keeps an old reference without writing it (#1084)

Can a claim that makes no update stand for the binding of a reference
parameter after its scope ended? Compare three runs in
`proof/Fixtures/OwnershipCounterexamples.lean`. In `twoKindsTransfer` the
transfer writes the captured argument to `p`. In `claimedTransfer` a claim
writes that same reference. In `claimKeepsParameter` the claim leaves the
old value in place. All three should give the same target, but only the
ordinary write establishes a fresh binding [FN-10, REF-2].

The last run would show a gap in realization if every step realizes its
node, the program meets the premises and its frames agree through the
transfer's input, yet on re-entry the frame disagrees and `p` is invalid.
If the claim already fails realization or the frame agrees on re-entry,
this comparison gives no ground to change the transfer's checks.

On `5ba0caff0`, [proof run 48982108574](https://github.com/Ming-Research/Whitefoot/actions/runs/48982108574/job/150657132915)
failed the last check of `claimKeepsParameter`. The list of unrealized
steps was empty. The preceding checks passed, including `entryHeld` after
the transfer at function 1 node 2, the first frame disagreement at function
1 node 0 and the invalid reference `p` there. The ordinary write ran clean
and the claim writing the reference failed realization at the transfer.

`execRow` records an access alone for the unchanged claim. The scope exit
ended the old binding in the trace, and only the ordinary write records
the new binding (`RowEvent.ofWrite`). In `stepActs` the claim has no written
value to check, and `Ev.boundRefs` lists formations and selections but no
parameter of a transfer. The check on the destination therefore misses
this binding even though the store passes `transferLeaves` and `entryHeld`.

The correction extends the destination check in `stepActs` to reference
parameters at a transfer. An ordinary write of the captured reference
records its binding even when the value is unchanged. This keeps scalar
claims and avoids a separate scan of the trace for each parameter.

On `113dc8e88`, [proof run 48986827127](https://github.com/Ming-Research/Whitefoot/actions/runs/48986827127/job/150672125563)
passed with the same fixture as the failing run. The only unrealized step
of `claimKeepsParameter` was function 1 node 2. The first disagreement
and invalid `p` remained at function 1 node 0. The ordinary transfer and
both scalar claims still realized their nodes.

### Block D's row at an atomic update

For the two updates in "Instances found before block F's proofs", the
running frame already disagrees immediately after the row, before control
passes to the callee. On `2501460f9` the `proof` check (run 48946930979)
passed the entry checks and failed the two assertions of no
`RowEventsAgree` finding in `proof/Fixtures/OwnershipCounterexamples.lean`.
The first findings were function 0 node 2 for `updateUnderRef` and function
1 node 0 for `updateWhole`. The later findings at nodes 3 and 1 respectively
do not by themselves test the implication, which requires agreement on entry.

On `edf702753` (run 48947168606), `updateAgreement` took each of those first
rows' actual results. Each row had exactly one consumption, at the call's
pending destination. Keeping the output store, control, analysis and all
other records fixed, agreement was false with that consumption in the trace
and true with a write in its place. For these two rows this isolates the
distinction in [REF-2] between consuming a target and writing it. [OP-12]
gives the update the effect of a write. The comparison changes only what
the frame sees in the trace, leaving the old value absent while the callee
runs.

There is a separate [OP-12] obligation at the call. On `81efe6512`
(`proof` run 48948343815), `updateRuns` realized every step. In
`proof/Fixtures/OwnershipCounterexamples.lean`, `swappedUpdateArgs` changes
only the final call at function 0 node 2. It exchanges the values of
`cell` and `extra` (boxes containing 1 and 2) while keeping the argument
names, accesses and destination. The program premises held and
`firstUnrealized` returned `none`. The assertion expecting a failure in
what the step leaves failed. In `proof/Whitefoot/Realizes.lean`,
`callArgsMatch` checks the first owned argument's shape. Both boxes fit.
To distinguish these calls, realization needs the value the target access
actually took, even when earlier events in the row changed the store.

The correction at `5547c4514` keeps the consumption and its empty
destination. `execRow` records the value it took on that access in the row
result, so `callArgsMatch` can compare it with the first argument using
`Owned` equality. Only the mark travels with the access into the trace.
`accessesMatch` checks both the static position of the mark and the
concrete destination. `invEvOf` reads a marked consumption as a write,
preserving references to the target and ending those below it. Ordinary
moves and the other arguments keep their original effects.

The regression tests on `2f483b6ff` (`proof` run 48950142907) found the
two row and stack failures and the exchanged arguments. `updateAfterInit`
also initializes the target before taking it in the same row and checks
that the trace ends a reference to a field. On `8f4ee4ec7` (run
48950503064), with marked accesses available but their checks absent,
`updateAccessChecks` returned true for the original and all four changes
to it. Removing the mark, adding one on the other consumption, moving the
mark to it and changing the destination alone must each fail. This test
uses the actual row of `updateRuns` and calls the access comparison
directly so the independent control check cannot reject the destination
first.

On `c8593d1b6` (`proof` run 48951011777), both updates finished with
agreement after the rows, in the waiting and resumed frames and in the
trace. The targets held no value during the calls. `updateAfterInit`
realized every step and the field reference ended. The original
`updateRuns` realized every step, the four changed access comparisons
failed, and exchanging the two argument values first failed in what
function 0 node 2 leaves. Lean also checked the conditional proof
`rowEventsAgree_of_obligations` and the theorem inventory.

### Block D's entry holders and live owners

Two cases in `proof/Fixtures/OwnershipCounterexamples.lean` exercise the
premises of part 4. On `d6575e0ef` (`proof` run 48952446782) both frames
agreed on entry. On `0ecbbbecd` (run 48952448933) the model rejected both
counterexamples at the points below.

- `claimRebind` replaces only the write of `r = &y` in `rebindXY` with a
  claim. Both change the reference from `&x` to `&y`, and the valid output
  holder is absent from the input holders. The claim records no binding.
  It previously realized the row, contradicting `RowEntryHolder`.
  The changed run first fails realization at function 0 node 2. The
  ordinary write records the binding and realizes the row. Only a claim
  at the whole binding of a reference the node forms can hide that
  formation [REF-1]. Accordingly `stepActs` checks the concrete place
  against this activation's bindings named by `Ev.boundRefs` (a plain
  reference, a range or a selection). The control `claimValue` uses a claim to
  change an owned scalar from 1 to 2, where there is no binding record
  to require. On `c352b9cd6` (`proof` run 48960966614), the blanket
  exclusion of claims rejected this assignment at function 0 node 1.
  This control checks the scope of the L4 premise only.
- `undeclaredOnReturn` initializes an undeclared `x` with a heap aggregate
  and returns in the same node. All program premises previously held.
  The step realizes its node and leaves `x` live with release work, but
  `ownersLive` is false. Checking the live names on entry misses `x`, and
  testing only that a value write names no reference allowed an undeclared
  name. `nodeFormed` now requires `Body.isOwn` for all of `Ev.valueWrites`.
  It refuses the writing node, function 0 node 0. This is a requirement on
  the construct table's graph, with no change to the source judgment.

### Block D's claim before a release

`claimRepeatedSlot` in `proof/Fixtures/OwnershipCounterexamples.lean`
initializes a scalar `x`, assigns to it and leaves its scope in one node.
The assignment's claim writes a range naming one slot twice. On
`21d352f84` (`proof` run 48964744054), the program premises and entry
agreement held. The row owed releases of `$old1` and `x` in that order.
`x` was already absent from the live bindings, so `fitsIn` held while
`rangesWellFormed` failed in the store before release. Every step still
realized its node, contradicting `RowHeldWellFormed`. The same assignment
of a plain reference also passed realization.

No event in this node binds a reference. Checking the destination alone
therefore misses both writes. A claim of a word [SHARE-3] can leave it
alone or write an owned value. `execRow` keeps the actual result of the
claim's update in its row access, and `stepActs` rejects a plain or range
reference there. The trace still records just the access. The two changed
assignments must fail at function 0 node 0 and the scalar assignment in
the same row must still realize its node.

### Block D's new bindings and owners after a row (#921)

Part 4 proves nine statements of `OwnProofs/Interface.lean`: the three fits
`RowLiveFit`, `RowEntryTargetsFit` and `RowTemporariesFit`, and
`RowOwnersLive`, `RowEntriesApart`, `RowEntriesTyped`, `RowHeldWellFormed`,
`RowEntryHolder` and `RowLastBinding`. Its research of 2026-12-12 found six
instances while realization judged a node's formations in the store on
entry to the node, and planned to close five of them by a clause of the
node's form. Main closed them otherwise: realization judges each access,
formation and reference argument in the store the step's earlier accesses
leave (`rowStoreBefore`, `formationStep`, `rowSources`; decision
`l4-realization-judges-each-access-in-the-store-before-it`, which rejected
the form clause). What follows is the state on main at `cbd3bcb23`, with the
fixture section "Block D's part 4 on main's realization (#921)" of
`proof/Fixtures/OwnershipCounterexamples.lean`. The instances are executable
runs, not proofs about every run. None shows a fault in a rule of the draft.

**The earlier instances on main.** The `proof` check of `18dff33a2`
([run 50479121370](https://github.com/Ming-Research/Whitefoot/actions/runs/50479121370))
and of `6c28933ef`
([run 50481337533](https://github.com/Ming-Research/Whitefoot/actions/runs/50481337533)),
both 2026-12-19:

| instance | what it does | on main |
|---|---|---|
| `bindAfterPop 1` | one node takes the last of two slots, then forms `r = &s[1]` | meets the judged premises; node 1 does not realize (what it leaves) |
| `selectWordArm` | a selection through a reference binds the other arm's field | node 2 does not realize (what it forms); main's `armThenRead` is the same instance |
| `indexThroughCover 3` | `seen = &cur^[3]` below a loop head's cover, one element per window | node 4 does not realize (what it leaves) |
| `directEntryTarget` | a formation at an entry target whose variant the row changed | function 1 node 1 does not realize (what it forms) |
| `callAfterPop 1` | one node takes the last of two slots, then calls `f(&s[1])` | node 1 does not realize (what it leaves) |
| `structArm` | a selection consumes a struct, which has no variant, and covers its field | realizes every step; after node 1's row `ownersLive` fails and the fit, the entries apart, `heldWellFormed`, `entriesTyped` and the holders' types hold |

With the subscript in bounds, `bindAfterPop 0`, `callAfterPop 0` and
`indexThroughCover 0` realize every step with no finding. The cases `found`
asked for beside them: a binding, an end take and a rebinding of the same
variable in one node (`rebindAroundPop`), and a formation through a variable
the node has just rebound (`formThroughRebound`), realize every step with no
finding when the formed place exists and do not realize the formation's node
when it does not; a formation followed by an end take (`bindThenPop`) is held
invalid by the analysis after the node, with no finding. A payload formation
after an assignment of another variant in the same node was tried and did not
meet the judged premises; which premise it missed was not read, so it is not
an instance.

**A new instance: a write after a self-tail call prepared its arguments.**
`writeAroundPrepare`: `f`'s self-tail call prepares the argument temporary of
`r`, a reference to `e`'s `Token` payload, and then `p^ = cellIn` writes the
`Cell` variant, a type of the same shape, either after the call in its node
or in a node between the call and its transfer. Both meet the judged
premises and realize every step. After the write's row `entriesTyped` fails,
since the temporary selects a `Cell` for a `Token` parameter, and every other
clause holds (run 50481337533). `temporariesFit` holds, as the shapes agree.
Neither graph has the construct table's form for a guaranteed self-tail call:
FN-10 makes it the sole expression of a return, after which only the
releases of the scopes it leaves come before the transfer. That form is
`tailCallsTransfer`, which only the release statement takes (decision
`l4-release-premises-belong-to-the-release-statement`); no accepted case of
the fragment fails it.

**The corrections.** The question for each: which correction makes the model
say what a rule already says, and leaves each statement's proof a local
argument over one row. A correction is rejected if an accepted case fails it,
if it asks of the code the property the statement is to prove, or if a proof
would need an induction over runs.

1. `structArm`: `evTyped` gives `.select` and `.destructure` the typing it
   gives `.selectRef`: the operand's type has the selected variant, or is
   the struct whose fields are read, and each binder, an own-mode binding of
   its field's type, and each covered index name a field of it, the binders
   distinct [OWN-13, TYPE-8]. Part L3's typing gives it, as it gives a
   selection through a reference's binders (`callsTyped`). The fixture's
   `armTyped` refuses `structArm`'s node 1 and no accepted case's.
2. `writeAroundPrepare` in one node: the node's form says that in a node with
   a self-tail call only scope exits come after it (`nodeFormed`), the first
   clause of `tailCallsTransfer`. Asking it of `RowEntriesTyped` alone would
   put it in `RowEventsAgree` and every statement that reads it; asking the
   code that the temporaries stay typed would ask for the statement itself.
3. `writeAroundPrepare` with a node between: realization asks that a step
   whose node makes no self-tail call leave no prepared reference
   (`noPreparedRefs`), the check realization made only at a suspending call
   (`Control.canSuspend`, which this replaces). The
   other way, `tailCallsTransfer`'s successor clause in the program's form,
   still leaves `RowEntriesTyped` needing that no prepared reference is held
   on entry to a node that is no transfer's, a statement over runs by kind of
   step. The transfer consumes the temporaries, so a correct code meets the
   check at every step.
4. `RowHeldWellFormed` is `heldWellFormed` in the store the row leaves.
   Part 5c4c3 (item 1394) proves it, with the entry selections, at every cut
   of the row up to the last; its statement `RowPrefixReferences` names only
   the stores before each access. Stated at the final cut too, it gives
   `RowHeldWellFormed` as a corollary, and the entry selections that
   `RowEntriesApart` and `RowEntriesTyped` read after the row.

**What the other clauses need.** None of these is a fault of a statement;
each is a lemma its proof owes.

- `RowOwnersLive` at a write through a reference variable needs that a
  reference the analysis holds valid, with a location rooted at an own-mode
  binding, has that binding live: the invariant lets a dead binding hold a
  value whose release does no work. It is a property of the analysis alone,
  to be proved over the final pass as `Joins.Good` is. No state of the pass
  of any accepted case or of five of this section's programs breaks it
  (`deadRooted`, run 50481337533).
- `RowEntriesApart` for the next activation's arguments reads the call's
  comparison (`refArgsApart`) through `RowComparisonSound`,
  `SharedTargetsApart` and `SuffixJudgmentAtAccess`, all proved on main, at
  the preparation's cut (`RowContext.preparedAt`); its entry part reads the
  entry selections after the row (correction 4).
- `RowLastBinding` reads the formation at its event's snapshot from
  `RowPrefixBindings` (`RowContext.formations`, `sourceRecords`), proved on
  main, and carries it to the store right after the binding, across writes
  of the batch's binding roots only.
- A valid holder absent on entry was bound by an event of the node.
  `sourceRecords` covers source formations. An atomic begin needs a
  separate record check for `RowEntryHolder` (#1515 below).

**The choices and the parts.** The architect chose corrections 2 and 3 for
the owner (item 921's question `tail-call-form`, option 1): the release
statement still takes `tailCallsTransfer` whole. The corrections reach
`evTyped`, `nodeFormed`, `stepLeaves` and `RowPrefixReferences`, which other
blocks read, so they merge first, as parts 1, 3a, 5a, 5c1, 5c4a, 5c4c1, 5c4d
and 6a did: the architect split part 4 in four for the owner (question
`split`, option 1). Part 4a (item 921) makes the four corrections, brings the
fixtures and instance theorems they reach to them, has the harness check each
of the nine statements, and proves the three fits and `RowHeldWellFormed`
from the extended `RowPrefixReferences`. Then, beside each other, 4b proves
`RowOwnersLive` and `RowEntryHolder`, 4c `RowLastBinding`, and 4d
`RowEntriesTyped` and `RowEntriesApart`. Their sizes are not measured.

**What part 4a merged.** The `proof` check of `12c14b3e1`
([run 50487233960](https://github.com/Ming-Research/Whitefoot/actions/runs/50487233960)),
2026-12-19, passed with these fixture values:

- Correction 1: `armFieldsTyped` types a selection and a destructuring in
  `evTyped`, and `premisesMissed structArm = ["callsTyped"]`; main gave `[]`
  (run 50479121370). Review then found that a box, whose release frees its
  cell, and a handle passed the destructuring's first test, a type with no
  element and no variant. The test now also asks for no release action of
  its own, no handle and no primitive, and the fixture checks a struct, a
  box, a handle and a primitive, and `boxDestructure` misses `callsTyped`
  (the fixture's commit without the test, `26648e390`, fails them).
- Correction 2: `tailCallEnds` is a conjunct of `nodeFormed`, and
  `tailCallsTransfer` reads it for its clause within the node.
  `unformedNodes (writeAroundPrepare false) = [(1, 1)]`. It also refuses
  five fixtures that no accepted case is like: `argAtReturn` (a return after
  the call, node (1, 0)), `twicePrepared` and `rangePreparations` (two
  self-tail calls in one node, nodes (1, 3) and (1, 4)), and the three
  `waitingArgument` graphs with an ordinary call after the self-tail call in
  its node, node (1, 1), which realization already refused at that node
  when the call suspended. Their expectations now say so; their other guards
  are unchanged.
- Correction 3: `stepLeaves` asks `noPreparedRefs` after each step of a node
  with no self-tail call, in place of `Control.canSuspend`.
  `firstUnrealized (writeAroundPrepare true) = some "function 1 node 2: what
  it leaves"`; it was `none` (run 50481337533). The `waitingArgument` graph
  with the ordinary call in a node of its own (`lostNext`) is refused at
  that node as before. The fixtures with a self-tail call that the plan
  listed still realize every step.
- Correction 4: `RowPrefixReferences` states the entry selections and
  `heldWellFormed` of the store the row leaves too, proved by item 1394's
  cuts at the last one (`references_at_end`).
- Proofs (`OwnProofs/RowEstablished.lean`): `rowLiveFit`,
  `rowEntryTargetsFit` and `rowTemporariesFit` project `fitsIn` after the
  row, once `RowContext.output_after` shows that the analysis's state after
  the node is the fold of `evStep` over its events, and
  `rowHeldWellFormed_of_prefixReferences` gives `RowHeldWellFormed`.
- The harness (`rowEstablishedFindings`) names each of part 4's statements
  other than `RowLastBinding` where it fails after a realized row. It reports
  `RowOwnersLive` at `structArm`'s function 0 node 1 and `RowEntriesTyped` at
  `writeAroundPrepare false`'s function 1 node 1, and `RowEntryHolder`'s check
  refuses `bindAfterPop 0`'s node 1 once its output state is given a valid
  holder that no event binds. No accepted run reports any (`unclean`).
- Item 1013 (part 4b) merged before this part. It proved `RowOwnersLive`,
  and its node form (`temporariesTyped`) refused the node (0, 1) of both
  `structArm` and `missingStructField`. Correction 1's typing also
  refused both programs.
- Item 927 merged before this part too, with `rebindAtCapture false false`
  and `checkRepeatedCapture` meeting the program premises ("One self-tail
  capture per node" below). Correction 2 refuses their node (1, 4), a
  rebinding or a second preparation after a self-tail call, so they now
  expect it unformed; what realization finds at that node is unchanged.

### Block D's field lists and holders on entry (#1515)

**Can a row take one field twice (O5064)?** In
`proof/Fixtures/OwnershipCounterexamples.lean`, give `holderSplit` or
`ebArm` the binders `[("a", 0), ("b", 0)]` and no covered fields. The
unchecked row gives both names the same box. Both names are live, so
`RowOwnersLive`, already proved in #1013, still holds. The two programs
also met the program premises when the field was omitted or both bound
and covered ([run 50574818410](https://github.com/Ming-Research/Whitefoot/actions/runs/50574818410),
`4a9c9ca2c`). With a handle, each mistake also breaks `RowsKeepHandles`
at the destructuring (`handleSplits`).

L2's `namesFailures` judges source syntax. L4 takes the event graph
directly. Its `armFieldsTyped` checked binder names, types and bounds.
The distinct covered indices in `releaseEventsFormed` constrain the
release inputs at a consuming event, leaving the binder indices unchecked.
For [GRAM-8, OWN-13], `evTyped` now requires strictly increasing binder
indices for both kinds of arm and for destructuring. Equal field types
used to admit reversal as well as repetition in all three
([run 50575996777](https://github.com/Ming-Research/Whitefoot/actions/runs/50575996777),
`65fb2c6ac`). Where the event gives covered indices, membership must
complement the bound fields. Multiplicity of covered indices stays with
the release inputs (`repeatedCover`).

**Does the final state reference witness an atomic binding?**
`atomicTwice` enters one atomic statement twice through two handles of
one object. The first binding has gone out of scope, but its reference
remains in the slot. In `atomicClaim` the second write becomes a claim
returning no replacement. The slot still points at the expected state.
`controlMatches` accepted it, and `refBindsMatch` allowed the atomic
record to be absent. The row at node 3 violated `RowEntryHolder` and
the trace failed validity at nodes 4 and 5
([run 50575662618](https://github.com/Ming-Research/Whitefoot/actions/runs/50575662618),
`c0d5c27f3`). Requiring a matching record at each begin [SHARE-2, REF-2]
detects the missing binding at node 3 while allowing both ordinary writes.

`RowRun.binds_of_refWrites` finds the record for each source formation
by its capture position and for an atomic begin by the new check on
that single-event node. `RowEntryHolder.lean` follows a valid holder
back through the events. Invalidation preserves its full description if
it stays valid, scope exit only removes holders, and a binding of a
different name cannot have introduced it. This gives the same holder,
including its targets, in the entry state.

### Block D's last binding of a valid holder (#1579)

**What is proved.** `RowLastBinding.rowLastBinding_of`, in
`OwnProofs/RowLastBinding.lean`, has the type
`FramesDistinct → RowSharingInduction → RowFormedPlacesPresent →
RowLastBinding`. #930 widened the statement to a holder valid at an event
boundary after the binding (`RowAccess.SurvivesTo`), and its merge of main
adapted the proof: the holder of the boundary's state is a declared reference
variable (`RowRun.prefix_user`), the boundary lies after the binding event
because its records hold the binding access, and a later binding record
before that boundary falls in the records the survival excludes
(`RowAccess.later_binds_to`, by `RowPrefix.prefix_of_le`). `FramesDistinct`
is proved on main (`framesDistinct`), and the other hypotheses of
`RowSharingInduction` are supplied inside the proof by `rowComparisonSound`,
`rowPrefixCorrespondence`, `RowBinding.rowBindingShares`,
`RowEditAccess.rowEditShares` and `RowPop.rowPopShares`. The table keeps
`RowLastBinding` open, because the theorem does not have the statement's type,
and lists `RowFormedPlacesPresent` as open. The theorem reads none of
`RowInvalidationSound`, `RowSelectionKept`, `RowEventsAgree`, `RowHeldFit`.

**The three kinds of record.** `RowRun.sourceRecords` says that a binding
record of the node is a transfer's, an atomic begin's or a source event's, at
the position the capture counts give. For a holder valid at that boundary:

- A transfer's records bind argument temporaries only
  (`nonargument_not_transfer`), and the name of a holder of the boundary's
  state is no machine name (`RowRun.prefix_user`), so a transfer's record is
  ruled out.
- An atomic begin is the node's one event, and its binder is written by the
  last access of the row (`RowAccess.atomic_last`), so the cut after the
  access is the row's end store. `controlMatches` gives the binder holding
  the reference to the object's state (`atomic_control`). The reference
  selects an existing, typed place and is valid by the record the access made
  (`RowAccess.valid_at_bind`). The state lies outside the activation, so its
  shape is asked, and `selectionHoles` exempts the state a waiting
  statement's binder names (`Control.waitingBinder`).
- A source event writes the name at one access of its batch. The cut after
  that access is inside the batch, where later binders are not yet written.
  `RowBinding.binding_witness_at` gives the coherent witness there: its
  `binding_lookups` now also says that every cut of the batch holds the roots
  other than the batch's binders as they were before the event, and
  `root_interval` carries that to the cut. Following the holder back through
  the events up to the boundary (`EntryHolder.earlier_of_unbound`) shows that
  it is the one the event output, since no record before the boundary binds
  the name again. A range keeps
  its base in the held reference (`heldOf`, `heldOf_record`), which is what
  the selection's location reads when the range has no element, as in
  `emptyRangeTransfer` and `emptyRangeAcrossTake`.

**What the premises and the formation do not give.** `RowSelected` asks
that every place of the selection exists in the store the binding leaves, and,
outside the activation, that it holds a value of the variable's declared shape
but at the places the row exempts. The formation does not give either for a
slot. `Sel.lenShaped` checks `len ≤ cap` and the types along the path, and
its comment leaves the occupancy of other slots to the values' fit.
`RowEdit.route` reads the store at a field's parent, not at a storage's slot
components. `Store.placeExists` needs the physical part count of the
aggregate the slot is in, and no proved statement says that count at a cut
inside a row: `RowLiveFit`, `RowEntryTargetsFit` and `RowTemporariesFit` are
about the row's end, the entry agreement is about the entry, and
`RowHeldFit`, which would carry the entry's fit to the row's end, takes
`RowLastBinding` as a premise. The minimal witness is a node that writes a local
window `v` and then binds `r = &v[1]`: the places `r` selects exist only if
`v`'s slots still have two parts at the binding's access. No program that
makes it false was found, and none was proved to make it true. The statement
`RowFormedPlacesPresent` is that obligation, at the formation's cut: the
places the record selects exist in the store before the access, and, where
they and a range's base lie outside the activation, they fit the variable's
declared shape but at `selectionHoles`. The binding's write changes only the
binder's root and no target is rooted at it (`binding_witness_at`), so the
facts carry to the store after the access. Item 1611 proves it. The
alternatives were to prove the part counts in this item by an induction over
every kind of access, which overlaps `RowHeldFit`, and to prove existence only
for field and payload targets, which leaves most references to array
elements unproved.

**The check.** `formedPlacesJudged` in `Fixtures/Lowering.lean` judges
`RowFormedPlacesPresent`'s own definition at each access of a row's
execution: for each record of a variable the node binds in the activation,
the existence of the record's places in `x.before` and, outside the
activation, `heldFits` there with the variable's holes. `rowFormedJudged`
takes the accesses, the bound variables and the holes (`selectionHoles`) of
a frame's row from the machine, `rowFindings` reports the findings of
exactly its records, and `Report.rowStatements` lists the name.
`Fixtures/OwnershipHeldFit.lean` shows that the check detects the failure and
that the wiring is not empty:

- Handmade accesses, through `formedPlacesFindings`: `v[1]` of a window whose
  slots are cut to one part (a finding), the same access over the whole
  window (none), the same record of a variable the node does not bind (none),
  and a reference to an object's state holding an empty record where the
  declared type is `u64` (a finding on the fit; none for a number).
- Machine runs, through `rowFormedJudged` and `rowFindings`: the accepted
  case `contentWrite` and a whole array bind `p` to `a[1]` and judge one
  record each (`("p", true, true)`, no finding). The same program over an
  array whose descriptor counts two elements and whose slots hold one forms
  the reference from the descriptor words alone, and the run judges
  `("p", false, true)` and reports `RowFormedPlacesPresent` at
  `function 0 node 1: p`. A callee binds `r` to the vacant slot its caller
  passed, which lies outside its activation under the target its row
  reaches; the run judges `("r", true, true)`, and the same records judged
  with no hole give `("r", true, false)`, so the holes `rowFormedJudged`
  passes are those that decide the result.

The proof check of `c7c66bf7e`
([run 50636170339](https://github.com/Ming-Research/Whitefoot/actions/runs/50636170339))
passed with every earlier expectation unchanged, `emptyRangeTransfer`,
`emptyRangeAcrossTake`, `stateDuringUpdate`, `stateReopen`, `stateBegin` and
`handleAtCall` among them, and with the cases above. No run that
`rowFindings` judges in the fixtures reports `RowFormedPlacesPresent` beyond
the cut array. The count of fixture runs that contain a source binding was
not taken, so what the check judged on the other fixtures is not known.

### Existence at a formation and entry occupancy: what the probes found (#1611)

**Question.** Can `RowFormedPlacesPresent` (#1579) and `RowOccupied.EntryInnerFilled`
(#1580) be proved as stated, by reasoning along the row's accesses, without
`RowLastBinding`, `RowHeldFit` or the frames' agreement after the row?

**Runs.** Fixtures in `Fixtures/OwnershipHeldFit.lean`, section "An end take
beside an unreached parameter, and rows that write a place again (#1611)";
proof checks of `5fe725d77`
([run 50646510014](https://github.com/Ming-Research/Whitefoot/actions/runs/50646510014))
and `07df8d619`
([run 50704096289](https://github.com/Ming-Research/Whitefoot/actions/runs/50704096289)).

- `popBesideUnreached`, the sketch of O5406: `g(&v, &v[1])` where `g`'s row
  is `writes(p)` with no entry for `r`, and `g` takes `p`'s last element. The
  premises hold, every step realizes its node, the run exits 0 and reports no
  finding. `EntryInnerFilled` judged over every reference parameter is true
  before the take and false after it; judged over the parameters the row
  reaches it is true at both. The statement as written is false of an
  accepted run. A formation reads a parameter's entry target only where the
  row reaches the parameter (`slotRootTyped`, which `evTyped` asks of every
  formation root), so the clause over reached parameters is the one
  `RowOccupied.formed_filled` uses.
- `fieldRewritten`: a local `o : Outer` holding `Outer(Inner(1), 2)`; one
  node writes `o` a record of no parts, binds `y = &o.0` and writes
  `Outer(Inner(3), 4)` to `o`. The premises hold, the analysis rejects
  nothing, every step realizes its node and the run exits 0. `rowFindings`
  reports `RowFormedPlacesPresent` at `y` (`o.0` does not exist at the
  binding) and `RowsKeepHandles` (the second write displaces the empty record
  into a temporary the node's release takes as `Outer`). `y` is invalid after
  the node. So `RowFormedPlacesPresent` is false of an accepted, realized
  run, because no premise types the value an `init` or `assign` writes
  against its destination's declared type: `evTyped` gives those events no
  condition, and realization asks the shape only after the row, of
  arguments and of results.
- `stateRewrittenUnderBinding`: inside an atomic statement, `v^.0` is written
  a number where `Inner` is declared, `y = &v^.0` is bound and `v^.0` is
  written `Inner(3)`. No finding: `selectionHoles` exempts the open state at
  an intermediate cut, and `y` stays valid.
- An earlier probe over a local array whose slots hold fewer parts than its
  descriptor counts was refused by the analysis (run 50646510014), so it
  says nothing about the statements.

**What follows for the proof.**

1. Whether a formed place exists depends on how many parts the values along
   its path have. An access changes a part count only by writing a whole value
   at the place or at an ancestor (`Store.put`, `setRoot`). A consumption
   leaves `.vacant` and keeps the count. So existence along a row needs the
   values a row writes to have their places' declared shapes, and the model
   gives no such fact. A proof forward from the row's entry has to establish
   this first.
2. A proof backward from the row's end (`RowLiveFit` and the other end fits,
   with no structural write after the binding) holds only for a holder that
   survives. It also needs, at each later access, that an access which keeps
   the holder valid writes no strict prefix of its target. That is
   `RowInvalidationSound`'s content, whose premise is `RowSelected` at the
   access, existence included. So that route depends on the statement it would
   prove.
3. A formation through a reference variable `z` needs `z`'s target to exist
   and hold a value at the event's start. That is the holder clause of #930's
   `RowBoundarySelected`, which #1575 proves from part 4c. The precedent of
   #1580 (decision `l4-occupancy-at-a-binding-follows-the-boundary-clause`)
   applies: prove the step from the boundary clause at the event's start, and
   the statement from every boundary.
4. `EntryInnerFilled` over reached parameters, and the entry-window clause of
   `RowBoundarySelected` on #930's branch, both say that a filled slot at or
   under a reached entry target stays filled through the row. One per-access
   lemma serves both.

### Written values and the boundary statements: what the implementation found (#1611)

**Typing the source is not enough.** With `srcTyped` in `evTyped`,
`fieldRewrittenByCode` (`Fixtures/OwnershipHeldFit.lean`) is
`fieldRewritten`'s typed twin, which writes `Outer(Inner(0), 0)`, with a
patch that makes the code write a record of no parts at that assignment. In
the proof check of `3d61274d2`
([run 50753452531](https://github.com/Ming-Research/Whitefoot/actions/runs/50753452531))
it met every premise, every step realized its node and the run exited 0,
while `rowFindings` reported `BoundaryShaped` at the two boundaries after the
write and `RowFormedPlacesPresent` at `y`. Realization compared a step with
its node by access places, reference records and the shapes a row leaves at
its end, and never by the value an initialization, an assignment or a
creation writes. The same run showed that the second case's transcription
wrote each operation chapter 7 does not model (`+`, `+wrap`, `<`, `==`, the
loop's advance) as an aggregate of its operands whose value the code
supplied, which `srcTyped` refuses.

**The correction** (item 1611's question `write-typing`, version 5, option
1; #1637 extends it to every event that writes, below). Realization checks that each initialization, assignment and creation
writes the value its source gives (`writesMatchSources`, the last conjunct
of `stepLeaves`): a literal its own value, a use the value its access read,
in the store just before that access, an aggregate the aggregate of its
operands' values with its tag and heap flag, and an operation (`Src.op`, of
a result type and its operands) a value of its result type's shape. The
written value is read at the event's last access, its write, in the store
just after it, and a creation's from the step's control. The second case
writes its operations as `Src.op` of result type `u64` or `bool`, whose values
its patches supply. The fixtures' lowering writes an operation's operands as
an aggregate in its place (`srcValue`), so an unpatched operation is refused.
`firstUnrealized` names a step the check refuses `…: what it writes`, before
the open state's fit. The fixtures whose patches have the code write
another value than the source's at an initialization or an assignment are
now refused by it at that step: `fitsAfter`'s old instances `unitStruct`,
`missingField`, `misfitThroughParam` and `windowRead` (both windows), the
reference `escapeThroughParam` and `unresolvedWrite` write, the rings
`droppedHandle` and `misfitAtExit` write (whose runs still lose a handle,
`handleLost`), the moves of another handle in `twice` and `thrice`, and the
boxes `boxBeforeCall` and `boxBeforeUpdate` write over a word, and the
word `middlePair` writes over a pair, which was refused at its formation's
source.

**Each fit clause keeps an instance only it refuses** (`fitAloneRefuses` in
`Fixtures/OwnershipCounterexamples.lean`: the writes match their sources at
the step and the clause is false): `fitsAfter` at `misfitTailArg`'s self-tail
call, which writes an argument temporary; `retFits` at `retMisfit`'s return;
`openStateFit` at `earlyEnd`'s step after the state release; and
`pendingFit` at the new `pendingMisfit`, whose exchange writes a record of no
parts to a word that a call's result then overwrites. Since #1637
`writesMatchSources` refuses the steps of `misfitTailArg` and `pendingMisfit`
too, and each fit clause is still the only fit clause that does.

**Typing controls.** Fixtures that write an ill-shaped value from the source
are refused by `callsTyped` alone, at that write (`untypedEventsIn`), each
beside a typed twin: `fieldRewritten`, `stateRewrittenUnderBinding`, the
ring past its capacity, `missingSibling`, `storeState (strct [])`,
`stateAtBinding` and `stateExchange` with an empty aggregate, `stateBegin`
and `stateReopen` moving a `Shared` handle into another handle type, and the
shortened intermediate ring.

**Entry occupancy.** `EntryOccupancyKept` speaks of the places at a reached
entry target, not under one: in `popBesideUnreached`, whose row writes `p`,
the slot `v[1]` under `p`'s target `v` is filled on entry and vacant after
the take (`entrySlotAround`). A slot under a reached entry target that is
itself no reached entry target is therefore kept by nothing here.

**Probes.** (i) A row `writes(p), reads(r)` called as `g(&v, &v[1])` misses
exactly `refArgsApart`: `r`'s argument lies under `p`'s written entry. (ii)
A row `writes(p.len), reads(r)` whose body takes `p`'s last element: part
L4's judgment has no effect-row rejection and accepts it, and `rowsCover` is
the one premise it misses. (iii) A move out of `v^.0` inside an atomic
statement is rejected by OWN-1 at the move.

### Entry occupancy: the proof (#1636)

**Claim.** At every event boundary of a row, a reached entry target is
counted as a filled slot exactly where it was when the row started
(`EntryOccupancy.occupancy_kept`). `entryOccupancyKept` and `entryInnerFilled`
follow, both with a row's context and the boundary as their only hypotheses.

**Argument.** Let `t = p.[slots, j]` be a reached entry target. `slotFilled`
reads the storage type at `p` and three words of `p`.

1. No write covers `p`: it would replace a proper ancestor of an entry target
   (`EntriesTyped.protected_write`, from `writesUnderRow`, `rowsApartHeld` and
   `atomicSources`). So the storage type at `p` stays, with the declared type
   of the root (`EntriesTyped.rootTy_step`).
2. An access at a word of `p` other than its slots is at no typed address and
   at no whole binding, so it is one of the two window edits of an end take
   (`RowEditAccess.access_place`), and the length write of a take whose window
   is `p` (`word_write`).
3. No take of the row has the window `p` (`no_take`). `rowsCover` puts the
   location of the consumed slot, the window's location followed by its
   `last` part, under a `writes` entry. That entry's path is a prefix of the
   location and cannot end in the window part, since `RowStep` has only
   fields, payloads and measures. So it is a prefix of the window's location,
   and what it selects covers `p`, a proper ancestor of `t`, which 1's lemma
   for a `writes` entry (`EntriesTyped.covered_protected`) refuses.

The length write alone would not do: a row `writes(p.len)` covers it, and the
entry `p.len` covers no ancestor of `t`. It is the consumption that the row
must cover.

**What 3 rests on.** The static view of a call widens a row entry that names
a window part or a position to the window, because `RowStep` stops before
them. In the language, `writes(p.last)` beside `r = p[i]` is refused at the
call by [WIN-2], under which every position of a window overlaps its `last`
part, so the widening loses no accepted program here. If `RowStep` gains
window parts, 3 has to be redone: an entry for `p.last` would cover the take
without covering `p`, and `rowsApartHeld` on entry would have to compare the
last slot with `t`, for every take of the row and not only the first.

**On entry.** For `EntryInnerFilled`, the entry target `z` strictly above `t`
fits its type with no exempt place when the row starts (`fitsIn`), so the
window at `p` below it has the shape of [WIN-1] and counts each slot that
holds a value (`filled_under`), which `t` does. Under a named constant the fit
is the constant's own (`constantsHeld_fit`). A state open in this activation
is above no entry target (`RowRun.entry_state`).

**Controls** (`Fixtures/OwnershipHeldFit.lean`). `boundaryFindings` reports
`EntryOccupancyKept` at each boundary where a reached entry target lost its
slot, on every machine of every fixture walked. `popBesideNested`, a row
`writes(p.0), reads(r)` that takes from the ring `p.0` while `r` is a slot of
the ring `p.1`, meets every premise and has no finding. `popBesideParts`, a row
`writes(p.len), writes(r)` that takes `r`'s own slot, misses `rowsCover` alone,
and probe (i) misses `refArgsApart` alone; both are reported at the boundary
after the take.

**What stays open.** `RowBindingOccupied` lacks only `BoundaryOccupied`, the
clause on valid holders (#1575), and the composition (#1577).

### The shape at each event boundary (#1637)

**What is proved.** `RowShape.rowShapeStep` has the type `RowShapeStep`: an
event keeps the boundary shaped (`BoundaryShaped`: every live own-mode
binding, every reached entry target and the open statement's state holds a
value of its declared type's shape). It takes no premise beyond the
statement's. `RowShape.rowShapeStart_of_openState` proves `RowShapeStart` from
one open statement, `OpenStateShapedOnEntry`. Neither takes `RowLastBinding`,
`RowHeldFit`, `RowEventsAgree`, `RowFormedStep` or `RowFormedPlacesPresent`,
or that the program is sequential.

**The statement was false.** #1611's check compared with its source only what
an initialization, an assignment and a creation write. An exchange, an end
take and a destructuring write values they read, and a later assignment of the
same node can hide what their code wrote. Each program below is patched so
that its code writes a record of no parts at the event, and its next
assignment writes a value of the right shape (`Fixtures/OwnershipHeldFit.lean`):

| Program | What the code writes wrongly | On #1611's check |
| --- | --- | --- |
| `exchangeByCode` | `x`, at the exchange of `x` and `y` | every premise met, every node realized, exit 0; `BoundaryShaped` fails after the event, and `RowFormedPlacesPresent` at `r = &x.0` |
| `takeByCode` | `y`, which takes the last element | the same, `BoundaryShaped` alone |
| `destructureByCode` | `a`, a binder of the destructuring | the same, `BoundaryShaped` alone |

The unpatched twins have no finding. The runs are 51041385584 on
`a40277bee`, which failed only on two of these fixtures' own expectations, and
51042585201 on `870bc54ed`, which passed with the findings above as expected
values.

**Four writes into temporaries, and an arm's variant.** Main's check was then
asked what else a step's code may write (run 51046117458 on `627d68541`). It
realized every node, with exit 0 and no finding, where the code wrote another
box into the temporary that keeps an assignment's displaced value
(`displacedByCode`), into a field `..` covers (`coveredByCode`), into a
self-tail call's argument temporary (`preparedByCode`), and, at the self
transfer, into an owned parameter (`transferredByCode`). The control releases
the first two and the next activation owns the last. The run failed on one
expectation: an owned selection of a variant the value does not hold was
refused by the shape its binder is left with, not by the variant, so, read
from the definitions, an arm that binds nothing had no check.

**The correction** (question `write-values`, version 3, option 1).
`evWrites` in `Realizes.lean` is one total function that gives, for each
access of an event that writes, in the order of `evAccesses`, what the write
leaves: a source's value; a value another access of the event found; the length
less one; a part of an operand's value; or a reference. It names every event
and has no default arm. `RowWrites.evWrites_length` proves one entry for each
writing access. `writesMatchSources` compares each write, in the store just
after it, with its entry. A reference's entry names the check that compares the
reference itself: `refBindsMatch` and `boundRefsHeld`, `tailArgsHeld`,
`transferLeaves` or `entryHeld`. `variantHeld` compares an owned selection's
variant with the tag of its operand, whether or not the arm binds a field. The
seven patched programs, a take whose code leaves the length as it was, a binder
of an enum's arm written wrongly and the four selections of a wrong variant now
fail at their step ("what it writes"), and their twins realize every node.

**What else the proof needed.** Each of these is a rule of the draft that the
model did not state:

- An end take's binding is an own-mode binding of the window's element type
  (`evTyped`) [OP-10].
- An aggregate of a storage type, as any other, is of no primitive and no
  handle type (`srcTyped`), and an owned selection's operand is no storage
  (`armFieldsTyped`) [TYPE-5, OWN-13].
- A self-tail call has no destination (`evTyped`) [FN-10]. `tailDestination`
  had one, which nothing writes, and stayed live without a value.
- An assignment names no part of a window (`evTyped`) [TYPE-10], as a removed
  element's slot is reached by the take alone (`assignLast`).
- A read finds a value of the type its node is judged at: `RowEdit.editTyped`
  asks an address of the written place's type of a read as of an edit. A place
  that names a range is typed at the range's type, and code could read one of
  its elements as that value. Where the destination leaves scope in the same
  node, nothing the step leaves shows it. With every read left untyped, such a
  program (`rangeRead`) meets every premise, realizes every node and exits 0,
  while `BoundaryShaped` fails after the read
  ([proof run 51153290942](https://github.com/Ming-Research/Whitefoot/actions/runs/51153290942)
  on a probe commit, which fails only at a proof that uses the rule).
  Now the read's address check alone refuses the step.
- A descriptor word's type is primitive, a window's slot map is injective and a
  window is no run of segments (`LawfulCells`) [WIN-1]. Without the last two a
  take of the last element would vacate a slot below the new length, or leave
  one past it that must hold a value.

**Occupancy.** `RowShapeStep` has the premise `RowOccupied.BoundaryOccupied`.
A write needs only that its place exists, so an assignment through a valid
reference whose target is a vacant slot would put a value where the storage's
shape allows none. An assignment through the reference shows nothing of the
slot, while the boundary's occupancy does.

**The open statement's state on entry.** The frame's agreement says a value
fits only for what a valid reference selects, and the binding of an open
statement can be invalid at a node of an accepted program
(`Fixtures/OpenBinderWriteThroughParam.lean`,
`Fixtures/OpenBinderDeadPredecessor.lean`). So the state's shape on entry does
not follow from one row. `OpenStateShapedOnEntry` states it (question
`open-state-entry`, version 2, option 1). No run has shown it false. It needs
an induction over the run: the statement's begin finds the state shaped, and
every row until its end keeps it, which `rowShapeStep` and `openStateFit` give
for one row.

**The proof.** A place is *whole* at a type where it holds a value of the type
and its own address has the type. The boundary's clauses say that the live
bindings, the reached entry targets and the open state are whole, and the
induction over the event's accesses keeps them so:

- A read finds a value of its place's type, since the place lies under a whole
  one: a binding, an entry target, the open state, a constant, or what a valid
  reference selects (`RowReads.lean`).
- A write of a fitting value over a value keeps every whole place at or above
  it, and no write replaces an ancestor of an entry target or of the open state
  (`put_keeps`). The occupancy of the written place comes from the steps
  written after the start of its path, which select filled slots, and at the
  start from the boundary.
- An end take vacates the last filled slot and lowers the length by one. The
  storage's shape holds again after both writes (`FitEdit.take_fit`), so the
  take is one unit of the induction. A take of an entry target's own part is
  excluded by the row's cover (`EntryOccupancy.no_take`).
- After the node's last event the row's end gives the shape (`rowLiveFit`,
  `rowEntryTargetsFit`, `openStateFit`).

**What stays open.** `OpenStateShapedOnEntry`, and with it `RowShapeStart`.
`RowFormedPlacesPresent` still waits for `BoundarySelected` (#1575).

### Existence at a formation (#1638)

**What is proved.** `RowFormedStep.rowFormedStep`, in
`OwnProofs/RowFormedStep.lean`, has the type `RowFormedStep` and takes no
premise: `OpenStateRootTyped`, the one open statement its plan expected to
take, is proved by #1620. `RowFormedPlacesPresent` stays open. It follows
once every event boundary is shaped and selected
(`rowFormedPlacesPresent_of_boundaries`). #1637 proves the first from
`OpenStateShapedOnEntry`, and #1575 is to prove the second.

**The pending destination is exempt only after the node's last event.** At
#1611 `BoundaryShaped` exempted the row's pending destination at every
boundary. A node may form a reference to a part of the place its last event
updates (`r = &x.0`, then `x = f(move x)`, `formedInUpdateTarget` in
`Fixtures/OwnershipHeldFit.lean`). With `x` exempt before the update, the
premises admitted a store in which `x.0` does not exist where `r` is formed. A call and an update are their node's last
event, and they read their operands before the destination is emptied, so
before that event the destination holds its value. `boundaryHoles` is the
pending destination after the last event and nothing before it, and
`BoundaryShaped` uses it. `boundaryFindings` checks the same rule: it reports no
boundary of the accepted run, and over a code that writes `x` a record of no
parts it reports both boundaries before the update, where the old exemption
passes `x`.

**The same rule for a valid reference's selection.** `RowSelected` gives the
fit of a valid reference's places outside the activation but at
`selectionHoles`, the pending destination among them. A formation through a
reference reads there, and if the pending destination covers the place, the
clause says nothing of its value. Where the destination is itself reached
through a parameter or lies in the open statement's state, the entry target's
or the state's own fit answers. Where it lies in an object's state that a
binding of a closed statement still names, an answer needs a run invariant
that relates saved bindings to closed statements, which no merged result
gives. `BoundarySelected` therefore also states the fit with the boundary's
own holes (`boundarySelectionHoles`). The addition holds something only
before the last event: after it the two lists are the same, and
`RowSelected` gives it. #1575 proves it with the rest of the clause.
`boundaryFindings` checks it at every boundary of the fixtures' runs. No
expectation of an earlier fixture changed, and a reference to a constant that
is short of one of its type's parts is reported at both boundaries of the row
that reads it.

**The proof.** A formation's written steps start from one of four selections
(`start`): an own-mode binding, a constant, a reference parameter's entry
target, or the selection of a valid reference. `FormedFit.walk` carries
existence and fit over the steps, for the places of one root at a time, since
each step keeps the root. A field exists because the value the step reads
fits its type and so has a part for each field; a slot exists because the
storage's fit gives its slots component the descriptor's `cap` parts. At or
under an exempt place a step still reads the store, and there the fit
restarts from the exempt place's own (`Restart`):

- In the activation the root is an own-mode binding. It is live, from the
  formation's own check or, through a reference, from
  `validRootsLiveAfterPrefix`, and `liveFit` gives its whole value's fit.
- Outside, the exempt places are the reached entry targets and the open
  state. `entryTargetsFit` and the open clause of `BoundaryShaped` give their
  fits. Their typed positions come from the entry's by the row's writes never
  replacing an ancestor of a reached target (`EntriesTyped.protected_write`),
  and from `openStateRootTyped`, carried between the row's end and the boundary
  by `RowShares.boundary_types`.
- A named constant keeps the fit it had when the run started.

The event's accesses before the record write only the event's binders, whose
roots have no declared type, so the boundary's facts hold in the store before
the record. `formed_present` states the fit outside the activation without the
pending destination, which is what `BoundarySelected` asks of the new
reference at the next boundary.

### Covered field types and reference-arm variants (#1523)

For an owned selection or destructuring, `writes_owned` reads the covered
field's type from `callsTyped_at` through `armFieldsTyped`. Membership in
the cover list gives a bound in the very field list `coveredTypes` uses
for `evTempReleases`. `structArm` and `missingStructField` isolate event
typing from node formation. Node formation still checks the type of an
assignment's displaced value. In `displacedUndeclared`, layout typing has
no type for the root, and evaluation stops at the first assignment before
the edit checker can run. `stepRealizesAt` accepts that stuck row, so the
edit checker cannot supply the formation premise.

For reference arms, L3's `matchTy` resolves the header with `armVariant?`
against the scrutinee's enum before reading its binders [GRAM-12, TYPE-6].
The source-to-event correspondence in #762 needs to preserve that resolved
variant's ordinal. The L4 event graph presently checks the ordinal through
each binder's `stepTy`, and `callsTyped` adds checks on the reference path.
An empty binder list leaves the variant ordinal unchecked in that graph.
In the `referenceArm` fixtures, `E` has two variants. The binderless arm
with ordinal 2 meets the same program and row checks as ordinal 0. The
fixture supplies the arm's reference read explicitly because `evRow`
cannot execute `selectRef`. The same invalid ordinal with a payload
binder fails `evTyped` and `callsTyped`.

### Block D's entries after a row (#1517)

Does the caller's comparison imply the separation of the prepared
arguments in `rowsApartHeld`? A range's length is captured [REF-4, EFF-1].
For a one-element range holding slot z, `selStep` selects no place for
its length. Appending `RowPath.below` to every element instead gives
z followed by `Layout.len`, a part of z by the machine prefix test.

The instances in `proof/Fixtures/OwnershipCounterexamples.lean` compare
these accounts at a self-call. `tailLengthWrite` models a declared write
of a captured length alongside a read of the first slot. L4 checks row
coverage, leaving exactness to chapter 9. The converse
(`tailLengthRead`) reads the length and passes either that slot or a
separate binding for a write. The other writable parameter receives
an empty range. Require the program checks, the derivation's answers,
the incoming agreement and shared targets, and step realization through
termination. A failure of `RowEntriesApart` at preparation with all these
checks satisfied and the separate binding clean would distinguish the
two accounts. A missed premise disqualifies that instance. These are
graphs of L4 and test individual runs only.

On `b363c2a67`, [proof 50576888055](https://github.com/Ming-Research/Whitefoot/actions/runs/50576888055)
failed at precisely the two cases that share a slot. Both first failed
`RowEntriesApart` and therefore `RowEventsAgree` at function 1 node 1,
before the transfer. Both returned status 0. At that node fit, ownership,
typed positions and well-formedness held. No step failed realization.
The comparison with the separate binding passed. In the read case the
next activation actually writes the selected slot. The write case alone
would leave open whether forbidding a write to a captured length suffices.

Trial: use the existing `rowSels` in the frame and for the writes of
a waiting frame's callee. It selects ordinary measures on a single place,
all the elements on a bare range and no place on a projection from
elements. No new test appears in the source judgment. For a projection
with no place, protect the reached parameter's slots from a write strictly
above one of them. `entriesTyped` still types them and `RowKept.Edit.typed`
needs that protection. Test separately the slot itself, a write above it,
a bare range, an empty one and an ordinary length. Base protection in
`Query.holds` and `protectHeld` is independent of this comparison.

A second question concerns `stackRootTy`. Can a begin in a called frame
introduce a different declaration for a state an incoming parameter
already names? `shadowStateType` passes an owned handle and a reference
to its state. Vary the two declarations at the receiving end together,
leaving the handle's identity, the state's value and the call unchanged.
Inspect the reached row's result before applying its control, as
`RowContext` does. The interpreter stops a nested begin at the control.
Neither instance represents a legal nested statement [SHARE-2, WAIT-1].

On `a44d1fef8`, [proof 50577905748](https://github.com/Ming-Research/Whitefoot/actions/runs/50577905748)
stopped at `Joins.empty_agrees`. It needed the empty selection of an
absent binding. With that reduction on `063e35761`,
[proof 50578152192](https://github.com/Ming-Research/Whitefoot/actions/runs/50578152192)
compiled the range examples and the matching declarations. The only
error was the changed declarations. The wide build took 336.729 s
against 290 s. At function 1 node 0 both the entry and the holder
`p` still select the whole state. Before the begin the caller supplies
its type `u64`. After the row the callee supplies `Ring<Shared>`.
`RowEntriesTyped`, `RowSelectionKept` for p and `RowEventsAgree` failed.
The checks of the graph, the incoming witnesses and step realization
passed. The row returns a control which the interpreter refuses, so
a condition only on the machine after taking a control is too late.

`argsTyped` checks the mode of a value argument. `argsMatch` checks its
shape, which admits a handle for either handle type. Checking declared
handle types at each begin therefore does not establish a common type
for a shared state. Enforcing typed handle provenance through all moves
and aggregates would require an invariant about the whole run. Even
agreement of the two declarations would still admit the nested begin.

Trial: check the part of [SHARE-2, WAIT-1] that a row needs. Before
starting a statement the current frame cannot have a valid reference
to a state. A statement's begin and accesses through its own state
binding cannot also have a state passed at a reached parameter. The
second condition distinguishes two routes to a state when following
an edit back to a row entry. `underRow` covers a reference parameter
but exempts a statement's own binding. The latter cannot supply the
edit of an incoming state's parent. Check the two routes there so
a row proof need not reconstruct the chain of waiting calls. Do not
search all old bindings for a state, since a scope end can leave a
stale value in the store. `readPassedState` keeps the call and lets
the helper read the incoming parameter without starting a statement.

On `88ccff79e`, [proof 50579199747](https://github.com/Ming-Research/Whitefoot/actions/runs/50579199747)
passed. Both begins failed only the new realization clause at function
1 node 0. The interpreter is stuck there with either declaration.
The ordinary helper returned status 0 with no findings. The range cases
returned status 0 with no findings, including at and after transfer.
The wide build took 498.371 s against 290 s. Both wide builds changed
shared definitions and the two builds rebuilt different sets of files.
These are build costs on hosted runs, not measurements of the marginal
cost of a judgment.

**The map at the call.** Part 5c4d's earlier account of
`FramesDistinct` predates the proof of `WaitingStackOrder`. Today
`StackOrdered` at the cut before the running frame gives the fact
directly. Try that specialization, then use the boundary clause of
`RowSharingInduction` on the one map from `RowContext.shares`.
Repack each witness's known and relative walks together, obtaining
`targetsShared` on the input of the event. This tests whether the
remaining dependencies are precisely the induction and
`RowEditShares`. Both are implications' inputs. In particular the
experiment must not invoke `RowEventsAgree` or either conclusion it
is meant to support. Test also that the frame selects exactly
`selPlaces` at an entry for arbitrary held values and row paths.

On `65c4af094`, [proof 50580610205](https://github.com/Ming-Research/Whitefoot/actions/runs/50580610205)
passed. The cached build took 261.589 s against 75 s. In
`OwnProofs/RowEntries.lean`, `framesDistinct` proves the specialization
suggested by #1146's observation 5079 and `RowContext.sharedAtBoundary`
proves the map result with exactly the two premises above.
`CallCover.lean` proves `rowPlacesHeld_entry` without hypotheses about
the values or the program. The fixtures also check recording and absence
of a race at the cut, and exercise the two state restrictions separately.
The L4 instances have no lowering patches. The general creation walk
lemma in `Fixtures/LoweringWalks.lean` and `cells_lawful` in
`Fixtures/OwnershipAtomicRealizes.lean` apply. The fixture runs do not
constitute universal realization proofs. Both part 4d statements remain
open.

**Proof obligations after the trial.** These are deductions to check
in Lean, not results of the runs.

1. Give both consumers the same self-call argument lemma. At the boundary
   preceding the call, each reference actual resolves to the selection
   stored in its final argument temporary, with holder validity there,
   no residual dereference and `RowEdit.selectionTyped` in the final
   store. Use `RowRun.preparedAt` for the end of the operands,
   `argumentSources` at the individual operand and `tailArgsHeld` at
   the end of the row. Equate the earlier records with the holder by
   `prefixFacts` and the newest binding argument of `RowBinding`.
   Successful fresh steps exclude residual dereference by `parentFits`.
   A value argument can consume only from a local own-mode root here
   (`consumeRejection`, `Body.atomicsFormed`). A reference actual is
   under an incoming parameter (`tailArgsFromParams`). Prove that
   its root, base and reads are outside the activation, then replay
   across those consumptions and the reserved temporary writes. Only
   scope exits can follow and they have no row accesses. Check this
   with a rebinding before the call, a move on each side of a reference,
   and a re-slice with no elements. Do not identify the stores.
2. For entry types use the actual selection from `Cover.lean`, before
   `writesUnderRow` forgets it. On the same parameter a write descends
   from its target or one of its sibling slots. On a different one the
   incoming comparison excludes a strict ancestor, including when the
   other projection has no place. Use `RowKept.Edit.typed` for each
   edit. `OutsideActivation` covers other bindings only. For a state
   root, exclude a statement's own access by `atomicSources` and trace
   the resolved location back to a parameter by the same prefix proof.
   For a state type lookup use stack order at every frame cut and the
   separation of atomic binders from ordinary writes. A begin stands
   alone and has no reached state target. Constant roots use the existing
   clause of `typedAt`. For a temporary, extend the address route by the
   slots component and index for a range, and use `rowTemporariesFit`
   with no pending destination to supply occupancy of the selected
   value and its parents. Induct using `walk_field` and `walk_slot` to
   obtain `typeUnder`. A shape alone would not fix the declared type.
3. For separation carry entry selections through the final cut of
   `rowPrefixReferences`. Compare only the corresponding temporaries,
   using the event input, `sharedAtBoundary`, `RowComparison.operand`,
   `substRow_mem` and `refArgsApart`. Extend both selected walks by
   row steps when they succeed. Use the boundary's first access or the
   final comparison for `RowComparisonSound`. When the other actual
   holds elements and has a nonempty row suffix, the extension fails.
   Prove only exclusion of a strict ancestor there. In the paired walk
   of `ov_besideFrom`, stop at the unextended right end. Separation
   earlier gives disjoint descendants. Otherwise the remaining left
   walk descends from the common selection, whose siblings have equal
   depth. Use the same argument on the mapped walks of one identity
   and cut mixed covers at their known prefixes. For distinct parameter
   roots, `apartGround` supplies a concrete covering pair. An entry
   extending into the failed projection could not have selected, so
   use the covering prefix at or above the argument, as in
   `RowPrefixWindows.lean`. This last case is why simply applying
   `Selected.extend` twice is insufficient. Requiring every projected
   row path to select would also eliminate the separate-binding control.

The argument lemma serves both proofs. Isolate its statement before
writing the three proofs independently. The type proof needs the
incoming separation in `frameAgrees`, never the output separation.
The separation proof uses the same incoming frame, never the output
typing. An implication proves only its conditional result until its
inputs are discharged (`proof/Theorems.lean` checks exact types).
The neighboring prefix-reference, comparison and binding proofs have
1,021, 952 and 1,439 lines on this revision. These are comparisons for
planning, not measurements of the new proofs.

#### One comparison at both call boundaries (#1517, #930)

On main at `23cf406cd`, PR993 has proved `RowEditAccess.rowEditShares`
and added `RowPopShares` to the inputs of `RowSharingInduction`. Keep
the proved activation and access results together when joining the
theorem lists. Project #930's `RowBoundaryWitnesses` by
`RowEdit.boundaries` from the induction with the remaining end-take
premise. `sharedAtBoundary` takes this projection and the map on entry.
It keeps that very map for all arguments, including holders rebound
earlier in the node. A call that is last can still use #930's
`sharedBeforeLast`. A self-call can precede scope exits.

**Comparison with #930 at `f1df5dffa`.** Its
[proof run 50572050821](https://github.com/Ming-Research/Whitefoot/actions/runs/50572050821/job/156046021428)
on `fd787e203` checked the ordinary and update controls in “What a range
parameter's row selects at a call” on that branch. The ordinary
`rangeLengthEntry` gave `some true`. The update with a declared length
write gave `some (true, true)` for empty writes and destination
separation. A whole-range write gave `some (true, false)` for the
expected slot list and separation. Both whole-range controls missed
`refArgsApart`. Reuse that evidence. It does not check the stronger
frame condition or prove a general call theorem.

Use #930's `rowSel`, `rowSels`, `heldRowPlaces`, the four cases and
`heldRowPlaces_target` in `Interface.lean`. The two `selPlaces` equalities
in `Overlap.lean` replace the trial's entry equality. This also lets
`WritesUnderRow` retain the selected place. The old containment lost it
by mapping each path over all targets. Keep a single selection for
`writeEntryPlaces`, `RowCallApart` and the actual writes of `rowsApartHeld`.
The last predicate adds a requirement on the **other** parameter.
An element of its range remains a typed position even if the row
mentions only the captured length. A write replacing a parent could
change the type walk. When the projection selects nothing, comparing
two lists alone accepts such a pair. Checking strict ancestors admits
the slot itself. Testing overlap with every slot would lose the
same-slot control. Range-base protection in the validity and query
judgments still applies separately, even to an empty range.

`rangeFrameCases` isolates this distinction for entry copies and
argument temporaries separately. In order, expect a length read
beside a write of the slot, its parent or an independent binding to
give true, false, true. Expect a whole-range read beside the same slot
to give false and either read of an empty range beside it to give true.
These are tests of a frame predicate. They do not assert that a
caller can pass the ancestor case. `rowApartFrom_protected` tests the
direction needed by #1573 in Lean. If the selected write covers an
edit, this guard excludes the edit from all strict parents in
`RowKept.Edit.typed`. Stability of the root type is still separate.

**Deriving the guard is a proof obligation.** In #930 at
`f1df5dffa`, the inner loop of `CheckedCall.rowsApart` obtains a place of the
second projection before it calls `RowActual.operand`. That loop is
vacuous for a projected range. `RowCallApart` protects holders that
survive the call. An arbitrary pair of new arguments need not be two
such holders. Use the following inputs to one comparison proof.

* For an ordinary call or update, #930 has the entry copies,
  `ComparedRows` from `refArgsApart`, the boundary store and witnesses,
  and the formations there. Keep `RowActual.operand` for the concrete
  write. Use `RowActual.baseOperand` on the right before testing
  whether its projection selects. The fresh frame's temporaries are
  empty. #930 owns the ordinary application, including the offset of
  an update and any needed access to the node's grounded answers.
* At preparation #1574 uses the input before the self-call and
  `tailComparisonInput` on both parameters under one map. Distinct
  parameter names give distinct indices. Use the resolved substituted
  paths in `refArgsApart` with offset zero. Existing entry copies
  follow from `RowPrefixReferences`. Without preparation
  `noPreparedRefs` suffices. The transfer already copies the paired
  temporaries in `RowNext`. No entry is compared to a temporary.

The distinction has an independent control in #930. On `77f479045`,
[run 50584749747](https://github.com/Ming-Research/Whitefoot/actions/runs/50584749747/job/156085447172)
accepted the container write in `lengthAgainstWrite` for both pairs.
It was the only failing assertion. The other writes and the empty
range gave their expected answers.

**Shared implication.** In #930 at `747e37c26`, `CheckedCall.rowsApart`
uses `RowComparison.compare` for selected places. For a range on the
right it also has the unextended selection from `baseOperand`.
`RowComparison.projected` in `OwnProofs/CallProjection.lean` takes that
selection, the selected write and the judgment against the **extended**
right location. The conclusion excludes each strict ancestor. At one
root or mapped target the walks separate before the projection or the
write reaches at least the elements' depth. At different parameter
roots the covering entries must select. An entry cannot project past
the elements, so the grounded answer separates the actual selections.
The ordinary application in `CheckedCall.entryApart` uses a sequential
program premise to recover formations. The comparison itself has no
such premise. This is a comparison of branch sources. The checks of
#1517 do not build #930's call proof.

For #1574 use the two locations from `tailComparisonInput` at the
same cut, extending the write selection by its row steps. It returns
`.deref ∉ (writtenSteps d.context p).2` alongside the actual path
`p`. This is the fact from `RowTailSelections` used by
`RowComparison.operand`. Keeping it with the witness lets
`argumentSuffix` use the same path and `RowEdit.prefix_good` without
a second lookup. Apply `extendSuffix` on the write side.
The comparison facts and unchanged parameter roots are at the next
access or the final cut, as in #930's `RowContext.comparisonAt`.
That lemma is private there and accepts any event boundary. Share
the lemma when both callers need it. Use `RowContext.grounded` for
the entry answers. Keep the comparison as an implication input while
it is unmerged. The self-call application remains to be checked in Lean.

**The four parts.** This item publishes the corrected premises, cases,
`framesDistinct`, boundary lemmas and the statement of
`RowTailSelections`. The statement compares one selection at the
event input, the actual operand offset, the start and end of
preparation and the final reference temporary. This preserves the
base and ordered elements even for an empty or shortened capture.
The two conditional uses check that #1573 gets the final address type
with the fit free of pending destinations, and #1574 gets a selected
location for each substituted entry in one map. #1572 proves that
statement. #1573 proves typing and #1574 proves separation, each
using only the input frame and explicit outstanding premises.
All three follow this change independently. No implication here
closes any of their three statements.

**Checking the argument statement.** In `Realizes.lean`, `argumentSources`
starts at the call's access count and advances by `leafAccesses` for
a value or `resolveAccesses` for a reference. Accordingly the snapshot
for argument i in `RowTailSelections` counts just `args.take i` after
the event prefix. Its `RowEdit.fresh` uses the prefix's recorded
bindings. The call input and the store after evaluating all arguments
use `resolveFormation` with the bindings in those stores. The latter
store starts `RowRun.preparedAt`. The call's `evAccesses` then adds
one temporary write per argument. `preparedRefsMatch` checks the
resulting temporary and `tailArgsHeld` checks the final one.
`RowTailSelections` requires both to hold the same `v`. The equation
`v.sel? = some x` ties it to all three resolutions, including the base
and ordered elements of a range. An argument with no accesses can
share its snapshot with the next one.

**Atomic scope.** #1516 at `925eb5985` records
[proof run 50577931743](https://github.com/Ming-Research/Whitefoot/actions/runs/50577931743)
on `b2ba06e5f`. In both `waitingBegin` schedules the child bound the
right object. Before the parent's update returned the state was
absent, and after the return it fit. The child waited in both cases
and held a fitting state on acquisition. Those diagnostic controls
distinguish object identity from content fit. The restrictions in
`atomicSources` concern simultaneous routes to state and nested
begins in one call chain. They require no whole-state fit at begin
and do not bar another strand from waiting. This work checks the
specific graphs and the realization clause. #1225 owns deriving
that clause from the complete rules. #1516's content obligations
remain separate.

[Proof run 50584824029](https://github.com/Ming-Research/Whitefoot/actions/runs/50584824029)
on `440699f1b` passed all six stages, including the new frame comparisons,
`rowApartFrom_protected`, the shared boundaries and both conditional uses.
The wide rebuild took 499.638 s against 290 s. This checks the implication
from the guard to protection. The call comparisons still have to establish
the guard. The merge at `f4c13ef43` brought in the new library, fixture
imports and cache rules. It did not change the L4 statements.

#### Separation of the entries after a row (#1574)

`OwnProofs/RowEntriesApart.lean` proves `rowEntriesApart_of`, which takes
`RowTailSelections` (#1572) and `RowBoundaryWitnesses` to `RowEntriesApart`.
Both premises are proved (`rowTailSelections`,
`RowShares.rowBoundaryWitnesses`). The table still lists the statement as
open, because no theorem applies `rowEntriesApart_of` to them. The proof reads neither `RowEntriesTyped`,
nor `RowEventsAgree`, nor the frame's agreement after the row.

`rowsApartHeld` pairs an entry copy only with an entry copy and an
argument temporary only with an argument temporary. Its two pairs are
proved separately:

* Entry copies. `RowPrefixReferences` keeps each entry's selection to the
  row's end, and the conjunct reads a held value only through `Held.sel?`.
  The frame's agreement on entry therefore decides the pair.
* Temporaries without a self-tail call. `noPreparedRefs` leaves no
  temporary with a target, so the pair is empty.
* Temporaries at a self-tail call. `tailComparisonInput` gives, under
  one map at the boundary before the call, each reference parameter's
  location and the selection its final temporary holds. `refArgsApart`
  at the call judges each pair of substituted entries apart, in the state
  before the event, with offset zero for the callee `d.b` (`fn = d.fn` by
  `callsTyped`). `resolve_row_subst` puts the two extended locations among
  those it judged. `RowContext.comparisonAt` gives the comparison facts
  and unchanged roots at that boundary, and `RowContext.grounded` gives the
  entry answers.

One lemma, `RowComparison.heldApart` in `OwnProofs/CallProjection.lean`,
turns such a judged pair into the `rowApartFrom` conjunct. It needs no
premise for the same or different targets, path and cover mixes, an
ordinary length, a whole range or an empty range. When the other entry
projects from captured elements, it selects no machine place, and
`RowComparison.projected` excludes every strict ancestor of those
elements. #930's ordinary call checks the same conjunct and can use the
same lemma.

The shared pieces are copied from #930's branch at `1dfa96735`:
`CallProjection.lean`, `groundedComparison` and `RowContext.grounded` in
`RowPrefixWindows.lean`, and `comparisonAt`, `stepsFrom_row` and
`resolve_row_subst` made public. #930 also moved `capturePositions`,
`access_count` and the two `output_after` into `RowSteps.lean` and added
`finalBoundary` there. Its `rowSelected_at_finish` hunk in the same file
was not taken, because it needs #930's `RowAccess.SurvivesTo`. `comparisonAt`
is public in `RowPrefixes.lean`, which `CallSteps.lean` can import.

[Proof run 50640005701](https://github.com/Ming-Research/Whitefoot/actions/runs/50640005701)
on `c7b86dbeb` passed all six stages. The cached wide build took 202.745 s.

#### Reached state objects at the two boundaries (#1517, #1518)

The architect chose option 1 of #1518's `state-origins`. Compare
the objects as well as the two ways of accessing state. #1518 at
`a3989e800` has the isolated comparison in a fixture. The implementation
of the check belongs in `Realizes.lean` once, whichever branch merges
first. The three input conditions are distinct.

* A begin cannot have a valid holder into state. This includes a
  holder whose name does not occur in the row. A record left after
  scope exit alone does not make a holder valid.
* If any reached entry names state, there can be neither a begin nor
  an access at a local state root. The object of such an access need
  not equal the incoming object for this prohibition to apply.
* The object of an incoming place, including a proper descendant or
  the base of an empty range, must have no whole-state binding of this
  activation among the names `stackRootTy` searches, both before and
  after the row. Look up the parameter in the input store for both
  tests. A reference to a handle in an ordinary binding does not name
  the state. A different activation's binding may supply the state type.

**Evidence from #1518.** On `272bfb5f4`,
[proof run 50580560797](https://github.com/Ming-Research/Whitefoot/actions/runs/50580560797)
checked three `stateOverField` graphs. At function 1 node 0 the caller's
record field lies at the offsets of slot zero. After the second begin
the entry is still typed. Only the window view of length zero loses
fit when the hole at that field is removed. Thus stability of the
type of the selected slot does not imply the surrounding value fits.
On `71ef1fd9c`,
[proof run 50581415099](https://github.com/Ming-Research/Whitefoot/actions/runs/50581415099)
found the local whole-state binding on output alone in all three
graphs. In `stateOverSlot` the helper wrote the slot from 2 to 9
through its parameter, with neither local binding, and exited 0.

**Combined trial.** Reuse those graphs and the three type rows, with no
copy of the fixture's candidate source check. Project both object tests
from `atomicSources` for an arbitrary target or base in
`Kernel.atomicSources_entry` in `Common.lean`.
Expect the three second begins to miss realization only at the new
clause, while preserving their original raw fit observations. Require
`stateOverSlot` and `readPassedState` to run cleanly. At an ordinary
read, vary a reached input to test the input and output conflicts in
isolation. Removing the parameter from the output must not suppress
a conflict at the saved empty range's base. Adding it only in the
output must not create a conflict. Distinguish the object, activation,
whole-state path and row membership. These variations are unit tests
of the clause. They are not executions. #1225 must justify the shared
premise from the full rules, including the status of stored bindings.
Neither the timing of a state's fit nor `RowHeldFit` is a conclusion
of this trial.

**Result.** On `7eaabbd4c`,
[proof run 50586166644](https://github.com/Ming-Research/Whitefoot/actions/runs/50586166644/job/156089812646)
passed all six stages. All five second begins failed realization
only at function 1 node 0, reported as `atomic sources`. In the two
`shadowStateType` runs the old three clauses still held. In the three
`stateOverField` runs the slot remained typed and only the length-zero
window lost fit. The helper read and the slot write both exited 0
without findings. The isolated read rejected each boundary conflict
alone, both together and the conflict at a saved empty base. The other
object, other activation, field binding, absent row and output-only
parameter passed. The fixture changes distinguish the two ends without
requiring a reachable execution to create a conflict at just one end.
The build ran without a restored cache on an AMD EPYC 7763 and exited
0 after 1210.872 s against 235 s. This gives no marginal cost for
the extra check.

#### A begin below a frame that holds the state (#1517)

The test of this work's `deeperShadow` puts an ordinary helper between
the frame holding the passed state and the frame that begins. On
`4417e3a47`, the test over main at `b67ce4cde`,
[proof run 50616048307](https://github.com/Ming-Research/Whitefoot/actions/runs/50616048307)
and on this branch's `d767cfb6d`
[proof run 50616050250](https://github.com/Ming-Research/Whitefoot/actions/runs/50616050250)
reported no realization finding at function 2's begin. The waiting
helper's entry still selected the whole state. Its type changed from
`u64` to `Ring<Shared>` after the row. `SuspendedFramesAgree` judges the
waiting frames in the row's store with the whole stack's root types, so
the graph refutes it under the realization premise. The frame that
begins holds no valid state reference and its row is empty. The
condition on that frame alone therefore cannot see the helper below.
Passing only the handle from the first statement's frame gives the same
graph without the helper. There the waiting frame's own statement binding
is the reference that changes type.

Trial: at a begin, judge every frame of the strand by the references
whose selections the frame invariant types (`refsTyped`). For each frame
these are the entries of the reference parameters its row reaches, the
argument temporaries of its reference parameters and the holders valid
in the state on entry to its node. Read a frame below from the analysis
at its own node, as `FrameAgreesAt` does. Do not search stored statement
bindings, since an ended statement's binding still stores its
reference. `statementsInTurn` ends the first statement before the call
and checks that the record remains. Expect `deeperShadow` and
`handleOnlyShadow` to fail realization at function 2 node 0, reported
as `atomic sources`, with both declarations. Expect the waiting type to
change only with the different declaration. Expect `statementsInTurn`
to exit 0 without findings, and every earlier fixture and instance walk
to keep its result. A finding in a lawful case or a failing walk rejects
the trial.

**Result.** Commit `cc12aab13` is off the branch. It holds the new
fixtures over the earlier check. On that commit,
[proof run 50619353238](https://github.com/Ming-Research/Whitefoot/actions/runs/50619353238)
failed only at the four second begins. None of them had a realization
finding, and their waiting types were as expected. The program premises
and `statementsInTurn` passed there. On `174fc3082`, with the frames
below judged,
[proof run 50619353547](https://github.com/Ming-Research/Whitefoot/actions/runs/50619353547)
passed all six stages. All four second begins failed realization only at
function 2 node 0 as `atomic sources`. `statementsInTurn` exited 0
without findings while the ended statement's binding still stored its
reference. The earlier fixtures, `stateSourceInputs` with its sixth case,
which isolates the frames below, and the instance walks kept their
results. The wide build took 699.248 s against 235 s, so this run gives
no marginal cost for the check. #1225 must derive the stack form of the
premise from the full waiting rules. The architect chose this form for the
owner (this work's question `atomic-stack`, option 1).

Main's #1516 then added `beginAtType` to `SharedStates`. At each begin it
compares every matching declaration on the stack with the creation. With
the different declarations, the second begins of `shadowStateType`,
`deeperShadow`, `handleOnlyShadow` and the window view of `stateOverField`
therefore also report `creation type`. With the same declarations,
`beginAtType` admits the nested begin, and only the frames-below check
excludes it. #1516 also defers a waiting binder's fit until its statement
takes effect (`Control.waitingBinder`). For the length-zero window of
`stateOverField`, `RowEventsAgree` therefore no longer reports the begin's
row. The lost fit still shows in `finalFit`.

#### The argument statement proved (#1572)

`OwnProofs/RowTailSelections.lean` proves `rowTailSelections :
RowTailSelections`. Its premises are the merged `RowPrefixBindings`,
`RowPrefixReferences`, `FramesDistinct`, the boundary positions of
`RowPrefixPositions` and the row's realization. It takes no premise from
`RowSharingInduction`, `RowBoundaryWitnesses`, `RowEntriesTyped` or
`RowEntriesApart`. It does not assume that two stores are equal or that the
output frame agrees.

The selection is read where the statement ends. `tailCallEnds` leaves only
scope exits after the call (`tail_split`). They make no access
(`exits_none`), so the call's last access is the row's last. The store where
preparation starts (`RowRun.preparedAt`) is then the store the row leaves.
`preparedRefsMatch` at that store gives the temporary's held value `v` and its
selection `x`. `passedRefsOutside` in `RowPrefixReferences`' final conjunct
puts the anchor of `x` outside the activation (`anchor_outside`). The final
check `tailArgsHeld` is not needed.

The stores are compared only at that anchor. From the event's input to the
row's end, each access of the call reads an operand. Otherwise it consumes an
own-mode binding of the activation (`moved_owner`, by `consumeRejection` and
`atomicsFormed`) or writes an argument temporary (`call_access`). The
snapshots at the event's input, at the argument's operand, after the operands
and at the row's end therefore agree at every root but those bindings
(`Agree`, `agree_between`). A resolution with no referent step after its
start keeps the root it starts at (`fold_under`). One root's agreement then
carries the whole walk (`fold_congr`), the base and ordered elements of a
range included. The start is the selection of the argument's reference
variable or its root's (`startSel`). At the operand, a reference variable the
node bound earlier holds that binding's selection (`start_now`, by
`RowBinding.prefix_newest` and `written_lookup`). A parameter's entry copy is
unchanged by `RowPrefixReferences`. The selection is typed at the row's end
because the root types agree (`rootTy_agree`, by `framesDistinct` and
`atomic_ref`). The argument fold shows that the holder is valid before the
call (`holder_valid`). The node's last event is the tail call or a scope
exit, so `controlMatches` leaves no pending destination (`pending_of_step`).
Without a self-tail call `stepLeaves` gives `noPreparedRefs`
(`RowContext.noPreparedRefs_of_noTail`).

The proof uses five lemmas that were private:
`RowRun.binding_formed`, `RowRun.source_checks` and
`RowRun.event_source_checks` in `RowPrefixBindings.lean`, `final_snapshot` in
`RowPrefixReferences.lean` and `RowBinding.prefix_newest`. Their statements
are unchanged.

`rowFindings` in `Fixtures/Lowering.lean` checks the statement at every self-tail call
of a row it judges (`tailSelectionsHold`), so each `checkRebuild` run checks it.
`Fixtures/TailSelections.lean` consumes a box between two reference arguments,
`r^` and `q`, and rebinds `r` in the call's node. It runs this over a plain
reference, an empty range and a range of one element. The statement holds at
each of the three calls. A temporary written with the other entry binding
`a`, at argument 0 before the consumption or at argument 2 after it, fails
the check for each kind. It also fails realization at function 1 node 4.

On `320521d44`,
[proof run 50641525727](https://github.com/Ming-Research/Whitefoot/actions/runs/50641525727)
passed all six stages. These include the theorem table with
`RowTailSelections` proved and `StandardAxioms`, a default target of the
build. In the control commit `351a0b643`, argument 2's stale temporary was
expected to pass.
[Proof run 50641526876](https://github.com/Ming-Research/Whitefoot/actions/runs/50641526876)
failed its build there, and the only error was that expectation at
`Fixtures/TailSelections.lean:119`. The next commit restored the expectation.
Main's merge at `7066a98f6` added `Steps.withBoundWrites`, and
`steps_valid` takes it as one more case.

#### What part 4d's typed positions proved (#1573)

`OwnProofs/RowEntriesTyped.lean` proves `rowEntriesTyped_of_tails :
RowTailSelections → RowEntriesTyped`. #1572's statement is its only
premise, so `theorems.txt` keeps `RowEntriesTyped` open with a note naming
the proof. It reads the incoming frame's `rowsApartHeld`, `entriesTyped` and
`heldWellFormed` from `frameAgrees`. It takes neither `RowEntriesApart` nor
`RowEventsAgree`, no agreement of the output frame and no sequential
premise. It follows obligation 2 above as follows:

- The entry binding stays the same through the row, by
  `RowPrefixReferences`.
- Each target keeps its typed position by `RowKept.Edit.typed` at each
  edit. A write in another activation keeps the place `writesUnderRow`
  selected. On the same parameter it lies at or below a slot of that
  parameter's held value, and `rangeHeldOk` gives every such slot one
  depth. On another parameter `rowApartFrom_protected` excludes a strict
  ancestor.
- A write in this activation has another root (`ov_entry_outside`).
- For a write rooted at a state, `Cover.lean` adds `stateWriteSource`. It
  is the state counterpart of `stepWriteCover` and keeps the place a
  parameter's `writes` entry selects. When no such entry covers the write,
  it comes from a statement of the node, and `atomicSources_noLocalState`
  excludes that.
- A constant is never written (`RowKept.edit_of_advance`).
- A state root keeps its declared type because a row that reaches the state
  begins no statement (`atomicSources_noLocalState`), and such a row writes
  no statement binding of any frame (`RowShares.boundary_types`). Since
  #1636 `rootTy_kept` says so at every event boundary, not only at the row's
  end.
- A prepared argument temporary takes `RowEdit.selectionTyped` and its fit
  with no pending destination from `RowContext.tailTypingInput`. The fit
  gives the selected place a value, which makes every parent on its route
  occupied, and `RowKept.walk_field` and `walk_slot` give `typeUnder` layer
  by layer (`route_walk`). A range's elements take their type from
  `RowEdit.range_types`. A node with no self-tail call holds no prepared
  reference (`noPreparedRefs` of `stepLeaves`).

On `7119f8f9b`, [proof run 50637683422](https://github.com/Ming-Research/Whitefoot/actions/runs/50637683422)
passed all six stages. The build includes `StandardAxioms`, and the
theorem stage checks the table. After main's merge at `b6d975ec2`, the proof
uses main's `RowRun.atomic_sources` and `atomicSources_noLocalState` in place
of its own copies. The new file then has 613 lines, and the additions to
`Cover.lean` have 77. No fixture changed, and every fixture kept its
result.

### Block D's ownership after a row (#1013)

Do the program and step premises imply both clauses of `RowOwnersLive`?
In `proof/Fixtures/OwnershipCounterexamples.lean`, compare `structArm`
with `structCover`, changing only the selection of a nonexistent variant
to a destructuring of the same struct field [OWN-13]. Compare
`scalarBeforeCall` with `boxBeforeCall`, changing only the machine's
initial write to a primitive destination in the call's own row. The
return would overwrite that value [STOR-3].

Check entry agreement, run the actual row and evaluate `ownersLive` with
the control's pending destination and releases. A failed ownership check
with program premises and realization intact refutes the implication.
For the second pair also remove only the pending destination from the
check to isolate that clause. A correction must exclude the ill-formed
selection and the incorrect machine write while preserving both controls.

On `034c42a4f` (`proof` run 48994253825) both controls passed. The
two expected exclusions failed. The program premises admitted `structArm`
and all its steps realized their nodes. At node 1 the ownership check
failed, while the destructuring passed. For `boxBeforeCall` every step
realized its node. At node 0 the destination held the box and the check
failed only with that destination included. The primitive declaration
in `resultsLandDead` does not establish the shape of an earlier write
in that row, since `fitsAfter` exempts the pending destination.

The old value of an assignment is another temporary [WIN-4]. Compare
`displacedField` with the same declaration changed from `Holder` to
`u64`. If both rows realize their nodes but the latter leaves the box
in the old-value temporary without a release, a correction confined to
covered fields would miss this case.

On `4eb05944d` (`proof` run 48994615687) both declarations passed the
program and step checks. With `Holder` the ownership check passed. With
`u64` it failed, and the executed row left the first box in `$old1`
with no release there. The two earlier exclusions still failed. In
`Realizes.lean` the displacing assignment in `evAccesses` names the
old-value temporary even when `Body.placeTy` gives no type, and a
consuming selection names every covered temporary. In both cases
`evTempReleases` lists only those for which it finds a type.
These are gaps in the premises on the graph and its execution. The
fixtures do not establish that any source program has such a lowering.

On `f4e9bae52` (`proof` run 48996441877) the five exclusions failed,
including a missing struct field and a box left at a copied update's
target. The controls include a consuming arm of `Either`. It selects
variant 0's field 0, checks the payload in the temporary and requires
the control to list its release even when the payload has no release
work. Rejecting every consuming arm with a covered field on the trial
revision `7280e2e88` failed this control (`proof` run 48996438886).

The graph now requires each covered field's type and the type of
every displaced value. The assignment uses liveness after its right
side, so a whole reinitialization creates no such obligation. This also
excludes the displacement through undeclared `z` at (1, 1) in
`unresolvedWrite`, in addition to its initialization at (1, 0).
On `96d5d0258` (`proof` run 48996841692) checking the pending value
even for a nonprimitive declaration also excluded the two handle
overwrite examples at execution. Their graph already fails
`resultsLandDead`. The step's check now covers just the primitive case,
preserving the independent evidence for the graph requirement.

Can an indirect write reach the storage of a reference binding itself
[REF-1, OWN-17]? In `swapThroughCover`, the two backedges project
different fields of a pair of handles. Compare taking the referent
step before the projections with projecting from the binding directly.
For each graph, run the exchange at (0, 4) with the first write to the
selected field, then with only that write redirected to the reference
binding. The machine takes neither backedge. Check agreement on entry,
the actual handle after the write and the control's releases. If the
program and step premises both hold while `rowOwnership` fails, matching
the root of a resolved location alone cannot establish that it is
owned by a live binding.

On `a172ce96e` (`proof` run 48999326588) the earlier corrections and
their controls passed. On `7bdf1e6ee` the only failure in
[run 48999324257](https://github.com/Ming-Research/Whitefoot/actions/runs/48999324257/job/150712011412)
was the expected exclusion of `coverWritesBinding`. The program premises
held and every executed step realized its node. The frame agreed on
entry to (0, 4). The exchange left the second field's handle at
`pair`, which had held a reference to `slots`. The control owed no
release there and ownership failed. Writing the field instead restored
ownership. On the same machine row, adding the referent step to both
backedges made (0, 4) the first failure of realization. With that step
and a write to the field, the graph, execution and ownership all passed.

In `Realizes.lean`, `Ev.referentFormed` excludes an extra referent step
but allows a field projection that omits the required one. The
`slotRootTyped` check in `stepsTyped` applies only to slot paths.
The two projections then give the loop a cover anchored at the binding
itself. A cover includes its anchor [REF-1], and `accessMatches`
allows either alternative of the reference. The draft already requires
the referent step before a field [TYPE-7, REF-1]. The counterexample
concerns the model's premises on a graph and its code.

`Ev.projectionsFormed` checks the first step at node formation.
It reads each event's places, counting the implicit range, payload
and last-slot steps of a range binding, a selection through a reference
and an end take. Passing a reference argument alone adds no projection.
The graph check should reject precisely the two backedge nodes, leaving
the exchange and its execution as witnesses. Checking only the resolved
targets of writes for local ownership and liveness would miss malformed
projections on a path that no write uses.

Is a valid holder's local location live at a loop header when the location
comes from the settled summary [REF-1, REF-2, OWN-17]? `settle` stops
once a pass adds nothing. It keeps every contribution of earlier passes
(`keepHolders`), and `addBack` contributes a backedge's locations even
while the header holds the holder invalid. A pass can differ from the
last one where a judgment depends on the summaries. `payloadRejection`
asks for the variant of the resolved path when the reference names a
path and for the variant of the written place when it names a cover.
`formRef` keeps the old binding when it refuses. The hypothesis is that
an earlier pass can leave a location rooted at a binding that the last
pass holds dead at the header.

In `staleSummary` (`proof/Fixtures/OwnershipCounterexamples.lean`) the
derivation proves the variant of `q^` and not of `e.0`. In the first
pass `q` names `e.0` and both payload formations of `x` are refused.
`x` reaches the second header invalid, and its backedge brings `y`.
In the last pass `q` is the cover `e.**` and the formations pass.
`staleWrite` adds an assignment through `x^` at the start of the second
body over boxes. The patched row writes the location `y` that the
header's description holds instead of the payload. The program must be
accepted with every program premise. The patched step must realize its
node from an agreeing frame. If ownership still holds, the hypothesis is
refuted. Without the patch, ownership must hold.

On `66cae3c5b` (`proof` run 49009093134) the hypothesis held. Both
programs are accepted, meet every program premise and have no unformed
node. At node 5 the last pass holds `x` valid with a location rooted at
`y`, and `y` is not live there. The settled summary holds that location
valid. The frame agrees on entry to (0, 6), and the redirected step
realizes its node. The step leaves the box at `y` with no release owed
there, and ownership fails. The unredirected assignment keeps ownership.

So the model's analysis is not monotone across its passes, and the
settled summary keeps a location that the last pass's backedges do not
deliver. A static statement that a valid header holder's summary
locations name live bindings is false for an accepted program. It cannot
serve as the premise of `RowOwnersLive`, and no proof of monotonicity
exists to give. Correcting this changes the draft's loop rule or the
rejection behaviour of formations.

The owner chose the loop rule (item 1013's question
`stale-header-summary`, option 1). A reference whose header summary names
a binding not live at the header is invalid there [REF-1]. `enterHolders`
in `References.lean` applies it, and the Lean check reads only the
header's summary (`namesDeadLocal`). On `c2f6e9cc9`
(`proof` run 49015230881) the fixtures give the rule's effect. The
redirected `staleWrite` is refused at node 6 (REF-2). `staleSummary`
remains accepted with every program premise, and `x` is invalid at
node 5. With both variant facts the header holds `x` valid, its summary
names no `y`, and the assignment keeps ownership. The same rule makes
`coverWritesBinding` refuse the exchange at node 4, since `r`'s summary
names the cover of `pair` and no reference variable is live there. Node
formation refuses exactly its two backedge nodes, (0, 5) and (0, 6). Its
other program premises hold. With the referent step on both backedges
the program is still accepted, realizes every step and keeps ownership
at (0, 4).

Proving the binding clause found one more gap. An exchange writes into
existing storage, yet no premise typed its places. An exchange at a field
of a binding the body does not declare met every premise
(`swapUndeclared`), and no judgment reads that root's liveness. No run
holds such a binding, but only an invariant over the whole run shows it.
Ownership after a row reads only the frame the row starts from. On
`faa4907e1` (`proof` run 49015225016) the only failure was that this
fixture met `callsTyped`. `evTyped` now requires an exchange's two places
to have one type [OP-11]. On `c2f6e9cc9` (`proof` run 49015230881) the
fixture misses only `callsTyped`, and every other check passed.

The proof of `rowOwnersLive` (`OwnProofs/RowOwners.lean`) follows one
binding through the row. The concrete accesses that reach the binding
are tracked in execution order (`tracked`). Either a write reached it,
or it held release work on entry and no access took it whole. A walk
over the node's events matches these accesses with the static ones
(`walk`, `walk_prefix`). Each event leaves the binding in one of four
states: live; released by a temporary's or the closing scope exit's
release; bound as a reference, which `boundRefsHeld` excludes; or an
argument temporary (`event_step`, `writes_owned`). An access through a
valid reference resolves to a live local root by the header rule.
`LiveTargets.pass_live` proves this for every state of the settled pass,
which the walk reads. For the pending destination, a call's or a
sharing's binding that is dead before the last event holds nothing by
the same walk (`dead_quiet`). A live one has a primitive type
(`resultsLandDead`), and its value fits that type (`pendingFit`). An
update's consumed target is vacant (`vacant_run`); otherwise its type
is primitive.

Premises merged later refuse three of the witnesses above earlier than
node formation or ownership. `callsTyped` checks each step against its
base type's layout (`layoutTyped`, `1c5c8bff7`) [TYPE-2]. Realization
checks a fresh field step's parent against its declared type and
requires each access at a place its written place selects
(`accessHeld`, `RowEdit.parentFits`, `1c5c8bff7` and `4e875a83a`). A
loop head holds a rebound variable's cover with no suffix (`Loc.atHeader`,
`fedce8e93`) [REF-1]. On `8fc5fbab6`
([`proof` run 50484529935](https://github.com/Ming-Research/Whitefoot/actions/runs/50484529935))
`displacedField` declared `u64` misses `callsTyped`, its step does not
realize (0, 0), and it still has the unformed node (0, 0). On that revision,
node formation also refused the untyped covers of `structArm` and
`missingStructField`. `coverWritesBinding`'s exchange does not realize
(0, 4), since `pair` is no place `r^` selects. In `staleWrite`
with both variant facts the second header holds `x` as the cover `e.**`.
The write through `x^` then ends `q`'s validity. The formation through
`q` at node 7 is refused, and `x` comes back from the backedge invalid
after `y`'s scope exit. The analysis refuses nodes 6 and 7 (REF-2). The
control with both facts is now `staleSummary`, which has no write in the
second loop.

### Block D's part 5: the corrections of `RowInvalidationSound`'s instances (#922)

Item 922's research, on 2026-12-12, ran three programs against
`RowInvalidationSound` as part 2 stated it, before any proof. Under the
definitions as they then were, each met every premise `premisesHold` reads,
every step of its run realized its node (`firstUnrealized` was `none`) and its
run ended with status 0; after one row the frame did not agree with the state
after its node (`RowEventsAgree`'s conclusion), because the analysis held a
reference valid that the trace had ended. They are the last three sections
before "The release list before any pending release" of
`proof/Fixtures/OwnershipCounterexamples.lean`. The `proof` check ran them on
commit `5345d871e` (GitHub Actions run 48994718568, the first two) and on
commit `701a75f6a` (run 48997840151, all three), each run red only at a guard
whose expected value the research had guessed and the run's message
corrected, and ran every guard green on commit `55f375dd6` (run 48999350228),
with no correction.

| Instance | What runs | Why the statement failed | The correction |
| --- | --- | --- | --- |
| `writeCoverAnchor` | `cur` enters a loop as `&x.0` and is rebound to `&x.1`, so the head describes it by a cover anchored at `x`; `cur^ = ...` in the body. The code is patched: the write lands at `x`, not at `x.0` | `accessMatches` reads a cover by `concretizesB`, which accepts every place under the anchor, so the patched step makes its node's accesses. `mayProperPrefix` keeps `cur` across a write at its own target (equal identities, equal suffixes), and `x` is a proper prefix of `x.0` (`coverWriteCheck` gives `(true, false)`: the write is at `x`, the trace ends `cur`) | item 923's clause of realization: an access through a reference variable is at the place the variable holds when the step makes it (`accessHeld`, "What one access preserves (#923)" above), as `boundRefsHeld`, `tailArgsHeld` and `argsMatch` hold a formation and an argument; the patched step is the first that does not realize its node |
| `emptyUnderWrite` | `main` calls `f(&x, &x)`; `f`'s row is `writes(p^)` alone; `f` forms `r = &q^[0..0]` and assigns `p^`. The code is the lowering's. The derivation answers `.apart p q[0..0]`, a pair no caller compared (`apartOffRowIn` is 1) | `Query.holds` of `.apart` asks only that the selected places do not overlap, which an empty range meets in every store, so `ProvesHolds` admits the answer. `mayProperPrefix` keeps `r` by it, and the write of `x`, the range's base, ends `r` (`rangePathEnds`; `validAfter` gives `(true, false)`) | item 922's: `Query.holds` of `.apart p q` also asks that no place `p` selects covers the base of the elements `q` selects, and the reverse (`Sel.base?`), which is `rangePathRel`'s proper prefix of a range's path. The answer's ground gives it, since every caller compared the row's entries as whole paths. The answer fails at function 1's machines, so the instance misses `ProvesHolds` |
| `staleTarget` | `x` enters a loop as a range of `other`; each edge back rebinds it to `arr[0..2]` or `arr[1..3]`; the body assigns `x^[0]`, reads `y^` and forms `y = &x^[1].0` before `x` is rebound. The code is the lowering's, and the program is accepted | from the second round the head describes `x` under `arr` by a cover of identity `(8, "x")`. The edges back deliver `y` as that cover extended by `[1].0`; `y` had no location under `arr`, so `contribute` adds the location as delivered, and at the next arrival it still carries `x`'s identity, which now stands for another target. The assignment compares suffix `[0]` with `[1].0` as below one target and keeps `y`. In the third iteration `x` is `arr[1..3]` and `y` is `arr[1].0`: the write of `arr[1]` is a proper prefix of it. The findings begin `RowEventsAgree` at node 9, `FrameAgrees` at node 10 | item 922's: where the description holds no location of the delivered location's root, `contribute` adds a delivered path as it is and a delivered cover `.cover a _ _` as `.cover a tgt []`, the holder's own (`Loc.asOwn`); the model rejects the program with `REF-2 at node 10` |

The architect answered item 922's two questions for the owner on
2026-12-12. `split`, option 1: item 922 makes the shared corrections and
merges first, item 1139 then proves `RowInvalidationSound` with the case of
two references below one target identity as a premise, and item 1140 gives
the invariant what that case needs, the two beside each other. `apart-base`,
option 1: `.apart` speaks of a range's base, and the invariant gains no
conjunct. Item 923 merged meanwhile (`4cd1c7b8f`) with the clause
`writeCoverAnchor` needs, so item 922 makes the other two corrections and
restates the three sections.

`staleTarget` departed from no rule of the draft: [REF-1] joins a
contribution that is no entering shape into `R.**` and gives each rebound
header holder a distinct target identity, under which the write through `x`
and `y`'s cover are unrelated and `y` ends [REF-2]. The model's `contribute`
read "a reset can add a root" as adding the delivered location whatever it
is. Item 1141 states the case in the draft's REF-1: a static path that adds
a root keeps its shape, and a cover that adds one becomes the receiving
holder's own `R.**`, with that holder's identity at the header and an empty
suffix. The model's `contribute`, which carries that line's mark, gives both
cases, read from the definitions: on a root the description does not hold it
adds `l.asOwn tgt`, which leaves a path as delivered and makes a cover
`.cover a tgt []`, `tgt` the head and the receiving variable. A delivered
path's offsets are already the header's opaque identities, which
`Loc.atHeader` gives each rebound variable's locations before the join
("Header identities of rebound references (#1149)" below). The compiler
rejects a source of the program,
`tests/conformance/next/cases/ref2-neg-loop-new-root-stale-target.wf`, by
REF-2 at `y^` under both the active and the draft rules.

The proofs that read the two definitions are `overlapSound`'s `.apart` case,
which takes the first conjunct, and `contribute_has` and `Paths.add`, whose
new case `Stable` gives with the anchor as its own prefix (`asOwn_stable`,
`asOwn_paths`). Six runs of the `proof` check give the instances before and
after the corrections. The first passed with the guards as the research
wrote them, each of the next three runs' builds reported the errors listed
and no other, and the last two passed.

| Run | What was built | What the build reported |
| --- | --- | --- |
| 48999350228 | the branch at `55f375dd6`, before item 923 merged, with neither definition changed | every guard of the three sections as above: `firstUnrealized writeCoverAnchor` is `none`, `emptyUnderWrite`'s answer holds at every machine of function 1, and `rejectionsOf staleTarget` is `[]` |
| 49020218916 | the branch at `c2a97aebb`, with item 923 merged and neither definition changed | `firstUnrealized writeCoverAnchor` is `some "function 0 node 4"`, where the section expected `none`; `staleTarget`'s first findings are `RowEventsAgree at function 0 node 9`, then `RowInvalidationSound at function 0 node 9: y`, the finding the harness's check of the row statements now gives (`rowFindings`) |
| 49020221967 | the same with the two definitions changed and the proofs that read them repaired | `emptyUnderWrite`'s `.apart` answer holds at no machine of function 1; a check of every listed fact at every machine was too wide, since a bound listed for a function does not hold before its binding is initialized; `staleTarget` no longer meets the judged premises, since the model rejects it. `rejectionsOf staleTarget` is `["REF-2 at node 10"]`, and `y` at node 9 holds `.cover ⟨arr, []⟩ (8, "y") []` and no cover of identity `(8, "x")` |
| 49020878183 | main at `7fa195695` with the same changes, the check narrowed to `.apart` answers, a program `emptyBeside`, and one theorem left unproved on purpose | the axiom check names the unproved theorem alone, so `contribute_has`, `Paths.add` and `overlapSound` are proved as repaired; two guards of `staleKey` (`proof/Fixtures/OwnershipHeaderTesting.lean`), below |
| 49021937656 | the branch at `c90966e08` with the same two definitions and the three proofs repaired, the three sections' guards and `staleKey`'s two restated, `emptyBeside`, and the check of `.apart` answers over the accepted cases | the check passed: every guard below, the theorem table and the axiom check |
| 49529357481 | the branch at `dfeabbc0d`, which holds main at `f4f438101` with item 1113's clauses of realization (call entry, resolved arguments and reference captures at formation), with the same changes | the check passed: the same guards with the same values, the theorem table and the axiom check |

The guards after the corrections, each value different from the one the
runs before them gave (48999350228 for the three sections, 48513279561 for
`staleKey`). `firstUnrealized writeCoverAnchor` is `some "function 0 node 4"`,
by item 923's clause, and `writeThroughCover`, the same program with the
lowering's own code, still runs with status 0 and no finding.
`emptyUnderWrite`'s `.apart` answer fails at five machines of function 1, at
each of its four nodes (`apartFailing`), while `premisesHold` stays true and
every step realizes its node: the instance misses `ProvesHolds`, which no
judgment of the program decides. `rejectionsOf staleTarget` is
`["REF-2 at node 10"]`, `y` at node 9 holds `.cover ⟨arr, []⟩ (8, "y") []`
and no cover of identity `(8, "x")`, and `x` holds
`.cover ⟨arr, []⟩ (8, "x") []`. `staleKey`'s pass settled again from the
emptied inner header gives `["REF-2 at node 5"]`, and its summaries equal the
settled ones. Item 1113's clauses of realization move none of these values
(run 49529357481): `writeCoverAnchor`'s patched step is still the first that
realizes no node, at function 0 node 4, every step of `emptyUnderWrite`,
whose call passes `&x` twice, and of `emptyBeside` still realizes its node,
and `emptyUnderWrite`'s frame still fails to agree after function 1 node 1.

What else held in those runs. Every transcribed case keeps its recorded
verdict and every accepted case's run has no finding (`disagreeing`,
`unclean`). No accepted case lists an `.apart` answer that fails at a machine
whose running frame is in the answer's function (`apartUnheld`); four cases
list such answers, two each, and a guard names them (`exchangeTransfer`,
`delegatePair`, `writeThenRead` and `narrowRowDelegate`), each of two
reference parameters' places with no range step, so this shows no
regression and not that callers establish the stronger meaning, which item
494 owes. `emptyBeside` is `emptyUnderWrite` with two arrays and both
parameters in the row: it is accepted, its answer is under the row's entries
and holds at every machine, its run ends with status 0 and no finding, and
the analysis and the trace both keep the empty range across the assignment.
No other fixture's expectation changed.

`staleKey` under the changed `contribute`. Its inner loop rebinds `k` to
`&r^.key`, where `r` is the outer loop's cursor, so the inner backedge
delivers `k` as a cover of the outer head's identity for `r` with the suffix
`key`, under a root `k` did not hold at the inner head. As delivered, that
location kept `k` across the write of `r^.val`, a sibling below one target,
and the model's rejection came only from the first round's shape that the
summary keeps ("What a header's summary holds" above). Taken as `k`'s own,
it relates `k` to no target of `r`, so the write may be a proper prefix of
it: the pass settled again from the emptied inner header now gives
`REF-2 at node 5` too, and its summaries equal the settled ones. The model's
verdict on `staleKey` does not change. The outer head's identity for `r` is
not taken anew while the inner loop runs, so keeping such a location as
delivered would be sound there; it is unsound where the identity is the
header's own or an inner header's (`staleTarget`), and telling the two apart
needs the loops' nesting in the fold. The same-root case of `contribute`
already gives the holder's own cover whatever identity is delivered, and
REF-1 says each rebound header holder has a distinct target identity, so the
changed case follows it. The draft's REF-1 lets a header keep no projection
of an enclosing loop's cursor on a root its holder did not hold: such a cover
becomes the holder's own whatever identity it was delivered with (item 1141).

Read from the definitions, not run. With the corrections, one case of the
statement still has no proof from the invariant as it is written, and item
1139 takes it as a premise: a write through one reference variable, judged
against another variable's location of the same target identity by their
suffixes (`mayProperPrefix`'s case of two covers). The comparison is sound
where both are read below one target, the selection the identity's holder had
on its last arrival at the head. Conjunct 2 of the invariant says of a cover
only that the reference lies under its anchor (`locSelects`), for one
location of the variable's list, so it relates no two variables. A statement
that does needs a selection for each identity that every valid reference's
location is read below, chosen anew at each arrival at a head, where the
head's identities take what their holders hold. The store holds no such
selection once the holder is rebound, and a range holder's is a list of
elements that no place below it gives back. `EdgeKeepsAgreement` compares two
states in one store, so a selection kept by the store or given with the code
as the symbols' values are would not agree on both sides of an edge into a
head; one the invariant asserts to exist for each state does. Every other
case of the statement, two paths, a path against a cover, two covers of
different identities, a consumption, a marked take and a range's base, reads
only `OverlapSound`, the invariant's conjuncts 2, 8 and 9 and the corrected
meaning of `.apart`.

Read from the definitions, not proved: with the change a header's seed
carries no cover of that header's identity or of a header inside its loop,
since such a cover reaches an enclosing head only on a backedge, as a
contribution, and is taken there as the holder's own; item 1140's statement
rests on it.

### Block D's part 5b: which facts pass between selections (#1139)

On `b1f21fdac`, `OwnProofs/Interface.lean` asks for `RowAccess.Keeps` for
**every** `RowSelected` of a surviving holder after its last binding.
`RowCoversApart` gives the first test, `keepsTests`, at the actual access
if any pair shares an identity. It gives no test at the containing window.
The other two tests read the known path and the declared types of the
storages of a cover's slots and range base (part 6c1 above).

#### Where the direct argument stops

In `Fixtures/OwnershipCounterexamples.lean`, `slotBeforeTake` uses the loop
of `slotAfterTake`, binds a reference to slot zero through the rebound
cursor, then takes slot one through it. The
[proof run on ccd8d09fb](https://github.com/Ming-Research/Whitefoot/actions/runs/50571781781)
checked the premises, realization, exit, row findings, common identity and
both physical accesses. At the length write the results were

| actual binding | REF-2 tests | slot words kept | valid at next node |
|---|---|---|---|
| cursor at the window | yes | yes | yes |
| reference to slot zero | yes | no | no |

The second row fails `SurvivesTo`. This is consistent with [OP-10] in
`spec/next/kernel-spec.md`. The slot remains filled, but the take ends a
reference formed into that window. The test does not refute the theorem.

The [proof run on 2407a2325](https://github.com/Ming-Research/Whitefoot/actions/runs/50573294838)
also checked two **local** combinations in that store. Pair the cursor's
cover with the slot and with an empty range based at the window `q`.
Neither combination claims membership in an actual holder. Comparing
the cover with itself gives `atOrAbove` and clears `intoWindow`.
Both captures pass `locHolds` and the length write's `keepsTests`.
Both fail `readsBelow` with the identity mapped to `.one q`, fail
`slotWordsKept` and fail the REF-2 write test at `q` itself. The cursor
passes that last test and reads below the map. Thus a proof using only
the anchor and this static answer loses information. For an actual join
with two different candidates see `joinedTarget` below. For distinct
parameters see “An empty range when another parameter shortens the
window” below. Separation of element lists gives no constraint on the
base of an empty list.

#### A sufficient fact at the window

The following is a proof plan. The tests above check instances. For a
selection `y` of the surviving holder, prove `RowComparison.NoProper
(.one q) y`. In other words, `q` is no proper prefix of any target and
covers no range base, even by equality. This is exactly the target and
base test for a write at `q` (`Interface/Relations.lean`). It allows
a reference to `q` itself. There is no whole-window write in the trace.

* Every strict descendant of `q` then covers neither a target nor a
  base, by transitivity. This covers both the consumption of the last
  slot and the length write. The result binding is a separate edit.
* At the same store, two witnesses for one binding have equal `held`
  by uniqueness of `root?` and equal `targets` by `Held.targets`.
  Consequently the two inequalities transfer, including the base of an
  empty range. No equality of locations, descriptor reads or mapped
  suffixes follows. Across the take and result write, trace the lookup
  backwards with `reference_after_put` from `RowPrefixBindings.lean`.
  The take has a nonempty path and the result is an own-mode binding.
* Rebuild the protection for the requested location in the actual
  pre-access store. A known storage step starting at `.one q` puts
  every target strictly below `q` and any range base at or below `q`.
  Factor the prefix argument of `RowEdit.observe_walk` through
  `encloses_after_step` and `protected_ancestor` with the write test
  at `q`. A plain reference supplies a target and a range always supplies
  a base. This excludes that step and gives the missing length case of
  `RowEdit.classified`. With the actual binding and REF-2 protections,
  `rowEditKnown` now gives `wordsKept`. For the cover words, obtain
  `storageAt` at the length access from `fresh_measure` and the operand
  check. Apply `RowEditClass.slot_words_kept` at the typed parent
  (`storage_facts`), then restrict to its child by transitivity.
  Keep the declared-type check, as in `joinedRecord`.

#### Getting that fact once

On the separate #1403 revision `9661b8aff`
([proof run](https://github.com/Ming-Research/Whitefoot/actions/runs/50570733946)),
`RowEditShares` handles ordinary edits and `RowPopShares` states the two
edits inside the window. Both concern a mapped witness at the access.
The latter's conclusion does not expose the above two inequalities at
the window. Merely copying its `Keeps` to a different location would
skip the proof about that location's known path.

Use the first projection of the instantiated `RowSharingInduction`
(#1334) at the **start of the pop**. It supplies a witness for each
valid holder under one map. The entry map alone predates possible
bindings in the row. Obtain the window selection under that map from
the operand after the address and descriptor reads, which leave the
store unchanged. `RowRun.endTake` fixes the same window for both edits.
This uses no mapped selection after either edit. Use the projection
directly once proved, since `RowEdit.compose` projects only the other
conclusions. Its inputs on #1403 include #1530's `RowPopShares` and do
not include `RowInvalidationSound`.

Share the window comparison with #1530. For `atOrAbove`, use
`RowComparison.above` and `noProper_depth` on the coherent pair.
For a disjoint answer against `filled`, inspect the separating step.
A separation before the appended step already separates the window.
At that step [WIN-2] overlaps every index, range and page. Rule out
the exceptional measure and `next` or `free` cases on the holder's walk
from formation and the static pass, including summaries. For an
`.apart` answer use `CompareAt`'s first clause with `AtComparedCut` at
the window before `filled`, retaining a shortened cut where the judgment
used one. The last clause alone only separates the filled places.
These are obligations for the Lean proof. No window lemma with this
conclusion is assumed proved on this revision.

Using the proved boundary result costs a dependency on #1334 for the
final implication. It avoids a second induction through all earlier
bindings and edits, or changing the meaning of `RowCoversApart`.
Part 5b can develop the local transfer independently. Its public
target remains `RowCoversApart → RowInvalidationSound`. The statement
table requires a theorem of the exact unconditional type for part 5c5.

#### What main gives part 5b after #1334 (main at `ee13f5a3f`)

Main at `ee13f5a3f`, merged into this work as `cbf79b5fa`, proves the
facts the two subsections above asked for. Each is a proved Lean
declaration. Nothing in this subsection was run.

* `theorems.txt` marks `RowCoversApart`, `RowBoundaryWitnesses`,
  `RowEditShares` and `RowPopShares` proved. Part 5b does not read
  `RowCallApart`, the fourth part of `RowSharingInduction`.
* `RowShares.walk`, with `begin_obligations` and `boundaries_of`, gives
  the mapped witness in the store before every access of an event, for
  a holder that `Passes` it. `carried_of_survives` derives `Carried` from
  `SurvivesTo`, but only for an access at a cover location.
* `RowPop.window_noProper_selected` gives `NoProper (.one q) y` for a
  selection `y` with the targets and base of **any** `RowSelected`
  witness, at either window edit of an end take. `known_storage_excluded`
  then excludes a known storage step at `q`. The window fact asked for
  above is therefore proved once, by #1530, and part 5b only reads it.
* `RowEditAccess.Case.apart` gives the access's REF-2 facts (`Apart`:
  no proper prefix of a target, no cover of a base, no cover of a target
  by a plain consumption). They name only the held targets and base, so
  they hold for every witness of the binding. `place_cases`,
  `typed_bindings_kept` and `slot_words_kept` take a witness's `Known`
  part or no witness at all.

What remains is composition, plus three cases the induction leaves out.
1. A holder that a path-location access does not `Carry`, because its
   event binds references. The binding is before the access in the event,
   so the access is a later name's whole-binding write. This happens only
   in `selectRef`.
2. The atomic begin's binder write.
3. Rebuilding `wordsKept` per location with `RowEdit.rowEditKnown`.

With `RowCoversApart` proved, the unconditional `RowInvalidationSound`
follows. The ledger entry can then be marked proved.

### Block D's part 5c: what a target identity stands for (#1140)

Item 1140's research, of 2026-12-15. Its checks are
`proof/Fixtures/OwnershipTargets.lean`, which the `proof` check ran on
commit `a3729ae86`
([run 49543882337](https://github.com/Ming-Research/Whitefoot/actions/runs/49543882337))
and, with the programs' counts and `ringCall`, on `fc9bc2f81`
([run 49592256526](https://github.com/Ming-Research/Whitefoot/actions/runs/49592256526));
the values below are those two runs', and every guard of the file passes on
`8213cfa4e`
([run 49594283379](https://github.com/Ming-Research/Whitefoot/actions/runs/49594283379)).
Nothing here is proved in Lean; what is a proposal says so.

The fact tried. Beside a run, the fixture keeps for each activation a map from
target identities to selections (`Tgts`): when a frame arrives at a loop head,
each identity of that head takes what its reference variable holds then
(`arriveAt`), and nothing else changes the map. The fact asks, at every frame
of every machine, that each reference variable the state holds valid have one
location that selects its reference (`locHolds`) and that, where it is a
cover, gives exactly the reference by its suffix's steps from what its
identity stands for (`readsBelow`), each subscript below and each range's end
at most the `len` it steps from (`suffixBounded`). Two reference variables
that both read below one identity are then two paths from one selection, which
is what the comparison of their suffixes needs.

It must name one location. `joinedTarget` joins `y = &arr[2].0` with
`y = &x^[1].0`, `x` a cover of `arr`: after the first, at nodes 11, 12 and 13,
`y`'s cover of `x`'s identity selects its reference, since `arr[2].0` lies
under the anchor, and does not read below `x`'s target, where `x^[1].0` is
`arr[1].0`; its path does. A fact asked of every location that selects the
reference is false there.

The static fact the head's case rests on, checked and not proved
(`identityFaults`): over the transcribed cases and the 22 programs of
`cursorPrograms`, a settled state at node `j` holds no identity of a head
after `j`, and on entry to a head the head's own identities are held by their
own variables with no suffix. So a head can take its identities anew without
changing what any other location reads below.

What the runs gave. No accepted case of the transcribed corpus reaches a frame
with a reference variable that reads below a target identity, so those runs
say nothing of the fact. The sixteen programs of `runPrograms` are each
accepted, realized throughout and ended with status 0, with no statement of
the harness failing, and in each the fact holds at every frame of every
machine, no suffix step is past a length, and no two locations of one identity
that the judgment keeps apart select overlapping places. Six of them reach
such a reference variable; the counts are of frames at which one reads below
an identity, and of ordered pairs of variables that read below one identity,
the case part 5b takes as a premise:

| Program | Reads below an identity | Pairs of one identity |
| --- | --- | --- |
| `writeThroughCover` | 7 | 0 |
| `freshTarget` | 39 | 20 |
| `joinedTarget` | 27 | 6 |
| `ringWithin` | 17 | 8 |
| `ringCall` | 25 | 16 |
| `resliced` | 5 | 0 |

`ringCall` is `ringWithin` with a call between the formation of `y` and the
assignment: 8 of its 16 pairs are at the call's resume node, which its frame
is at in four machines, two ordered pairs in each; the node runs once, so in
the others the frame waits there while the callee writes through its own
reference parameter (read from the count, not from the machines). The other
ten programs, those of `OwnershipTesting.lean` with calls among them, reach
no such reference variable, so no program here has a waiting frame whose
suffix walks a storage the callee writes.

A subscript past a ring's length, below a cover. `ringLoop formed written`
rebinds `x` between two rings of two slots, forms `y = &x^[formed].0`, assigns
`x^[written]` and reads `y^`, with the derivation's answer that the two
subscripts differ. With the assignment at subscript 2 (`ringPastLen`) or the
formation at subscript 2 (`ringFormedPastLen`), the ring's capacity, the slot
is slot 0, the other subscript's. Each program is accepted and meets every
premise, every step realizes its node and the run ends with status 0; the
analysis keeps `y` across the assignment, by the suffixes, and the trace ends
it: `RowInvalidationSound` fails at function 0 node 7 for `y`, the run's first
finding with `RowEventsAgree` at that node. Read from the definitions:
`Loc.boundedAt` reads a location's known prefix, a cover's anchor, so no
premise bounds a subscript in a cover's suffix; `accessHeld` and
`resolveFormation` take the steps written below a reference variable by
`selStep`, which maps a ring's offset past its length to a slot, and
`formationStep` bounds only a range formed again below a range's elements. The
fact above holds at every frame of `ringPastLen`'s run (a reference variable
reads below a cover's identity 17 times, two do 8 times), so the invariant
does not exclude the instance: the bound is owed by the access.
`unboundedSteps` is that bound as a check of a step, each step written below a
reference variable taken from what the variable holds then and bounded by the
`len` it steps from; it fails at `ringPastLen`'s node 7 and at no step of an
accepted case or of `runPrograms`. Asked of every written step of an access,
below a reference variable or not, it fails at no step of them either.
`ringFormedPastLen`'s access is bounded and its formation is not: the fact's
suffix bound fails for `y` at nodes 7 to 10.

Proposed by the research, and made by part 5c1 (below): `accessHeld` takes
each written step of an access only where it is bounded so, and a formation
likewise, as `Loc.boundedAt` asks of a path's steps [OP-4, REF-4]. The branch
of item 927 at `217b5dfac`, not merged, has that bound for a formation's
subscript and range steps (`formationStep`), and leaves `accessHeld` with
`selStep`. It changes definitions parts 5b and 6b prove against, so it is the
first part of the split item 1140's question `split` put to the owner.

Proposed, read from the definitions. The map cannot be a clause of the
boolean `frameAgrees`: `EdgeKeepsAgreement` holds its two states in one store,
and the map differs across an edge into a head. The fact is a predicate
beside `frameAgrees` with the map quantified in each frame, kept by the same
induction as `AllAgree`; whether the blocks' statements conclude it with
their frames' agreement or item 1140 proves it kept by statements of its own
is item 1140's question `placement`.

Within a row, `accessHeld` resolves the written place in the store just
before the access (`x.before` in `RowAccess.Matched`), accounting for earlier
reference bindings in the row (`boundSoFar`). Only a reference parameter's
static root takes its binding from the step's entry store (`formationStore`).
Even for that root, `formationStep` reads descriptor words and checks bounds
in `x.before`. A formation uses the store at the start of its event
(`captureSelection`).

The variable an access is written through need not be valid after the node.
The proposed row proof therefore follows every reference variable valid so
far, from the fact on entry through the row's formations.
`RowAccess.SurvivesTo` covers a holder valid at an event boundary at or after
the access, with no binding of it in between. For a cover, `Loc.readsBelow`
requires the suffix to select the held reference from the mapped target in
the current store (`stepsFrom`). To carry that fact from `x.before` to
`x.after` for a reference the access keeps, the proof still needs to show
that the access leaves the descriptor words the suffix reads unchanged.
`wordsKept` covers the known prefix, which for a cover ends at its anchor.
The suffix needs its own preservation argument along the lines of part 6b.

To establish part 5b's premise (`RowCoversApart`) for two covers of one
identity, the proposed proof uses the fact at the access for both the
holder and the variable written through. It can then compare two bounded
walks from one selection (`SuffixJudgmentSound`, using the lemmas for one
step in `OwnProofs/Overlap.lean`). An edge needs the static fact above.
A frame that waits needs the callee's writes to leave the descriptor words
its suffixes read unchanged.

The same case at a call. Read on item 930's branch at `10020f87e`, not merged:
the lemma that gives a caller's protection of its valid references at a call
(`waitsForCall` in `OwnProofs/CallSteps.lean`) takes as a hypothesis that,
for each location of a reference variable that selects its reference
(`locHolds`), the judgment's answer for that location against an argument's
location gives the machine's places apart, and nothing on that branch supplies
it yet. For two covers of one target identity that is the case above. It is
asked there of each location alone, and `joinedTarget` has a location that
selects a reference and reads below no target, of which the comparison of
suffixes says nothing; no run here tried that hypothesis. From the judgment's
answers for all of a reference variable's locations the places apart follow
as at an access, through the location that reads below its target. So the
fact is needed where a call's argument is judged against the caller's
references, as well as at a row's accesses.

#### What part 5c1 made

Item 1140 is part 5c1 of five (its question `split`, option 1, answered by
the architect for the owner), and the fact is a second invariant beside the
frame invariant (question `placement`, option 1, answered by the owner). It
proves no long statement.

The access bound. `formationStep` takes a subscript from one place only
below the `len` word of the storage it steps from, and a range's end from one
place or from a range's elements only at most its `len` (`Sel.len?`), the text
of item 927's branch at `217b5dfac`; `accessHeld` resolves the place an
access writes by `formationStep` in place of `selStep`. Before it,
`runVerdict` of `ringPastLen` and of `ringFormedPastLen` was
`([], [], none, some 0)`: accepted, every premise met, every step realizing
its node, while `RowInvalidationSound` failed at node 7 (runs 49543882337 and
49594283379 above). After it, on commit `bcb7f179c`
([run 49617725171](https://github.com/Ming-Research/Whitefoot/actions/runs/49617725171)),
`ringPastLen`'s first unrealized step is its assignment, `function 0 node 7`,
and `ringFormedPastLen`'s its formation, `function 0 node 6: what it
leaves`; every accepted case, every guard of the other fixtures and the
seventeen run programs are as they were, so no other program takes a
subscript or a range's end past a length. The fixture's own bound check
(`unboundedSteps`) went with it: the realization asks the bound.

The second invariant, in `OwnProofs/Interface.lean`. A frame's `TargetMap`
gives what each target identity stands for; `Loc.readsBelow` asks of a
cover that its suffix's steps from that selection, each taken as a formation
takes it (`stepsFrom`), give the reference; `targetsShared` asks of every
reference variable the state holds valid one location that selects its
reference (`locHolds`) and reads below its target; `Realized.SharesAt` asks
of a frame a map under which its state on entry reads so, and
`Realized.AllShare` asks it of every frame of every strand while the
execution has not ended. `Realized.StepFrom` holds it at the step's machine
as its last conjunct, `RowContext` holds the running frame's map
(`shares`), and `RowEventsAgreeShared`, which block D's parts prove through
`rowEventsAgree_of_obligations`, takes it; the goto and creation derivations
take `RowEventsAgreeShared` with the map from `StepFrom`, and
`rowEventsAgree_of_shared` gives `RowEventsAgree`, which the release block
reads, at reached machines. `allAgree_of_reached` proves both invariants
from the eleven obligations of each, the host's steps' among them
(`HostStepsAgree` and `HostStepsShare`, both proved in
`OwnProofs/Calls.lean` by part L6, #494: the host produces nothing in a
realized run, and the second invariant asks nothing once it has terminated
the execution); the release block and every `…Agrees` statement are
unchanged. Part 5c5 has nine obligations, not seven: main
gained the obligations of a step that starts or joins a strand while this
work was written (#1221), and the second invariant has one of each
(`StartStepShares`, `JoinStepShares`).

The statements part 5c1 left open in `theorems.txt` under each part were
`TargetIdentitiesOwn`, `EdgeKeepsSharing` and `StartShares` (5c2),
`SuffixJudgmentSound` (5c3), `SharedTargetsApart`, `RowKeepsSharing` and
`RowCoversApart` (5c4), and `OwedStepShares` to `JoinStepShares` (5c5).
`RowCoversApart` is `RowInvalidationSound`'s conclusion's REF-2 tests where
the access's static access and the holder have covers of one identity
(`RowAccess.SharesCover`), the premise item 1139 takes. `SharedTargetsApart`
speaks of a written place resolved in the frame's store through a reference
variable the state holds valid, judged by its locations in that state
(`resolve`); a call's argument extended by a path of the callee's row is
such a place where that path's steps, taken by `formationStep`, give the
places of `.below` of the row's path, which is inferred for field and payload
steps and which item 930's proof of its call hypothesis confirms. A first draft, never merged, spoke of any list of locations
and a selection one of them reads to under the map; its premises admit a
counterexample, read from the definitions and not run: a cover of an
identity no valid reference variable reads below, with an anchor apart from
the variable's path, so that the judgment answers no, reads under the map to
whatever the map gives that identity, a proper prefix of the variable's
place among them. `SuffixJudgmentSound` takes the judgment's answers as
holding in the store. Part 5c3 checked which of those answers concern the
anchor or the empty binding and what the walk needs at its actual start.

The checks, in `Fixtures/OwnershipTargets.lean`, judge with the model's
definitions: `targetsShared` at every frame of every machine, and three
statements at the steps a run takes, `EdgeKeepsSharing` at each edge,
`RowKeepsSharing` at each row that realizes its node and agrees on entry,
and `SharedTargetsApart` at each place a row's node writes or reads through
a reference variable and each reference argument it passes, resolved in the
store the step starts from. In run
49617725171 none fails in an accepted case or in the seventeen run programs,
`ringArgument` among them: `ringCall` with the call passing `&x^[1]`, which
the callee assigns while the caller's frame waits at node 9 holding `x` and
`y = &x^[0].0`, two covers of one identity (8 ordered pairs there, 25 frames
reading below an identity and 16 pairs over the run, as `ringCall`). Where a
frame arriving at a head keeps what its map had (`renew := false`), the
check of the invariant fails in `freshTarget` first at `function 0 node 8:
x`, and the check of an edge at `function 0 node 14 to 8`, the backedge after
`x` is rebound: the checks see a map that is not taken anew.
`SuffixJudgmentSound`, `TargetIdentitiesOwn` (beside `identityFaults`) and
`RowCoversApart` (beside `RowInvalidationSound`'s check in `rowFindings`)
had no check of their own in part 5c1.

#### What part 5c2 proved

In `OwnProofs/TargetIdentities.lean`, `targetIdentitiesOwn` follows from
`TargetIdentities.pass_ids` for any summary table. Forward predecessors
carry only earlier identities. For a variable the loop may rebind,
`Holder.atHeader` gives every entering cover this head's number, the
holder's name and an empty suffix. When `enterHolders` adds a cover from a
summary, `contribute` does the same, even for a new root. Events may extend
the suffix or copy the identity but keep the bound on its number.

Block E's `Joins.Retains k y x` now needs a predicate stable under shortening
at just `(k, x.name)` (`StableAt`). In `edgeKeepsSharing`,
`Joins.Transfer.shares` takes this head's selections anew. For a variable
the loop may rebind, any witness from `Transfer.agrees` at the arrival
valuation works. A path needs no map and every cover reads the variable's
selection in zero steps. For other variables the transfer retains the
particular witness that read below the old map, up to shortening.
`CapturesCarried` preserves both its anchor's symbols (`locHolds_congr`)
and its suffix's (`TargetIdentities.stepsFrom_congr`), including the
values used in the bounds checks.
`startShares` uses the empty entry state of the parameterless start.

For part 5c5's self transfer, `Joins.entry_transfer` gives
`Transfer 0 ((entryState b).atHeader 0 (reboundAt b 0)) a`.
`Transfer.shares` takes `Joins.entry_good`, the second conclusion of
`TargetIdentities.analysis_input` at node zero, `CapturesCarried` and
agreement and sharing for the parameter bindings in the new store.

#### What part 5c3 found

Item 1237 tested the three conclusions of `SuffixJudgmentSound` in
`Fixtures/SuffixCounterexamples.lean`. Each witness used `Query.holds`
itself for the judgment's answers. These are counterexamples to a statement
over selections, stores and type cells. No accepted source program is
known to exhibit them.

**Separation.** On `d78e059d9`
([run 49638035997](https://github.com/Ming-Research/Whitefoot/actions/runs/49638035997))
Lean proved the negation of the original statement three ways. In each
case two suffixes judged disjoint selected the same slot.

| Witness | Missing fact | Where the corrected statement gets it |
| --- | --- | --- |
| Indices 0 and 1 in a captured list containing slot 0 twice | The anchor's steps can satisfy `elemsDistinct` whatever the target map holds. | `Sel.wellFormed` requires distinct slots of the base, as for a stored range. `Loc.readsBelow` carries this fact in the second invariant. |
| Segments 0 and 1 both with extent [0, 1) | The two extents fit the total and survive slot edits. | `LawfulCells` requires the earlier segment to end at or before the later one starts [OP-13]. Empty segments can share a boundary. |
| Ordinary indices 0 and 2 in a run of three segments over two elements | Both indices are below the segment count, but the slot map wraps at two. | Paths and suffixes use `Sel.lenShaped` for index, range, page and window part steps. A segment step from one place requires a shaped run of segments. |

The fixture keeps the actual selections and disjoint answers and checks
the failed premise in each case. In L3, `extent_ordered` follows by
removing one length from the common list and shifting both extents by that
length. In `TypeProof/Cells.lean`, `checkedExtent_ordered` gives the new
clause for `rowCells` and `actualCells`. The row proof from item 1069
discharges it with the same length reader and retains its two premises,
`SlotMapInjective` and `ExtentBounds`. Their composition belongs to L3.

At a loop head, `TargetIdentities.reads_renewed` gets the well-formedness
of a newly captured range from `heldWellFormed` in the frame before the
edge. An older identity keeps the same selection and its proof through
`ReadsAway.carried`. The statement of `EdgeKeepsSharing` stays the same.

Observation O4327 also asked about `partIndex` and `partRange`. A length
query can concern the anchor or even the binding named `""`. In
`0028904ac` ([run 49650460801](https://github.com/Ming-Research/Whitefoot/actions/runs/49650460801))
that binding holds a window of length one and `partIndex` separates its
append slot from index 0. The proof gets each bound from `formationStep`
at the selection actually reached. The window part cases of `ov_sep`
therefore need no length fact about the anchor or the empty binding.

**Ancestry.** On `1de07584f`
([run 49648518403](https://github.com/Ming-Research/Whitefoot/actions/runs/49648518403))
Lean proved three more negations. The logical level count in the prefix
tests can miss an equal place, a proper ancestor or a range base.

* From a captured range, index 0 selects a slot the empty suffix already
  selects. A re-slice to [0, 1) followed by index 0 has the same effect.
* From a window, the field at `Layout.slots` adds one machine path
  component and an index adds two. Both count as one logical level.
* A binding can hold an empty range based at itself. The empty suffix
  selects the base and a referent step reaches the range at logical level
  zero. REF-2 protects the base even when the range has no elements.

On `35a8c3418` ([run 49651895476](https://github.com/Ming-Research/Whitefoot/actions/runs/49651895476))
the four guards asking for possible ancestry failed, including the re-slice.
The controls also check a field below the slot, the reverse comparison,
equal depth after re-slicing and a disjoint empty subrange that keeps its
base.
On `6b0f7ac9b` ([run 49656156783](https://github.com/Ming-Research/Whitefoot/actions/runs/49656156783))
the four guards, the controls and the proof of all three conclusions passed.

For covers of one identity, both prefix tests retain every positive
answer (`ov_suffix_preserves`). If logical levels would rule out the
comparison, `suffixMayReach` also compares machine path lengths from
each possible common start, one place or captured elements. Selecting
among existing elements adds no components. A remaining referent step
can switch roots, so only a separating answer can exclude ancestry
there. This finite check can report more possible ancestors. It leaves
the path and different-identity cases and the overlap judgment unchanged.

**Proof.** `ov_stepsFrom` supplies the same step bounds as the path proof
to `ov_walkFrom`, which starts from any common selection. A segment step
now enters `OkO`. Ordered extents and injectivity below the element total
separate different segments. Equal segment indices select the same range.
After a separating pair, `ov_apart_tails` also protects the right range's
base through any further steps. In `ov_prefixWalkFrom`, a separation
against a prefix cut persists on the full walk. Otherwise
`ov_suffixDepth` relates the computed depth to each selected place,
counting a range at two components below its base even when empty.
Both walks take the start and judgment base separately, so part 5b can
reuse the walk lemmas where its path hypotheses supply their premises.

#### What a row has to carry (#1236)

Can the three statements of part 5c4 use the same comparison as part
5c3? The following are executable checks in
[`OwnershipTargets.lean`](../../../proof/Fixtures/OwnershipTargets.lean) at
`7df4174f6` ([proof run 49687213853](https://github.com/Ming-Research/Whitefoot/actions/runs/49687213853)).
They check particular inputs and runs of the draft model. They do not
construct a Lean proof of the universally quantified `RealizesProgram`
or exhibit a source program accepted by the compiler.

**The inputs of the comparison.** `SharedTargetsApart` takes the point
and static state from the run but quantifies separately over the written
place, store and holes. `prefixProbe` checks the given frame agreement,
map, answers, validity through the written place, successful formation and
the held reference. It requires nonempty sets of locations on both sides.
Each row below asks about every pair of locations and then about the
actual machine places.

| Instance and written place | Passes both layout and step typing | Judgment rules out proper ancestry | Machine finds a proper ancestor |
| --- | --- | --- | --- |
| `heldIndex`, node 2, field at `Layout.slots` | no | yes | yes |
| Same frame, array index 1 | yes | yes | no |
| Same frame, array itself | yes | no | yes |
| `ringWithin`, node 7, index 1 through the cursor, capacity 2 | yes | yes | no |
| Same comparison, capacity 1 | yes | yes | yes |

The array's slots field and an element index each count as one logical
level. Only the index descends twice in machine storage. The field is
an input to the statement that the array's layout does not admit. The
ring comparison has the same hole at the ring in both stores. Changing
only the capacity leaves the length at two and maps index 1 to slot 0.
Both indices pass their length checks. The unchanged map, trace and
typed positions therefore do not supply the missing shape. The modified
store is a local input, with no claim that the run reached it.

**Inside the row.** `middleRing` installs a ring of length two through
the cursor, forms a reference to a field of element 0, writes element 1,
reads through the reference and replaces the ring. Both runs passed the
program checks and returned status 0. The installation
overwrites the cursor's referent, so the formation that follows it in the same
row is OP-4's rejection: the model has no fact about the length the overwrite
gives. The installation is a row of its own (node 6, ending with its scope
exit, which releases the ring it displaces) and the formation, the
write, the read and the replacement are the next row (node 7). The capacity 2
run realizes every step. In the capacity 1 run the installation row is the
first step that does not realize its node: it leaves a ring whose capacity is
below its length, which is not a ring of its type (`function 0 node 6: what it
leaves`).

| Capacity installed at node 6 | `lenShaped` before the read | Valid in the analysis | Valid in the trace |
| --- | --- | --- | --- |
| 2 | yes | yes | yes |
| 1 | no | yes | no |

The last replacement ends the reference in both cases. This tests the
proposed induction over holders valid so far. It does **not** refute
`RowCoversApart`: its `SurvivesTo` does cover a holder valid at the boundary
before the replacement, but the statement speaks of rows of realized steps,
and the capacity 1 run's installation is not one. Checking only
the input and output shapes misses this difference. A check at the
selection must distinguish a bad capacity from a temporary hole in a
different slot.

**One witness after a join.** `joinedSegment` gives a variable a direct
path on one arm and a cover through a cursor on the other. Both executions
take the direct arm. Node 7 forms a reference to segment 0. The fixture
supplies the machine row for the segment selection, as in `SegmentCall`
below, and uses its fixed table with boundaries 0, 1, 2. The judgment,
program premises, trace and ordinary run checks passed on both inputs.

| Direct arm selects | Exact path selects | Exact path bounded | Cover holds | Cover reads below its identity | Rows losing the common witness |
| --- | --- | --- | --- | --- | --- |
| First run of segments | yes | no | yes | yes | none |
| Second run of segments | yes | no | yes | no | function 0 node 7 |

The cursor points into the first run. Its anchor encloses both runs.
`boundedIn` returns false at every segment step of the known path, while
the cover's segment is in its suffix. In the second execution no one
location supplies both tests of `targetsShared`. The existing frame test
accepts the cover. Requiring just some location for each test separately
would lose the connection between the two walks. Refusing segment
suffixes too would lose the fixed-boundary call in “A segment selected
after a loop summary” below. [TYPE-12, OP-4, REF-4] distinguish the
segment index bound against the count from its extent within the total.

**Proof dependencies inferred from the definitions.** `RowAccess.SharesCover`
only says that *some* pair has a common identity. The actual witnesses may
be paths or a path and a cover. The same issue occurs at a call. In the
unmerged call proof at `10020f87e`, `waitsForCall` picks one location for
the argument and one for the holder before asking for protection. Its
`survivesEvent` supplies the comparison for all pairs. Keep that
quantification until the actual selections are known. A call needs the
state before the last event, the argument binding and the appended row
steps. It also needs the case of a primitive write for which the analysis
asks no prefix question.

The proposed row proof proceeds forward. At an event boundary keep one
location per valid holder, with both the known path or anchor and the
walk from the map. A binding extends that witness from the event's
snapshot. For a cover this is `List.foldl_append` on `stepsFrom`, with the
same base and ordered elements. A write needs the actual operand at its
access, including the row's earlier bindings. For a surviving witness
keep the descriptor words read on **both** walks, and use
`LawfulCells.segmentExtent_setAt` for a change under a segment's slots.
The machine and static event indices must be related even when an event
has no access or has several. `RowPrefix.storeBefore` and
`RowAccess.matched` give the store and the decomposition for one access.

Take the comparison lemmas for paths and mixed pairs below the induction,
beside `SuffixJudgmentSound`. Use them to establish the tests at the
current access, then advance the witnesses. The output map and the tests
for holders surviving the row are projections of this induction.
Calling `RowInvalidationSound` to advance it would use the very
`RowCoversApart` that the induction is to supply. `ProvesHolds` supplies
answers at row entry. A comparison in a later store may reuse arithmetic
answers on the same valuation, but a store-dependent `.apart` answer
needs a justification at its use.

#### An empty range when another parameter shortens the window (#1236)

Starting from `emptyUnderWrite`, `emptyAtTake` in
`Fixtures/OwnershipTargets.lean` forms `r = &q^[1..1]` at length 1 and
takes the last element through `p` at function 1, node 1. The callee
returns in that node. Its answer about the length at formation need
never hold at a later node. The [proof run on
`f9e2dd388`](https://github.com/Ming-Research/Whitefoot/actions/runs/49694186462/job/153075185925)
checked all three executions on the definitions before the correction.
Each passed the program, trace, listed-answer and incoming frame checks,
had no unrealized step and returned 0. Sharing held at entry in all
three. The take changed the length at `p` from 1 to 0 and left the
empty list and base in `r` unchanged.

| Arguments and answer for `q[1..1]` against `p.filled` | Answers off the row | Analysis keeps `r` | Bound after take | `targetsShared` after take |
| --- | ---: | --- | --- | --- |
| Same window, yes | 1 | yes | no | no |
| Same window, omit just that answer | 0 | no | no | yes |
| Different windows, yes, both entries compared | 0 | yes | yes | yes |

Only the first run reports `RowKeepsSharing` at function 1, node 1.
In the second, invalidation removes the obligation for `r`. In the
third, the caller compares `writes(p^)` with `reads(q^)` and the bound on
`q` still holds. These are checks on the executions and the listed
answers. They do not prove the quantified run premises.

The old `Query.holds` test of that pair is true before the take in
**all three** runs, even where the answer is absent. No element of the
empty range can overlap a slot, and the filled slot does not cover the
range base. Repeating the test immediately before the take would admit
the same answer. Yet [WIN-2] makes every range of that window overlap
its filled part. The write of `len` destroys the bound [REF-4, OP-10].
`apartOffRowIn` diagnoses the missing comparison on the first run.
The caller has only `writes(p^)` to check there. Neither `refArgsApart`
nor the old `ProvesHolds` requires a comparison against an unlisted
`q`. The failure is in what L4 allows as an answer, with no evidence
here of a source program receiving it from the derivation.

#### The shared conditions for the row proofs (5c4a)

The examples above exercise the earlier definitions. On `fa05254aa`
the [proof job](https://github.com/Ming-Research/Whitefoot/actions/runs/49697694752/job/153086974021)
ran the new expectations against those definitions. The two indices
in `SuffixCounterexamples` still replayed on segmented storage.
`OwnershipTargets` found the missed ancestry, accepted the shorter
capacity, rejected the direct segment at the join and failed to
distinguish valid segment indices from invalid extents. Reversed
slices still formed. The run checker reported no unsupported answers
even on the shared window.

The [proof job on `5f7c9ca3d`](https://github.com/Ming-Research/Whitefoot/actions/runs/49707785511/job/153120591705)
passed with the shared conditions. Both `joinedSegment` inputs have
one location meeting both tests at node 7. The short ring fails at
the first selection after installation, while a hole in another slot
leaves the selection usable. In `emptyAtTake` the unsupported answer
fails at both running nodes. Removing it ends the holder. With distinct
windows and the compared entries, the holder keeps its bound. These
guards check finite inputs. The general statements for 5c4b through
5c4e in `OwnProofs/Interface.lean` were open at that revision.

**One step.** The segment offset cell of [TYPE-12] requires `i < len`.
This is the same `.ltLen` question that `boundedIn` asks for an element
index. What the selection does with the answer differs [OP-4, REF-4].
In a run made from lengths `[3]`, segment 0 ends at 3 although the count
is 1. In a run made from `[0, 2, 0]`, segment 2 has extent `[2, 2)`
although the count exceeds the total. These expected results follow
from [OP-13] and `L3.extent` in `TypeCells.lean`.
An extent returned by a cell must have ordered endpoints within the
element total. The check on the index is needed even for a cell returning
an in-bounds extent at the first index past the count.

`Sel.stepShaped` tests the selection before each step in formation,
access matching and replay. `Sel.stepBound` reads the concrete bound
in formation and replay. `boundedIn` asks the corresponding question
at each prefix in `Loc.boundedAt`. On a single storage place, a step
using length for slot offsets requires a non-segmented storage and
length at most capacity. On captured elements, lookup and re-slicing
use their own length. Value fit checks occupancy. Repeating that test
on every step would include an unrelated slot during an edit. The
overlap walk and the wrapping counterexample retain raw `selStep`.

The proof consequence is local. In `OwnProofs/Overlap.lean`,
`ov_apart_segments` takes the two step facts available in `ov_sep`
and `ov_walkFrom`. Each supplies its own extent bound.
In `OwnProofs/OccupiedSlots.lean`, `advance` has a successful step and
`FitsIfPresent`. The step gives the owned run, so the fit supplies full
shape there. The extent bound and `filledEnd` then give the premise of
`range_elements` even for a segment followed by an element index.

**Which store supplies the answers?** In `OwnProofs/Overlap.lean`, the
uses of the answer premise in `ov_sep` reduce to `ov_holds_ne`,
`ov_holds_lt` and `ov_holds_le`. All three read only the valuation.
The window part comparisons get the actual bounds from the two steps,
as in part 5c3 above. The entry store is independent of the selection store
in `ov_walkFrom`, `ov_prefixWalkFrom` and `SuffixJudgmentAtAccess`.
`SuffixJudgmentSound` specializes the latter to one store. The different-root
branch of `judge` can use `.apart`, which reads both selections. That answer still needs proof
in the store of the comparison, including at a cut of the paths.

**Which comparison protects a window bound?** On the L4 side,
`RealizesProgram` now requires `apartGround` at a running node.
`ProvesHolds` still checks the paths asked about. For two different
reference parameters, `entryCovers` identifies a pair of covering
entries in the body's row, at least one a write. `coveringPathsApart`
requires both paths to select and checks `Query.holds` on that pair
at node entry. This needs neither an extra answer in the fixture nor
a new conjunct of `frameAgrees`.
`rowsApartHeld` alone checks pairs of places, of which an empty range
has none. A general ban on equal range bases would also lose disjoint
slices of one array [OWN-7].

The concurrent walk proof from #1224 uses an arbitrary answer function.
`answersGroundedAt` supplies its covering comparisons at the machines
that pass the walk's test. In `firstAtomic_realizes` the answer function
is constantly false, so the theorem still has no extra hypothesis.

In `emptyAtTake` the required pair is `q` and `p`. The first run has
no entry for `q` and the two whole windows coincide. Dropping the
unsupported answer gives the second run. The third has both entries,
and the two windows are the distinct bindings `y` and `x`.
`refArgsApart` compares the substituted entries [EFF-5]. This use of
the row is specific to L4's `RowStep`, cut before positions and window
parts. In L6, `rowApart` in `Calls.lean` also
accounts for a written path beside a constant and for requirement reads
in `comparedCovers`. Preserve the constant case [CONST-2] and keep the
full L6 comparison, including its contract footprint, at that boundary.

At the actual cut that
`judge` uses, 5c4c supplies the two covering selections through
`RowComparisons` and the window through `RowContext.endTake`.
`AtComparedCut` allows the filled part to extend that window by one
step, so the comparison in `CompareAt` applies to the window itself.
A row path derives its places from the parameter's
entry binding by field, payload and measure steps alone. Their addresses
survive the prefix under the entry-root convention of `formationStore`.
Follow the checked walks in the current store, using `enclose_prefix`
for resolved extensions. In particular, the row path covering
`p.filled` ends at or above the window. Thus 5c4b can separate the
window itself from the holder's places and range base in this branch.
**Comparison at one access (5c4b).** In
[`RowComparison.lean`](../../../proof/Whitefoot/OwnProofs/RowComparison.lean),
`rowComparisonSound` transfers the covering pair's answer to the two
selections. At a common root or target, `ov_besideFrom` protects both
range bases from one ordered judgment. Reversing an arithmetic question
would need an answer the state need not give. The filled step [WIN-2]
extends a selection just as a written projection does. When the holder
is at or above the window, depth alone excludes coverage by a filled slot.

`sharedTargetsApart` uses the same comparison in one store. Each holder
contributes one candidate that both encloses the selection and agrees
with the target map. The operand's written steps extend that candidate,
so the static premise over every pair applies to the two witnesses.
The correspondence, edit and row induction statements remain separate.

In 5c4d a selection that reads this window's length on the way into its
slots has a descendant target or a range base at or below the window.
This applies both to the known walk and to the walk from the map.
Re-slicing captured elements reads their captured length. Link the
consumption of `last` to the later write of `len` in that same event.
`RowEditShares` takes the local comparison and access facts. Its
conclusion protects each descriptor read before replay, including when
there is no element to examine. `RowBindingShares` takes the snapshot
that all binders of an event share. Both use `RowSelection.Witness`
for the binding, ordered targets, location and walk from the map.
`RowSharingInduction` carries those witnesses across event boundaries
and gives the tests for an arbitrary surviving `RowSelected`. It does
not assume `RowInvalidationSound`. `RowCallApart` uses the actual call
bindings and the substituted writes in the state before the last
event. Only structural writes need the proper-prefix test.

**Depth.** `rootSel` in `Places.lean` starts a binding, constant or state
at one place. A reference parameter can start at one place or at captured
elements. `pathDepthMayReach` compares the possible machine depths from
the same starting kind on both sides, alongside the logical levels.
An index into captured elements adds no depth. The base is retained
even for an empty range. Substituting `suffixMayReach` in the proper-prefix test
would flag even two identical paths containing a referent step.
`ContentWriteKeepsValidity` covers every syntactic extension on one root.
`mayProperPrefix` preserves that case and uses machine depths for
resolved paths, which have no such step. Roots of unknown relative
depth still need separation.

On `e107f1223` the [proof job](https://github.com/Ming-Research/Whitefoot/actions/runs/49704417986/job/153109398359)
failed the old equality between `headAsField` and `headSwap`.
The former names the head by a field step of depth one, which can be
above an index of depth two. The latter names the measure that [WIN-2]
separates from the slot. `headSelection` now checks the two static
verdicts independently. Both runs must keep the captured target and
its trace validity while the location starts selecting another slot.
The original rejections by `callsTyped` and `measuresKept` still apply.

**Two consumers on other branches.** At `07257298e` (#1136),
`ReadsSame.step` in `OwnProofs/RowKept.lean` eliminates a segment by
contradiction. Its `SameHead.agg` permits different parts of the same
length. That alone cannot establish that a boundary stayed fixed.
The edit proof needs the location of the write. For a disjoint edit the
run stays the same. For an edit within a slot,
`LawfulCells.segmentExtent_setAt` gives the equality, even for a hole.
`RowSelection.observations` requires `SegmentSlotEdit` on both walks.
`SegmentSlotEdit.extent` supplies the resulting equality. At `10020f87e` (#930)
`SelectedArgument` in `OwnProofs/CallSteps.lean` uses a separate
`segmentsResolved` switch and `segmentBound` compares the end with
`len`. Use the common bound and `ov_segment_facts` for the element total
when adapting that branch. These are integration points in the named revisions.

#### Page bounds and capture after an end placement (#1372)

[TYPE-12] and [OP-4] require a proof that the page index is below
`pageCount B len`, which counts initialized pages. [REF-4] captures the
page's initialized extent at formation, and [OP-10] preserves that
reference across an end placement. The existing `Kernel.pageCount` computes
the rounded-up quotient from the element length.

The [proof job on `1a5b724b4`](https://github.com/Ming-Research/Whitefoot/actions/runs/49738325724/job/153220722455)
ran `Fixtures.OwnershipTargets` against the definitions from #1236.
With the fixture's page length of four and capacity of eight, lengths
and page indices `(0, 0)`, `(4, 1)` and `(5, 2)` all formed empty
selections, passed `Loc.boundedAt` and replayed through `stepsFrom`.
Both checks of the binding record and final store also passed for each
invalid formation. The full last page `(4, 0)` and partial last page
`(5, 1)` passed their binding checks. `boundedIn` also accepted page 0
when its answer function returned false for every question.

`boundedIn` and `Sel.stepBound` take their default `true` branch on a
page. `Sel.stepShaped` checks length against capacity and a positive page
size. When the start is at or beyond the length, `selStep` uses a
truncated `Nat` subtraction in `offsets`, so it returns an empty
selection. Both formation and replay use `formationStep`, which reaches
that selection. `accessHeld` also uses `formationStep` for written paths.
An element access into an empty selection can fail at the subsequent
element index. In L8, `StateCode.selectionAt` already checks a positive
page size and `k * B < len`. The observed failures are in L4's judgments.

The same run checked a page formed at length five and then extended the
store by one slot and updated the length word. Fresh selection found
slots 4 and 5. Resolving the held reference gave slot 4, which it had
captured. `holderSelected` returned false because `locSelects` compares
the recorded ordered slots with the selection recomputed at the new
length. This check uses the model's binding row and subsequent holder
judgment on the post-placement store. It exercises no compiler verdict.
The shared frame and row proofs use `locHolds`, and the common-target
invariant also replays cover suffixes through `Loc.readsBelow`. A repair
must retain the formation-time extent in those checks and still require
the exact current extent at a fresh formation.

**Which selection is needed?** The
[proof job on `9ca4ee8f4`](https://github.com/Ming-Research/Whitefoot/actions/runs/49739656311/job/153225082473)
ran the additional comparisons in `Fixtures/OwnershipTargets.lean`.
The build exited 1 with six expectation failures. In addition to the
four above, `boundedIn` accepted an answer function proving only
`2 < w.len`, and `pageWitnesses` returned three false answers. The first
two should be true. Each asks `targetsShared` about the same stored
reference to slot 4 after the append. One uses the holder's exact path.
The other gives it a cover with the window as mapped target and page 1
as suffix. The third changes only the suffix to page 0.

The following controls met their expectations in that job.

| Check | Result |
| --- | --- |
| Fresh page 1 at length six, then the same row with the range write shortened to slot 4 | `bindingChecks` accepted both the record and final binding for slots 4 and 5 and rejected both for slot 4 alone. |
| `pageReplayControls` on a path and a mapped suffix | Both refused an empty page, a shifted start, reversed slots, a different base and a truncated ordinary range. Both admitted the empty range from 6 to 6. |
| `pageAccesses` after the append | Both access checks accepted slot 5 directly and slot 4 through the holder. Both refused the first element of page 2. For slot 5 through the holder, `accessMatches` succeeded on the resolved path and `accessHeld` failed on the written operand. |

These are checks of a binding row, an edited store and individual
judgments. The mapped target is supplied to the judgment. The fixture
does not execute a loop or an append call. A failure at the element
lookup alone cannot show that a page formation checked its bound.

**Repair proposed.** Give `boundedIn` a question about the page count
at the prefix before the step. Its store interpretation and the page
case of `Sel.stepBound` can use the same `Kernel.pageCount` with the
base type's page size. The question distinguishes evidence about the
page count from evidence about the element count. The latter can hold
even for the first absent page. L5's `judgeOp4` in `OpJudgments.lean`
distinguishes an unproved obligation from a refuted one. L4 takes
answers as input and checks concrete selections in the store.

Consider two holders formed on either side of the append. Both can
have the same root and page index, yet their ordered lists must be
`[4]` and `[4, 5]`. Putting the extent in `StepR.page` would make
replay exact from the path alone. It would need a separate capture per
formation and transport through `StepR.atHeader` and cover suffixes,
keeping the extent out of page identity [OWN-7]. The machine already
stores the distinguishing information in `Held.range` [REF-4].

Use the held list as the extent. Only for a walk ending in a page,
check that the base agrees and the list is a nonempty ordered prefix
of the current page. Use this one test for the exact path in
`locSelects` and the suffix from the map in `Loc.readsBelow` and
`Loc.selectsUnder`. An empty suffix still denotes the mapped selection
exactly. This checks continued coverage of an existing capture. A
shortened fresh record would pass that test too, so keep exact agreement
with `resolveFormation` at the source binding and argument, including
the independent record and final-store checks in `Realizes.lean`.

The proof cost is local to how the walk is used. In
`OwnProofs/Resolution.lean`, `exact_selection` would be false for the
first holder. For the raw walk in `extend_selection`, indices found in
a prefix agree and dropping and taking preserve the prefix. For a
checked extension, the upper bound on a re-slice ensures that the two
slices agree exactly. An access through the holder must first succeed
on the captured list. For #1335 the full walks still give separation
for every retained member with the same base, so `SuffixJudgmentAtAccess`
can stay as stated. For #1336 retain the actual selections at the
event and access cuts. For #1337 extend from those selections on a
binding and preserve the same held list through a surviving edit.
These are proof obligations for the repair. The CI comparisons above
establish only the finite cases.

**Which length must the proof name?** [REF-4] requires the end of a
re-slice to be at most the length of its input. In the same store after
the append, `pageSliceProof` in `Fixtures/OwnershipTargets.lean` supplied
the endpoint order and one upper bound. It checked both facts with
`Query.holds` in the entry store. The [proof job on
`644310992`](https://github.com/Ming-Research/Whitefoot/actions/runs/49741704810/job/153231701147)
exited 1. The first two rows below failed their static expectations.
The last met both expectations.

| Selection before the slice | Upper bound supplied | Static pass (`passEvents`) | Formation (`capturesThrough`) |
| --- | --- | --- | --- |
| Held page, slot 4 | 1 at the holder | refused | succeeded |
| Same | 2 at the direct page | admitted | failed |
| Form the same page again in the node, slots 4 and 5 | 2 at the direct page | admitted | succeeded |

The fixture supplies a constant store for the snapshots and uses the
earlier bindings in the capture fold. This isolates the effect of
rebinding. In `References.lean`, `rangeRejection` asks `leLen` of the
resolved path for an exact target. Both bindings resolve to the same
page step. Always asking about the written holder would lose the last
row, since `ProvesHolds` in `Realizes.lean` interprets answers at node
entry, when the holder still has one slot.

The proposed repair keeps the subject of the length proof separate
from the path used for overlap. For a page already held at entry use
the entry reference. For a new page in the node use its formation
base and selector. A bare alias takes the source's subject before
rebinding, so a later change of the source name cannot retarget it.
Only the current node's preceding bindings are needed. At the next
entry the stored reference supplies the captured length again.
This identifies the question to ask. Earlier descriptor writes still
require the concrete checks at the formation snapshot, as in
`pageAfterPop` in `Fixtures/OwnershipTesting.lean`.

**Who chooses the bound?** [TYPE-12] gives the same paged type both
an element offset and a page selector. The [proof job on
`9606273ed`](https://github.com/Ming-Research/Whitefoot/actions/runs/49744303295/job/153240157196)
exited 1 with the eight earlier failures in `Fixtures/OwnershipTargets.lean`
and three in `Fixtures/OpJudgmentCases.lean`. The new OP-4 probe gave
both sites the same offset and the same element length term, which
`SubscriptSite` permits. Its answer function recognizes only the exact
comparison named in each row.

| Answer supplied for a page selector | Current OP-4 result | Required result |
| --- | --- | --- |
| None | Unproved | Unproved |
| Derive only `k < w.len` | Accept | Unproved |
| Derive only `k < w.pages.len` | Unproved | Accept |
| Refute only `k < w.pages.len` | Unproved | Refuted |

The failing guards and the definition of `boundsObligation` explain
these results. In `OpJudgments.lean`, `judgeOp4` passes the caller's
`lenTerm` to the derivation unchanged. The flat element and segment
controls passed. So did the fresh binding in `pageSliceProof` with
`provedPage` supplying the page count term, a derivation for just that
comparison and a separate check against the store. This probes the
interface between a site and its judgment. The Lean fixtures construct
the sites themselves. No compiler lowering or general derivation ran
in these probes.

Supply the base term before the selector and let OP-4 choose the
measure. A run selector on a row with the page cell needs
`MeasureCell.pageCount.name`. Flat elements, segment indices and
elements of a selected page still need the length of their own base.
This keeps the failure disposition in OP-4. In L4, `selectorRejection`
checks the storage kind and `Loc.boundedAt` checks the concrete
selection. Neither derives a subscript obligation. Passing a held
page introduces no page selector.

**Which window was selected?** In the same job `reboundPageSlice`
extended `OwnTesting.pageAfterRebind` with a slice from 0 to 2 in the
same node. On entry `r` names `x`. The node binds `r` to `y`, takes
page 0 through `r` and slices the new reference. Both cases supplied
the page bound on `y` and checked the slice facts at entry. With one
element in `x` and two in `y`, the bound on `y.pages[0]` passed both
`passEvents` and `capturesThrough`. With the lengths reversed, the
bound on `r^.pages[0]` held at entry and both judgments refused the
slice. The fixture uses the actual row prefixes for the captures.

These two controls already pass because `resolve` uses the earlier
binding of `r`. Preserve that behavior when separating proof subjects
from paths. At a new page formation freeze the base selected by the
preceding bindings, then append the selector. A saved spelling through
`r` alone would read `x` under `ProvesHolds` in both cases.

**Comparison after #1335.** At `fa067216b` the theorem table lists
`RowComparisonSound` and `SharedTargetsApart` as proved. In
`OwnProofs/RowComparison.lean` the exact path and mapped suffix proofs
use equality with the full walk. For a retained page prefix, membership
implies membership in the full walk and the base determines the same
`Sel.pathDepth`. Use those facts for `path_depth`, `sameTarget` and
`above`. For `Selected.step` first check the extension on the capture.
A successful index or bounded re-slice gives the same result on the
full page. These are proposed changes to the proofs. The job above
predates this merge.

The [proof job on `5e0606b01`](https://github.com/Ming-Research/Whitefoot/actions/runs/49773264084/job/153337184708)
built the adjusted model and the OP-4 fixtures. Coverage, the theorem table,
the standard-axiom check and the three model runs passed. The full build
failed on the existing covered-array re-slice and argument tests in
`Fixtures/OwnershipCounterexamples.lean`. The first version of subject
transport also substituted a saved source for a covered ordinary re-slice.
Those fixtures ask for the written base after an explicit range step, which
is the entry value of a name the node has already rebound. That version kept
the question for a cover with a non-page suffix; the rule of the ordinary
covers below replaced the split. `Fixtures/OwnershipTargets.lean` checks
aliasing with an exact page and both forms of cover.

The [proof job on `8d4f1b971`](https://github.com/Ming-Research/Whitefoot/actions/runs/49775273749/job/153344174933)
built the covered-array regression fixtures. The tail-argument record probe
in `Fixtures/OwnershipTargets.lean` accepted all four inputs. It accepted
the full fresh page and the one-element capture as expected, but also
accepted shortening the fresh page and extending the old capture.
`transferBindMatches` checked the resolved location for each record, while
`tailArgsHeld` checked only the final binding. The record check now compares
each write with the checked formation of the actual operand in the call
store. The fixture also compares two traces ending with the same correct
binding, with only the first write shortened in one trace.

The [proof job on `89cd216c8`](https://github.com/Ming-Research/Whitefoot/actions/runs/49777429236/job/153351595870)
passed the complete Lean check. The page, slice and argument fixtures kept
their positive and negative cases, and `RowComparisonSound` and
`SharedTargetsApart` remained proved. A page count is now a separate query
at the selected storage in `boundedIn` and supplies `formationStep`'s concrete
bound. Path and suffix replay use `Sel.matchesCapture`. The overlap proof
compares full walks and restricts the result to the held members and their
bases. A checked extension of a held prefix selects the same place or slice
as that extension of the full walk. `lengthSubjects` keeps entry-relative
length queries beside the node's bindings, independently of path identity.
These cases exercise Lean selection, binding, access and argument judgments.
The page append is represented by the resulting store, and the proofs of
`RowBindingShares` and `RowEditShares` remain separate work.

Review found that a cover ending in a range step could still come from a
captured page. The [proof job on `201ec7175`](https://github.com/Ming-Research/Whitefoot/actions/runs/49801106316/job/153433208913)
checks a node where `s` and `q` name the same page with one and two captured
elements, respectively. The node first rebinds `q` to `s^[0..1]`. For the
next slice, the check refused the length proof about `s^[0..1]` even though
formation succeeded. It accepted the two-element bound about entry `q^`
even though formation failed. `rangeRejection` then followed the saved subject
through successive range steps after a page selector and used the written base
for the other covers; the rule of the ordinary covers below replaced that
split. The [proof job on `e35c427a7`](https://github.com/Ming-Research/Whitefoot/actions/runs/49803845797/job/153442673996)
accepted the first bound and refused the second, with the concrete formation
results unchanged.

The [proof job on `f41f75ef1`](https://github.com/Ming-Research/Whitefoot/actions/runs/49824771311/job/153516627399)
reproduced both static errors when each page was held by a cover with an
empty suffix. In that case the appended range step reveals nothing about the
mapped target's origin. A record on the reference holder of whether a target
could carry a page extent, kept by aliases, re-slices and joins, made the
check use the saved subject there. The
[proof job on `ffc90bc6f`](https://github.com/Ming-Research/Whitefoot/actions/runs/49840639219/job/153573031974)
passed the complete Lean check with that record. With the empty suffix the
fixture accepts the bound about the saved slice and refuses the bound about
the entry `q^`, as it does for the cover that still shows the page step. This
tests the Lean static judgment and the concrete formation of one node, not an
append call or a loop run. The rule of the ordinary covers below made the
record unnecessary and removed it.

**Ordinary covers.** The test review added `coverRebindSlice` in
`Fixtures/OwnershipTargets.lean`: at entry `q` holds two slots and `s` and `u`
four, each by a cover with no page step. The node rebinds `s` to `q^[0..2]`
(and `u` to an alias of `s`), then slices `s^` (or `u^`) to three elements
with a fact about the entry `s^`, which holds. The judgment accepted the slice
and the formation failed, the same pair as the page case with the page step
left out of the cover. The cause is the one the page cases found:
`rangeRejection` asked about the written base `s^` for a cover without a page
step, and a fact is read at node entry, where `s` is not the slice it holds
once the node has rebound it. REF-4 asks `hi <= x.len` in the state before the
step. The rule is now that of an exact path: `rangeRejection` asks about the
base's subject, the place its variable holds in the state before the step
(`lengthSubjects`), which is the written base where the node has not bound the
variable and the saved source where it has. The split by the cover's
suffix and the holder record are gone.

The earlier `sliceAfterShortening` finding above (the fixture states only that
the node check agrees) was this gap in the same function. Its two fixtures
and `sliceArgument`, which accepted `view = &cur^[0..2]` and the argument
`cur^[0..2]` after `cur` was shortened to one element, now state the bound of
`cur^[0..1]`, the slice `cur` holds, as a fact true at entry where it is true.
Where the request is longer than one element no true fact states it, and the
judgment refuses it. `shorteningChecks` and `sliceArgumentChecks` return the
judgment's verdict beside the concrete formation check and the first unrealized
step: the verdict is `true` exactly where the formation check holds and `false`
where it fails. `coveredWrites` states `cur^[0..2]` for its second slice. The
concrete checks of those fixtures are unchanged; they no longer rely on the
judgment accepting an overlong slice, so they read the premises beside the
judgment's acceptance (`premisesBesideAcceptance`).

After merging #1336, the [proof job on `a518b34d9`](https://github.com/Ming-Research/Whitefoot/actions/runs/49814905029/job/153481478489)
reported two failures in `OwnershipTargets`. `transferBindMatches` compared
each temporary with the first call's operand in the final store. The
comparison refused a valid preparation before a source rebind and valid
interior preparations with different extents. Exact selection now uses
#1336's `eventSelectionsMatch`, where `preparedRefsMatch` reads the written
operand and temporary at each preparation's own cuts. `transferBindMatches`
supplies the resolved location check. The page fixture checks the complete
fresh page, the original held extent and a shortened first preparation
followed by the same correct final temporary.

After merging main's second whole program, the [proof job on `34833ddd6`](https://github.com/Ming-Research/Whitefoot/actions/runs/50474376546/job/155742369262)
failed in `StateAnswers`: `Query.toObligation` had no case for the page-count
question, and the modules built on it were not reached. The second program's
sites also give the length term its fixed-length arrays state, the literal
`i < 4`, which only a state setting knows. `SubscriptSite` therefore keeps
the base term for the page count and takes an optional `lenTerm` for the
length a type fixes; the judgment still chooses the measure from the base's
cell. The page-count question translates to `i < base.pages.len` only for a
type that has that measure, and a fixture checks the type with and without it.

#### Which records fix a prefix? (#1336)

Two questions about `RowPrefixCorrespondence` in
`proof/Whitefoot/OwnProofs/Interface.lean` concern the store *before*
an access. Test them on the rows of `proof/Fixtures/OwnershipTargets.lean`
using the proof check. These are model graphs. A passing execution only
checks the decidable conditions on the run the fixture followed.

* When two preparations write the same temporary, does the first
  reference agree with the argument at that preparation [REF-1, FN-10]?
  Compare the lowering, a repeated slot and a different field under the
  same cover. Compare the graph order required for releases
  (`tailCallsTransfer`), distinct slots and equality with the selection at
  preparation. A check of the record must distinguish the changed writes
  from the lowering even when the last temporary agrees in all three.
* Can the final length write of a take go to a different window
  [OP-10]? Use a ring containing two windows. Read the first at logical
  offset zero. Compare a fresh destination with a graph using the ring
  itself as destination. In the latter, replace the ring at the destination
  write, vary its head and vary which length the last write names.
  Compare the actual first length read with the final write. A changed
  window matters here only if the program checks, entry agreement and
  remaining run checks pass. Keep the checks at each access in every
  comparison.

**Results.** The first repeated-slot check failed at `a035bc49c`
([proof 49737144189](https://github.com/Ming-Research/Whitefoot/actions/runs/49737144189/job/153216863638)).
The expanded comparison at `52df31736` failed only the two expectations
for each of the three changed executions below
([proof 49739390438](https://github.com/Ming-Research/Whitefoot/actions/runs/49739390438/job/153224201316),
build exit 1). In each, `firstUnrealized` returned `none`. All other
expectations passed. No result here establishes the quantified
`Realized.Reached` premise for a graph or a defect in a Whitefoot program.

At function 1 node 3 in `twicePrepared` the loop head gives `cur` a cover
of parameter `p`. Both preparations pass the first field through `cur`.
Only the first write of the corresponding argument temporary changes.
The program checks, cover, entry agreement, target map, next read of
`cur` and final `heldWellFormed` pass in each case. The cut is just
before that next read. The first four columns of results come from
`firstArgumentChecks`, the last two from `preparationChecks`.

| First write | Release order admits graph | Well formed at cut | Exact at cut | Exact at finish | Old run passes | Revised run passes |
| --- | --- | --- | --- | --- | --- | --- |
| Lowered first field | no | yes | yes | yes | yes | yes |
| Same slot twice in a range | no | no | no | yes | yes | no |
| Other field under the cover | no | yes | no | yes | yes | no |

`Ev.endsStep` lets the preparation precede another event. The ordinary
graph is useful for testing that relation even though [FN-10] gives a
sole self-tail call in the return. Importing `tailCallsTransfer` from
the release premises in `OwnStatements.lean` loses the control as well.
A distinct-slot test alone misses the other field. The static check in
`transferBindMatches` admits both changed records under the cover.
`tailArgsHeld` uses the first call's operands in the last store, after
the second write has hidden the first.

For [OP-10], `evRow` in `Fixtures/Lowering.lean` saves the selected
window once. In `nestedTake` the base is logical offset zero in a ring
of two windows. The first length, head and capacity reads and the
consumption name the first window and its last slot. The length write
follows the consumption at once and the destination write follows the length
write (item 1617; the destination used to be written first). The altered rows
(`moveLength`) write the length at slot 0 or slot 1 of the ring. The two
possible length writes both put zero. `windowChecks` checks the addresses in the actual execution.
Program checks, entry agreement, sharing and trace checks pass on all three.

| Row | Length written at slot | Same address as first read | Run passes |
| --- | --- | --- | --- |
| Lowered | 0 | yes | yes |
| Altered | 0 | yes | yes |
| Altered | 1 | no | no |

The last row fails the step's own access check: the length write is not at
the place the static access selects in the store before it. Before item 1617
the destination write came first, so a ring replaced there moved that
selection, and two more rows could be built: a write at the first read's
address that the recomputed selection did not match, and a write at the
recomputed address that differed from the first read, which only the
equality of the two addresses caught. With the length written before the
destination nothing is written between the first read and the length write
that changes the window's resolution, so neither row can be built. The
equality of the two addresses stays: `takeAddresses` gives it to
`RowPopShares`. Before #1637 the altered rows took the ring itself as
destination and replaced it there: `evTyped` said nothing of a take's binding.
It is now an own-mode binding of the window's element type, and
`writesMatchSources` compares the length and the element the take writes, so
the rows write a fresh `u64`.

**Change tried.** In `Whitefoot/Realizes.lean`, keep `stepActs` and
add the two links to `stepLeaves`. Walk the events only for nodes with
a preparation or take. Advance the state by `evStep`, the event number
by one and the access count by the length of `evAccesses`. For a take,
skip the address reads and compare the places at offsets zero and five (four
since item 1617 put the length write before the result write),
requiring both accesses. For a preparation compare each reference
argument with the corresponding temporary at the end of its own event,
including an empty range's base and all slots in order. Keep the final
handoff and suspension checks. The existing projections of
`OwnProofs/Common.lean`'s `stepLeaves_parts` still have their old types.
There is no change to the trace, `RowContext`, the four conclusions,
the checker, or the release premises.

* `2a3c1facf` used the end of each preparation for both lookups.
  [Proof 49740572814](https://github.com/Ming-Research/Whitefoot/actions/runs/49740572814/job/153228014188)
  passed with the fixtures unchanged from `52df31736`. The first
  failures are now “what it leaves” at function 1 node 3 for both
  incorrect arguments and function 0 node 1 for the changed window.
* `67d0ed3db` separates the two stores in `preparedRefsMatch`.
  The last `args.length` accesses of that event are the writes indexed by
  `List.range`. Resolve the operands in the store immediately before
  this block, compare in the store after it. This lets the proof use
  range distinctness already established at the source. Requiring it
  at the end to justify a new range there would be circular.
  `differentPreparations` rebinds `cur` in between. The same temporary
  holds paths `[0]` and `[1]` in turn, and the run passes.
  [Proof 49742855066](https://github.com/Ming-Research/Whitefoot/actions/runs/49742855066/job/153235414703)
  passed including this control, the earlier comparisons, the theorem
  audit and existing cases. Neither trial changed the expected failures
  to make them pass.

The extra walk repeats part of the static fold and uses two existing
prefix queries per preparation. Keep one helper for the exact argument
checks and prove the offsets against the event lists so a change in
access order breaks the proof. The two successful fast jobs reported
wide builds over budget (459.4 of 235 seconds and 354.4 of 290 seconds).
On the same 6975P-C model the original failed wide build took 360.3
seconds for 227 modules and the last took 354.4 for 225. The longest
modules in both were `FirstCaseWalk` and `OverlapCaseProof.Judged`.
These builds differ in cache contents and sources. They give no
isolated cost for this change. The first successful job also reported
51.0 of 45 seconds for `proof-runs`, 46.3 in
`inv1-pos-break-free-inner-continue-outer`. The last took 39.2 seconds
for that stage. After #1335 merged,
[proof 49745257361](https://github.com/Ming-Research/Whitefoot/actions/runs/49745257361/job/153243235947)
at `c81af401a` passed all six stages. The 6975P-C wide build again
exceeded its budget (363.9 of 290 seconds for 226 modules), with the
same two longest modules. The comparable overrun predates both changes
to realization. Keep the build cost visible at integration. No budget
changed.

**Proof dependencies.** At `ea74cefff`, the theorem table lists
`RowComparisonSound` and `SharedTargetsApart` as proved and
`RowPrefixCorrespondence` as open. The four statements in
`OwnProofs/Interface.lean` share the original `RowContext`. Steps 2
through 7 below describe the remaining proof obligations.

* **5c4c1** covers step 1. It supplies the first conjunct of
  `RowPrefixCorrespondence`, the counts, state, snapshot, append and
  last-event clauses of `prefixFacts`, and the decomposition and first
  four clauses of `factsAt`. The latter clauses hold for every matching
  decomposition. `RowContext.preparedAt` and `RowContext.takeAddresses`
  give the two checks of `eventSelectionsMatch` at their own positions
  for 5c4c3 and 5c4c4.
* **5c4c2** covers steps 2 and 3. Lookup at event boundaries alone
  would not tell 5c4c3 which formation supplied a range written inside
  the event. Give the position of the source write and its record in
  `RowAccess.added`. For a batch of `b` source bindings ending at access
  count `stop`, binder `i < b` uses access `stop - b + i` and the common
  incoming snapshot (`RowAccess.sourceAt`). `RowContext.sourceRecords`
  also accounts for every record in the other direction, distinguishing
  temporaries and atomic bindings. This is the only premise from
  5c4c2 that 5c4c3 takes.
* **5c4c3** covers steps 4 and 5, the next two clauses of `factsAt`.
  **5c4c4** covers steps 6 and 7, the pop clause of `prefixFacts`,
  the last clause of `factsAt` and the comparison at the finish.
* **5c4c5** applies the binding proof to the reference proof and combines
  all four results. Keeping the position lemmas in their own module lets
  each of the three parallel modules import them without importing the
  module that will combine their proofs.

1. Split `nodeAccessesFrom` at an arbitrary prefix with arbitrary
   initial ordinal and state. Fold `captureEvent` in parallel to obtain
   its index, access count and input. Specialize to an empty tail and
   to a singleton tail for `stateBeforeLast`. In `OwnProofs/RowSteps.lean`,
   `execRow_induction`, `RowAdvance.one_access` and
   `RowPrefix.storeBefore` give a route to every machine cut up to the
   length from `accessesMatch`. For a prefix of access count `n`, carry
   just a `RowAccess` at every index strictly below `n`. The empty
   prefix has no such index. Each step preserves the earlier witnesses
   and gives the path, advance and continuation for index `n`.

   Recover the cut at zero from `RowPrefix.entry` and `d.result`.
   For a cut at `i + 1`, take the witness at `i`. Extend its path by
   its advance and use `rest` to continue from the resulting store and
   records. This includes the final cut and retains all of `added`,
   including any binding. For two paths in the same row context with
   equal access counts, apply `RowPrefix.beforeAccess` at offset zero to
   each with the frame's point. Both paths yield the result of the same
   truncated execution, so their stores and record lists agree. Events
   with no accesses can share that cut while their ordinals and static
   states differ.

   From `RowAccess.matched` obtain one decomposition, then
   identify the static access in *any* decomposition by indexing the
   whole list at the prior access count. Project `accessHeld` for the
   actual operand. `RowAccess.operandAt` retains the checked selection
   and edit type at that snapshot. `RowEdit.fresh_resolves` gives the
   same selection for comparison. Keep all candidate locations. For a specified take
   or preparation in the list, membership enables the guarded check in
   `stepLeaves`. Peel the preceding events with the same three fold
   equations, including the case where the specified event is last.
   The final argument writes form a suffix of length `args.length`, so
   subtracting that length from the stop count gives the cut after
   operand evaluation. For a pop the two addresses are at offsets 0 and
   5 after `resolveAccesses`. These projections give the stores and
   address equality. Steps 5 and 6 supply their semantic consequences.
2. Prove where each source record occurs. `matchRefRecords` alone gives
   order, with no access numbers. Label the source writes in
   `evAccesses` by the names in `Ev.boundRefs`. Use `RowEvent.ofWrite`
   and `refBindsMatch` to bound the records at each access by these
   positions. Exclude extra source records using `nodeFormed`'s
   `valueWrites`, `callsTyped`, reserved names and the exact selection
   in `accessHeld`. A valid incoming holder selects typed storage
   (`holderTyped`, `stackRootTy`). For new selections carry the exclusion
   of whole reference variables using `refToRefRejection`,
   `Ev.referentFormed` and the earlier bindings. A further dereference
   needs a reference at a whole root by `Store.get?`. A claim cannot
   supply a source binding. Separate the standalone atomic begin and
   the argument temporaries. Prove saturation from the total count
   required by `matchRefRecords`, also for names rebound in later events. This
   positional argument is an obligation to prove, not an implication
   supplied by the list matcher.
3. Read `boundSoFar` newest first. Prove lookup agreement on source
   names including absence before a first binding, distinguishing
   `some none` from a miss. Use `refBindsMatch`'s successful formations,
   the common incoming snapshot for all payload binders and
   `captureEvent`'s reversed batch. Within one selection, `evTyped`
   requires distinct names and `RowEdit.select_source` identifies the
   field found by `Ev.formedPlace`. Use `stepRealizes_sources` and the
   lookup agreement to recover the same physical source through
   `boundSoFar`. Extending the shared-target witness is the separate
   obligation `RowBindingShares`.
4. For `rootSel` on every parameter name, exclude writes and consumptions
   at the entry binding. Generalize the private name and destination
   lemmas in `OwnProofs/ReleaseOwners.lean` around `good_before` and
   `recorded_write`. The latter handles writes and permits transfer
   destinations. Here `d.ordinary` excludes transfers. For resolved
   targets use `nodeAccessesUnderRow`, `formationStore` and
   `ov_entry_outside`. Separate the generated names from entry names,
   then apply `Store.put` at a different root.
5. Carry `heldWellFormed` at intermediate stores. Only a whole-root
   reference write can install a range. From the source snapshot or
   the pre-temporary store prove `SlotsOf` and `Nodup` along the actual
   formation by `ov_sibs_step` and `ov_nodup_step`. Supply the latter's
   hypotheses by the step bounds and shape, the formation checks on
   range, page and segment kinds, exclusion of written window parts,
   and `LawfulCells`. Convert back to `rangeHeldOk`. A temporary is
   written once in its block so later writes there preserve that root.
   For its outside targets and base use `transferBindMatches`,
   `tailArgsFromParams` and enclosure back to the entry parameter.
   An atomic begin writes a plain state reference. No final
   `RowHeldWellFormed` or frame induction is needed as a hypothesis.
6. For `endTake` use the unchanged store and lookups through the address
   reads and three descriptor reads. Peel the final measure or part
   step using `resolve_final_step` in `OwnProofs/Overlap.lean`.
   Obtain the unmarked last-slot consumption, whole destination and
   length write from the six matched accesses. The new equality closes
   the gap across the consumption and destination write.
7. Prove `RowComparisons` for arbitrary current store. Unpack
   `apartGround` at entry in both parameter/constant orders and for two
   parameters, preserving which entry writes. Use `ov_judge_same`
   and `entryCovers` to cut the known path. A row step cannot include
   the extra filled part of `AtComparedCut`. Field, payload and measure
   addresses agree from the entry root restored by `formationStore`.
   Apply `Joins.encloses_of_selects` and `Joins.enclose_prefix`, carrying
   the base even when there are no elements. Specialize before each
   access and at the finish. `RowComparison.compared` uses this result,
   so cannot supply it.

#### Binding positions and prefix lookup (#1393)

At `d3130cc73`, the theorem table marks `RowPrefixPositions` proved and
`RowPrefixBindings` open. The latter asks for each source binder's record at
its own write, the origin of every other binding record, and agreement of
the reference lookups at every event boundary. `matchRefRecords` consumes
the captures in order while skipping accesses, so its success alone
supplies the order of the records but gives them no access ordinals.
`RowPrefix.same_cut` identifies the actual records at each cut.

The [proof check on `fc621f94a`](https://github.com/Ming-Research/Whitefoot/actions/runs/49818053870/job/153492595968)
ran the checks in `Fixtures/OwnershipTesting.lean` over machine executions.
In all three rebinding rows the final target is `y`. The lookup after the
first write gives `x` for the ordinary row, `y` when the final target is
written twice, and no binding when the first write records no reference.
The last two rows fail the record match even though the final-store check
passes. In the payload selection, the first write is already visible at
the cut before the second, and neither captured selection's snapshot has
that binding. Both records name the expected fields, and the step realizes
its node. These cases check the distinction between the records and the
final store, and between a selection's entry and its writes.

The proof uses #1337's address typing to exclude an ordinary edit of a
reference binding. That leaves the direct writes in the node's binding
batches as the possible source-record positions. Their ordinals contain
the actual source-record ordinals as a sublist. The successful match
gives both lists the same length, even when successive events bind the
same name. Filtering that alignment at a cut gives the records to fold
for lookup. Formation extends the selection supplied by that lookup
through the checked steps, preserving the ordered elements and the
base of an empty range.

#### Range preparation control (#1394)

`rangePreparations` in
`proof/Fixtures/OwnershipTargets.lean` reads the machine store after each
of four preparations that reuse one temporary. The unmodified row has
`heldWellFormed` at all four cuts. Writing the same slot twice in the third
preparation gives `[true, true, false, true]`, while the final handoff and
exit agree with the unmodified run. The realization check reports the
changed row at function 1 node 4. The empty-range base and reversed-slot
controls keep `heldWellFormed` at all four cuts, but changing either
selection also fails realization. The
[proof check on `2ff232077`](https://github.com/Ming-Research/Whitefoot/actions/runs/49814510344/job/153480100678)
passed these expectations. These executions exercise the model's checks.

`RowPrefixReferences` is proved by strong induction on the number of
completed accesses. Each cut derives the unchanged entry selections and
`heldWellFormed` from the preceding access and the facts at the cuts where
its references were formed, so the final store's frame invariant is not a
premise. A temporary's write is tied to its own preparation batch, which
keeps a later write to the same temporary from hiding an earlier wrong
selection.

#### A wrapped last slot inside a row (#1395)

The `wrappedTake` fixture in `proof/Fixtures/OwnershipTargets.lean` puts a
length read on either side of the take. The ring has length 2, capacity 3
and head 2. Its logical last element is at physical slot 0. The trace
check expects the six accesses between the other reads to use slot 0 for
the consumption and the same length address for the read and the write.
The final store must hold the first element and have length 1. The
`nestedTake` and `takeAfterRead` cases above exercise the equality of the
length write's address with the first read's and the agreement of each access
with the place it selects.

The [proof check on `4bdc13f2c`](https://github.com/Ming-Research/Whitefoot/actions/runs/49814647292/job/153480580018)
passed the new fixture and the existing controls. The theorem table on
that revision still lists `RowPrefixWindows` as open.

#### One binding's witness at the next boundary (#1401)

`OwnProofs/RowBinding.lean` proves `RowBindingShares` for one new binder. The location of its source is chosen
in the incoming store: the formation, the earlier records of the row and the
captured selections all read that store for every binder of the event, a
name the event rebinds included (`binding_formation`, `binding_ready`,
`binding_location`). The event's reads leave the store alone and each
binder's whole-binding write fixes its root at its own ordinal, so the next
boundary holds the captured selection in the binder and every other root as
it was (`binding_lookups`, `binding_stored`; the records come from
`rowPrefixBindings`). `prefix_newest` shows that the newest record of a name
in a row prefix binds what the store holds there, which gives the captured
lookup the source location needs. The location and its known and mapped
walks stay typed in the next store because the roots a walk reads are
untouched (`known_eq`, `binding_finish`).

`RowBindingShares` takes one hypothesis, `FramesDistinct`: the frames of a
reached strand's stack that share the running frame's activation are that
frame. `stackRootTy` finds the declared type of an atomic state by searching
every frame of the stack for a binder holding it, so the write to the event's
binders could change the search through another frame of the same
activation. `RowSharingInduction` and `RowEdit.compose` carry this
premise. `framesDistinct` in `OwnProofs/RowEntries.lean` supplies it
from `waitingStackOrder` for the reached machine at the cut before
the running frame (see “Block D's entries after a row” above).

The check on `523c82a00`
([run 50486401415](https://github.com/Ming-Research/Whitefoot/actions/runs/50486401415))
built `RowBinding.lean`; its only failure was the theorem table asking for a
closed `Prop` it did not list.

With the page bounds of #1372 the proof reads a binder's selection as a
captured prefix of the walk the location selects (`Selected.exactPath` and the
mapped suffix walk return both). `TypedLocation.extend` types the steps added
to a location along the full walk: `fresh_bases_prefix` shows that a step
checked from the capture selects the same result from the walk
(`formationStep_prefix`) and that the two have the same base type
(`slot_prefix`). `known_eq` has a case for the page-count question, which
`boundedIn` now asks of a page step, and `Sel.stepBound` takes the type cells.
`bind_targets` holds for any saved length subjects. `StackOrder.location_of`
reads the base a path location selects from the walk's capture: a single place
is no range base, and a range keeps its base.

#### Binding and edit witnesses at one event (#1337)

Can the two statements of part 5c4d follow from the current binding
and access checks? The probes in `proof/Fixtures/OwnershipTargets.lean`
compare the selection before and after the event, using the same target
map. A valid holder with no location meeting both tests of
`targetsShared`, or a surviving witness failing `keepsAccess` at its
write, rules out relying on those checks alone. These are finite
executions. They do not establish every quantified premise of
`RowContext` or `CompareAt`.

**Binding.** The [proof job on `12b31e9ee`](https://github.com/Ming-Research/Whitefoot/actions/runs/49737065946/job/153216609197)
checked `payloadNames`. In function 0 at node 4 a loop cursor selects
an enum with two word fields. The fixture supplies the machine row for
`selectRef`. With distinct names it writes references to fields 0 and 1.
With the name `r` twice it records field 0 twice, the field
`Ev.formedPlace` finds by name in `Realizes.lean`. Both executions pass
`premisesHold`, have no `checkRun` findings and exit with 0.

In `References.lean`, `selectRef` folds `bindRef` over the binders, so the
last field for a name supplies its static targets. In the repeated case
the sole location of `r` passes the cover's anchor test but is absent
from the resolution of the recorded source. Its suffix fails to select
the recorded reference from the cursor. Only this row reports
`RowKeepsSharing`. [GRAM-8] requires a fresh binder and [TYPE-6] excludes
competing declarations in one scope. `Body.boundNames` checks call
bindings, leaving this obligation for the arm's own binder list.
It concerns a single arm, not rebinding across successive events.

**Edit.** The [proof job on `7b003009f`](https://github.com/Ming-Research/Whitefoot/actions/runs/49738503725/job/153221299788)
checked `payloadWrite` and the binding pair. In function 0 at node 4
the current variant holds a window at payload offset 0. A reference
names its first element. The control assigns a byte to that element.
The other assignment names offset 0 of variant 1, whose declared type
is a word. Both pass the program checks, agree on entry, realize every
step and exit with 0. Both leave the same enum after a second assignment
replaces it whole.

At the first assignment's write, `payloadEdit` finds the same valid
holder in the event's output in both runs. Only the element write
passes `keepsAccess`, preserves `locHolds` and keeps sharing. In
`References.lean`, `writeEffect` skips the prefix check for a primitive
target. `fieldStepTyped` in `Realizes.lean` reads the declared payload
type, and `selStep` in `Places.lean` takes the offset without testing the
stored tag. Thus the machine writes the window itself in the second
run. [REF-1] requires the current variant for a new payload step, and
[REF-2] permits the primitive shortcut at an existing leaf. The missing
link is between the written path and the actual layout at the access.
The old payload reference must still be usable after its arm ends.

#### Which addresses need a type at one edit? (#1337)

Would checking the type of the destination alone suffice? Compare
the two maps in `recordEdit` on the same execution of `joinedRecord`
in [OwnershipTargets.lean](../../../proof/Fixtures/OwnershipTargets.lean).
The test for sufficiency is whether every map admitted on entry keeps
one location for each valid holder after the write. A second question
is whether the premises about other steps or comparisons distinguish
the probes above. The [proof job on `75a6a049d`](https://github.com/Ming-Research/Whitefoot/actions/runs/49765376403/job/153310380967)
passed the following checks, including the local lemmas in
[RowEdit.lean](../../../proof/Whitefoot/OwnProofs/RowEdit.lean).

**A record in place of a window.** In function 0 at node 9, the two
alternatives for `y` come from a branch. One cursor selected a record,
the other a window. Both have since been rebound. The record has three
words and a pair. Its first word is at the offset of a length and its
pair is at the offset of the slots. The actual reference names the
first member of the pair. An assignment through `count` changes the
first word from 2 to 0. Both `route` and the declared type of the
written reference give a word. The analysis keeps `y` valid.

| Map for the old identities | Entry frame agrees | Shared before | Window suffix selects `y` before | Record suffix selects `y` before | Shared after |
| --- | --- | --- | --- | --- | --- |
| Window and record at their own addresses | yes | yes | no | yes | yes |
| Window at the record address, record absent | yes | yes | yes | no | no |

The latter map is a choice of the quantified `G` in `RowEditShares`.
It is not the map obtained by renewing the cursors on this execution.
The window cover passes `locHolds` and `keepsAccess` in both tests.
The latter examines `selectionReads` on the known path. Only the suffix
under the second map reads the edited word as a length. In
`Fixtures/Lowering.lean`, `storage` and `strct` can give identical
`Owned.agg` trees. In `OwnProofs/Interface.lean`, `Loc.readsBelow` checks
the start's well-formedness and runs the suffix, with no type lookup
at a slot base. Hence agreement on the actual leaf type and even the
ordered places and base of the final selection cannot determine the
role of an intermediate address. Rejecting this record write would
lose the first row too.

**Premise audit.** On the two `payloadNames`, two `payloadWrite` and
one `joinedRecord` inputs, `rowWalk` passed `staticPremises`, empty
answers, initial constants, the symbol test and the walk from the
start with bound 24. The walk checks `envFree`, recording, `realizedAt`
and absence of creation. Its leaf test is trivial. The following
implications are from reading the definitions and proofs.

* `Realized.Reached` asks for realization, true answers, reachability
  and constants. It omits the race premise of `RunPremises`.
  `Lowered` enters at (0, 0). The fixtures use the identity point map
  into `some`, the empty environment and `Sym.own`. Empty `Lowered.facts`
  makes `ProvesHolds`, `answersGroundedAt` and `RowComparisons` vacuous.
  `stepClause_of_walk` in `Whitefoot/WalkRealizes.lean`
  gives the running-frame clause from a successful
  walk with those node checks. `walk_live_node` gives the same node
  test for the creation premise. `cells_lawful` in
  `Fixtures/OwnershipAtomicRealizes.lean` supplies the cell laws.
  `recordCells` changes only `fields`, which none of the clauses of
  `LawfulCells` reads.
* The hypothesis `noReboundHolders` of `realizes_of_walk` is stronger
  than needed here. On a rebound valid holder the test finds no symbol
  in any known path. Use `locHolds_congr` in `OwnProofs/Common.lean`
  on whichever location made `holderSelected` true. The same location
  works under `Sym.own`. On the other holders and on waiting frames the
  two valuations agree by construction. These are the alternatives
  of `CapturesKept`.
* Each cut starts in the first event. The empty prefix gives the input
  state, zero access count, initial store and empty earlier bindings.
  The binding node contains only the selection. `payloadWitness` checks
  the access count and compares each capture, resolution and lookup
  by its ordered places and optional base, which distinguish the two
  constructors of `Sel`. Both inputs pass entry agreement. The duplicate
  alone fails `decide e.boundRefs.Nodup`. `Body.boundNames` in
  `Ownership.lean` lists parameters and their entry bindings.
* At the two assignment sites `editPremises` checks the access index,
  snapshot, `accessMatches`, `accessHeld`, empty prior bindings and
  `heldWellFormed` at entry and at the write. The only addition to the
  store is the fresh temporary `$old0`, distinct from every `$in` name.
  Thus all parameter root selections agree. With the cell laws and
  empty answers these are the premises of `rowComparisonSound` in
  `OwnProofs/RowComparison.lean`, even for the second map. The first
  assignment has no binders and a following event. No final survival
  premise can be inferred for it.

No remaining clause in this audit supplies unique arm names, the
current variant at the write, or a type for the mapped storage base.
The walk and the stopped executions are executable evidence. They do
not construct kernel terms for `RowContext`, the continuation in
`RowAccess` or the negations of the two statements.

**Checked local results.** `select_source` proves agreement with the
first name lookup for a list with distinct names, even with an earlier
binding of that name. In `editType` the two declared destinations are
primitive. The physical type agrees only for the element write.
`segmentPositions` admits a vacant slot and excludes a child of its
primitive element, the three descriptor words and a boundary.
`route` walks from a declared root using `partTy` at actual aggregate
parents. It stops at primitives and handles and crosses a storage by
the slots component and an index. It checks address structure only.
Bounds and existence still belong to formation and execution.

`route_cut` reduces a longer address to its tail at a typed prefix.
`primitive_leaf` forces that tail to be empty at a primitive.
`outside_word` excludes either direction of prefix overlap between a
strict typed storage descendant and any descriptor word.
`segment_inside` localizes a successful `Owned.setAt`, clearing a slot
included, to a `SegmentSlotEdit` at that base. `replay_step` uses
`SegmentSlotEdit.extent` and `replay` transports a successful walk
without referent steps given these local observations. It still needs
the observations derived from the actual access.

**Chosen conditions.** Check distinct names in one selection
[GRAM-8, TYPE-6]. A later event can bind the name again. At each
formation and access check newly written payload steps against the
parent's variant in that snapshot [REF-1, REF-2]. Do this on the
written operand. `stepsFrom` also uses `formationStep` to replay a
captured suffix, which needs no fresh proof from the selecting arm.
`payloadRejection` at formation and an answer at node entry alone do
not inspect a write after another event. Checking a tag alone also
leaves the record pair above unchanged. Carry physical address types
from the same declared root for the actual edit and the chosen
witness. Qualify its selected places, range base even when empty, and
each single-place storage base on both walks. Require a storage base
to have elements and be neither primitive nor a handle. The layout
checks use only the earlier store. The proof must derive separation,
word equality and the slot edit. A mark changes which validity test
applies to a take, while its physical change still clears a place.

**One type lookup for a captured range.** The proposed qualification
can check the physical route to the range base once. In
`OwnProofs/Overlap.lean`, `ov_root_range` gives `SlotsOf b es` for a
stored range under `rangesWellFormed`. For a mapped range,
`ov_range_ok` gives it from `Sel.wellFormed`. The argument for
`ov_sibs_step` carries it through a re-slice by list inclusion.
At a boundary without either fact the witness still needs evidence
that every element is a slot of this base. The first test of
`rangeHeldOk` checks exactly that address relation.

Suppose the declared root has type `t`, the route along `p` to `b`
returns `a`, and `a` has element type `e` and is neither primitive nor
a handle. The missing direction of `route_cut` is extension. By
induction on the successful prefix, routing along `p ++ tail` gives
the result of routing along `tail` from `b` at type `a`. The field
case reads the same parent and the storage case consumes both address
components. For each member of `es`, `SlotsOf` supplies a tail
`[Layout.slots, k]`, which returns `e` even at a vacant slot.
This derivation by inspection still needs a Lean proof. It saves a
walk from the declared root per element in the new qualification.

Compare element types where `tyAgrees` admits a range. A page or
segment and its range reference can have different base types. Check
the actual storage type even for an empty list. Slot membership alone
also holds for a repeated or reversed list. Keep distinctness and
ordered selection checks, as exercised by `rangeCall` and
`changedRanges` in `Fixtures/OwnershipTesting.lean`.

Keep this qualification in the target-sharing invariant. The old
predicate remains useful for comparison. A separate existential
location for the types would allow the two alternatives of the record
pair to supply different facts. At a loop head `Joins.Transfer.shares`
currently takes any selecting location for a rebound holder. The
replacement must transport the known prefix with its layout through
the header's symbol substitution, then renew the identity with an
empty suffix. Preserve the typed choice for a non-rebound holder.
In `selected_on_entry` in `OwnProofs/RowSteps.lean` use that witness for
the known path. The known-path part must also hold for the witness
given to `RowInvalidationSound` and `RowSelectionKept`, which have
no map argument. None of these steps may assume either result.

Item 1337's `layout` answer (option 1) keeps the machine representation.
A distinct storage constructor would separate the record and the window
but would change construction, equality, access and release, and would
still leave the two variants to distinguish at a fresh payload step.
The cost of the typed witness is the transport through entry, joins
and loop heads just described. These proofs belong with the correction.

**Interfaces for the three proofs after item 1337.** At a binding,
`RowContext.formations` gives the computed selection. Show that the
store at the next boundary holds it by matching the source record to
the whole-binding write at that position. A lookup in the last store
would miss an earlier binding of the same name. `RowBindingShares`
must give the source, its ordered selection including the base, and
the qualified witness together, even for a name bound again later.

The proposed `RowEditWalk` isolates one `RowAdvance` with lawful cells.
Give it the typed witness before the access, the physical kind and
address of the edit, protection of the holder and root bindings, and
the prefix tests on targets and the optional base. A length edit also
needs exclusion of that window from the bases the walk uses. Derive
`wordsKept`, both walks' `RowSelection.observations` (including slot
confinement and equal segment extents), and the same witness afterwards
under the same map. Factor out the known path so that parts 5b and 6b
can use it without a map. The replay lemmas above consume observations
inside this proof. The access proof must derive the protection tests.
Adding them to realization or to the hypotheses of `RowEditShares`
would leave a gap in the induction.

At an edit,
`RowAccess.factsAt` gives the operand through `boundSoFar` at the
access. `RowComparison.operand` takes a shared state in that same
store and an empty list of earlier bindings. Transport the actual
operand's source and append its remaining steps there. The event's
incoming state need not still describe every holder after a move.
For an exchange [OP-11] one must also relate the second write to the
target read before the first write. `argumentsApart` in
`Realizes.lean` concerns calls and updates.

For an end take, derive the comparison with the filled part from
`endWindowRefs`. Use the last slot for the consumption and the window
address for the later length write. `CompareAt`'s filled-slot clause
alone says nothing about equality of two bases when the range is
empty. Use the comparison at the cut before the filled part for an
apart answer and the depth bound of `RowComparison.above` for a
holder at or above the window. The two accesses must be tied by
`RowContext.endTake`. The access proof can take `RowEditWalk` as a
premise to prove `RowEditShares`. Discharging it with the walk proof
gives the statement `RowSharingInduction` consumes. None of the three
proofs uses `RowInvalidationSound`, the row induction or survival to
the end of the row. The table above describes the division of work.
The three open statements are in `OwnProofs/Interface.lean`.
`RowEdit.compose` checks how they feed the induction. The walk takes
one table of root declarations. The access argument must also relate
that table to the stack lookup after the instruction, including any
binding that supplies the type of an atomic state.

**Carrying the layout at a header.** A selecting alternative alone
does not identify the storage bases used to reach a leaf, as the
record example shows. `HeaderLayouts` asks the arriving valuation to
select through compatible bases whenever an assignment of the header
offsets does so. This concerns only the known path in the arrival
store. `TargetIdentities.known_header` transports the incoming path
under substitution, and `stable_known` permits shortening it. The map
is then renewed from the actual holder. For a retained identity the
proof uses the same incoming alternative and carries its suffix under
unchanged symbol values. Neither case asks for sharing on arrival.

#### Which facts are available at the binding and at replay? (#1337)

The [proof job on `4fbffb48f`](https://github.com/Ming-Research/Whitefoot/actions/runs/49775031398/job/153343313151)
checked the two probes below in
[OwnershipTargets.lean](../../../proof/Fixtures/OwnershipTargets.lean).

**A field of a temporarily ill-shaped parent.** `middlePair` uses one
declared program. The second lowering changes only the first write to
`x` at (0, 0). Both rows bind `r` to `x.0`, then replace `x` with
the same pair. That replacement ends the reference. The cuts immediately
before and after binding `r` are at one and two accesses respectively.
The binding writes only `r`. No access reads the parent to resolve
the field.

| First value of x | Program premises, entry agreement and walk | Capture and resolution give x.0 | Shared immediately after binding | Physical type at formation and after binding | Final type and fit |
| --- | --- | --- | --- | --- | --- |
| Pair | pass | yes | yes | u64 | u64, pass |
| Integer | pass | yes | yes | none | u64, pass |

Both return 0. `rowWalk` checks the static premises, empty answers,
constants, the symbol condition and realization on the walk from entry.
The premise audit above applies with no loop, no creation and no
reference parameter. The event prefix consists of the initialization.
There is no incoming `r`, and `targetsShared` holds there with an empty
map. `pairFormation` checks that the holder is valid at the next cut,
its only location belongs to the source resolution, and the machine
writes the expected reference. The replay of this prefix uses the same
empty earlier bindings as the capture. These are executable checks of
the instance. The proposed stronger binding theorem remains open.

`selStep` appends a field offset even when `partTy` cannot read an
aggregate parent. `fitsAfter` sees the restored pair. The correction
therefore needs evidence for the written source in the snapshot of
each formation, including one overwritten later. Check its physical
route from the declared root using the actual parent values. Permit
a vacant terminal slot. Expose the checked source and selection in
`RowContext.formations`. The binding proof must still connect them to
the recorded write and the location after the event.

**A referent step in a local walk.** `referentWalks` supplies four
locations directly to the local predicates. All select the same field
and pass the target tests for a write at that field. With a trailing
`deref` on the known path, `selectionReads` includes the field itself
and `wordsKept` fails. A trailing `deref` in a cover suffix escapes
that test, which reads only the known path. `argLocHolds` excludes both
unresolved examples. These probes do not claim a formed program can
produce either location.

Require the two exclusions explicitly on the local walks. In
`OwnProofs/Joins.lean`, `Resolved` currently speaks only of the
known steps. Carry the corresponding suffix fact in the static
`Paths` proof. `Ev.referentFormed` excludes a remaining referent step
after resolution through a binding. Extension appends only the
remaining steps, and a newly summarized cover has an empty suffix.
Use `FinalPass.goodAt` and `Good.event` along the event prefix for
the current holders, and `FinalPass.outGood` for a final survivor.
This leaves `wordsKept` to be proved from the edit.

**Which program premise rejects a duplicate?** `callsTyped` applies
`evTyped` to the selection. `programFormed` is a separate conjunct
of `RealizesProgram`. For the corrected negative fixture require
`missesOnly L ["callsTyped"]` and check the event itself.
`premisesMissed` alone omits the judgment, program form and argument
apartness that `missesOnly` also checks.

#### The second address of an exchange (#1403)

The [proof job on `8aceaec41`](https://github.com/Ming-Research/Whitefoot/actions/runs/49827987221/job/153528042313)
ran `exchangeSlots` in `proof/Fixtures/OwnershipTargets.lean`. The patched
row reads a ring and its first logical slot, then installs a replacement
ring and writes a slot. All three variants pass the fixture's program
premises. With the original head, the second read and write use slot 0
and the step realizes. With the head advanced, writing the saved slot 0
fails realization while writing the newly selected slot 1 realizes. The
probe uses the actual row interpreter and realization checks. Its exchange
operands are a ring and its descendant slot, which [OP-11] rules out. Its
writes are not the values read at the other operands, so since #1637 no
variant realizes its step, and `exchangeAddresses` reads the two address
checks on their own.

`evAccesses` lists the two operand reads before the two writes.
`accessesHeldFrom` resolves each in its own snapshot. `eventSelectionsMatch`
checks the saved selection for a take and a self-tail call, and leaves an
exchange's two pairs of access records unconnected. Check the address of
each exchange write against its operand read at that event's positions.
The corrected proof can use both the address selected before the writes
and the checked destination type at each write.

#### The store of an operand at a later access of one event (#1403)

`RowEditShares` takes `targetsShared` at the boundary store `s` before the
event and `CompareAt` at the store `x.before` before the access. The
comparison `CompareAt.2.1` asks `Loc.selectsUnder` of the access's own
location at `x.before`. For an operand that names no reference variable
`RowComparison.direct` gives it from `x.operandAt` and `x.before` alone. For
an operand written through a reference variable `r`, `RowComparison.operand`
reads `r`'s selection through `holder`, which asks `targetsShared` in the
store of the access, and the statement supplies it only at `s`.

An access after the first of its event sees a store the earlier accesses
changed: an assignment consumes its operands before it writes, a call or
`init` consumes its operands in order, and an update takes its target before
it evaluates the other arguments. Keeping `r`'s selection across those
accesses is `RowEditWalk` for `r` at each of them, with tests from `evStep`
surviving `r`. `RowEditShares` receives the correspondence facts of one
access only, so it cannot prove facts about the earlier ones. The statement
therefore takes the selection of the access's own location at `x.before` as
a premise, and the row induction (#1334) supplies it by advancing through the
accesses of an event and applying its access theorems to earlier accesses.
Per kind of access, in accepted programs:

- After reads only the store is the boundary store, and `targetsShared` with
  `RowComparison.operand` gives the selection. #1334 takes it from its
  boundary invariant.
- An assignment's write follows the consumption of its operands. The holder of
  the written place survived them (`evStep` checks `accessRejection` after
  `useLeaves`), so each consumption passed the tests for it and left the
  descriptor words its selection reads (`wordsKept`). #1334 applies the
  theorem to each consumption for that holder.
- An end take's length write follows the take, and the write of its target
  follows the length write (item 1617 put them in that order; the model had
  written the target first). Its address is the one the first length read
  saved (`takeAddresses`), and the result goes to a whole binding. #1334
  carries the window's selection across the last-slot consumption
  (`RowPopShares`) to supply the premise at the saved length address; the
  result write is `RowEditShares`'s.
- An exchange's second write follows the first. Both reads leave the store
  as it is, [OP-11] with decision `swap-excludes-possible-ancestry` excludes
  the first target being a proper ancestor of the second, so the second
  target still selects the address its read saved. #1334 uses the first
  write's prefix protection when replaying the selection of the second.

The conclusion about the store after the access is stated under
`rootTy` of that store, and the proved walk gives it under `rootTy` of the
store before. A read, including a read of an atomic binder on the way to
an object's state, preserves the store (`RowAdvance.read_store`). For an
edit, `stackRootTy` can change at an atomic state: it looks up the state's
declared type through a binder of a frame that holds it. An atomic begin
installs such a binder, and a write to a binder of another frame would also
affect the lookup if the frames shared an activation. The access theorem
takes equality of the root-type maps for writes and consumptions. It
proves that a covered edit leaves the running activation's atomic binders
untouched. A typed address starts from an owned binding or another kind of
root. A whole-binding edit in the theorem installs a reference bound by the
event, writes an own-mode declaration, or writes a machine temporary.
Program formation keeps reference bindings separate from atomic binders,
and every atomic binder has a reference declaration. #1334 uses this
protection with `FramesDistinct` to establish root type equality. It handles
the write that installs an atomic binder using its scope. The handle and
path reads of that begin stay in the access theorem. `FramesDistinct`
follows from `waitingStackOrder` (#1146).

`proof/Whitefoot/OwnProofs/RowEditAccess.lean` proves what does not depend on
the premises: the tests `keepsTests` of a write, a marked take and a
consumption from the static comparison (`keeps_write`, `keeps_consume`,
`write_tests`, `consume_tests`), the typing of every selected place and base
(`targets_typed`), the primitive-write case of `writeEffect`
(`primitive_no_proper`), roots with no declared type (`untyped_root_apart`)
and the length word of a storage (`word_apart`).

#### How `RowEditShares` is proved, and the end take's two accesses (#1403)

The proof reads the tests an access passed from the event's judgment and
not from the store. `evStep` of the event is a sequence of invalidations,
bindings and deaths (`RowEditEvents.Steps`); a reference that is valid
after it passed the test of every invalidating event on the way
(`Steps.survive`), and the event raises no rejection in an accepted program.
`RowEditEvents.cert_event` gives, for each access of the event's static list,
what the judgment answered a surviving reference's location: the write test
(`mayProperPrefix`, a marked take included), the consumption test
(`mayPrefixOrSelf`, or the test at the whole binding for a consumption of a
place of an own binding), or no question, for a place of a primitive type that
is no measure and for a whole binding with no own-mode or a primitive
declaration. `RowEditShares.lean` turns those answers and the selection
premise (`CompareAt` asks the access's own location to select its place) into
the tests `keepsTests` reads (`Apart`, `tests_of`), the descriptor words an
access leaves (`slotWordsKept`), the bindings it leaves (`bindingsKept`) and
its classification (`classified`), a typed address or a whole binding.
The whole-binding certificate identifies an atomic binder write by the
begin event that installs it. The access theorem covers the reads of that
event. It then applies
`RowEdit.rowEditWalk`. The pop clause is `pop_survives`. The proof uses no
post-edit validity, no equality of descriptors, no `RowInvalidationSound` and
no induction over nodes.

`RowPopShares` states preservation for the end take's last-slot consumption
and length write. `RowEditShares` covers its reads and result binding. The
filled-slot test can protect the holder's selections from the consumed slot.
For the length write, the missing fact excludes every storage step of the
holder at the shortened window, even one that selects an empty range. A
cover can also depend on that descriptor through its selected slot or range
base (`slotWordsKept`). Preservation by earlier accesses gives the selection
immediately before the write. Even the last-slot consumption can have left
the length and the holder's selection intact. Those facts do not relate the
selection's descriptor reads to the forthcoming write. `RowInvalidationSound`
would be circular as a source, because its proof (#1139) uses what #1334
delivers.

[TYPE-10] rules out forming a reference to `next` or `free`, even though both
parts compare apart from the filled slots. `partLocal` and `partAcrossTake`
in `Fixtures/OwnershipCounterexamples.lean` use a `Slots<u64>` with one spare
slot, form `r = &w.next` or `r = &w.free`, then take the last element and read
through `r`. The formation passes `callsTyped` at type `u64`. The judgment
gives `TYPE-10` at formation and `REF-2` at the read. A direct empty range of
the window is invalidated by the take even at offset zero. With different
reference parameters, the existing `emptyAtTake` cases distinguish an
unsupported positive apart answer for two aliases from a grounded answer
for different windows. The length at the range's bound is still available
after the slot consumption in both cases. It is the length write, which
follows the consumption, that can lose the bound at the same base.

A source for a future proof is the reason the judgment returned separation
from the filled part. [WIN-2] compares a range and the filled part at the
same window as overlapping. Where separation comes from an `apart` answer,
`AtComparedCut` and the first clause of `CompareAt` protect the range base
against the enclosing window. To finish, connect the surviving holder's
static answer to that clause or to the appropriate structural comparison,
then account for all storage steps of the known path and cover suffix and
the cover's `slotWordsKept` obligation. #1403 left `RowPopShares` open.

#### Comparing the window before the end take (#1530)

On `b64ce9cf8` the statement in `OwnProofs/Interface.lean` is unchanged
from #1403. The following is a derivation to formalize. The execution
results below are from the fixtures. They do not certify the derivation.

**Which selection to compare.** Let `s` be the store at the start of the
pop, after the preceding events of this node. Let `q` be the place in
`RowRun.endTake`, and `y` the selection of the value held at the surviving
reference's binding in `s`. The useful public conclusion is
`RowComparison.NoProper (.one q) y`. A target may equal the window. A
range base may neither equal it nor be below it, even for zero elements.
This is the comparison requested in #1139's research at `b9e7f6168`.

The access premise supplies a location extended by `last` or `len`.
Removing the extension from a cover leaves its anchor unchanged. Enclosing
the last slot at that anchor alone does not establish a selection of the
parent window. Instead use the first length read. In `take_agrees` in
`RowPrefixWindows.lean` the address reads and the three word reads
leave the store and the reference lookup table unchanged. Keep the
length read's operand evidence at this cut. Split `RowEdit.fresh` at its
final measure step. The prefix resolves to `.one q` by
`RowEdit.fresh_resolves` and uniqueness of the resolution in `endTake`.
The step's `parentFits` gives `storageAt` there.

Use `RowBinding`'s source-location argument with the actual `boundSoFar`
at this cut. The prefix supplies the newest binding, and the first
read supplies agreement on the saved parameter roots. The pop passed
`accessRejection`. Its `evTyped` checks the path ending in `last`, so
`slotStepTyped` permits a referent step only at position zero on a
reference binding. Thus the source argument gives one resolved location
`l` selecting the window under the boundary map. From `targetsShared`
take one qualified witness of the holder with location `r` selecting
`y` under **that map**, including its mapped suffix. Keep the two checks
on the same candidate through a join. `take_agrees` uses `positionFacts`.
Apply `rowPrefixCorrespondence` to the first length read to get the
full `factsAt`, including the root, range and comparison facts at `s`
for `rowComparisonSound`.

**Where separation occurred.** Apply `RowEditAccess.pop_survives` to
this pair. For `atOrAbove r l`, `RowComparison.above` bounds the depth
of `y` by the depth of the singleton and gives the sibling condition
for `noProper_depth`. Otherwise `judgeLoc` separated `r` from `l` extended
by `filled`. If it also separates `r` from `l`, the overlap implication
of the second clause of `CompareAt`, with the result reversed, suffices.
The following cases exhaust what appending that one step can change
(`Places.lean`, [OWN-7, WIN-2] in `spec/next/kernel-spec.md`).

| holder, window | comparison that can change |
|---|---|
| two paths | full paths |
| cover, path | common-length cuts of anchor and path |
| path, cover or covers of different identities | none, since the window anchor stays fixed |
| covers of one identity | relative suffixes from the same mapped selection |

For the mixed cut, write `m` for the length of the window path. Only
an anchor longer than `m` changes the cut. It is then cut at `m + 1`,
including the position beside `filled`. Distinct roots separated by
`rootsApartFor` remain separated on the resolved shorter paths. For
a positive `.apart` keep the **original ordered question**, including
that longer cut on the holder side. Use `Selected.cut` or
`Selected.shorten` and `Cut.comparedAt` for the holder. On the other
side use the second alternative of `AtComparedCut` with the unextended
location and `.one q`. As in `Cut.comparedAt`, presence of the known
selection and `formation_lookups` transport `locHolds` to the formation
store. The first clause of `CompareAt` now puts `y` beside `.one q`.
Reverse this and apply `noProper`. No answer on a shorter pair is needed.
The final clause, `filledPart`, only excludes coverage by individual slots.

**Stopping the common walk at the window.** Factor the induction of
`ov_besideFrom` in `OwnProofs/Overlap.lean`, keeping that theorem's
statement. Write `walk o xs` for `xs.foldl (ovStep tc val s) o`.
Take the same hypotheses on the common start `o`, the cells, the entry
answers and the current store, with `OkFrom` for `as` and `bs` alone.
The proposed helper has the following implication.

```text
judgeSteps tc pr base as (bs ++ tail) same = .disjoint →
  let x := walk o as
  let y := walk o bs
  let rs := as.drop bs.length
  (ApartBaseO x y ∧ ApartBaseO y x) ∨
    (x = walk y rs ∧ ∃ base' same', judgeSteps tc pr base' rs tail same' = .disjoint)
```

When `bs` ends, the second alternative holds with the current `base` and
`same`. An empty left list cannot give a disjoint judgment. For two
nonempty lists, `.separates` and transparent index or segment pairs with
unequal offsets already give the first alternative by `ov_beside_tails`
on the remaining **unextended** walks. An identical pair or a transparent
pair with equal offsets gives equal next selections. Reuse
`continueWalk`'s transport of sibling, distinctness and bound facts and
extend the comparison base on the left. Dropping a step on each side
leaves `rs` unchanged. The `.overlaps` verdict contradicts the hypothesis.
With `tail = []` the residual judgment cannot be disjoint, giving the
original theorem for all its callers.

For `tail = [.part t .filled]`, keep the holder steps as compared and
remove just the appended step from the window walk. In the mixed case
that includes the step, the holder list is still cut at `m + 1`.
For paths start at `rootSel`, use `Cut.facts` at the actual holder cut
and the unextended window, and use `Selected.exactPath` for the window.
For suffixes start at the same well-formed mapped selection and use
`ov_stepsFrom`. In each case the holder walk encloses the targets and
base, and `Sel.matchesCapture_prefix` for a singleton fixes the end of
the window walk at `some (.one q)`. The first alternative therefore
gives separation by
`beside_of_walk` and `beside_under`. In the second, `rs` must be nonempty.
The right list has just one step, so its pair must separate immediately.
Inspecting `stepJudge` leaves only a part (`next` or `free`) or
`.measure i` with `i < Layout.slots` on the holder side. Even an empty
range overlaps `filled`.

* Carry absence of part steps on the known path and the cover suffix
  in the proof of `Joins.PathFacts`. `Good.resolve` gets it for the
  written steps from `accessRejection = none` and `namesPart` [TYPE-10].
  Substitution appends the remaining steps. Range and payload formation
  append a range and a payload, respectively. Parameter and state roots
  start with no steps. Joins retain candidates or take a prefix
  (`anchor_pre`). `asOwn` and conversion of a rebound cover at a header
  discard its suffix, and `headerSteps` changes offsets only. These
  cases carry the property through the existing induction over passes.
* For a measure, the second alternative starts `rs` at `.one q` itself.
  Use `Joins.enclose_prefix` on the steps after the measure, which contain
  no dereference. The word `q.below [i]` then covers every target and any
  base. This contradicts `RowEditAccess.word_apart` using `storageAt` at
  `q` and `targets_typed` for the qualified holder. A range supplies a
  typed storage base even when it supplies no element. This uses no
  claim about measures in provisional loop summaries.

This would change the internal induction used for ordinary comparisons.
Keeping that proof separate and tracking `Inv2` in a second induction
would leave it untouched, but would repeat the analysis of transparent
steps and require a further equal-or-apart argument at the measure.
The shared induction also avoids reconstructing a shorter judgment on
the holder anchor. The different-root `.apart` case above still needs the
original question.

**What passes to another witness.** Counting from the length read,
the two accesses in `RowPopShares` are at offsets 3 and 5. Offset 4
writes the result binding and belongs to `RowEditShares`. Align stores
by the prefix snapshots. For offset 5, follow the held reference back
through 4 and 3 by `reference_after_put`. The destination has own mode
and the holder has reference mode. The consumed place has a nonempty
path. At offset 3 the store is already `s`. Uniqueness of `root?` and
`Held.targets` now transfers both exclusions to any `RowSelected` for
that binding in the relevant pre-access store. It gives no equality
of locations or of descriptor reads.

Both edits are strictly below `q`, hence neither covers a target or a
base. To classify the length write, suppose a storage step of the
requested witness starts at `.one q`. The prefix argument of
`RowEdit.observe_walk` through `encloses_after_step` puts every target
strictly below `q` and any base at or below it. Either a reference target
or a range base contradicts the transferred exclusions. Apply this
argument to the known walk and, for a mapped witness, also to its
suffix. For the consumption, the slot itself has a typed address. For
the length write, `fresh_measure` on its operand gives the typed parent
in the store immediately before the write. Use the address of this
parent and both exclusions in the coverage argument of
`RowEditClass.slot_words_kept`. A word missed by the parent is also
missed by its length child. This covers `len`, `head` and `cap` of
the storages behind a cover's slots and base, including an empty range.
`RowEditWalk` then handles the descriptor reads and segment
extents of that witness. This needs no whole-window write, restored
frame invariant or post-edit selection as input.

The implementation exposes `RowPop.window_noProper` at the operation
entry and `RowPop.window_noProper_selected` at either window edit.
`RowEdit.projected_encloses` supplies the same projection argument to the
edit replay and the window's descriptor exclusion.

**Execution evidence.** The [proof run on
`be75b42f2`](https://github.com/Ming-Research/Whitefoot/actions/runs/50583440798)
checked `takeGround`, `takeSelection` and the separate `ApartGround`
diagnostic in `Fixtures/OwnershipTargets.lean`. The merge at `b64ce9cf8`
changed only imports in that file and `OwnershipCounterexamples.lean`.
For the three `takeCases` the actual range is empty at offset 1. The
last column follows from the observed bases by the definition of
`NoProper`.

| window and range base | positive answer | ground failure | holder survives | window misses base |
|---|---|---|---|---|
| same | yes | yes | yes | no |
| same | no | no | no | no |
| distinct | yes | no | yes | yes |

All three executions exit with zero and satisfy the query on the
range and filled slots. The first loses sharing at the length write
and lacks the covering read. Adding both entries for the aliases fails
the caller comparison. The second lacks survival. The third keeps
sharing. In `OwnershipCounterexamples.lean`, both `emptyRangeAcrossTake`
offsets 0 and 1 give [REF-2] on the later read, and `wholeDuringTake`
keeps the window target even while `heldFits` is false between edits.
The [shared cursor execution in
#1139](https://github.com/Ming-Research/Whitefoot/actions/runs/50573294838)
also distinguishes a surviving window from an invalidated slot. The
substituted slot and empty range at that cursor's anchor fail
`readsBelow`. None of these executions refutes the comparison under
all its premises.

#### The node induction and its open cases (#1334)

Read at `50ea9044f` (main at `7f6dc95a6`), with the branches of #930 at
`0ec63368b` and of #1517 at `ffc09cbe6`. The paragraphs before "What is
proved" are a derivation from the definitions, made before the proof.

**What carries a witness.** `RowEditShares` and `RowPopShares` keep the
witness of a holder valid both before and after the access's event
(`h ∈ (evStep c a e).1.holders`, `h.invalid = none`) that the event does not
bind. A read leaves the store, and so every witness, as it was
(`RowAdvance.read_store`). The induction walks the accesses of each event in
order and applies the access theorem that fits each access that is not a read.

**The selection premise.** Each access theorem asks that the access's own
location select its place in the store before it. For a `.path` location
`factsAt` gives this through `accessMatches` and the entry roots. Only a
`.cover` needs a walk from `G`, and a holder's witness supplies that walk
(`RowComparison.operand`, `Selected.extend`). By `evAccesses`
(`Realizes.lean:210`), three kinds of access go through a reference after an
access of their own event that is not a read: an assignment's write, an
exchange's second write and an end take's length write. Consumptions are rooted
in an own-mode binding or a state (`consumeRejection`, `Ownership.lean:387`),
and binding writes are at `bindingLoc`, so both are `.path` locations. An
assignment checks the holder of its written place after the operands' uses
(`evStep`, `References.lean:536`). An exchange's second holder survives the
first write if [OP-11] (decision `swap-excludes-possible-ancestry`) implies a
negative `mayProperPrefix` against that holder's own location, which is still
to be confirmed.

**What the implementation found (#1334).** A referent step fails `parentFits`
(`Realizes.lean:1835`), so the fresh resolution `accessHeld` checks shows that
an access's written steps hold no referent step. The other findings are these:
- The end take. A probe lowered `x = take_back(x.w)`, with `x` a node whose
  window holds one node that itself holds two. It also lowered the same take
  through `r = &x.w`. It ran on commit `ae39c0cfe` (GitHub Actions run
  50632715821) and was then deleted. For both programs the judgment accepts,
  `programFormed` and `callsTyped` hold, and `checkRun` reports the take's node
  unrealized, with `RowEventsAgree` and `FrameAgrees` findings. After the take's
  row the new value's window has length 0 while slots 0 and 1 still hold their
  nodes. The length write lands in the value the result write put there. The
  model wrote the result binding before the length (`Realizes.lean:253-262`);
  item 1617 corrected the order, and the two programs are now fixtures of
  `OwnershipTargets.lean` (`takeUnderDestination`,
  `takeUnderDestinationViaRef`) that realize their node and keep the window's
  length 2 and both slots.
  The specification makes `take_back` write the window's length
  (`spec/next/kernel-appendix.md:168`, `spec/next/kernel-spec.md:1482`), and
  `set` evaluates its right side before its target (`spec/next/kernel-spec.md:497`).
  `RowPopShares` asks no selection of its access's location: its proof never
  read that premise. Both of its accesses are at the window the take's first
  length read resolved at the event boundary (`takeAddresses`).
- The assignment. `writeEffect` (`References.lean:142`) ends every holder that
  some location of the written place may be a proper prefix of. That includes
  the written place's own holder: a reference whose targets are `x` and
  `x.w[i]`, as a join can leave them, is ended by `r^ = y`. `RowEditShares`
  does not carry such a holder. An assignment can consume a moved operand, or
  write the displaced value's temporary, before its write (`evAccesses`,
  `Realizes.lean:212`). When it does, no merged theorem gives that holder's
  witness at the write. `RowEditAccess.Case` reads the holder's survival of the
  whole event only in `Case.pop` and `Case.conclude`. In `Case.conclude` that
  survival gives the judgment's answers for the access (`Answers.of_in`).
- The exchange. It checks both holders before either write (`evStep`,
  `References.lean:554`). [OP-11] is judged only by L5's `judgeOp11`
  (`OpJudgments.lean:631`), and no L4 premise reads it. So nothing in L4 keeps
  the second write's holder through the first write.

**The atomic begin.** `evStep` binds the statement's binding by `bindRef`
(`References.lean:595`), and `Ev.boundRefs` does not list it
(`References.lean:726`). So `RowBindingShares` gives no witness for the new
holder, and `RowEditShares` excludes the binder write through its premise. The
write changes the root value that `stackRootTy` reads for a state
(`Realizes.lean:1731`). On main, nothing prevents a valid holder from
selecting under a state whose type that lookup takes from a stale binder.
#1517's `atomicSources` requires that, at a begin, no valid holder, reached
entry or argument temporary of the running frame or of its callers holds a
reference into state. With that premise, the binder write and the change of
`stackRootTy` at state roots leave every other witness as it was. The new
holder's typing comes from `beginAtType` of `SharedStates` in the store the row
leaves (`Realizes.lean:2762`), once the object's creation is recovered.

**Arbitrary selections.** `keepsTests` reads only `w.targets` and
`w.held.base` (`Interface.lean:530`). `RowSelected` fixes both from the store
(`RowSelected.root`, `RowSelected.places`), so the tests for the witness in a
store give the tests for every selection in that store. A holder valid at a
later boundary, with no binding in between (`SurvivesTo` on #930's branch), is
valid after its access's event by `EntryHolder.earlier_of_unbound`
(`RowEntryHolder.lean:171`).

**The call projection.** `RowCallApart` compares the places the callee
writes, taken from the machine's binding, with the holder's binding in the
store the row leaves. The final boundary supplies that holder's witness. Where
an argument goes through a cover, its selection needs a walk of its own
location in that store. The reference it goes through can be ended by the call
itself after the arguments (observation 5307, from #930's research), and then
`RowEditShares` does not carry it. #930's branch relates the machine's bindings
to the arguments (`CheckedCall`, `argsMatch` in `CallSteps.lean`).

**What is proved (#1334).** `OwnProofs/RowShares.lean` proves
`RowBoundaryWitnesses`, `RowKeepsSharing` and `RowCoversApart` from
`framesDistinct`, `rowComparisonSound`, `rowPrefixCorrespondence` and the
three access theorems, and none of `RowInvalidationSound`,
`RowEventsAgreeShared` or the frame invariant's theorems. It walks each event's
accesses in order and carries the witness of every holder valid before the
event that the event writes no reference to (`Passes`):
- The end take. `RowPopShares` no longer takes the selection of its access's
  location. The model's order of the take's two writes, found above, is
  corrected by item 1617.
- The assignment. `RowEditAccess.sharesOfAnswers` carries a holder on the
  judgment's answers at each access, in place of its survival of the whole
  event, and `rowEditShares` follows from it. The written place's holder,
  valid after the operands' uses, is carried across them to the write
  (`held_passes`).
- The exchange. Under the answer to item 1334's question `exchange-order`
  (option 1), `argumentsApart` requires that the first write's static effect
  leave valid the reference the second operand goes through (`exchangeKept`),
  the part of [OP-11]'s exclusion of possible ancestry a run needs. The
  accepted case `op11-pos-swap-same-place-admission`, transcribed as
  `swapSamePlace`, meets it, and `probeAncestorExchange`, the shape of
  `op11-neg-wildcard-ancestor-exchange`, is accepted by chapter 7 and fails
  it (`OwnershipCases.lean`, `OwnershipProbes.lean`).
- The atomic begin. It is its node's only event. Its binder write is the
  node's one access that is not a read, so it starts from the row's entry
  roots (`begin_write`). It changes only the binder's root, which has no root
  type, and the root types at state roots, which no valid holder selects at a
  begin (`atomicSources`), so every other witness is kept (`witness_moved`).
  The binder selects the state its control names, whose root type is the
  binder's declared type (`beginAtType` of `SharedStates`, with the creation
  `WalkOrder.objects` recovers from the machine's walks).

`RowShares.accessWitnesses` gives the witness before each access of every
holder valid before and after its event that the event writes no reference to
(`refWrites`, which also lists an atomic begin's binder). `RowCoversApart`
follows because an event with a written access at a cover writes no
reference, and a later event that rebound the holder before the surviving
boundary would record its binding after the access (`carried_of_survives`).

**What is proved (#1612).** `OwnProofs/CallSteps.lean` proves `RowCallApart`
and assembles `RowSharingInduction`. Neither takes `prog.sequential`,
`RowInvalidationSound`, `RowEventsAgreeShared` or a theorem of the frame
invariant. `CallEntryAgrees` no longer takes `RowCallApart` as a premise.

`RowCallApart` speaks only of a structural write, one whose substituted path
has a declared type that is not primitive. It was false of a primitive write,
and so was `waitsHeld`, whose protection then read every write:

- `otherArm`: `main` holds `r = &e.0[0]` while `e` is the variant with the
  window and calls `f(&e)`. `f`'s row writes the other variant's `u64`, and
  `f` writes it only after a test of the variant. The payloads of two variants
  have the same place index in the machine, and selecting a row's places reads
  no tag, so the place selected for the `u64` is a strict ancestor of the
  element `r` names. [REF-2] keeps `r`, since the write is primitive. The
  program met every premise and exited 0 with `r` valid, while the frame
  invariant failed in two states
  ([run 51104077486](https://github.com/Ming-Research/Whitefoot/actions/runs/51104077486)). It is an accepted
  program, so the statements changed.
- `primitiveField`: with a type table that gives the primitive `u64` a field,
  `g`'s row writes a `u64` and `h`'s row writes that field of it. `h`'s
  structural write then lies under `g`'s primitive entry alone, so protection
  from `g`'s structural writes does not give protection from `h`'s. The
  program met every premise
  ([run 51106745199](https://github.com/Ming-Research/Whitefoot/actions/runs/51106745199)). No source program
  has such a table. The premise `structuralWritesCovered`, a part of
  `rowsCover`, refuses it; every accepted case meets it.

The proof takes the holder's witness at the final boundary. The argument's
binding is not read through the reference it goes through, which the call may
have ended: the checked call gives the machine's binding, and the locations of
the argument have the root types of the boundary store. A place the row selects
below that binding is then compared with the holder's targets by the
judgment's answer, and with a range's base separately. An empty range, which
selects no place, still has its base compared.

A proof that a frame's step keeps a waiting frame (#1144) splits the frame's
own writes by the declared type of the written place. A primitive place has
no place below it, so its write is above no reference's target. A structural
write is under a structural entry by `structuralWritesCovered`.
`proof/Fixtures/OwnershipPayloadWrites.lean` holds both programs, a nested
call of `otherArm`'s form, and states each part of the clause refuses.

**The statements' text.** The two branches state `RowBoundaryWitnesses` and
`RowCallApart` identically. Their `rowApartFrom` docstrings and their
`rowsApartHeld` bodies differ, so the second branch to merge will meet a
conflict there.

### Block E's corrections (#818)

Block E's research found twelve programs the model accepts, each run through
its transcribed lowering with no patch, before block E's proofs. The `proof`
check confirmed every value below on commit `dc20f3718` (GitHub Actions run
48121938001; the first ten also on `bee6b1e7d`, run 48120528145), where every
premise that judges the program alone held (`premisesHold`) and every step
realized its node unless the row says otherwise. On the model with block G's
corrections (commit `fba131ac4`, main at `d45058f04` and none of block E's
edits; run 48133154205) the checks of `backSucc`, `oneSided`, `exitedInLoop`,
`resliced`, `entryHead`, `recaptured`, `capturedThenOwed`, `staleAlias` and
`leftInArm` held as first written, while `stateOutlives`, `tempRef` and
`twoLoops` no longer met `premisesHold`: block G's typing refuses their
formations (`callsTyped`), the last because its formation `r = &r^.0.0` binds
a `u64` place to `r: &Outer`, a slip of the probe.

| Instance | What its run showed | Statement it bears on | Why | Correction |
| --- | --- | --- | --- | --- |
| `backSucc`: `y = move x` in a node that names itself as its successor | on the edge from the node to itself the frame agrees with the state after the node and not with the state on entry; `ConsumedNotReused` finds `x` at the node | `EdgeKeepsAgreement`, `ConsumedNotReused` | `preds` reads earlier nodes only, and neither `accepted` nor `programFormed` judged where an edge goes | `programFormed` takes the edge condition `Body.edgesFormed` beside the nodes' form (`programNodesFormed`) and block H's conditions: a successor is a later node, a backedge returns to a node not after its own; `EdgeKeepsAgreement` takes `programFormed` |
| `oneSided`: `r = &x` on one edge of a branch, the run taking the other | the edge into the join agrees with the state after its node and not with the join's; `r` is valid by the analysis there and not by the trace | `EdgeKeepsAgreement`, `StaticValidityIsRefValid` | `joinHolders` kept, valid, a holder that one input lacks | a holder that an edge into a join does not bind is not valid there (`unboundOnEdge` in `joinHolders`, joined over the edges by `joinEdges`) [REF-1] |
| `exitedInLoop`: `r` in scope at a loop's head, its scope ended in the body | the head's frames agree until the body's scope exit and not after; `r` valid by the analysis and not by the trace at the head and after the loop | `ScopeExitStepAgrees`, `EdgeKeepsAgreement`, `StaticValidityIsRefValid` | `headerHolders` left a head's holder that a backedge's state lacks as it was | in `headerHolders` a backedge's state that lacks the variable stands as a holder with no location that is not valid (`unboundOnEdge`), and the fold's rule for a backedge's holder applies to it [REF-1] |
| `resliced`: `part = &a[0..4]`, then a loop that sets `part = &part^[1..3]` | the edge into the head does not keep agreement, and the rebinding's step is the first not realized (what it leaves) | `EdgeKeepsAgreement`; the step relation refuses a faithful lowering | the head's cover is anchored at `a[0..4]`, whose places are the elements, and `locHolds` asked that one of them cover the reference's base `a`, which a range selected below them keeps (`selStep`) | `locHolds` holds a cover's range whose base is the base of the anchor's own range |
| `stateOutlives`: `r = &h.state` outside an atomic statement, then `h` leaves scope | the frame agrees after the scope exit and not from the first owed step on; `r` valid by the analysis and not by the trace | `OwedStepAgrees`, `StaticValidityIsRefValid` | `staticRel.rootIs` reads binding roots only, so no event ends a reference rooted at an object's state | block G's typing of formations (`evTyped` in `callsTyped`): an object's state has no type (`Body.placeTy`); a model that gives it one, as atomic statements will need, meets the program again, and its section's last guard then fails |
| `tempRef`: `r = &$old0`, the temporary an assignment displaces its old value into | the frame agrees at the machine that owes the temporary's release and not after it | `OwedStepAgrees`, `StaticValidityIsRefValid` | no judgment ends a reference to a binding the body does not declare | block G's typing of formations: a binding the body does not declare has no type |
| `twoLoops`: `r = &o`, a loop that sets `r = &r^.0.0`, a second loop, then `o.0` assigned | the edge into the second head does not keep agreement; after the write `r` is valid by the analysis and not by the trace | `EdgeKeepsAgreement`, `StaticValidityIsRefValid` | from the second round a head's summary stands in place of what its entering edges give (`overrideHolders`), so the first loop's cover never reaches the second head [REF-1] | block C's (#816) |
| `entryHead`: a loop whose head is node 0 and that rebinds a reference parameter | the backedge to node 0 does not keep agreement; the parameter is valid by the analysis and not by the trace at the return | `EdgeKeepsAgreement`, `StaticValidityIsRefValid`, `StartAgrees`' comment | `runPass` gives node 0 the entry state whatever its summary | block C's (#816) |
| `leftInArm`: a branch whose true edge initializes `x: Box<u64>` and reaches the join with no scope exit | the return leaves `x`'s allocation in its activation (`ReleasedExactlyOnce`'s finding); the frames agree as the invariant stands | `ReleasedExactlyOnce`; `EdgeKeepsAgreement` once the invariant says a dead binding owns nothing (#821) | `joinLive` keeps the bindings in scope on every edge and judges only their liveness, so a binding live on one edge is silently neither in scope nor live at the join | block H's (#821) |
| `recaptured`: `r = &y`, then a loop that forms `r = &x[i]` twice | at the formation's second step the frame does not agree | `FramesAgree` | the head's summary holds the formation's own symbol, which the formation reads again while `r` holds the element the last iteration selected; one valuation of a machine and a frame cannot give both values | block D's (#817) `CapturesKept`, false of the run at both of the formation's steps: `r` names the symbol on entry to the formation's node, and the run's valuation moves it from its own number to 0 at the first and from 0 to 1 at the second; then #1149: the head describes `r` as `y` or `x[ι]`, `ι` its opaque identity [REF-1], no valid reference names the formation's symbol, `ι` takes on each arrival the index of what `r` holds, and the run is clean |
| `capturedThenOwed`: `r = &x[i]`, then `i = 1`, whose step owes a release | at the machine that owes the release the frame agrees under the run's valuation and not under one that gives the symbol `i`'s value there | every statement that concludes agreement at a machine that owes a step | `RealizesProgram` and `ProvesHolds` read the valuation at running frames only, whose strand owes nothing | block D's `CapturesKept`, which reads the first frame of a strand that owes a step too: the step into the machine owing the release keeps the symbol under the run's valuation and does not under the one that moves it there (`owedMoved`) |
| `staleAlias`: `r` carries `&x[i].0` around a loop; in the body `q = &r^`, then `r = &x[i].0` again, a write of `x[j]` with `i != j` true and proved there, and a read of `q^` | the analysis accepts the read; the trace has ended `q`; the frame does not agree from the write's node on, and the read's step does not realize its node, so no statement's premises hold of the run | the valuation premise; REF-1's opaque identity of a rebound index | the judgment separates `x[j]` from `q`'s `x[s].0` by a fact about the index read in the body, while `q` holds the element the last iteration selected | block D's `CapturesKept`, false of the run at the body's formation on its second step, which moves the symbol from 0 to 1 while `r` and `q` name it; then #1149: the head's summary names `x[ι].0`, `ι` its opaque identity [REF-1], the fact names the body's symbol and not `ι`, so the write ends `q` and the model rejects the read with REF-2 at node 11; with the read before the write (`staleAliasReadFirst`) the program is accepted and its run is clean |

`proof/Fixtures/OwnershipCounterexamples.lean` holds a section for each of
`backSucc`, `oneSided`, `exitedInLoop`, `resliced`, `stateOutlives` and
`tempRef`, and for the three of block D's defect, whose sections keep the
probes' checks; the file of probes is deleted. `twoLoops`, `entryHead` and
`leftInArm` have no section here: block C's and block H's sections hold the
same defects, and their rows above keep the commit and run.

The corrections' runs. On commit `24b5d973b` (run 48133163029) the edge
condition alone refused `backSucc`, `resliced` with the base clause ran clean
(every step realized, no `FrameAgrees` finding, both sides of the edge into
the head agreeing), and no other `#guard` or expectation under
`proof/Fixtures/` changed, the transcribed cases' among them. On commit
`b64677bf1` (run 48135880585), with the edits to `joinHolders` and
`headerHolders` on the fold main has, every section's guards held: `oneSided`
and `exitedInLoop` run clean, the analysis holds `r` not valid at the join and
at the head, and no other `#guard` or expectation changed.

`recaptured`, `capturedThenOwed` and `staleAlias` are instances of the defect
block D's research (#817) found in `Realized.val`, and their correction is
block D's. `recaptured` and `staleAlias` add that a loop head carries a
formation's own symbol in its summary: REF-1 gives a rebound index at a
header "a finite opaque identity distinguished by loop, holder, path and
endpoint", which the model does not have, so a premise that a symbol in a
valid reference's location keeps its value leaves out every run of a loop
that forms an indexed reference again while carrying it past the head.
`leftInArm` broke none of block E's four statements as the invariant stood.
Block H's sections hold the same defect as `joinScope`, with a backedge and a
self transfer that lose an owner the same way (`backedgeScope`,
`transferLocal`), and block H corrected them with a scope condition in
`programFormed` (`scopesClosed`), together with the invariant's conjunct that
needs it (conjunct 7), so block E adds no condition of its own for this row.

The loop-head correction is written so that it reads the same on main's fold
and on block C's (`headerHolders old cur h backs` on its branch, `50a773263`,
a summary that holds only what the backedges add): the backedge's holder is
`(s.holders.find? (·.name == g.name)).getD (unboundOnEdge { name := g.name,
targets := [] })`, and the fold's rule for a backedge's holder applies to it,
in place of the case that leaves the description as it is where the state
lacks the variable (`| none => acc` there). On main's fold it leaves the
head's locations and ends their validity; on block C's it contributes no
location to the summary and ends the summary's validity where the head holds
the variable valid. Whichever of #816 and #818 merges second carries that line
onto the fold it finds, and `exitedInLoop`'s section, which asserts a clean
run, fails the `proof` check of a merge that drops it. With block C's node-0
correction, `StartAgrees`' comment says that node 0's state is the entry
state, whose reference variables' descriptions are joined with the header's
summary where node 0 is a loop head (`enterHolders`).

The corrections were tried once before, on commit `bd369b423` (run
48120535550), and taken back (`fdf06f8fc`). As tried: a holder that an edge
into a join or a backedge does not bind is not valid there; the entering
description joins a head's summary in every round, node 0 included (block
C's part); a cover accepts the base of its anchor's own range; and three
conditions on a program beside `programFormed`: the edge condition above, a
condition that an event's written places are rooted at a declared binding or
a named constant with a referent step only first and only below a reference
variable, and one that no node reads again a symbol a valid reference's
location holds on entry to it. In that run the edges of `oneSided`,
`exitedInLoop`, `twoLoops`, `entryHead` and `resliced` kept agreement on both
sides, their runs reported no `StaticValidityIsRefValid` and no `FrameAgrees`
finding, and `resliced` realized every step. Every other `#guard` and
`expectEq` of `proof/Fixtures/` passed unchanged, and no program of the
transcribed cases, of `OwnershipCounterexamples.lean` or of
`OwnershipProbes.lean` broke the first two conditions. The run's two failures
were expectations of `staleAlias` written wrongly: the facts were asked at
nodes before `x` exists, and the read's step was expected to realize its
node. Of the three conditions only the first is added. The third is block D's
premise on captured symbols. The second is not needed: block G's typing of
formations, merged since the trial (`evTyped`, a conjunct of `callsTyped`),
asks that a formation's place, a range formation's base and a selection's
place have a type (`Body.placeTy`), which a place rooted at an object's state
or at a binding the body does not declare has not, and only those three
events and a reference parameter bind a holder (`Ev.boundRefs`). This
argument covers the declaration at the root. For the position of the
referent step, see `deadReferent` in #927 below.

Not tried in a run by block E: that every edge keeps liveness (a binding live
after a node is live on entry to each node its edges reach), which `leftInArm`
breaks. Block H's `scopesClosed` gives it for an accepted program, since
`joinLive` and `loopAgreement` refuse a binding in scope on both sides whose
liveness differs (reasoned from the two definitions, not run).

### Block E's scope exits and pending work (#927)

Can a field move and a whole-binding reinitialization share a row while
keeping the release of the old owner's parts separate from the new value?
[WIN-3] and [PROV-7] give the old parts, [OWN-17], [SET-1] and [WIN-4] give
the store after the move, and [STOR-3] gives the order. The test is the
lowering in `proof/Fixtures/Lowering.lean`, over the same field moves
in `proof/Fixtures/OwnershipCounterexamples.lean`. Compare a row boundary
that carries the right side in a typed binding across the old releases
with moving the rest of each owner to a private temporary in that row.
Use a one-field owner, repeated replacement with distinct handles, and a
nested move with handles both inside and outside its parent. Keep the
ordinary field move and the wrong walk at an emptied owner as controls.

Reject a representation if the source operation has no faithful lowering,
the new value is missing after the releases, a handle ends out of order
or twice or is lost, or a run fails the program, realization, frame or
release checks. Compare the necessary changes to the other blocks' premises
where the existing checks require a different representation. A second,
independent question is whether a self transfer can realize a scope exit to
an ordinary successor. Change only its control on a graph with that edge and
check agreement at that successor and which step first fails realization.

#### What the runs showed

With the ordinary lowering and no patch, `rebuildFromField` moves the
only field of `h` into a new value of `h`. At node 2 the pairs (pending
count, frame agrees) were `[(1, true), (0, false)]`, with `premisesHold` and
`realizedThroughout` true (`b9750e136`, [proof](https://github.com/Ming-Research/Whitefoot/actions/runs/48962711151)).
In `Whitefoot/Realizes.lean`, `siblingReleases` ends with the original
binding, even for an empty remainder. The fixture's `evRow` writes the new
value before `nodeRow` hands the list to the machine. A pending release
carries a place and a walk. `pendingStep` in `Interpreter.lean` uses `release` in
`Objects.lean`, which reads and clears what is there at that step. Thus the
new and the old owner cannot share that place while the release is due.

The [expanded comparison](https://github.com/Ming-Research/Whitefoot/actions/runs/48963439976)
at `fd5cd8cb8` used the same lowering. The numbers below are object indices
in handle-end order. The expected order follows [WIN-3] and [STOR-3].

| Case | Store in the same row | Store in the following row |
| --- | --- | --- |
| Only field | Frame disagreement after release | Clean exit |
| Two replacements, each reusing the box and changing the handle | No normal exit, `RowsKeepHandles` at node 4 and frame disagreement with releases due | Clean exit, 0, 1, 2 |
| Move `h.0.0`, leave handles in `h.0.1` and `h.1`, install another pair | No normal exit, `RowsKeepHandles` at node 8 and frame disagreement with releases due | Clean exit, 1, 0, 2, 3 instead of 0, 1, 2, 3 |

The third row isolates a second fault even with separate owners.
`siblingReleases` listed every outer sibling before descending. Both trials
descend at the field's own position between the earlier and later siblings,
also for a payload, keeping the owner's node last. Only the struct example
above distinguishes the nested order in this comparison.

The same run let `transferAsExit` realize every step. It changed only the
transfer's control, to an empty scope exit along an ordinary successor.
The transferred parameter was present at function 1 node 2, whose state
held it dead. The transfer is already its node's only event, as
`nodeFormed` requires. Both trials also disallow a transfer in the events
matching a scope-exit control (`controlMatches`). The first unrealized
step is now function 1 node 1.
This preserves the cleanup *before* a transfer and its jump to entry
([FN-10], `releasingTransfer`). It also supplies the non-transfer hypothesis
of `RowEventsAgree` without borrowing the release theorem's graph premises.

#### Keeping the old value separate

* **Move the remainder.** In `f60c4682f` the lowering consumed the old
  root after the field, wrote its remainder to a temporary named by the
  event and binding, and used that root for every remaining release.
  The access list and the proof of the walks followed the new places.
  The ordinary `fieldMove` still returned 42 and passed the trace check,
  but failed `RowsKeepHandles` at node 2
  ([proof](https://github.com/Ming-Research/Whitefoot/actions/runs/48963890954)).
  That premise asks for a complete typed value in a release temporary.
  Checking for a vacancy exactly at the moved path and type fit elsewhere
  removed the finding in `67a515b99`
  ([proof](https://github.com/Ming-Research/Whitefoot/actions/runs/48963893424)).
  Both builds also failed on indentation in `Fixtures/LoweringWalks.lean`.
  With that fixed, [proof passed](https://github.com/Ming-Research/Whitefoot/actions/runs/48964342013)
  at `29aeaed50`, including the stores in one row and the deliberately
  wrong walk on the emptied root, redirected to the temporary. This trial
  predates #816. Its remapping would also need checking against the new
  `NodropNeverReleased`, which identifies the final place via
  `siblingReleases` itself.
* **Carry the result.** In `6f67b3d87` the graph stores the right side in a
  fresh typed binding, finishes the old releases and moves the result to
  the complete binding on the next row. The proposed `nodeFormed` checks
  the moving event itself and its suffix for a whole write to that owner.
  The checker still accepts the original assignment. The three premature
  stores fail node form at nodes 1, 4 and 8 respectively.
  [Proof passed](https://github.com/Ming-Research/Whitefoot/actions/runs/48964344527)
  with `[(1, true), (0, true)]` at the boundary in `stagedRebuild`. All
  three staged runs exited with status 0, no findings, `releasedOnce`
  true and end orders `[]`, `[0, 1, 2]` and `[0, 1, 2, 3]`. The ordinary
  move and `walkOnShell` used their original checks.

The trial built the list of all whole writes in each suffix.
`releasesBeforeReuse` now searches the suffix only after finding a proper
move with an owned root `x`. The lemma `writesBinding_iff` relates that
search to membership of `x` in `suffix.flatMap Ev.valueWrites`. Include the
current event because the assignment's right side can move the field.
The search can stop at the first match. No timing comparison was made.

In the [control at `199aa522a`](https://github.com/Ming-Research/Whitefoot/actions/runs/48969646515),
skipping the current event missed `rebuildFromField`. The old walk failed
both `middleMoveOrder` checks, for a field and a payload with siblings on
both sides. A separate comparison of held values did not elaborate there.
After matching the owned field explicitly, the
[control at `26c587301`](https://github.com/Ming-Research/Whitefoot/actions/runs/48969965565)
detected a different boxed value despite the right type, a write moved
from before the field move to after it, and a whole move changed to a field
move. The positive cases read the original box after writeback and permit
an earlier write, a write to another binding and reuse after a whole move.

On the owner's behalf, the architect chose to carry the result across the
releases (#927, `release-before-reuse`, option 1). It costs a binding and
another row where the owner is reused. An ordinary move keeps its existing
accesses, `RowsKeepHandles` still checks complete values, and the static
and dynamic statements name each release the same way. Both trials use
hand-built L4 graphs.
The staged one demonstrates a lowering for the cases above. Producing
these boundaries from arbitrary source remains an obligation of the
construct table. `Whitefoot/Rows.lean`'s `edge` calls a parameter, and
`Whitefoot/Interface/Constructs.lean`'s `edgeReleasesFor` supplies scope
releases. Neither implements this general transformation. The results are
fixture checks of particular runs, not proofs of either step theorem or
of `ReleasedExactlyOnce`.

#### What the trace must establish

With the staged trial and #816, two more calls to the same machinery
exposed separate problems (`267a25d70`,
[proof](https://github.com/Ming-Research/Whitefoot/actions/runs/48964862665)).

* In `claimBeforeExit`, a reference to `x` is rebound to `y` by changing
  just the write to a claim. The store changes, but `execRow` records
  no `refBind` for a claim. Every step realized its node. Agreement was
  `[(0, true)]` before leaving the scope of `x`, then
  `[(1, false), (0, false)]`. The trace still names `x`.
* In `deadReferent`, a move of `h.0` is followed by forming a reference
  through `h^.1` on the owned root. The program met the fixture premises,
  and agreement was `[(2, true), (1, false), (0, false)]`. A referent
  step makes `ownRoot` return none, even here where resolution has no
  reference variable to substitute.

The [combined trial](https://github.com/Ming-Research/Whitefoot/actions/runs/48964860187)
at `8315b7c42` passed. It tried the check of #1010 (`ff22cd54e`) against
claims at bindings of references formed by the node and that of #926
(`172927b6b`) against referent steps left after resolution. The former
first fails realization at node 3, the latter fails program form and
ordinary rebinding still passes. Reuse the checks where those parts supply
them. The experiment does not establish that every reference in an
arbitrary store has a matching trace record.

#### A reference parameter handed back to the same target

Does excluding claims at `Ev.boundRefs` suffice when a self transfer
rebinds a reference parameter? Compare `twoKindsTransfer` with two changes
to its write of `p` alone. One claim writes the same reference as the
transfer (#920's `claimedTransfer`). The other writes nothing, leaving
the same target in place. The preceding scope exit still ends `p`.
Check the last binding and validity before and after the handoff, entry
target agreement, the first unrealized row and agreement on reentry.
Reject a condition that admits either claim with the expired record, or
that refuses an ordinary transfer or a claim that changes a scalar beside
the formation of a different reference. Also check the graph premise
`programReleasesOwners` separately on the staged runs.

At `ffa0f7308` the [proof check](https://github.com/Ming-Research/Whitefoot/actions/runs/48968376072)
failed only the two expectations that realization first fail at function
1 node 2. In all three runs the stored target stayed `x` and `entryHeld`
passed. In the ordinary transfer `lastBind` changed and `refValid` went
from false to true. With either claim the last binding stayed the same
and invalid. The first frame disagreement and the first failure of
`StaticValidityIsRefValid` for `p` were at function 1 node 0 on reentry.
This is a failure at the handoff, before any further scope exit.

The transfer already occupies a node of its own. Its writes come from
`evAccesses`, while `Ev.boundRefs` lists formations and selections.
Checking a claim's new value alone would miss the second case. In the
claim branch of `execRow` in `Step.lean` at #1010's `5f0b4f39b`, keeping the old
value records an access with `none`. The test of `value.bind Held.targets`
in that revision's `stepActs` then finds no reference. This comparison
is by inspection of that revision. The trial here checks the destination
of a claim in `stepActs` as well. A transfer must bind each reference
parameter afresh [FN-10, REF-2], even when the target is unchanged.
This uses the existing access and parameter information. The row's
ordinary formations are checked separately.

Two [negative controls](https://github.com/Ming-Research/Whitefoot/actions/runs/48968378865)
at `6d48d284d` failed independently. Refusing all claims broke realization
at function 0 node 1 in `scalarBesideRef`, where the claim changes `x`
from 1 to 2 while the row binds `r` to `y`. Adding an undeclared name
to the staged owner's scope exit failed only `programReleasesOwners`.
The fixture premises, exit status, findings, trace check and handle order
were unchanged. All three staged graphs now check this separate graph
premise of `ReleasedExactlyOnce` directly in `checkRebuild`.

After removing both controls, the [proof check](https://github.com/Ming-Research/Whitefoot/actions/runs/48968901128)
at `e27b1140d` passed. The only change to the model from `ffa0f7308` was
the destination check in `stepActs` for a transfer's reference parameters.
Both claims now first fail realization at function 1 node 2. The normal
handoff, the scalar claim and all three staged graphs passed. The raw
machine runs still expose the expired binding in both negative cases.
The change concerns which rows implement a transfer, leaving the
machine, the source judgment and the release theorem's premises intact.

The architect chose ordinary writes for the handoff on the owner's behalf
(#927, `transfer-binding-record`, option 1). They record the binding through
`RowEvent.ofWrite`. A separate check of the trace after each transfer would
allow other ways to record it, at the cost of another check to relate to the
store and reference validity.

#### Which reference the argument temporary captures

The transfer reads the temporary. Does the preceding capture put the
right reference there? In `copiedLocalArg`, the first argument is the
incoming `p^`, but reading the scalar argument `r^` also reads a reference
to field zero of the current activation's pair `y`. The patched row puts
that local reference into the temporary for `p`. The static argument meets
FN-10. The original `refBindMatches` also accepted any reference copied from
a read, bypassing the argument's location check. The transfer correctly
copies the temporary into `p` and its entry binding, then writes `y`. This
last write invalidates the new record for `p` under REF-2.

At `d5046afde` the [first run](https://github.com/Ming-Research/Whitefoot/actions/runs/48973149060)
confirmed both transfer checks and the invalid new record. The capture
passed at function 1 node 3. The first unrealized step was the final return
at node 6, after releasing the pair again, with a declared read of `p`
that the body never uses. With the unused entry removed, the
[run before the corrections](https://github.com/Ming-Research/Whitefoot/actions/runs/48974457881)
at `6bf2787f4` found no unrealized step in this execution despite the
invalid new binding. Both runs admitted capturing the other empty
range's base and both ways of using a claim to capture a reference.
A claim needs an old value, so `claimAtCapture` fills the temporaries
in a preceding node before testing the second capture. Such a graph tests the shared
realization relation alone.
`ReleasedExactlyOnce` separately requires every capture to lead to its
transfer (`tailCallsTransfer`).

To distinguish matching a static location from matching the actual
argument, `otherRangeBase` has two branches that bind `r` to different
empty ranges before joining. Both bases are possible in the analysis.
Only the one selected on this run may be captured. `refBindMatches`
checks the static location. `tailArgsHeld` checks the actual targets
and base. The ordinary copy check still applies when a transfer moves a
temporary into its parameter. In `stepActs`, `capturedRef?` identifies
the reference temporary that needs an ordinary write. A scalar temporary
in the same row may still use a claim.

#### A referent step in a call or update argument

`referentArg` moves `h.0`, finishes releasing the rest of `h`, then passes
`h^.1` to a parameter absent from the callee's effect row. The same
[run](https://github.com/Ming-Research/Whitefoot/actions/runs/48973149060)
admitted both the call and the update. Every step realized its node,
but the callee's first frame disagreed and its valid reference named a
missing place. Like an explicit binding, a reference argument forms a
reference (`callStep`, REF-1). `Ev.referentFormed` applies the same TYPE-7
check to its `writtenSteps`. A first referent step through an actual
reference variable is resolved there, so passing a valid alias still works.

The proof check at `6bf2787f4` failed just these six expectations. With
the same fixtures, the [check after both corrections](https://github.com/Ming-Research/Whitefoot/actions/runs/48974454522)
at `dbad5a998` passed. In function 1, the check of what the capture left
detected the local reference at node 3 and the wrong range base at node 4.
Both claims on the reference temporary failed `stepActs` at node 3.
For both the call and the update, program form ruled out the dead root
at function 0 node 3. The ordinary captures, the scalar claim and the
call and update through valid aliases returned 0 without findings.

Main's step checks now also refuse both dead-owner executions. In
[run 50484181674](https://github.com/Ming-Research/Whitefoot/actions/runs/50484181674/job/155772548297)
`deadReferent`'s step at function 0 node 1 did not realize its node
(what it forms). The call and the update through `h^.1` failed what
their step at function 0 node 3 leaves. Their raw runs still show the
callee's frame disagreement and the missing target of `p` at function 1
node 0. The program form keeps refusing the formation's referent step.
Main checks a call's or update's reference arguments only at the step.
Its fixtures in `OwnershipTesting.lean` take a formed program with an
extra referent step in such an argument and expect the step to fail. In
[run 50485233629](https://github.com/Ming-Research/Whitefoot/actions/runs/50485233629/job/155775717667)
the extension of `Ev.referentFormed` to arguments refused those programs
first, so four of those expectations found no premise-satisfying step.
The extension was withdrawn, and the step check alone now excludes the
argument through the consumed owner.

#### Rebinding before a self-tail capture in one row

In `rebindAtCapture`, `r` names `p` on entry. At a join `s` can name
either `p` or `q`. The run took the branch that bound it to `q`. The row
rebinds `r` through `s` and captures `r^`. Both targets now fit the static
locations of `r`, but only `q` is the reference read by the call [REF-1,
FN-10]. The same distinction applies when both ranges are empty.

The [proof check at `ae91e682d`](https://github.com/Ming-Research/Whitefoot/actions/runs/48978285530)
failed four expectations. For both plain references and empty ranges,
capturing `q` failed the check of what function 1 node 4 left. Changing
only the first argument temporary to hold `p` let every step through.
The control that captured before rebinding passed.

`refsBefore` resolves the bindings preceding the call, newest first for
lookup. `tailArgsHeld` resolves the argument against those selections,
using the incoming binding for a name the row has yet to bind. It also
compares the temporary with its own recorded selection. `recordedSelection`
searches only this row, so a previous row cannot supply the record. Resolving the source again in the final store would instead
see a later rebinding. To check that boundary,
`rebindAtCapture false false` captures first and then rebinds `r`.
It tests the shared premises alone, since `tailCallsTransfer` separately
excludes that order for release.

Main's capture checks have since replaced `refsBefore` and
`recordedSelection` on this branch. `eventSelectionsMatch` resolves each
self-tail call's reference arguments just before that call writes its
temporaries. `tailArgsHeld` resolves them again in the store the row
leaves, because only scope exits follow a tail call in the nodes the
construct table builds [FN-10]. In
[run 50482708535](https://github.com/Ming-Research/Whitefoot/actions/runs/50482708535/job/155768048845)
the correct captures after rebinding still passed and the stale ones
were still refused. `rebindAtCapture false false` met the program
premises and returned 0, but its step at function 1 node 4 did not
realize its node (what it leaves). A rebinding that changes the source
after its capture in one node is thus refused at realization. No source
program builds such a node, so the refusal leaves out no execution the
construct table can produce.

#### One self-tail capture per node

`checkRepeatedCapture` captures `(r^, q^, false)`, rebinds `r` from
`p` to `q`, then captures the same arguments again in function 1,
node 4. The calls share one set of argument temporaries. Looking up
the first call in `tailCallArgs` and the last write of `$arg0` in
`recordedSelection` compares two different captures.

Both [before merging the access checks](https://github.com/Ming-Research/Whitefoot/actions/runs/49019759296/job/150778300956)
and [after merging them](https://github.com/Ming-Research/Whitefoot/actions/runs/49019761479/job/150778307820),
writing the old target twice met the program and step premises. The
fixture checked both records and the parameter at the next entry.
The new `r` named `b`, yet the transfer gave `p` the old target `a`.
Writing `b` on the second capture gave `p` the new target and failed
realization. Neither run had an unformed node.

FN-10 requires a self-tail call to be the sole expression of a return.
A node needs only one such capture. `nodeFormed` counts these calls, so the
selection resolved by `tailArgsHeld` and the temporary's final binding
belong to the same call. With [the same fixtures](https://github.com/Ming-Research/Whitefoot/actions/runs/49019765322/job/150778321579),
both versions fail this graph condition only at function 1 node 4.
The ordering of scope exits and the requirement on the successor stay
in `tailCallsTransfer` for release. Main's capture checks, described in
the previous section, refuse at realization a rebinding that changes the
source after the capture.

Main's `eventSelectionsMatch` checks each preparation against the store
just before and just after its own writes. Its fixtures in
`OwnershipTargets.lean` build nodes with two or four preparations, a
graph of the model rather than a source return, and expect the program
premises to hold. In
[run 50486224445](https://github.com/Ming-Research/Whitefoot/actions/runs/50486224445/job/155778752605)
the count in `nodeFormed` refused those programs, and eight of their
expectations failed on the premises alone. The count was withdrawn.
`checkRepeatedCapture` now expects formed programs. In
[run 50487313705](https://github.com/Ming-Research/Whitefoot/actions/runs/50487313705/job/155782069670)
both of its writes through `r` failed what function 1 node 4 leaves,
the correct one as well as the stale one. That rebinding moves `r` from
`p`'s target to `q`'s, outside the locations `r` had at the first call.
The fixture keeps that case and adds one through `s`, which the join
already lets name either target. There, rebinding `s` from `q`'s target
to `p`'s keeps a correct second write realized, and only a stale second
write is refused. No source return holds two preparations, so refusing
the correct write through `r` leaves out no execution the construct
table can produce.

#### Two successive aliases before capture

`chainedCapture` uses the same join. On entry `r` names `a` and `s` names
`b`. After `r = &s^`, the formation `s = &r^` must read the new `r`.
The call then captures `s^` [REF-1, TYPE-7, FN-10]. In the
[run at `d26104f09`](https://github.com/Ming-Research/Whitefoot/actions/runs/48984682749)
the check of what function 1 node 4 left rejected the correct `b` and
accepted `a` for both plain references and empty ranges. Only the second
formation was changed. In both runs the temporary matched `s`. Rebinding
`r` again after forming `s` also caused a correct execution to fail.

`formedRefs` pairs each formation's selection with the event prefix
ending there. `boundTargets` uses this prefix to find its static
locations. `eventRefs` resolves all the binders of one event against the
same earlier selections, so `r = &r^` reads the old `r` and a later alias
sees the new one. `refBindsMatch` consumes the named records in order
and checks the base even when both ranges have no elements.
`boundRefsHeld` compares the final value with the last selection. The two formations of
`r` through `s` exercise a wrong first binding and a missing first record
that the second write would otherwise hide.

#### A page formed after rebinding its source

In `reboundPage`, `r` names `a` on entry. The row binds `r` to `b` and
then forms `s = &r^.pages[0]`. The two storages have lengths one and two
in either order. Both fit on the first page of the fixture's
`Paged<u64>` (four slots). The row reads `b.len` and captures `b` as
the base of `s` [REF-1, REF-4]. The page clause of `RangeLenIsDifference`
used `lenOf` on the written `r^` in the incoming store, which reads
`a.len`. The fixture checks the incoming length, the read of `b.len`,
the captured base and the element count separately from the clause.

`formationBase` follows the bindings visible at the final formation.
The page case of `selStep` takes the descriptor at that place and returns
the place as the range's base. `refBindsMatch` checks that base and the
selected elements, and `boundRefsHeld` checks the last selection against
the resulting store. The page clause identifies the base through the
preceding events and reads its length word in the output store. The statement concerns a formation that ends the row.
Only the reference binding is written after the page read, so the
descriptor there still gives the length at formation, including any
[earlier exchange](#a-storage-exchange-and-a-slice-in-one-row).
The storage's `len` and the page bounds give the required length
independently of the number of elements the row wrote.

#### A slice formed after shortening a covered range

In `sliceAfterShortening` the incoming `a[0..2]` and the backedge's
`a[0..1]` give `r` the cover `a.**`. Node 4 runs once. The row first
forms `r = &r^[0..1]`, then `s = &r^[0..2]`. For a cover,
`rangeRejection` asks about the written base `r^`. Both upper bounds
hold in the store where `ProvesHolds` interprets the queries, on entry
to the row. At the second formation the source has only one element.
`selStep` uses `List.take`, which returns that element. The cover's
anchor passes `locHolds`, yet the length is one where
`RangeLenIsDifference` requires two. This was the judgment's reading
before the rule of the ordinary covers (see "Ordinary covers" above): it
now asks about what `r` holds after the first formation, `r^[0..1]`, so
only a bound of at most one element is stated of it and the judgment
refuses the longer request.

For each range step, named formations and arguments use `resolvePlaceWith`
with `formationStep` to check the upper bound against the actual selection
before applying `selStep` [REF-4]. `Sel.len?` reads the length of a
range's captured list or the selected storage's length word. This also
distinguishes `[1..1]` at the new end from `[2..2]` past it, even
though both results are empty. `sliceAfterArrayChange` checks that
distinction when the new source is a shorter array. It states the bound of
`p^`, which `r` is rebound to, only where it holds at entry (one element),
beside the bound of the entry `r^` (two elements), which holds and
authorizes neither slice; the judgment refuses exactly the slice past the
end. `callAfterShortening`
passes the slice directly to a callee. Both `[0..1]` and `[0..2]` pass
the same single element in the raw execution. Only the first fits the
range at the call. The fixtures give
the length facts only at the nodes that use them and check those facts
at every running frame. The machine still exposes the raw results, so
the fixtures check their lengths separately from the step judgment.

#### A storage exchange and a slice in one row

In `sliceWithSwap` the loop joins `a.0` and `a.1` in the cover for
`s`. At node 4, `s` names `a.0` and `r` names the two-element `c`.
The row exchanges `s^` and `b` [OP-11], binds `r = &s^`, then forms
`z = &r^[2..2]` [REF-4]. The bound on `r^` held at row entry in the
original fixtures. At formation `r` held `s^`, so the judgment asked for
the bound of `s^`. The original fixture gave that fact only if `a.0`
had two elements at entry and no exchange preceded rebinding. The static
answer used the entry descriptor. An exchange from two to one would let
that answer admit an invalid slice, as `directSliceAfterSwap` showed on an
exact path. An exchange from one to two could make the slice valid even
though its old base supplied no such fact. The fixture checks the companion
premises separately from static acceptance. A refused formation leaves
its reference unbound in the analysis, so the realization check can also
report the difference from the machine's raw selection.
Following the new binding gives the right place, `a.0`.
Reading its entry descriptor would still give the wrong length.
The exchange from one to two makes the slice legal, and the exchange
from two to one puts it past the end. Both capture the same base and
an empty list. The page variant reads the new length at `a.0` to form
page zero.

`RowEvent.ofWrite` records an ordinary write's place. Its value is
available only through the stores at the boundaries of the row.
For a step on one storage, `formationStore` checks the actual accesses
for writes and consumptions overlapping its descriptor words
(`Access.writes`, `Place.overlaps`). A segment extent can read the
whole value. The full prefix includes writes immediately preceding
the binding even when a literal slice required no machine read.
In `directSliceAfterSwap` an exchange shortens the array from two
elements to one. The literal slice `a[2..2]` has an exact path, so
the failed bound is also visible to `frameAgrees` on the raw result.

`refsBefore` counts the accesses of each preceding event with
`evAccesses`. `accessesMatch` pairs them with the actual accesses in
order. For a formation before the end of the row, if the prefix left
the words alone, the input gives their values. Otherwise the output
gives them when the suffix left them alone. A final formation writes
only the reference bindings, so it can read the descriptor directly
from the output. A later exchange alone therefore cannot change a bound
already checked. An unrelated exchange leaves the selection unchanged.

With a write on each side, both boundary lengths can be two and the
length at formation one. The execution graph must put a step boundary
between the formation and one of the writes. The staged example moves
the second exchange to node 5, keeping the rebinding and the legal
slice together in node 4. This restriction applies to realization of
the row. It leaves the source judgment and the
machine's exchange unchanged. A captured list of elements supplies its
own length. An ordinary call or update ends its row and `argsMatch`
already checks the actual selection in the output store.

The [entry descriptor comparison](https://github.com/Ming-Research/Whitefoot/actions/runs/49016484203/job/150767736250)
at `ccd119690` kept the preceding bindings but read the last formation's
descriptor on entry, including in the page length statement and proof.
Six assertions failed. The check refused the legal empty slice after
growth, the staged exchange, the page and the first ring element. It
admitted the empty slice past the new end and the literal slice past
the new end. The [output descriptor comparison](https://github.com/Ming-Research/Whitefoot/actions/runs/49016480074/job/150767724020)
at `2f965b39b` passed the same fixtures and the proof of
`RangeLenIsDifference`. Both comparisons checked the range and page
length equations. The fixtures distinguish which executions meet the
premises of those equations.

#### A ring index after an exchange

In `indexAfterSwap`, the loop gives `s` the cover `a.**` and the run
selects `a.0`. At node 4 the row exchanges `s^` with `b` before forming
`z = &s^[1]`. The ring's `(len, head, cap)` changes from `(2, 0, 2)` to
`(1, 1, 2)`. The entry bound holds and the entry slot is 1. After the
exchange, `(head + 1) mod cap` gives slot 0. That place exists, but only
slot 1 holds a value [WIN-1]. The raw binding can match the new slot and
satisfy the cover while failing `heldFits` in `RowEventsAgree` and at
the successor's entry.

For a storage index, `formationStep` requires `i < len` [OP-4] in the
same store that supplies the head and capacity to `selStep`. Index 0
therefore selects the occupied slot 1. A second example starts with
three elements and forms index 2 after the same exchange. That index
wraps onto slot 1 too, so even checking that the slot holds a value
would miss the failed bound. The check belongs to the realization of
the formation. It adds no read to the machine row.

#### Static bounds after exchange (#1524)

The [Lean regression at `a65c563b1`](https://github.com/Ming-Research/Whitefoot/actions/runs/50556092082/job/155995712996)
reports empty static rejection lists for `directSliceAfterSwap` and
`indexAfterSwap 3 2`. Both programs satisfy the other checked premises and
their facts hold at row entry. Realization reports `what it leaves` at
node 1 and node 4, respectively. `rangeRejection` resolves the current base,
then `Ctx.proves` answers from the row's entry derivation. The exchange
updates reference validity and leaves the proof answer indexed by row entry.
`formationRejection` checks access, payload, range and selector kind. It omits
the element bound at this position. Concrete formation catches both failures.

The [active compiler probe at `68057ba6`](https://github.com/Ming-Research/Whitefoot/actions/runs/50556705191/job/155997643938)
checks references after exchange of two `Slots<u64, 4>` windows whose entry
lengths are one and zero. The formations are `&a^[0_u64]` and
`&a^[1_u64..1_u64]`. With `swap` and `let` on one physical line, both exit 1
under FORM-2 at the space after the semicolon. Active GRAM-4 treats these as
separate statements, and GRAM-5 takes atoms as call operands. With canonical
line breaks, both exit 1 on formation, at `0_u64 < a^.len` (OP-4) and
`1_u64 <= a^.len` (REF-4). For each positive control, the requirement on
the second window's length is dropped and a test of `a^.len == 1_u64`
guards formation after the exchange. Both exit 0. The probe records the
source verdicts, the full input generator and the compiler invocation.

The static judgment follows each bound over the preceding writes, newest
first. A definite exchange target maps the bound to the other operand's
value [OP-11, STATE-3]. A separated write leaves the read unchanged. A
write that may change the read and supplies no definite predecessor leaves
the obligation unproved. A successful walk asks the existing derivation
for the bound at row entry over the resulting subject. All alternatives of
a reference must pass, and both exchange operands are resolved before the
exchange. The realization check still selects the storage in the actual
formation store.

The [extended pre-fix fixtures](https://github.com/Ming-Research/Whitefoot/actions/runs/50558478853/job/156003292900)
admitted the slice between two exchanges using its true entry bound of two,
and rejected the legal slices whose bound came only from the donor. The
fixtures check the intermediate length even where the row's entry and exit
lengths agree. They also check an unrelated exchange before formation, a
captured slice across an unrelated later exchange, loss of a donor bound
after a write, and an in-bounds Ring reference whose only proof is the
donor's. The two negative Ring offsets distinguish the logical length
from whether the wrapped slot holds a value.

The [proof check at `543d0af61`](https://github.com/Ming-Research/Whitefoot/actions/runs/50562633992/job/156016435463)
passed the static verdicts and realization controls. Each rejected case
still executes as a raw row in the fixture. The fixture checks the raw
descriptor or selected slot directly. The static state contains no binding
for the rejected formation, so `RowEventsAgree` and `FrameAgrees` have no
bound reference to report there.

The row fixtures also exercise rebinds and later exchange operands. An
index through a rebound holder owes the new base's bound even when that
base is separated from the exchange. Both operands of a later exchange
are checked in the state before it writes either target, including the
range bound of a range followed by a subscript. Separation of
fixed projections of entry targets can carry an exchanged bound between
reference parameters. The same capture of a joined reference receives the
donor along every edge, and a later rebinding loses that correspondence.
A range held at entry keeps its captured length while the reference stays
valid. A loop that takes a page on entry and a subrange on its backedge can
summarize the target by their common page prefix. The guarantee that each
incoming binding captured a range lets the length fact survive a write to
an initialized element even with that summary. A page prefix also admits
a window below the page, whose bound follows its own exchanged value.

The same loop fixture reported REF-4 at the re-slice in the
[pre-fix proof check](https://github.com/Ming-Research/Whitefoot/actions/runs/50582186924/job/156077581606).
The [corrected check](https://github.com/Ming-Research/Whitefoot/actions/runs/50582188390/job/156077584545)
accepted and realized both visits, with captured lengths two and one.
An element at offset one is out of bounds on the second visit. The fixture
with that subscript was [wrongly accepted](https://github.com/Ming-Research/Whitefoot/actions/runs/50585954643/job/156089140876)
when the capture alone sufficed for OP-4. Requiring a proof of the subscript
bound gives [OP-4 at the formation](https://github.com/Ming-Research/Whitefoot/actions/runs/50585955221/job/156089142248).

A page can also be captured in the same row as the re-slice. In the
[pre-fix run](https://github.com/Ming-Research/Whitefoot/actions/runs/50592734305/job/156110021192),
an unrelated exchange followed by a page capture and an initialized element
write left the page's length at two. Static judgment refused the one-element
re-slice. The captured length now uses the writes up to capture, and a
binding to that same range keeps its original length source. The controls
require a bound for the page, including when an exchange before capture
changes which window supplies it.

#### A write other than an exchange before a formation

The earlier writes of a row end the entry answer about a length as an
exchange does. A call that writes the length, or an overwrite, left the
bound the row's entry gave in use when no exchange was in the row. The
[tester's check](https://github.com/Ming-Research/Whitefoot/actions/runs/50619628957/job/156194087042)
and the extended audit [accepted](https://github.com/Ming-Research/Whitefoot/actions/runs/50620583049/job/156197093205)
the slice `[2..2]` of a two-element `a` after `a` was overwritten with one
element, and a subscript at zero after a call wrote the length, on entry facts
about `a`. A whole program with an end take of its two-element base and then
that slice, with no exchange in the row, has the same shape: the entry fact
holds at the row's entry and the raw slice runs past the one element that is
left, so the step does not realize its node. A take of another window leaves
the slice valid and realized. The formation now reads the entry
answer through the history of every earlier write of the row, not only of a
row with an exchange. A write the subject's support is apart from leaves the
answer; a write that overlaps it makes the answer unavailable. An element
write or a write elsewhere leaves the bound, which the controls check, and the
audit covers every history of up to three exchanges and writes.

The same reading rejects an index after an end take in one node, since the take
writes the length. Four of part 4's instances in this section change: the two
programs after the take, `bindAfterPop` and `callAfterPop`, no longer meet the
judged premises, and `rebindAroundPop` with either order of its indices is
rejected as well. An in-bounds subscript after the take was accepted only
because the entry fact was read after the write; the model has no fact about
the length after the take, so it rejects those too. A formation through a
reference the row bound again reads its entry fact about the target it had at
entry, and is not changed here (`formThroughRebound`, whose index three is out
of bounds at the second node and meets the judged premises).

The page fixtures of `Fixtures/OwnershipTesting.lean` that formed a page in
the take's own row, `pageAfterPop`, `passShortPage` and `tailPageAfterPop`,
meet the same reading: the take writes the window's length, the entry facts no
longer describe it at the capture, and the first formation is OP-4's
rejection. The take removes exactly one element, but a fact names a captured
symbol and the model has no arithmetic on one, so it keeps no fact across the
take. Each fixture now has a `split` form with the take in a row of its own and
the capture at the next row's entry, where the facts describe the shortened
window. The split forms repeat each record, store, bound and realization
check of the one-row forms. The page a tail call's argument names already
selects the temporary's one slot before the call's step, where it selected two
slots in the one-row form. The take's own row stays in place with its dynamic
guards (`popCaptures`, `shortenedTemporary`) and a check of the judgment's
verdict that it is refused. What the split forms no longer exercise is a
descriptor write inside the capture's own row that the checker accepts; an
exchange before the formation, whose donor supplies the bound, is the accepted
row of that kind.

### Block B's corrections (#815)

`OverlapSound` and `SameOrDisjointSound` quantify over every pair of resolved
places, while the judgment is given places a resolution never forms, and
they read the frame's store, which no judgment at a node describes. Item 815
found the instances below before its proofs; each is a section of
`proof/Fixtures/OwnershipCounterexamples.lean` under "Places the overlap
judgment separates that select overlapping storage", named in its first
line. On commit `fb1f3294a`, before any correction, the `proof` check (GitHub
Actions run 48118100420) ran the guards of `derefAlias`, `measureSlots`,
`mixedSubscriptTypes`, `mixedPartTypes`, `dupStore`, `entryTargetFact`,
`nonInjectiveRange` and `allOverEntries` green, and a probe of that commit,
deleted since, counted the pairs of the overlap oracle's extended places
(`proof/Fixtures/OverlapOracle.lean`: a ring of `head` 1 read as a ring and as
a `Slots`, the slots' descriptor word, places through a reference variable)
the judgment got wrong at each of its nine valuations, 140, 140, 110, 140,
142, 112, 92, 92 and 54, five covers at each, and the verdicts of its first
43 places, 387 one place, 12648 disjoint, 72 equal or disjoint and 3534
overlapping. On commit `d8346ee44`, with the first three rows' corrections,
the check (run 48118107116) counted no wrong pair, no wrong cover and the same
verdicts, which the oracle's guard `verdictCounts` now fixes.
`nonInjectiveSteps` was found after those corrections. On commit
`8ff2a93ae`, before its correction, the check (run 48514591514) ran its first
form green, under the cells of `nonInjectiveRange`, which `LawfulCells` now
excludes. It is now written under `entryCells`, which meet every clause of
`LawfulCells`: on the side commit `cd1cf240a`, `8ff2a93ae` with only the two
pairs over `Entries<u64>` added and not merged into the work's branch, the
check (run 48523888908) passed whole, so the judgment without the fourth rule
separates both pairs under lawful cells while each selects slot 0 twice. `dupStore`'s range first held slots of a binding of the frame's
own activation, so it broke both clauses of conjunct 9; its storage is now the
named constant `W`, and it breaks the range clause alone.

| Instance | Statement it broke | Why | Correction |
| --- | --- | --- | --- |
| `derefAlias`: `r = &x` and `s = &x`; the places `r^` and `s^`, and `r^` beside a cover anchored at `x` | `OverlapSound` | different roots separated (`rootsApart`) whatever a referent step selects, and `separatedBefore` judged the places cut before it | roots separate only places that hold no referent step (`rootsApartFor`), in `judge` and, on the whole places, in `separatedBefore` |
| `measureSlots`: `w.slots`, the descriptor word `Layout.slots`, beside `w[0]` | `OverlapSound` | a measure separated from every slot step whatever word it names, and every slot lies under that word | a measure separates from a slot step only when it names a word before the slots (`m < Layout.slots`) |
| `mixedSubscriptTypes`: on a full ring of `head` 1, `w[0]` as a `Ring<u64>` subscript and `w[1]` as a `Slots<u64>` one | `OverlapSound` | the judgment read one step's subscript cell and the machine selects each step's slot by its own | two slot steps of different base types overlap (`typesDiffer`) |
| `mixedPartTypes`: `w.filled` as a ring's part and as a `Slots`' | `SameOrDisjointSound` | `partPart` judged two `filled` parts one place whatever their types | as above |
| `dupStore`: a range parameter whose entry target holds slot 0 twice | `OverlapSound` | two subscripts proved distinct select one element, and no judgment at a node states that a held range's elements are distinct | invariant conjunct 9 (`heldWellFormed`, its `rangesWellFormed`), which both statements take (`held-references-fact`, option 1) |
| `entryTargetFact`: a reference parameter whose entry target is the frame's own binding `x` | `OverlapSound` | `rootsApart` separates a parameter's target from the body's bindings, which no judgment at a node states | conjunct 9 (`entryTargetsOutside`, which item 920 widened to `passedRefsOutside`), as above |
| `nonInjectiveRange`: cells that give `Keys<u64>` a range kind and a slot map sending every offset to slot 0; the accepted `&w[0..2]` selects slot 0 twice | conjunct 9, so the statements as now written | nothing tied a type's range kind to an injective slot map | the cells are lawful (`LawfulCells`, a conjunct of `RealizesProgram` that part L3 discharges, `cell-premises-home`, option 1) |
| `allOverEntries`: `&e.all` over `Entries<u64>`, whose slot map sends every offset to slot 0 | as above | the model formed a segment index, `all` and a page over any base | `selectorRejection` [REF-4]: a segment index and `all` only over a run of segments (`TypeCells.segmented`, a new column), a page only over paged storage (`restrict-page-segment-all`, option 1) |
| `nonInjectiveSteps`: under `entryCells`, lawful since `Entries<u64>` has no range kind, page size or segments, `e[0..1]` beside `e[1..2]`, and `e[0..2][0]` beside `e[0..2][1]` | `OverlapSound` | two ranges, an index beside a range, two pages and the parts separated by offsets alone, and the elements an earlier step selected are distinct only where its type's map is injective | two slot steps overlap unless their type's cell is injective and so is that of every step before them that selected elements (`injectiveIn`, `elemsDistinct`) |

The judgment's four rules (`rootsApartFor`, the measure's word, `typesDiffer`,
`injectiveIn` with `elemsDistinct`) judge places a resolution never forms:
a resolved place holds no referent step [OWN-7], a measure names a declared
word, and a resolved place's slot steps carry its storage's one type, whose
row has an injective cell wherever it admits a range, a page, a segment,
`all` or a part [TYPE-12]. So they change no verdict on a resolved place. They
add no hypothesis to any statement. `mayProperPrefix` and `mayPrefixOrSelf`
judge a write against a place cut to its depth (`takeLevels`), and the cut
keeps a leading referent step, whose level is 0, so `rootsApartFor` sees it;
`ContentWriteKeepsValidity` reads them on one root.

`LawfulCells` (`proof/Whitefoot/Realizes.lean`) requires a slot bound for
all storage with an element type, including non-injective cells
([block G](#where-to-supply-the-missing-facts)). Four clauses concern the
property table's injectivity and segment extents. `LawfulSubscripts` gives
injectivity where declared. A type with a range kind has an
injective slot map (the rows `arrayConst`, `arrayRuntime`, `slotsConst`,
`slotsRuntime` and `runSlice`, origin `range`, and `paged` and `runPaged`,
origin `run`). So do a type with a positive page size (`paged`) and a run of
segments (`segments`), whose segment extents lie within its element total
on a shaped run and stay fixed across slot edits (see "A segment selected
after a loop summary" below).
The final clause separates primitive and handle types (item 942): no primitive type
is a handle [TYPE-1], since a primitive type is one of the eleven keyword
types and none holds a handle; `scopesClosed` and `resultsLandDead` read a
primitive type as one that owns nothing. Item 920 reached the same clause
from `liveHandleTransfer`. The full `Prop` quantifies over all types and
values. The fixtures check individual clauses, including the one `keyCells`
breaks in `nonInjectiveRange`, and prove that `liveHandleTransfer`'s cells
`handleWordCells` break the final clause.

What gives the range clause of conjunct 9 for each formation, from the
judgment that admits it and a clause of `LawfulCells`, with `windowShaped`'s
`len <= cap`:

| Formation | Judgment | Cell premise | The offsets |
| --- | --- | --- | --- |
| range `&x[lo..hi]` | `rangeRejection`: `lo <= hi <= len` proved | a range kind: injective | `lo` to `hi`, below `len` |
| page `&x.pages[k]` | `selectorRejection`: `pageSize` positive | paged: injective | `k * b` to `min((k + 1) * b, len)` |
| `all` | `selectorRejection`: `segmented` | segmented: injective | `0` to `cap`, the element total, every slot of a shaped run (#1068) |
| segment `&s[i]` | `selectorRejection`: `segmented` | segmented: injective, extent within the element total | the extent |
| a range of a held range `&r^[lo..hi]` | `rangeRejection` | none | a run of the held range's elements, distinct slots by conjunct 9 |

Conjunct 9 is kept, as the owner's answer says, by the blocks of the
ordinary steps (D), of calls and tail calls (F) and of the edges and the
start (E), each at the steps its obligations cover: a formation writes the
distinct slots of the table above, a call's entry binds `$in x` in an
activation the call makes new to its caller's places, and an edge changes
no store. Each block
that applies `OverlapSound` or `SameOrDisjointSound` at a frame obtains
`heldWellFormed m.store f.act` from the agreement it already holds there:

| Block | Statements | Where `frameAgrees` comes from |
| --- | --- | --- |
| D | `RowEventsAgree` | its hypothesis `frameAgrees ... f.act [] [] a` |
| D, E, F | `GotoStepAgrees`, `CreateStepAgrees`, `ScopeExitStepAgrees`, `OwedStepAgrees`, `CallEntryAgrees`, `ReturnAgrees`, `OtherStepsAgree` | `StepFrom`'s `AllAgree m`, through `StackAgrees`' `FrameAgreesAt` of the running frame |
| E | `EdgeKeepsAgreement` | its hypothesis `frameAgrees ... o` |
| F | `SuspendedFramesAgree` | its hypothesis `SuspendedAgree`, each waiting frame's `FrameAgreesAt` |
| G | the statements that take `FramesAgree` | `FramesAgree`'s `AllAgree`, as above |

### Call entry (#930)

Two calls in `proof/Fixtures/OwnershipCounterexamples.lean` first disagree
at function 1, node 0. The `proof` check on `08d43b50e` (run 48963840053)
reported both failures below. These are checks of runs with the fixture's
cells and valuation. They do not prove the quantified run premises.

* `repeatedParam` calls a function with two own parameters named `x`, first
  a pair and then a word. The arguments fit in order. `Body.decl?` reads
  the first declaration and `bindArgs` writes the word last. The program
  passes the judgment and the fixture's program premises, and each step
  realizes its node. The check expecting `namesFormed` alone to exclude it
  found no missed premise (also on `8e3e593e7`, run 48963176620).
  [TYPE-6] refuses a redeclaration in that parameter scope. The shared
  premise requires distinct parameter names within each body.
* `passCoveredRange` passes a range described by a loop header's cover.
  Its steps realize their nodes and its frames agree. `repeatedRangeSlot`
  changes only the call's bindings, replacing the second slot by the first
  in both the parameter and its entry copy. `locSelects` at a cover checks
  containment, which both slots satisfy, and `entryArgsMatch` compares
  two equal lists. The check expecting the step at function 0, node 4 to
  fail `stepLeaves` found no unrealized step. The callee's range violates
  `rangesWellFormed`. [REF-1] passes the reference the variable holds.
  The call check keeps the location and bound tests and also compares
  the passed selection with the actual argument's base and ordered places,
  as `boundRefsHeld` does for a formation.

The `ringArg` calls in the same fixture compare two storage types on
`ringHeadOne`. In the `proof` check on `e4c6e97d4` (run 48965104763),
index 0 of the ring of length 1, capacity 2 and head 1 selected occupied
slot 1 with the `Ring<u64>` step. The frames agreed and the run exited
with 0. Changing only the step to `Slots<u64>` selected empty slot 0.
The fixture reported no unrealized step, a frame disagreement at function
1 node 0 and a stuck read. The check expecting `callsTyped` alone to
exclude the second call found no missed premise.

`stepTy` takes the element type from the base, while `selStep` uses the
step's type to map an offset to a slot. Both steps yield the same element
type, and checking the argument against the selection computed with that
step would reproduce its slot choice. [OP-4] reads the base's Subscript
cell [TYPE-12], whose map must select initialized storage [WIN-1].
The call check reuses `stepsTyped` when typing reference
arguments. An offset among elements a range step has already selected
does not consult a storage descriptor.

The `proof` check on `337696d35` (run 48966599593) extended the comparison.
`reversedRangeSlots` reverses the elements in both bindings, keeping
them distinct. It passed the old step check at function 0, node 4.
The controls passed too. In `rebindThenPass` the callee got `y`, the
target assigned to the reference earlier in the call's node. In
`rangeOffsetArg` offset 0 of the selected range reached array slot 1.
These cases distinguish the order of the elements, the store in which
to read the holder and a range offset from a descriptor lookup.

Two more calls in that run met the fixture's program premises and step
checks, disagreed at function 1, node 0 and got stuck on the read.

* `coveredIndexArg 1` passes index 1 of a window of length 1 through a
  loop-carried reference. Index 0 in the same program exits with 0 and
  the frames agree. The loop summary keeps the common root of the two
  windows. `Loc.boundedAt` checks only that known prefix, and `selStep`
  maps the index to a slot without testing the length. The correction
  checks the bounds on the argument's own path at the call.
* `wordLenArg` passes the length field of a word. `stepTy` returns the
  word type for a measure regardless of its base, and `selStep` appends
  the field number. A word has no such field [MSR-1]. The control
  `ringLenArg` reads the ring's length and exits with 0. Call typing
  checks the measure and its base.

On `d0d6b6a12` (run 48967446680), the guards for duplicate parameters,
repeated and reversed range elements and the two ring subscript types
gave their expected results, as did the rebinding and offset controls.
The `proof` job still failed. The two calls above still passed the
premises and step checks. Two further results distinguish the time of a
check from the place it checks.

* In `popThenPass`, a node removes the last element from a window of
  length 3 and passes an element by reference. Index 1 still names an
  occupied slot and the program exits with 0. Index 2 passes the bound
  on entry to the node but names the vacated slot at the call. All
  steps realized their nodes, the frame first disagreed at function 1,
  node 0, and the read got stuck. The bound on the argument path needs
  the store at the call, after the removal.
* `ringSlotsArg` used the slot aggregate as a word measure. The program
  missed no premise. The parameter already failed its type's shape at
  callee entry. The first unrealized step was the callee's own step at
  function 1, node 0, after the call. The separate case without a read
  did not run in this job because its body update failed to parse.

The `proof` check on `3e46fe6e8` (run 48967945650) ran that case too.
`unusedSlotsArg` has the same argument as `ringSlotsArg`, but the callee
has an empty effect row and returns immediately. It missed no program
premise and every step realized its node. The parameter failed its shape
check and the frame first disagreed at function 1, node 0. Checking a
read in the callee cannot establish the argument's type on entry.
The only failures in this run were the guards expecting `callsTyped` to
exclude the three invalid measures and `stepLeaves` to exclude the two
out-of-bounds selections.

The checks belong to different parts of the call premises.
For [OP-4, REF-4], `argsMatch` applies `boundedIn` to the written argument
with `Query.holds` in the store used for `resolvePlace`. It also checks
the known prefix in the initial store. For [MSR-1], `typeAtPath` gives a
descriptor word only on a storage and at a part below `Layout.slots`.
`argumentMeasuresTyped` applies that distinction to reference arguments.
This checks
the machine layout represented in part L4. `TypeCells` does not list
each type's declared readonly measure fields, so the layout check
alone cannot decide every source-level measure lookup.

Two boundary tests on `18f19f8f0` (run 48968609962, `proof`) failed
alongside the five guards above.

* `popThenSlice` takes offset 0 of a range starting at 1 after the
  removal. Both upper endpoints, 2 and 3, give the same occupied slot
  1. Endpoint 2 equals the new length and the frames agree through exit
  with 0. Endpoint 3 exceeds the new length, yet the call at function 0,
  node 1 realized its node. The check must include intermediate range
  endpoints even when the final element exists [REF-4].
* `lengthArgumentTyped` tests `argsTyped` directly. The parameter takes
  the type the word cell names. With the fixture's cells the ring length
  is accepted. Changing the word type to `Pair` still passed typing,
  though the integer 1 fails `fitsTy` for that type. This is a test of
  the abstract interface, not a source program. `windowShapedExcept`
  represents the three descriptor words as integers, `fitsF` checks an
  integer by `tc.primitive`, and `LawfulCells` gives no primitive-word
  law (#1637 has since added one, `LawfulCells.word_primitive`). Call typing
  requires that fact where a measure is passed by reference.

The `proof` check on `41ef93b80` (run 48969493262) reproduced those
seven failures and three more in `lengthArgumentTyped`. Removing the
element cell still allowed the length argument. Keeping the element
cell but marking the base primitive or a handle also allowed it, even
though a bare integer or handle then fits the base. Call typing requires
an element cell and excludes both classifications at a measure step.

On `9313df4a9` (run 48969496406), `proof` and `static` passed. The
three invalid measure arguments missed only `callsTyped`. The first
unrealized step was the caller's `stepLeaves` at function 0, node 4 for
`coveredIndexArg 1`, and at function 0, node 1 for `popThenPass 2`
and `popThenSlice 3`. The corresponding in-bounds calls exited with 0
and the frames agreed. This checks argument formation independently of
the atomic update's record and the two frame preservation theorems.

#### Referent steps in arguments

The `proof` check on `5dfa472bc` (run 48973409190) found no missed
program premise in three calls expected to miss `callsTyped`. Each
step realized its node. Each callee left its parameter unused and
first disagreed with its frame at function 1, node 0.

* In `throughPairArg`, `r` refers to the pair in `x`. Selecting
  field 0 through `r^` gave the field in `x`. The frames agreed
  throughout and the run exited with 0. Omitting the referent step
  in `missingDerefArg` selected a field under the binding `r`, which
  has no such field.
* In `deadPairArg` the owned pair `x` has never been initialized.
  The ownership judgment refused its field. Adding a referent step
  before the field (`extraDerefArg`) or after it (`lateDerefArg`)
  made `ownRoot` return no owner. The call passed a field of `x`
  that did not exist.

`Body.placeTy` starts with the declared type in either binding mode,
and `stepTy` preserves it at a referent step. Even an exact match to
`resolvePlace` can therefore name a nonexistent field. [TYPE-7] and
[REF-1] require the step when selecting through a reference and
exclude it on owned values. Forwarding a bare reference in source
passes the reference it holds, represented by `via` in the fixtures.
The check of binding events in `Ev.referentFormed` on `0c6b1d316`
covers formation and selection. Calls and updates pass arguments
without those events.

After merging `0c6b1d316`, the `proof` check on `aeb686730` (run
48974153677) again found no missing premise for any of the three
calls. Four additional guards in `wordReferenceArgument` failed.
They test `argsTyped` directly. It accepted the binding `r` itself,
a second referent step after `via "r"`, the saved entry target
`.refParam "r"` and a referent step on constant `C`. It also accepted
both controls, `via "r"` and the plain constant.

The distinction between a written argument and a resolved target
matters after rebinding. In `Fixtures/Lowering.lean`, `resolveRow`
reads the current binding for `via "r"` and excludes `.refParam` as
a written root. In `Places.lean`, `rootSel` reads the saved entry
copy for `.refParam`. The direct guards test that distinction at
the typing interface only.

`argumentReferentTyped` checks the root and steps in the reference
arm of `argsTyped`. A reference binding takes one leading referent
step. An owned binding or constant takes none. A saved entry target
cannot be a written argument. Both ordinary calls and the arguments
after an update's consumed value use this check. The existing checks
of bounds, selected places and entry copies still apply.

On `89d5058e9` (run 48974850919), `proof` and `static` passed.
`missingDerefArg`, `extraDerefArg` and `lateDerefArg` each missed only
`callsTyped`. Their steps still realized their nodes and the first
frame disagreement remained at function 1, node 0. `throughPairArg`
reached the field in `x` and exited with 0 with agreement throughout.
`wordReferenceArgument` refused all four malformed paths and accepted
both controls. In `rebindThenPass` the callee received the new target
`y`. These checks cover ordinary calls and the argument typing interface.
The update fixtures on this revision still expect frame disagreements.

#### The active variant when selecting an argument

The `proof` check on `c941b0d92` ([run 48977345466](https://github.com/Ming-Research/Whitefoot/actions/runs/48977345466/job/150641761720))
reported no unrealized step for `replaceThenPassPayload eitherWord`.
The fixture's program premises held. At function 0, node 1, `e` held
variant 0 on entry. The row moved that value to `old`, assigned
variant 1 to `e` and passed a reference to field 0 of variant 0.
The field existed, but the callee received an integer where it
expected `Slots<u8>`. Its frame first disagreed at function 1, node 0.
With `eitherWindow` as the replacement, the same field existed,
variant 0 still held at the call, every step realized its node, the
frames agreed and the run exited with 0.

`factsHoldAt` checks the variant fact at entry to the calling node.
The fixture's `Lowered.pr` lists facts by function. The test makes
no claim that the variant fact holds at every node of that function
as `ProvesHolds` would require for that choice of answers.

[REF-1] requires the variant when selecting a payload. The checker
asks for a proof in `payloadRejection`. The machine's `stepRow` and
the model's `selStep` both use the field number alone. Thus the
selected places can agree even after the tag changes. The reference
arm of `argsMatch` now applies `variantsProved` with `Query.holds` in
the store left for the call. Like the bounds check, it examines the
written path. Forwarding an already captured reference adds no
payload step. `NoHoleObserved` uses the same predicate with the
state's answers.

#### Which fields a type's values hold

Five more guards failed in the same run on `c941b0d92` (48977345466).
These test the abstract `argsTyped` interface directly. They use
modified type cells, separately from the machine runs above.

* `firstFieldTyped` accepted field 0 of the ordinary pair, and also
  accepted it with the same field list on a primitive, a handle or an
  enum. In each modified table a value without that field fit the type.
* `pairProjectionTyped` accepted the first descriptor word of a
  `Ring<u64>` as a `Pair` through an ordinary field and separately
  through a payload field. The ring value fit the storage type and
  `typeAtPath` gave that word type `u64`.

`stepTy` looks up a field in the corresponding list. `fitsF` and
`typeAtPath` use the storage layout before either list, and the
active variant's fields before ordinary fields [TYPE-2, TYPE-12].
`LawfulCells` does not require these lists to be mutually exclusive.
`argumentLayoutTyped` checks that an ordinary field steps from a
struct and that a payload steps from a non-storage type. For the
latter, the variant lookup in `stepTy` supplies the declared field and
`Query.holds` requires an aggregate with the selected tag at the call.

#### Call arguments with the atomic update record

On `d6258a941`, which merged `25245cd16`, [proof and static passed](https://github.com/Ming-Research/Whitefoot/actions/runs/48979533611).
The first unrealized step for `replaceThenPassPayload eitherWord` was
what function 0, node 1 leaves. The same field still existed and the
callee's first disagreement was unchanged. With `eitherWindow`, every
step realized its node, the frames agreed and the exit was 0. All five
ill-typed field projections above failed argument typing. The ordinary
pair's field passed, and the ring's first word still had type `u64`.

The merged `callArgsMatch` takes both stores and the row events.
For a consuming update, `accessMatches` checks the mark and destination
and `updateArgMatches` compares the first argument with the value
recorded at the marked access. The remaining arguments use the same
checks as an ordinary call. In both `updateUnderRef` and `updateWhole`,
the target was empty while the callee ran. The runs realized every
step and exited with 0. The row, stack and static validity checks
reported no disagreement, including on return to the caller.

Lean checked `checked_call`, `CheckedCall.values` and
`EntryBindings.agree` together on this revision. Applying them still
requires proving the actual reference selections satisfy `ReferenceAt`
and the callee's row entries satisfy `rowsApartHeld`. Both
`CallEntryAgrees` and `ReturnAgrees` remain open.

#### Physical slots and the element type of an empty range

On `b2733eaa4`, [the proof job](https://github.com/Ming-Research/Whitefoot/actions/runs/48983594581/job/150661864313)
failed four guards in `Fixtures/OwnershipCounterexamples.lean`. Lean
proved `LawfulCells` for both choices of `selectionCells`. The fixtures
check `stepRealizes` and frame agreement at the stated points of the
lowered machine with those cells. They do not establish the quantified
premises of `RealizesProgram`.

* In `shiftedIndexArg`, length and capacity were both one. The
  injective map sent offset zero to slot one. Both argument copies
  named that slot. Slot zero was vacant. The shape check and the
  initialization and call steps all passed, yet the frame disagreed
  at function 1 node 0 and the read got stuck. In `plainIndexArg` the
  map selected occupied slot zero, both steps passed and the callee
  frame agreed.
* In `wordsSliceArg`, three zero fields supplied the descriptor
  reads for an empty range. The caller agreed at function 0 node 1
  and both steps passed. The range kept its base and had no elements.
  Argument typing passed because the base and parameter types were
  equal, but that type had no element type. Both `bindingTyped` and
  agreement failed at function 1 node 0. In `arraySliceArg`, an empty
  array with an element type passed argument typing, the call step and
  the callee's agreement check.

The first three failures exposed the direction then missing from
`windowShapedExcept` [WIN-1]. Checking the contents of every allocated
slot against the mapped offsets says nothing about a mapped slot beyond
the allocation. The correction at `c08e572cf` checked every mapped offset against capacity,
including when a pending write exempts a slot's contents. This leaves
the source subscript obligation against length unchanged [OP-4].

The fourth failure concerns [TYPE-8, REF-4]. A range step preserves the
base type in `stepTy`, and `tyAgrees` then accepted equal types directly.
The call's layout check at `c08e572cf` required the actual prefix to have an
element type at every step selecting elements. This also covers pages,
segments and `all`. A subsequent offset still selects among the captured
elements. Neither correction added a law to the abstract type table.

[Repeating the check](https://github.com/Ming-Research/Whitefoot/actions/runs/48984896560/job/150665990550)
on `b2733eaa4` reproduced all four failures. After the corrections,
[proof and static](https://github.com/Ming-Research/Whitefoot/actions/runs/48985659110)
passed on `c08e572cf`. The shifted map failed the shape check and both
step checks. The three-field value still realized both steps but failed
`callsTyped`. The occupied slot and the empty array still passed their
checks. In `OwnProofs/CallSteps.lean` at that revision, `window_slot` derived occupancy
from a matching descriptor, a storage shape with no exemptions and a
logical bound. `TypedArgument.element` obtained the prefix's element
type. For distinct bounded offsets and an injective map, `ReferenceAt.slots`
combined the individual target proofs into a range proof.
`ReferenceAt.forParameter` transported the result to the parameter type.

#### Call and read witnesses after merging block G

Merge `3642e9b3c` brought in `cbc166b1b` (#934). On `0178ffcb8` the
[proof job](https://github.com/Ming-Research/Whitefoot/actions/runs/48996390691/job/150702496615)
and its [repeat](https://github.com/Ming-Research/Whitefoot/actions/runs/48996880057/job/150704101346)
both built `CallSteps` and failed in `Fixtures/OwnershipCounterexamples.lean`.
Two premises changed the observations above.

* `LawfulCells.slot_lt` in `Realizes.lean` now bounds each element
  type's slot map on every offset below capacity. For
  `selectionCells 1 false`, take `Array<u64>`, head zero, capacity one
  and offset zero. The required inequality is `1 < 1`. The old proof
  for arbitrary shifts fails. Block G's `offsetRead` uses the same
  shift on `Slots<u64>` to isolate the need for that law. Its guard
  requires `fitsTy` and both step checks to pass with the unlawful map.
  The extra traversal in `windowShapedExcept` rejects this very value
  because the list of filled slots is `[1]`. The guard fails even
  though the example proving `¬ LawfulCells offsetCells` still checks.
* In `wordsSliceArg`, the parameter receives a range with base `w`
  and no elements. The parameter type has no `rangeElem?`. The new
  first conjunct of the reference case of `argsMatch` is therefore
  false. Initialization still realizes, but the guard requiring the
  call to realize fails. Independently, `slotStepTyped` checks the
  element type of the prefix and `tyAgrees` checks the range even for
  equal types. The empty array control still passes.

Both cached builds selected 83 of 323 modules. The first took 104.0 s
against 75 s on an EPYC 9V74, the repeat 141.7 s against 100 s on an
EPYC 7763. The failing fixture module took 17 s and 24 s respectively,
and `CallSteps` took 9.8 s and 14 s. These failed builds do not isolate
the cost of either correction.

On this revision `TypedArgument.fromBase` follows the written path
given its starting selection, using `SelectionAt.slots` for storage
ranges. Call entry still needs the origins in `ArgumentRoots`, concrete
separation for `CheckedCall.rowsApart` and the waiting caller's write
guarantees. `returnAgrees_discard` uses `SuspendedFramesAgree` to resume
a caller without a destination. Restoring a destination after the pop
remains open. The table still lists `CallEntryAgrees` and `ReturnAgrees`
as open.

#### Sharing the slot law between calls and reads

The capacity law now belongs to the type table for both proofs. This
removes the reason for checking every stored value's mapped offsets
separately. In `window_slot`, the descriptor and shape give
`len ≤ cap` by `ov_shape_le`. For `k < len`, the element cell and
`LawfulCells.slot_lt` give a physical slot below capacity. Membership
in the mapped offsets and the occupancy check with no pending contents
then supply the value. Injectivity serves the separate proof that the
elements of a range are distinct.

After merging `a5d35a2ff`, the comparison at `45e2adc2a` keeps the
extra traversal and changes the guards. They require the shifted
call's shape and individual steps to pass in isolation, just as in
`offsetRead`, and the shared law to exclude the shifted map.
The unshifted maps must meet the law with either choice of element
cell. These observations use the named predicates on lowered machine
states and do not establish all premises of `RealizesProgram`.

The empty three-word range must reach a successful call control and
pass `stepActs` but fail `callArgsMatch` and `stepLeaves`. The array
control must still realize the call. The shared `slotStepTyped` checks
the actual prefix even on a reslice. `TypedArgument.slotBase` uses
`slot_base_typed` for both that element fact and the descriptor tag.
The call-specific layout check still covers fields and payloads on
paths with no slot step.

[Proof on the comparison](https://github.com/Ming-Research/Whitefoot/actions/runs/48999744092)
failed exactly the four positive checks for the shifted call's shape,
initialization and call and the unchanged `offsetRead` case. On
`8625e645f`, [proof and static passed](https://github.com/Ming-Research/Whitefoot/actions/runs/48999740587).
This checked both proofs about `selectionCells`, the occupied-slot
control and both empty-range cases, including the refusal at the call
for the three-word struct. The shared law excludes both shifted maps.
The marked takes in `updateUnderRef` and `updateWhole` still passed
the waiting and resumed stack checks.

The cached build on `45e2adc2a` selected 84 of 324 modules and took
89.8 s of 75 s on EPYC 9V45. On `8625e645f` it selected 79 of 324
on EPYC 9V74. The pre-build estimate was 83.524 s of 292.289 s, below
the one-third threshold. The build took 101.5 s of 75 s. The slowest
modules were `OwnershipCounterexamples` (17 s) and
`DerivationOrderTesting` (11 s). `CallSteps` took 7.6 s. The fast
check reported the overrun and passed. These jobs differ in host and
rebuild set and do not isolate the cost of the traversal.

[Rechecking the same revision](https://github.com/Ming-Research/Whitefoot/actions/runs/49001150757/job/150717956721)
on EPYC 7763 also passed proof. The cache comparison counted seven
changed modules instead of six. The build selected 79 of 324 modules
again, with an estimate of 69.540 s of 272.916 s. It took
130.1 s of 100 s. `OwnershipCounterexamples` took 25 s,
`DerivationOrderTesting` 17 s, `Cover` 12 s and `CallSteps` 11 s.
Both machines exceeded their cached budgets after removal of the
second traversal. These two runs give one sample per CPU model and
cannot by themselves set a new budget under the per-CPU rule.

#### A saved field update under a loop cover

[OP-12] locates the target at the first argument and commits the result
there. In `coveredUpdate` the reference `cur` can name either field of
the pair `x`. The loop gives it a cover. Function 0, node 4 reads
`x.0`, passes the word 3 to the identity function and saves `x.0` for
the result. `redirectedUpdate` changes only the destination in that
control to the whole of `x`.

On `1ad2c5f24`, [proof](https://github.com/Ming-Research/Whitefoot/actions/runs/48999746639)
failed only the check that the redirected call should not realize
node 4. Both lowerings passed the fixture's program checks. In both,
`updateReturnAt` observed the field read, the respective saved place,
a return of 3 and agreement of the stack just before return. The
unchanged run realized every step, kept agreement and static validity
and exited with 0. In the changed run the word replaced the pair and
the first frame disagreement was at function 0, node 5. This compares
the indicated predicates on the lowered runs. It does not establish
the quantified premises of `RealizesProgram`.

The cover in `controlMatches` admits its anchor as well as its
descendants (`concretizesB`). The first argument copies a word, so
there is no marked consumption for `accessMatches` to compare with the
destination. Commit `361d06677` keeps both checks and requires
`callArgsMatch` to match the saved destination to the single place
selected by `resolvePlace` in the store left for the call. It uses
the current holder and captured offsets. It requires no read of a
consumed leaf. `ResultSite` records this selection from the original
call together with the declared result type. For an ordinary call it
records the declared binding in the caller's activation.

On that commit [static passed and proof failed](https://github.com/Ming-Research/Whitefoot/actions/runs/49001154260).
Lean rejected the mixed typed and untyped binders in `ResultSite`.
Commit `81d9716fe` separates the two existential quantifiers.
[Proof and static passed](https://github.com/Ming-Research/Whitefoot/actions/runs/49003153063).
The fixture is unchanged from `1ad2c5f24`. It now rejects realization
of the successful machine call at node 4 in `redirectedUpdate` and
retains the same read, return and disagreement. The difference in
`stepRealizes` comes from the added destination conjunct of
`callArgsMatch` in `stepLeaves`. The ordinary control and the
consuming updates still pass. Lean checked `savedResult`, `received`
and `returnControl`. They identify the original selection and the
value's type. They do not establish that every intervening step keeps
the pending position suitable for that value. Restoring agreement
after the write and proving the general call-entry case remain open.

#### A field update over a storage descriptor

Does selecting exactly the place read suffice to write the result
back [OP-12]? In `Fixtures/OwnershipCounterexamples.lean` at
`ae599f6e3`, `pairStorageCells` changes only the element cell of
`Pair` in `selectionCells 0 false` to `some "u64"`. Its two ordinary
fields remain. Lean proves `LawfulCells` for both tables.
`zeroFirstField` updates field 0 of the live binding `w` by copying
its value to a function returning zero. The control `pairFieldUpdate`
starts with the pair (1, 1). Under the altered table,
`lengthFieldUpdate` starts with length and capacity 1, head 0 and
one occupied slot holding 1.

In the [proof job on that commit](https://github.com/Ming-Research/Whitefoot/actions/runs/49004794943/job/150729727235),
only the guard requiring `callsTyped` to refuse `lengthFieldUpdate`
failed. Both executions passed `fieldUpdatePremises`, including
`measuresKept`, and realized initialization, call and return. At
function 0 node 1 both read 1 without a marked take, selected and
saved exactly `w.0`, passed `stepsTyped` and gave that place type
`u64`. Both callers agreed there. At function 1 node 0 both callees
agreed, held 1 and returned 0. The waiting caller agreed with that
destination pending and passed `waitsHeld` under its own table.
At function 0 node 2 the first two words were 0 and 1 in both runs.
The ordinary pair still fit and the caller agreed. The storage failed
`windowShaped`, `fitsTy` and caller agreement. Its length 0 differs
from capacity 1, which `windowShapedExcept` forbids for a non-window.
These are checks of the named predicates on lowered executions.
They do not establish all quantified premises of `RealizesProgram`.

In `Places.lean`, `stepTy` uses the ordinary field list while
`fitsF` uses the storage layout when an element cell is present.
In `Realizes.lean`, a field-only path passes `stepsTyped` without a
slot check. Field 0 carries no explicit measure step [MSR-1].
`evTyped` checks the update's target type against the result and
first parameter, then applies `argsTyped` only to the remaining
arguments. The direct `argumentLayoutTyped` checks distinguished
the two targets in the same job.

The update arm of `evTyped` at `7a4cbd86c` checks the written target
with the same field judgment [TYPE-2, TYPE-12] as a reference argument.
This keeps the exact selection and marked consumption checks and
avoids imposing a field-list law on every type table. `savedResult`
derives layout at the original call and carries it in `ResultSite`.
[Proof and static passed](https://github.com/Ming-Research/Whitefoot/actions/runs/49006642725).
The unchanged update guards confirmed that `callsTyped` now refuses
the storage case and accepts the ordinary pair. Both executions kept
the machine observations above, including the storage's failed fit
after the write.

#### An update selects a payload after the enum changes

Can the take, field layout and exact destination together identify
the type of the field that receives the result [OP-12, STATE-2]?
In `replaceThenUpdatePayload` at `b271c7b79`, the caller replaces
`e` at function 0 node 1 before updating field 0 of variant 0.
`payloadCells` gives the two variants a `Slots<u8>` and an
`Array<u8>` respectively in that position. The one occupied slot
fits either type. The callee takes the full storage and returns a
window with length 0 and capacity 1. That result fits only `Slots<u8>`.

In [proof job 150735681518](https://github.com/Ming-Research/Whitefoot/actions/runs/49006637589/job/150735681518)
only the guard requiring the call to fail realization after changing
to variant 1 failed. Lean checked `LawfulCells payloadCells`. Both
variants passed `fieldUpdatePremises`, `callsTyped`, initialization
and the checks of layout, marked take, exact position, `stepActs` and
`fitsAfter`. The caller agreed at node 1. The field was absent after
the take. The callee agreed at both nodes and the waiting caller
agreed with the field pending. The return realized in both cases.
At function 0 node 2 the machine had put the same empty window
back into field 0. Only the caller with variant 1 failed fit and
agreement. These observations concern the named predicates on the
lowered machines and leave the quantified `RealizesProgram`
premises unproved.

`selStep` selects a payload by field number. `stepTy` uses the
written variant, while `partTy` uses the aggregate's actual tag.
`payloadUpdateCall` observed the required tag at node entry in both
runs and at the call only in the control. The update arm of
`callArgsMatch` now applies `variantsProved` to the written path
in the same store as `resolvePlace`. It reads each enclosing tag
even when the take has left the leaf empty. A captured reference
retains its original selection.

The [repeat on `b271c7b79`](https://github.com/Ming-Research/Whitefoot/actions/runs/49007717807/job/150739148732)
failed the same guard. [Proof and static on `d5fd48027`](https://github.com/Ming-Research/Whitefoot/actions/runs/49007714301)
passed with the fixture unchanged. The changed-variant call still
passes `stepActs` but fails realization at function 0 node 1 through
the added check in `callArgsMatch` in `stepLeaves`. The same-variant
call realizes and its caller agrees on resumption. Lean checked
`savedResult`, which derives the tag checks in `ResultSite` from the
original call, and the shared field and payload lemmas on
`ArgumentPoint`. Preserving the destination through intervening steps
and restoring agreement after the result write remain open.

#### Cost of checking the call witnesses

The [proof job on `81d9716fe`](https://github.com/Ming-Research/Whitefoot/actions/runs/49003153063/job/150724427717)
on Xeon 6975P-C selected 79 of 324 modules, with 11 changed and an
estimate of 63.965 s of 270.787 s. The cached build took 90.1 s of
100 s. `OwnershipCounterexamples` took 16 s, `DerivationOrderTesting`
9.0 s and `CallSteps` 7.1 s. The different CPU and cache inputs leave
the two EPYC overruns above unexplained.

Can the new call cases share an evaluation within a case? For example,
the guards for `rangeOffsetArg` and `coveredIndexArg 0` each invoke
`checkRun` separately for realization, frame agreement and exit.
`Lowering.checkRun` starts the machine from the beginning. The cost
of those repeated expressions in Lean is unknown. Compare one local
report per input against the separate expressions with identical
inputs, assertions and fuel. Compare the fixture's time and the whole
cached build on the same CPU model with comparable rebuilds. Reject
the change if it loses a diagnostic, the fixture shows no reproducible
saving or the build gets slower. A comparison across different CPU
models alone cannot establish a saving. Keep all cases and budgets.

The first comparison used the separate checks on `7a4cbd86c` and
one report per successful call in eight cases on `b99a8b18b`.
Both proof jobs passed. The third job includes the new payload
comparison and failed its refusal guard, so it is separate from
the timing comparison. All three selected 79 of 325 modules with
6 changed and estimated 67.939 s of 278.358 s.

| Proof job | CPU | Cached build / budget (s) | OwnershipCounterexamples (s) | DerivationOrderTesting (s) | CallSteps (s) |
| --- | --- | --- | --- | --- | --- |
| [7a4cbd86c](https://github.com/Ming-Research/Whitefoot/actions/runs/49006642725/job/150735698025) | EPYC 9V45 | 90.6 / 75 | 14 | 8.9 | 6.3 |
| [b99a8b18b](https://github.com/Ming-Research/Whitefoot/actions/runs/49006640331/job/150735690424) | Xeon Platinum 8573C | 102.6 / 100 | 18 | 12 | 8.3 |
| [b271c7b79](https://github.com/Ming-Research/Whitefoot/actions/runs/49006637589/job/150735681518) | Xeon Platinum 8573C | 117.2 / 100 | 21 | 14 | 9.5 |

The three repeats and the corrected payload build used the same
module counts and estimates as above.

| Proof job | CPU | Cached build / budget (s) | OwnershipCounterexamples (s) | DerivationOrderTesting (s) | CallSteps (s) |
| --- | --- | --- | --- | --- | --- |
| [7a4cbd86c](https://github.com/Ming-Research/Whitefoot/actions/runs/49007721698/job/150739159414) | EPYC 7763 | 145.1 / 125 | 27 | 17 | 11 |
| [b99a8b18b](https://github.com/Ming-Research/Whitefoot/actions/runs/49007724161/job/150739167669) | EPYC 9V74 | 113.8 / 75 | 19 | 11 | 7.8 |
| [b271c7b79](https://github.com/Ming-Research/Whitefoot/actions/runs/49007717807/job/150739148732) | EPYC 7763 | 138.6 / 125 | 26 | 17 | 10 |
| [d5fd48027](https://github.com/Ming-Research/Whitefoot/actions/runs/49007714301/job/150739138064) | EPYC 7763 | 139.6 / 125 | 26 | 17 | 10 |

The separate checks ran on EPYC 9V45 and 7763, the shared checks
on Xeon Platinum 8573C and EPYC 9V74. Neither CPU model from the
baseline recurred on the revision changing only the evaluation.
The other 7763 jobs also changed the fixture or model. The comparison
is inconclusive, so the eight cases keep their separate guards and
original fuel. All the cached builds exceeded their budgets. No
measurement isolated a cause and this work leaves the budgets and
cache classification unchanged.

The two proof jobs on `455316c77` both passed. Each selected 98 of
325 modules. Times in the last four columns are seconds.

| Proof job | CPU | Changed modules | Estimated rebuild / total (s) | Cached build / budget | OwnershipCounterexamples | DerivationOrderTesting | CallSteps |
| --- | --- | --- | --- | --- | --- | --- | --- |
| [49009104002](https://github.com/Ming-Research/Whitefoot/actions/runs/49009104002/job/150743666491) | EPYC 9V74 | 9 | 78.168 / 292.131 | 136.5 / 75 | 24 | 15 | 9.8 |
| [49012396765](https://github.com/Ming-Research/Whitefoot/actions/runs/49012396765/job/150754558791) | Xeon 6975P-C | 11 | 61.183 / 269.126 | 99.4 / 100 | 17 | 9.8 | 7.5 |

The next slowest module after the two fixtures was `Cover` at 12 s
and 8.3 s respectively. The repeat on the same commit came within
budget. Both the CPU and cache inputs changed, so the comparison
does not identify the cause of the first overrun.

#### Bounds of segment arguments and separation of two segments

The full argument check introduced for #930 met the segment cases of
#1083 on `315e2c9ab`. In [run 49018024222](https://github.com/Ming-Research/Whitefoot/actions/runs/49018024222/job/150772703266)
both `SegmentCall.findings` checks failed only at function 0 node 4 in
`stepLeaves`. The exact location check tests the cover's anchor.
Applying the same `boundedIn` to the written argument also rejected the
segment in the suffix, including the fixed table's valid selection.
The cached build on EPYC 7763 selected 80 of 330 modules, with 7 changed,
and took 141.4 s of 125 s. `OwnershipCounterexamples` took 28 s,
`DerivationOrderTesting` 16 s, `CallSteps` 15 s and `Cover` 14 s.

On `2c3de8045`, the argument still checks every index and range end in
the store left for the call. For a segment, `resolveFormation` must
obtain the extent of the segment and match its exact selection.
`TypedArgument.segmentAt` uses the extent bound from `LawfulCells` on a
shaped run. Keep the refusal of segments on exact paths and anchors
and retain both tests of the writes in #1083.

Does a bound and stability of each extent imply the separation of
different segments that REF-4 gives? Pass segments zero and one of the
same loop-carried run to parameters with a write and a read [EFF-5].
Compare the fixed table against one that maps segment one to the extent
of segment zero. Keep the identity slot map. Check the literal inequality,
static comparison, actual arguments, realization and agreement on both
sides of the call. A difference in entry agreement demonstrates a gap
only if the repeated extent also satisfies the shared type premises.
These are checks of named machine predicates, separate from proving
`RealizesProgram` for all runs.

The [repeat on 315e2c9ab](https://github.com/Ming-Research/Whitefoot/actions/runs/49018864600/job/150775412700)
failed the same two checks. On `5e1a7b913`,
[proof](https://github.com/Ming-Research/Whitefoot/actions/runs/49018866794/job/150775420462)
passed both unchanged single-segment checks. For the two arguments,
`segmentEntries` checked that the literal inequality holds, the caller
agrees at function 0 node 4, the call realizes and the entry bindings
select the specified slots. Both tables passed these tests and the
program checks. With the fixed table, the slots were 0 and 1, and
`rowsApartHeld` and frame agreement both held at function 1 node 0.
With `repeatedExtent`, both slots were 0 and both predicates failed.
Lean proved `repeatedExtentLawful`. The only failed check was the
requirement that this table fail `LawfulCells`.

The two steps below the same cursor compare their segment numbers.
Injectivity of the slot map separates different logical offsets, but
two individually bounded, stable extents can share a logical offset.
The boundaries built from lengths [OP-13] give each element at most
one segment [REF-4]. Commit `a49c60f6a` adds that implication to the
segmented cell's laws. It permits coincident empty extents. The former
positive proof for the repeated extent would now imply that segment
numbers 0 and 1 are equal. The fixture retains its proofs of the
individual bounds and stability, and uses offset 0 of the two-element
run to refute the new conjunction. The fixed and moving tables each
satisfy uniqueness for any one value. Only the fixed one preserves
the boundaries across element edits. In `CallSteps`, `segmentBound`
uses the descriptor of the selected run for both formation and
separation. The call proof no longer has a segment comparison of its own: it
separates arguments by the merged comparison (`RowComparison.compare`), whose
segment case (`Overlap.lean`) reads the order of the extents
(`LawfulCells.segmentExtent_ordered`).

The repeat on Xeon 6975P-C selected 105 of 330 modules, 12 changed,
and took 98.4 s of 100 s. `OwnershipCounterexamples` took 18 s,
`DerivationOrderTesting` 10 s and `CallSteps` 8.8 s. The run on
`5e1a7b913` on EPYC 7763 selected 85 of 335 modules, 8 changed,
and took 151.6 s of 125 s. `OwnershipCounterexamples` took 28 s,
`DerivationOrderTesting` 16 s, `Cover` 14 s, `CallSteps` 12 s and
`OwnershipTesting` 5.1 s. The rebuilds differ in their cache inputs
and do not isolate the cost of the segment cases.

The [repeat on 5e1a7b913](https://github.com/Ming-Research/Whitefoot/actions/runs/49020114018/job/150779461656)
again failed only the negative lawfulness example. On EPYC 7763 the
wide rebuild selected 233 of 335 modules, 19 changed, and took 295.6 s
of 235 s. `SyntaxProof.Select` took 109 s, `OwnershipCounterexamples`
29 s, `SyntaxProof.DeliveryCore` 23 s, `CallSteps` 15 s and
`OwnershipTesting` 5.1 s. The two builds on this commit had the same
CPU model but different rebuild selections and budget rows.

#### Descriptor references after the access corrections

Merge `4147406ab` brought in `4cd1c7b8f`. The event check
`layoutTyped` and the specific argument and update checks both apply.
The new `measuresKept` excludes a reference argument through a measure
even when the parameter is only read. In `typeAtPath` a descriptor
word now has no typed position. This conflicts with the earlier
`ringLenArg` expectation of a fully agreeing call. Direct typing of
the length as a word and execution of the read are separate checks.
`CheckedCall.noMeasure` uses the location witnessed by `argsMatch`
and the shared restriction at the last event. A measure written
after an initial dereference remains in the resolved path or cover
suffix. This excludes the measure branch of the argument induction
without requiring a new hypothesis on the call theorem.

On `1538c41b7`, [static](https://github.com/Ming-Research/Whitefoot/actions/runs/49020117642/job/150779474329)
passed. [Proof](https://github.com/Ming-Research/Whitefoot/actions/runs/49020117642/job/150779474049)
built `CallSteps` and passed the theorem check. Six checks failed in
`OwnershipCounterexamples`. The ring descriptor's position at path
`[0]` did not give `some "u64"`. Both combined guards for `ringLenArg`
failed. Separating the guards with the same expectations distinguishes
the missing premises and frame disagreements from a step failure or
an unsuccessful exit. Each of `ringSlotsArg`, `unusedSlotsArg` and
`wordLenArg` missed both `callsTyped` and `measuresKept`. The direct
checks of `lengthArgumentTyped` and both refusals of a projection as
`Pair` passed. The dependent `OwnershipTesting` module could not run
the revised segment examples in this build.

The cached build on EPYC 7763 selected 85 of 335 modules, 8 changed,
with an estimate of 76.065 s of 268.909 s. It took 158.3 s of 125 s.
`OwnershipCounterexamples` took 30 s, `DerivationOrderTesting` 16 s,
`CallSteps` 15 s and `Cover` 14 s. The earlier build on `5e1a7b913`
with the same selection count reached a different failed module.
These timings do not isolate the cost of the changed premises.

The [repeat on 1538c41b7](https://github.com/Ming-Research/Whitefoot/actions/runs/49022116648/job/150785987008)
failed the same six checks. Commit `42fb83a78` separated the observations
without changing their expected results. On `947fb05b1`,
[proof](https://github.com/Ming-Research/Whitefoot/actions/runs/49022119822/job/150785997425)
reported `none` for the position of the ring's length. `ringLenArg`
passed call typing and missed only `measuresKept`. Its steps realized
and it exited with 0. Its frame disagreed at function 1 nodes 0 and 1.
The other three arguments each missed `callsTyped` and `measuresKept`.
This distinguishes checking the layout of a measure in `argsTyped`
from admitting a reference to it in the frame proof. The restriction
on references also applies to `lenRead` in the access comparison above.
Both builds compiled `CallSteps` and passed the theorem check.
[Static](https://github.com/Ming-Research/Whitefoot/actions/runs/49022119822/job/150785997193)
passed on `947fb05b1`.

Both jobs ran on EPYC 7763 and selected 85 of 335 modules, with an
estimated 90.604 s of 292.456 s on four processors. Times are seconds.

| Commit | Changed modules | Cached build / budget | OwnershipCounterexamples | DerivationOrderTesting | CallSteps | Cover |
| --- | --- | --- | --- | --- | --- | --- |
| `1538c41b7` | 15 | 149.8 / 125 | 29 | 17 | 15 | 14 |
| `947fb05b1` | 11 | 162.3 / 125 | 30 | 16 | 13 | 13 |

The two revisions differ in the merged proofs as well as the diagnostics.
These jobs do not isolate the cause of either overrun.

The [repeat on 947fb05b1](https://github.com/Ming-Research/Whitefoot/actions/runs/49093956667/job/151016553213)
reported the same six differences. On Xeon 6975P-C the cached build
selected 86 of 335 modules, 12 changed, estimated at 91.240 s of
291.193 s. It took 106.8 s of 100 s and exited with 1.
`OwnershipCounterexamples` took 19 s, `DerivationOrderTesting` 10 s,
`ReleaseOwners` 8.9 s and `CallSteps` 8.7 s. Both host and cache input
differ from the first run.

[MSR-1] distinguishes a declared readonly field from a measure with no
field. The merged L4 restriction is narrower in scope than the draft.
As in `lenRead`, the complete list of missing premises for `ringLenArg`
must contain only `measuresKept`. The fixture checks the actual length
word independently of the absence of a typed reference position. It
requires both disagreements in the callee and retains execution through
exit. For the three malformed arguments the list must contain both
`callsTyped` and `measuresKept`. Checking just that the list is nonempty
would lose the distinction. These expectations apply to the lowered
examples and say nothing about rejection of a source program.

#### The port to main's model

The call proof was last green on `10020f87e` (run 49094903981), with
main up to `5f2a0b271`. After the branch merged main up to PR935, the
`proof` check on `700e45ac4`
([run 50482938315](https://github.com/Ming-Research/Whitefoot/actions/runs/50482938315))
failed first in `RowCreate`: main's `Event` has a fourth field, `byHost`.
With that fixed, the check on `9f01e6017`
([run 50485023475](https://github.com/Ming-Research/Whitefoot/actions/runs/50485023475))
stopped at Lean's limit of 100 errors, all in `OwnProofs/CallSteps.lean`.
A temporary workflow elaborated `CallSteps` alone with every error printed.
The port follows main's definitions, reusing main's facts where they exist:

* a call's destinations and a return's results are lists, and a return
  writes through `writePairs` after `Machine.dropActivation`;
* `stepActs`, `stepLeaves` and `stepRealizes` take the stores before each
  access and the frames, and `refBindsMatch` reads captures
  (`matchRefRecords_origin`);
* `argsMatch` checks an argument's location in the store the row leaves
  (`argLocHolds`), and the bound and selection lemmas read that store;
* segments are separated by the merged comparison (`RowComparison.compare`),
  through the order of their extents, and windows are bounded through
  `filledEnd` and `LawfulCells.slot_lt`;
* main's step now says a node that makes no self-tail call leaves no
  prepared reference (`noPreparedRefs`, PR956). A node whose last event
  calls and resumes makes none, since only scope exits follow one
  (`tailCallEnds`), which `call_no_tail` reads.

Every lemma that reads the call stack takes `R.prog.sequential = true`, as
`reached_shape` does since `4396eb749`. On `d5f78e0af`
([run 50507740209](https://github.com/Ming-Research/Whitefoot/actions/runs/50507740209))
one error was left. On `6e5ece36b` the elaboration reported none
([run 50509263752](https://github.com/Ming-Research/Whitefoot/actions/runs/50509263752)),
and the `proof` check passed
([run 50509261908](https://github.com/Ming-Research/Whitefoot/actions/runs/50509261908)):
the build, the theorem table, the runs and the syntax stages, with every
fixture of this section. Where a fixture's expected value changed with
main's model, its comment names the definition that gives the new value:

| Fixtures | Main's definition |
| --- | --- |
| `ringArg "Slots<u64>"`, `ringLenArg`, `unusedSlotsArg`, `wordLenArg` | the argument's fresh selection checked against its parameter's type where the call forms it (`rowSources`, `argumentSources`, `4e875a83a`) |
| `missingDerefArg` | node formation of a projection through a reference binding (`Ev.projectionsFormed`, `2c3913127`) and `rowSources` |
| `extraDerefArg`, `lateDerefArg` | the argument check reads only resolved locations (`argLocHolds`, `52e46fe07`) |
| `passCoveredRange` | the loop head's header path for a rebound range (`Holder.atHeader`, `fedce8e93`) |
| `lengthFieldUpdate`, `replaceThenUpdatePayload` | a fresh step's parent layout and variant (`RowEdit.parentFits`, `4e875a83a`) |
| main's extra-referent and wrong-payload fixtures, the dead-owner argument | this work's `argumentReferentTyped` and `variantsProved` in `argsMatch` |

The fixtures check named predicates on lowered machines. They do not prove
the quantified premises of `RealizesProgram`.

Main's ordered segment extents (`OrderedExtents` in `LawfulCells`,
`3c47023f7`) are the shared storage premise that `call-segment-uniqueness`
option 1 selected, so the conjunct of `a49c60f6a` is not added again. The
order comes from the draft's [REF-4], segment i being the elements from
boundary i to boundary i + 1, and [OP-13], which builds segment k from the
k-th of a list of lengths, so the boundaries do not decrease. Under the
order, Lean proves `¬ LawfulCells repeatedExtent` from
`segmentExtent_ordered`: segment 1 repeats segment 0's extent [0, 1), so
the later segment starts before the earlier one ends. `segmentEntries`
still gives `(some (true, true))` for the fixed table and
`(some (false, false))` for `repeatedExtent`.

`popThenPass 2` removes the last element of `w` and then passes `w[2]` in
the same node. On the integrated main it satisfies `premisesHold`, its
first unrealized step is still `function 0 node 1: what it leaves`, the
callee's frame first disagrees at function 1 node 0, and the read gets
stuck. `popThenPass 1` is realized throughout, agrees and exits with 0.
`popArgChecks` reads the refusing premise at the call: the argument check
(`callArgsMatch`) and, within it, the bound of the full written path in
the store the row leaves (`boundedIn` in `argsMatch`) hold for index 1 and
fail for index 2. The `proof` check on `1ac018b2b` gave both
([run 50512788320](https://github.com/Ming-Research/Whitefoot/actions/runs/50512788320)).

Main's `8892791c9` (PR1044) asks each index and range bound at a formation
of the state after the row's earlier writes (`indexAtFormationRejection`,
`boundAtFormation` in `References.lean`). The removal in node 1 writes
`w`'s length before the call forms its argument, so the judgment now refuses
all four programs: `popThenPass 1` and `popThenPass 2` with OP-4 at node 1,
`popThenSlice 2` and `popThenSlice 3` with REF-4 at node 1. The `proof`
check on `8e6c64896`
([run 50645115537](https://github.com/Ming-Research/Whitefoot/actions/runs/50645115537))
showed the four `premisesHold` guards false. The guards now read
`premisesBesideAcceptance`, every premise but the judgment's acceptance, and
two expectations state the refusals. The run checks are unchanged: they
still separate the in-bounds calls, which agree and exit with 0, from the
out-of-bounds ones, which the caller's step refuses.

#### Composing the entry

Two premises of the waiting link at a call are now proved:
- `liveBeforeLast` gives the liveness of each binding root of a valid
  holder before the call's event. It comes from main's `LiveTargets`
  (`pass_live`, then `TargetsLive.events` over the node's earlier events),
  with no `ValidRootsLive`.
- `callProtect` gives the protection from `RowCallApart`, on a `RowContext`
  built from the step. `waitsForCall` reads the protection only for holders
  that survive the event, and over every resolution of the actual.

With these, a composition of `callResume`, `checkedEntry`, `calleeFrame`,
`waitsForCall` and `callBelow` elaborated with four premises left as
`sorry` on `be50aa237`
([run 50516352743](https://github.com/Ming-Research/Whitefoot/actions/runs/50516352743)).
The four are `ArgumentRoots`, `rowsApartHeld`, the update entry's
separation and `PendingHeld`. The composition is not kept, so that no
`sorry` stays in the model.

The agreement after the row exempts the control's destinations, and four
cases need more than it gives (inferred from the definitions, not yet run
as fixtures):
- An update's consumed target is a hole. A reference argument from the
  same root cannot start the full-fit walk in that store. The section
  on recovering an origin below considers starting before the take.
- An update's copy target needs the value that `updateMatches` reads at
  the call.
- Separation for a cover needs the same target identity for both walks.
  The boundary before the last event in `RowSharingInduction` gives
  witnesses before argument evaluation. The `evAccesses` of a call
  can still move an operand, and an update reads or takes its target.
  Applying the comparison in the store that `callArgsMatch` reads
  therefore also needs a proof that these accesses preserve the walks
  used by the comparison.
- A live result binding passed by reference to its own call needs the
  old value to fit. `resultsLandDead` makes the binding primitive and
  `pendingFit` checks the shape of a present value. Presence is a
  separate obligation. The argument comparison rules out moving that
  root, and the row's ordered writes and consumptions track its occupancy.
  Removing the exemption for every ordinary result would require even
  a newly bound result to hold a value before the callee returns.

The last case follows from the existing premises. On `05dc35cda`
([run 50554610672](https://github.com/Ming-Research/Whitefoot/actions/runs/50554610672/job/155991095396),
[repeat 50556004749](https://github.com/Ming-Research/Whitefoot/actions/runs/50556004749/job/155995448011)),
Lean checked `Occupancy.present_at_call` and `callResultArgumentFit`.
The first follows the ordered accesses up to the call. The second
excludes a move of the live argument root and applies `pendingFit` to
the value still there. This covers passing a reference through a holder
too. For the separate question of references into a result binding,
`qualifiedAfter` uses witnesses at the last boundary of the row and
`primitiveClear` checks the range base even for an empty selection.
These lemmas leave the boundary witnesses to the row induction.

#### A pending result in a window slot

`updateSlot` takes the only box out of a one-slot window and returns
it unchanged [OP-12]. On `17ccf0e97`
([run 50556002749](https://github.com/Ming-Research/Whitefoot/actions/runs/50556002749/job/155995442850))
the lowered run met `premisesHold`, realized each step, agreed and
exited with 0. The failing guard, `slotResultChecks`, tests the local
writeback argument separately. After the callee drops its activation,
compare the actual store with a copy whose length alone is set to 0.
The latter is a constructed state. There is no claim that execution
reaches it or that the fixture proves the quantified realization premises.

Both stores have the same vacant destination, the same element type
and an agreeing caller with that destination exempt. Both accept the
same box there. In the original store all three checks pass. In the
copy, `slotFilled` and agreement after writeback fail, yet the old
`pendingPosition` passes. `typeAtPath` gives the element type without
reading the window and `windowShapedExcept` skips an exempt slot.
Writing the box into an empty window violates [WIN-1].

`PendingHeld` therefore requires `slotFilled` alongside `typedAt` at
the immediate callee's destinations. It checks the slot map against
the current descriptor, allowing the taken value to be absent. A
whole binding has no slot check. In a frame below an activation being
installed or dropped, the same root supplies the route to the storage
and all three descriptor words.

The [repeat on the original check](https://github.com/Ming-Research/Whitefoot/actions/runs/50557768535/job/156001014018)
gave the same single failure. On `847c8b6f3`,
[proof and static passed](https://github.com/Ming-Research/Whitefoot/actions/runs/50557766313)
with the fixture unchanged. The triples for window membership,
pending position and agreement after writeback were
`(true, true, true)` and `(false, false, false)` respectively.
This distinguishes the stores at the waiting condition. Establishing
the condition on entry to an update and preserving it through the
callee's steps remain proof obligations.

#### What a range parameter's row selects at a call (#930)

EFF-1 in `spec/next/kernel-spec.md` distinguishes a range's element
storage from its captured length. These are two tests of chapter 7's
lowered row interface. Neither callee actually uses the length. In
particular, the second test makes no claim that a source operation may
change a captured length. The tests check the named program and step
predicates in `Fixtures/OwnershipCounterexamples.lean`. They do not
establish the universally quantified premises of `RealizesProgram` or
the source typing and effect judgments of the other chapters.

In both tests, let `r` select the range [0, 1) of a one-element array
and let `q` select element 0 **through that same range**. The common
range step is identical. In `Places.lean`, `judgeSteps` proceeds to
`stepJudge` on a measure before `Layout.slots` and an index. They
separate. With the bare range in place of its length, one path ends
before the other and they overlap.

* `rangeLengthArgs false` passes the range and the element, with a
  declared length read on the first parameter and a write on the
  second. On `d258eb69e`,
  [run 50563903328](https://github.com/Ming-Research/Whitefoot/actions/runs/50563903328/job/156020427291)
  checked the base, the singleton slot list, the second entry's target
  and the one write. `rangeLengthEntry` returned `some false` for
  `rowsApartHeld` instead of `some true`. The disagreeing frames were
  function 1 nodes 0 and 1. Those were the only two failing assertions.
* `rangeLengthUpdate false` copies the element, supplies the range
  with a declared length write and returns the old word unchanged.
  On `9d4df03c6`,
  [run 50565020424](https://github.com/Ming-Research/Whitefoot/actions/runs/50565020424/job/156023957881)
  repeated the first two failures and failed just two more assertions.
  With the same base and slot and that slot saved for writeback,
  `rangeUpdateWrites false` returned `some (false, false)` instead of
  `some (true, true)`. The list of storage writes was nonempty and
  failed `apartFromDest`. The frame finding was
  `function 0 node 2: what the frame above writes`.

Both length cases passed `judgedPremisesHold`, had no
`premisesMissed`, realized every step checked and exited with 0.
Both whole-range controls missed exactly `refArgsApart` among the row
premises. The whole-range write selected exactly the saved slot and
failed separation as expected. The two cached wide builds exited 1.
The first selected 444 of 628 modules on Xeon 6975P-C and took 545.363 s
against 290 s. The second selected 446 of 630 on Xeon Platinum 8573C
and took 746.516 s against 235 s. The different builds and machines
do not isolate a timing cause.

The distinction follows by reducing the two definitions in
`OwnProofs/Interface.lean` at these revisions. They map
`Place.below [Layout.len]` over the singleton list of targets. That
gives a child of the element, which overlaps the element. In
`OwnProofs/CallCover.lean`, `concretize_entry` and
`concretize_subst` instead apply `rowSels` to the selection. On
`.elems`, the empty path preserves the selection and any first step of
the current `RowStep` type projects no storage place. The implication
`belowEntry` in `OwnProofs/Cover.lean` runs only from a selected place
to membership in the mapped list. Its converse fails here.

**Storage projection.** In `OwnProofs/Interface.lean`, `heldRowPlaces`
applies `rowSels` to the held selection once, then takes its places.
Both frame checks use it on entry copies and prepared arguments.
`RowCallApart` and `WritesUnderRow` quantify over the same places.
`selPlaces_entry` and `selPlaces_subst` in `OwnProofs/Overlap.lean`
relate them to the concrete walks. The containment `heldRowPlaces_target`
is useful for attributing a write to a live root. Covering that write
requires its actual selection. Both the step and the call use
`selectedRowEntry` in `OwnProofs/Cover.lean` for this direction.
The static comparison still checks every resolution of the substituted
paths. The captured base and element order are unchanged.

`preparedRangeRow` swaps the two slots between the entry copies and
the argument temporaries. The comparison must keep these pairs separate.
When only the prepared pair shares an element, a whole-range write
conflicts and a length projection still contributes no element write.
This probes the two frame predicates directly.

**A projected range on the right (#1517).** Reading its length permits
a write to one of its elements. Replacing a strict ancestor of that
element could change its type. `rowApartFrom` retains this second check
even when the effect projects no place. `lengthAgainstWrite` compares
the same range against writes to its container, its element and the next
slot, then checks a container write beside an empty range. It probes
entry copies and prepared pairs independently. These are comparisons of
constructed bindings, with no claim of reachability.
[Run 50584749747](https://github.com/Ming-Research/Whitefoot/actions/runs/50584749747/job/156085447172)
on `77f479045` returned four true results for each pair. Only the
container write in the nonempty case should have failed. This was the
only failing assertion. Both `CallSteps` and `CallPosition` built.

`CallProjection` uses the judgment on the full substituted paths.
For two walks from the same root or mapped target, either they separate
before the projection or the write reaches at least the depth of the
elements. A cut at a cover anchor can only make the write shallower.
For a separation answer between roots the covering row entries must
select at entry. Such an entry cannot project past the range, since the
first row step from elements selects nothing. This uses the unchanged
entry bindings at the boundary before the last event.

The first proof attempt at `640fb1fda` used the walk in the entry
store for a walk in the boundary store. [Run 50586652670](https://github.com/Ming-Research/Whitefoot/actions/runs/50586652670/job/156091296030)
rejected that step in `shorter` in `CallProjection.lean`. Applying `fold_rowSteps`
to both walks leaves only the entry binding to compare. The unchanged
`lengthAgainstWrite` checks passed on `3e48fc80b` in
[run 50588280605](https://github.com/Ming-Research/Whitefoot/actions/runs/50588280605/job/156096319161).
Each pair gave `[false, true, true, true]`. All six proof stages passed.
The wide cached build took 668.422 s against 290 s.

#### Live roots at an event boundary (#930)

`ValidRootsLive` includes the states after prefixes of a node's events
in addition to the input and output. The input can precede formation of
a reference that the call itself invalidates. `rootFaults` walks the
interior prefixes from the pass input. The malformed `interiorDeadRoot`
graph gives an owned variable a referent step, forms a reference to
that dead root, then initializes it. The endpoint probe `deadRooted`
cannot see the intermediate fault. This tests the diagnostic, outside
the formed programs of the statement.

The general statement for item 1519 assumes acceptance and program
form. Its `validRootsLiveAfterPrefix` takes the two lists at an event
split. The prefix case of `validRootsLive` supplies the remaining
list from the prefix witness, using the same event induction.
At a realized call, `liveBeforeLast` also has `callsTyped` to
obtain the formation facts for `LiveTargets`. It applies the existing
event induction to the prefix before the call. This leaves the general
statement independent of the call proof.

**Combined comparison.** On `a97719a98`,
[run 50570139990](https://github.com/Ming-Research/Whitefoot/actions/runs/50570139990/job/156039939184)
reported exactly six failing assertions. Four repeated the two range
comparisons above. For the prepared length case the two tests gave
`(false, false)`. Both whole-range controls already gave their expected
pairs. The interior-only root fault was missed while the endpoint list
was empty. On `d7d6cdc50`,
[run 50570140071](https://github.com/Ming-Research/Whitefoot/actions/runs/50570140071/job/156039939858)
stopped at an ambiguous name and proofs still using the old membership
test. After the name and proof corrections, on `fd787e203`,
[run 50572050821](https://github.com/Ming-Research/Whitefoot/actions/runs/50572050821/job/156046021428)
passed all six stages with the same assertions. `rangeLengthEntry` was
`some true`, `rangeUpdateWrites false` was `some (true, true)` and both
lists of frame findings were empty. The prepared pairs in order were
`[(true, true), (true, true), (false, true)]`. Only the prefix walk
reported `function 0: r at x`. The controls retain the complete bases,
targets and whole-range conflict, including `rangeUpdateWrites true`
at `some (true, false)`.

All three builds used the wide cached category. The first two selected
292 of 633 modules (24 and 26 changed) and ran for 560.931 of 235 s
on Xeon Platinum 8573C and 334.455 of 290 s on Xeon Platinum 8370C.
The third took 775.702 of 235 s. The failed compilation also incurred
rebuilds during later stages of the second check. The comparison does
not isolate a slowdown in a proof.

#### Comparing the arguments of the last event (#930)

A boundary in `RowRun.boundary` identifies a prefix of the actual
execution. `RowBoundaryWitnesses` names the first conclusion of
`RowSharingInduction`. `RowEdit.boundaries` projects it conditionally.
`RowContext.sharedBeforeLast` uses the same location in a witness for
the known prefix and the mapped suffix to reconstruct `targetsShared`.
`SelectedArgument.location` alone checks `argLocHolds`, which does
not identify the mapped walk at a join.

`RowContext.comparisonAt` takes the reference and window facts before
the next access, or at the end of the row when no access remains.
`qualifiedAfter` uses the final boundary separately. The last event
can invalidate a holder while using its reference. Even for a surviving
holder, `evAccesses` places the update's take or copy before the
remaining arguments. A consumed value is absent in the store the
callee sees. The two boundaries need not have the same store.

**Argument transport.** `CheckedCall.argumentBefore` uses the access
index of each formation from `argumentSources`. At that index
`RowEdit.fresh` checks the physical parent of each new projection.
`CallReplay.Evaluation` relates the concrete selection, including
the base of an empty range, at that snapshot, the earlier boundary
and the call store. Reads do not edit. The argument comparison
excludes a later move of the same owner. Across an earlier marked
clear, `Projection.before` works backwards from a successful formation.
A descriptor read after the clear cannot be below the cleared value.
A typed edit strictly under that storage follows a slot by
`RowEdit.storage_tail`. For segments the forward edit preserves the
extent. Offsets within an existing range read no descriptor.

At the earlier boundary, `RowComparison.operand` can choose the
coherent resolution. Extend it by successful row steps with
`Selected.extend`. Compare under the same map with the answers from
node entry, using the universal static comparisons on the chosen
locations. This avoids transporting *every* candidate through a
take or assuming that every holder survives the call. The boundary
statement does not by itself supply fit or window membership.

Run 50588280605 above checked `CheckedCall.entryApart`,
`CheckedCall.valuesAtCall` given the origins and
`updateEntryApart_of_sequential`. Only the last of these concludes a
step obligation for every sequential update push. It uses
`RowBoundaryWitnesses` and the proved single-push comparison.

#### Recovering an argument's origin before a marked take (#930)

At `d0305e1ac`, the access order gives a way to share the return proof
with entry. This is a proof proposal checked against the definitions.
The scope checked so far is recorded below.

Let `S` be the store at the boundary before the update, `T` the store
just after the marked take at `d`, and `U` the store the row leaves.
`resolveAccesses` in `Realizes.lean` only reads. The take starts in `S`.
`RowAdvance.consume` gives the read and the clear. `accessMatches` ties
the mark to the saved destination. `updateArgMatches` requires exactly
one marked record with the owned first argument. `callArgsMatch` checks
its fit, and `evTyped` equates its type with the target and result types.
Retain these facts together before `checked_update` in `CallSteps.lean`
drops the matching conjunct. This uses the actual old value, even when an
earlier event of the node replaced it.

For a part of a root the required inverse on values is

```
v.at? path = some old
v.setAt path none = some v'
-----------------------------------------
v'.setAt path (some old) = some v
```

Induct on the path using `Parts.get?` and `Parts.set?` at the changed
index (`Value.lean`). Treat a whole root by `Store.setRoot`. Putting the
old value into `T` then recovers the lookups of `S` and its activation
list. Equality of stores is too strong. `Store.setRoot` filters out the
old entry and puts the new one first. For example, restoring the second
of two distinct roots puts it first. And a later argument can move a
different owner between `T` and `U`.

Obtain the destination type and current slot membership independently
of the fit being recovered. The shortened-window control above rules
out inferring membership from the exempt fit. For each required origin
use the access order and whole-move comparison to carry its exempt fit
from `U` to `T` on the relevant root. Apply the same filling lemma as
at return, with the checked old value, and use lookup equality to get
full fit in `S`. This does not imply frame agreement at this intermediate
store. In particular, other arguments may have moved unrelated roots.

For an origin above the destination this fills the missing part. For
an origin equal to it this uses the old value directly. Rule out an
origin strictly inside the take before using the lemma. After the
initial dereference, a successful walk stays below its starting place
or retains a range base. `Sel.beside` protects that base even for an
empty final selection. A captured range's elements are direct slots
of its base by `rangeHeldOk`. A take strictly above one such slot but
below the base would name the slots component alone, which has no
element type at that path (`RowEdit.route`). An individual slot can
itself be the missing part of an intermediate range.

Reuse the successful prefix selections, bounds and current payload tags
in `S` needed by the comparison. Apply `TypedArgument.fromBase` there
and carry just the final targets forward through the take and the later
moves. For disjoint targets `RowKept.Edit.at_place` gives the same read
after excluding the enclosing case, and `Edit.existsAt` and `Edit.typed`
preserve their positions. The ordered list and its base come from the
selection proof. Check first a consumed field beside a sibling and a
range containing the taken slot whose final index selects another slot.
If an origin cannot be recovered, restrict the exemption-aware walk to
the unresolved case. A copying update keeps its old value and admits
overlapping reads, as in `OwnTesting.readDestination`.

**Recovery controls.** The same
[run 50572050821](https://github.com/Ming-Research/Whitefoot/actions/runs/50572050821/job/156046021428)
checked `takeBesideArgument` before the recovery lemmas. One lowered
update consumes field 0 and passes field 1 by reference. The other
takes offset 0 of a two-element range and passes a field of offset 1.
Both check the old value, marked record, saved place, entry copy and
resumed owner. Both exit with 0 and no realization, row, frame or
reference-validity finding. In each case the enclosing fit is true
before the take, true with the destination exempt after it, and false
without that exemption. `restoreSecondRoot` checks that putting the
old value back changes the order of the two roots while keeping both
reads and the activation list.

The inverse on values and per-place restoration, the argument snapshot
index and the comparison of update writes at one boundary elaborated
in [run 50572050598](https://github.com/Ming-Research/Whitefoot/actions/runs/50572050598/job/156046020287)
on `8d5ffc259`. Two errors in extracting the old value prevented the
module from building. The wide cached build selected 295 of 636
modules (23 changed) on Xeon Platinum 8573C and took 322.190 of 235 s.
`FirstCaseWalk`, `SecondCaseProof.Parses`, `OverlapCaseProof.Judged`
and `CallSteps` took 112, 92, 77 and 21 s. Only coverage and conformance
completed successfully.

**Recovering a local binding.** Run 50588280605 checked
`CheckedCall.localArgument` conditional on the first operand's evidence.
A copy reads the old value and leaves it present. A take restores the
saved value for the proof. Both cases use the pending position and the
old value's checked fit to remove the exemption. For a holder naming a
part of that binding, the physical route can cross slots selected before
this call. A successful read of a slot in a fully fitting parent gives
its current membership by `windowShaped`. When only the position exists,
membership must be supplied separately. The shortened-window comparison
still applies at the pending destination.

On `b6d457c30`, [run 50590972334](https://github.com/Ming-Research/Whitefoot/actions/runs/50590972334/job/156104629611)
rejected the copied holder's path at `CallSteps.lean:7092`. Simplifying
the concrete walk exposed a lambda in the fold where the goal retained
`ovStep`. The wide cached build on EPYC 7763 selected 318 of 670 modules
(20 changed) and took 674.602 of 235 s. `FirstCaseWalk`,
`SecondCaseProof.Parses`, `OverlapCaseProof.Judged` and the failed
`CallSteps` took 124, 97, 86 and 38 s. Each stage after the build
retried the failed module. These timings do not isolate the cost of
the copied-target proof.

#### Holders their own call invalidates (#930)

`callStep` invalidates every holder that a substituted write may be a
proper prefix of, the passed argument's own holder included. A joined
holder passed as `&g^` to a callee that writes its parameter is therefore
invalid after the call when the write of one of its places may be a proper
prefix of another. `joinedOwnCall` (`OwnershipTesting.lean`) joins
`g = &q1^ | &q2^` over two reference parameters that the fixtures'
derivation does not prove apart (`depthsUnknown`). The callee's entry still
reads the reference it passed. Five row statements took survival to the
row's end. Under the architect's answer to call-boundary-selection, they
now take survival up to a later event boundary (`RowAccess.SurvivesTo`),
and `RowBoundarySelected`, which #1575 proves, gives each holder valid
at an event boundary its selection and occupancy there.

**The passed holders before the call.** `RowContext.passedReady`
(`CallSteps.lean`) derives what `CheckedCall.argumentRoots` asks of each
passed holder at the boundary before an ordinary call's event. It uses
`RowBoundarySelected` there:
- A place inside the activation exists and is counted filled.
- A place outside, covered by a reached entry target, fits as that target
  does in the store the row leaves (the row's `entryTargetsFit` and
  `entriesTyped`). The call's event writes only the activation's own
  bindings there, so the fit carries back to the boundary.
- A place under no reached entry target fits but at the reached entry
  targets strictly inside it (`RowSelected`'s shape). `CallFill.fill`
  removes each such exemption with the target's fitting value.
- A named constant needs only its read.

A held reference selects one place, or slots of one base, so its targets
share one root. `selectionHoles`' captured states and an ordinary call's
local destination lie apart from such a place. The `proof` check on
`0ec63368b` ([run 50623308690](https://github.com/Ming-Research/Whitefoot/actions/runs/50623308690/job/156205607360))
passed all six stages with this proof.

**An inner reached entry target (plan_doubts v30, doubt C).** Filling an
exemption needs the inner target's slot among its storage's filled
offsets. The boundary statement as first stated gave occupancy only for
selected targets. The case arises because `rowsApartHeld` compares only a
write entry with other parameters' entries, so a parameter outside the
row may hold a target strictly containing a reached read-only one. The
callee's entry still needs a full fit for every reference parameter
(`ArgumentValues.reference`). Sketch, inferred and not run: the caller
makes the copy update `y.s[0] = f(y.s[0], &y, &y.s[0])`, and f, which
reads its third parameter, passes `&p^` to a function that never uses
its parameter. §3's owner-frame route does not reach this target:
`waitsHeld` keeps apart from saved destinations only the places the frame
above writes, so the caller's saved destination `y.s[0]` is exempt in its
own agreement. The running frame's agreement at the row's start has the
fact, through the fit of the holder that passed `y`. The plan widened
`RowBoundarySelected` instead: for each selected target outside the
activation, every place of `rowEntryTargets` strictly inside it is filled
at the boundary. The inferred route for #1575 is recorded with the
statement in `theorems.txt`.

**The entry-window carry (plan_doubts v32, doubt D).** An update whose
destination is a reached entry target E, outside the activation, needs E's
slot among its storage's filled offsets at the boundary before the update's
event (firstUpdate's `entry` and `holder` premises). `ownerSlot` and
`RowContext.entrySlot` (`CallSteps.lean`) give it where the row starts: the
waiting frame whose live binding holds E's root agrees with holes that do not
cover E, since `waitsHeld` keeps each place the frame above writes apart from
its protected destinations, and its `liveFit` counts the slot filled through
`windowShapedExcept`; the root frame writes nothing (`entryTakesNothing`). The
holder machinery the plan first cited does not carry this over the row's
accesses: `RowEdit.classified` classifies an access against a selection's
storage steps, and `RowKept.fit_place` exempts every reached entry target. The
plan took the doubt's option (a): `RowBoundarySelected` states the carry as a
clause of its own, for every reached entry target outside the activation that
is a filled slot where the row starts. Item 1611 states the same clause alone
(`EntryOccupancyKept`), which #1636 has since proved ("Entry occupancy: the
proof (#1636)" above) and #1575 reads. `entryUpdateSlot` and
`holderUpdateSlot` read it at the boundary before the event.

The walk checks the clause at each boundary. `popBeforeWrite`
(`OwnershipTesting.lean`) is its control: `each(&v[1], &v)`, whose row
writes both parameters, so the caller's call misses exactly `refArgsApart`.
`each` takes `w`'s last element, which consumes the slot `p`'s entry target
names, then assigns `p^`; the walk reports the clause once for that target,
and the inner clause once for `w`, whose place strictly contains it. The machine cannot write the vacant slot, and the walk
reads only a row that runs to its end, so the take ends its own row and the
assignment is in the next. As first written, with the take and the
assignment in one row, the whole row stuck at the assignment and the walk
reported nothing
([run 50744388686](https://github.com/Ming-Research/Whitefoot/actions/runs/50744388686)
printed the row stuck at its eleventh access, with the target's slot outside
its window at the boundary after the take). The accepted
`entryUpdateSlot` is `each(&w[0..1])` updating `xs^[0]` in place: its run
exits 0 with no finding, and the caller's agreement at the entry of the
update's node holds in the machine's store and fails once the caller's
window length is set to 0 while slot zero still holds its box. Its callee's
parameter type `Range<Box<u64>>` was missing from the fixtures' type table
(`Lowering.lean`), so the same run found the program refused by
`callsTyped`; the table now has that range row.

**The walk over every boundary.** `rowFindings` (`Lowering.lean`) reads
each reference variable valid at an event boundary of the row. At an
interior boundary it judges the per-access statements over the accesses
before it, in the store and records `execRow` leaves there.
`RowBoundarySelected`'s clauses are judged there and at the row's end
(`boundarySlotsOk`). `Report.rowStatements` counts that finding too. The
fixtures in `OwnershipTesting.lean`:
- `joinedOwnCall` passes `&g^`, `g = &q1^ | &q2^`, to a callee that writes
  its parameter. `g` is valid on entry to the call's node and invalid after
  it, the run is clean and the callee's entry agrees.
- `innerEntryTarget` is the copy update sketched above. Its run is clean
  and the entry of the callee that never uses its parameter agrees.
- Three controls each report their finding. The first is an access test
  that keeps nothing, at the read before a holder's own call: `g`, `q1` and
  `q2` are judged only at that interior boundary. The second sets `w`'s
  length to 0 before the call that invalidates `e = &w[0]`. The third sets
  `y.s`'s length to 0 in `innerEntryTarget`, so that only the reached
  target of `x`, strictly inside `p`'s place, lies outside its window.

Two expectations of `OwnershipCounterexamples.lean` gained a
`RowBoundarySelected` finding beside the one they had, on cfcb5c106
([run 50627394204](https://github.com/Ming-Research/Whitefoot/actions/runs/50627394204)):
- the redirected write of `coveredElement true false`, a step that
  realizes no node;
- the vacant slot of `slotAtEntry 1`, whose program `callsTyped` refuses.

Neither step meets the statements' premises, so neither finding is a
counterexample. Each is the boundary form of the finding the expectation
already held.

Two expectations of `OwnershipState.lean`, which came from main, gained
the same finding on 7c60115b2
([run 50628921089](https://github.com/Ming-Research/Whitefoot/actions/runs/50628921089)):
`stateReopen true` in "type at a second statement after the first scope
ends", and the last case of "creation type after a move, a value argument
and a closed binding". In both, the begin at node 6 keeps the ring's
creation type, `RowLastBinding` reports the binding `v`, and the run is not
realized throughout. The walk reports `RowBoundarySelected` for `v` at the
same boundary.

The first case of "state over field, selection and fit" in
`OwnershipHeldFit.lean`, which came from main, gained the finding for `w`
at function 1 node 0 on ad6818683
([run 50636357849](https://github.com/Ming-Research/Whitefoot/actions/runs/50636357849)).
Its window of length zero leaves the selected slot outside the window, as
`finalFit` reports, and the realization check excludes that begin. The ring
case of "closed binding at a later begin, with or without a type change" in
the same file gained the finding for `v` at function 0 node 6 on 13635e743
([run 50638321388](https://github.com/Ming-Research/Whitefoot/actions/runs/50638321388)),
beside its `RowLastBinding` finding, as `stateReopen true` did above.
The first case of "state over field, selection and fit" also gained the
entry-window clause's finding for the parameter's entry target, the field at
slot zero's offsets of the record at the row's start, which the begin's
window view of length zero leaves outside its window
([run 50703634133](https://github.com/Ming-Research/Whitefoot/actions/runs/50703634133)).
The same realization check excludes that begin, and
`EntryOccupancyKept`'s own finding (#1636) reports the same target there.
The first case of "a place written again under a binding", `fieldRewritten`
of the same file, gained `RowLastBinding` for `y` at function 0 node 1
([run 51000306631](https://github.com/Ming-Research/Whitefoot/actions/runs/51000306631)).
`y` is valid at the boundary after its binding and `o.0` does not exist
there, as its `RowFormedPlacesPresent` finding already said. The later write
of `o` ends `y`, so the walk over the holders valid at the row's end alone
did not judge its binding. `callsTyped` refuses the program, so the
statements' premises are not met.

**The open state at a row's start.** The architect asked (O5351) whether a
reference valid on entry, selecting a slot under the open atomic
statement's state through a loop-header summary, has its slot counted
filled at the row's first boundary, given that `fitsIn` reads no state and
`openStateFit` reads only the row's exit. The row's context has the fact.
The analysis binds the atomic binding to the whole state
(`References.lean`, `atomicBegin`). A write or update through it ends no
reference to the state itself (`writeEffect`, the `update` arm of
`evStep`). So the binding is a valid holder on entry to the nodes inside
its statement. `RowRun.agrees` is `frameAgrees` with no holes
(`Interface.lean`), and its holder clause asks `heldFits` of that binding:
the whole state is of its type's shape. A window's shape counts every slot
that holds a value filled. A consumption of the whole state ends the
binding and, through `mayPrefixOrSelf`, every location rooted at the
state, so no reference into it stays valid without the binding. That is
inferred from the definitions. `stateEntryShape` (`OwnershipState.lean`)
checks the instance: at the call inside `stateOverSlot`'s statement, the
store `slotInputs` builds, with slot 1 holding a value outside the window,
fails both the running frame's agreement on entry and the binding's
`heldFits`. No new premise is needed.

#### The update's destination: walks, constants and argument layout (#930)

The update's entry (`Realized.StepFrom.updateCall`) needs the destination's
physical address (`RowEdit.addressTy`) for the primitive branch of the take,
and the fit of each place it passes. Three faults of the model's checks came
out of that proof. The owner chose a correction of the check in each case.

**Two walks of a place's type (plan_doubts v35, doubt E).** `typedAt` read a
place's type by `typeAtPath`, which reads the parent's value. `addressTy`
reads it by the type's layout. They differed exactly where a path steps below
a primitive or a handle type. No program's path does that [TYPE-12], but
lawful cells allow it. `walkPrimitiveParts` gives `u64` a field of its own
type and walks `w.0.0` of a `Pair` whose field 0 holds a one-field record.
`walkHandleElement` gives the handle `Shared` the element type `u64` and
walks a slot below it (`OwnershipCounterexamples.lean`). Over the old walk,
on 462210768
([run 50798812894](https://github.com/Ming-Research/Whitefoot/actions/runs/50798812894)),
both gave `typedAt` true with no address, `(true, none)`. Under
`typed-position-route` (option 1), `typeAtPath` refuses a step from a
primitive or handle type in both of its step cases (c8148afe5). Both then give
`(false, none)`, and `CallFill.typed_address` gives the address of every
typed place rooted at a binding. The struct-field and storage-slot controls
gave `(true, some "u64")` before and after, and `LawfulCells` is proved for
both cell tables.

**An update of a named constant (plan_doubts v35).** `constUpdate` is
`set K.a = h(K.a)` with `K` a `const` item. Over the old row cover, on
462210768 (same run), it missed no premise. Its run stopped at `h`'s return,
stuck on `whyWriteUndefined`: a constant admits only reads
(`Access.admitted`). Under `update-const-target` (option 1), `underRow` has a
`.constant` arm refusing a written location [CONST-2, SET-1] (c8148afe5).
`constUpdate` then misses exactly `rowsCover`, and its run is unchanged. The
controls `constCopy` (a read of `K.a` into a local) and `constRefHeld` miss no
premise and exit 0.

**A constant passed through a reference (plan_doubts v38, doubt G).**
`underRow`'s arm sees only a location whose own root is the constant. In

```
const K: Pair = Pair(a: 1, b: 2);
fn g(y: &u64) writes(y) { set y^ = h(y^); }
fn c(w: &Pair) writes(w) { g(&w^.a); }
fn main() { c(&K); }
```

`main`'s row cover refuses the call's substituted write of `K`, but `g`'s
update resolves to a `refParam` location. The proof inside `g` sees only the
waiting frames. So `coverHeld` (`Interface.lean`) no longer admits a
constant-rooted write of the frame above outright: a write of the waiting
frame must cover it (064577512). `waitsAtCall` proves the arm through
`Cover.constantSelected`. `writesNotConstant` inducts down `SuspendedAgree`
to the root frame, which writes nothing (`StackBelow.bottomWrites`), so no
frame writes a constant. `RowContext.updateNotConstant` gives it for the
update's destination. This is `const-writes-carried`, option 1. The merged
keepers of `waitsHeld` needed no change.

**Payload and element steps of an argument (plan_doubts v36, doubt F).**
`argumentLayoutTyped` asked a field step's parent to be neither primitive
nor a handle, but asked nothing of a payload or element step's parent.
`CopyAt.slot` and `CopyAt.advance`'s payload step need that fact, under the
corrected walk, to type the place below. `layoutPrimitivePayload` gives `u64`
the variant `[u64]` and checks `y^.0.payload(0, 0)` of a `Pair`.
`layoutHandleElement` checks `y^.1[0]` of a `BoxHandle`, whose field 1 is the
handle `Shared`, with `Shared` given the element `u64`. Over the old clause,
on 5837d8016
([run 50808335436](https://github.com/Ming-Research/Whitefoot/actions/runs/50808335436)),
the check gave `(true, true)`. Under `call-layout-parts` (option 1), payload
steps and every element step carry the guard (922763826), and both give
`(false, false)`. The struct-field, enum-payload and storage-index controls
gave `[true, true, true]` before and after.

**A reached entry target inside the destination.** The plan expected to
carry the fit of a reached entry target strictly inside an update's
destination along the old value's walk. Two cases cover it. After a take, a
place strictly inside the destination has no typed position
(`taken_untyped`). For a copy update, `rowsApartHeld` and the distinct slots
of one range leave a written place covering no other reached entry target
(`RowContext.writeCoversEntry`). So such a target is the destination itself.
`copyNested` and `copyInside` (`OwnershipTesting.lean`) are the instances. In
`copyNested`, `f(&r, &r.s, &r.s.n)` makes `set y^ = h(y^, &p^)`, passing a
place around the destination. The plan's `copyInside` was
`set y^ = h(y^, &y^.a)` with `y: &Pair`, passing a field inside the
destination, which `h` reads. The model's program form refuses it: a copy
update's destination must be primitive (`resultsLandDead`, decision
l4-program-form-closes-scopes-and-lands-results-on-empty-places), so no place
strictly inside a copied destination can be passed. On 33b97e9f1
([run 50831184337](https://github.com/Ming-Research/Whitefoot/actions/runs/50831184337))
it was accepted and every node formed, but `programFormed` was false. It is
kept as `copyInsidePair`, expecting exactly `resultsLandDead` to fail.
`copyInside` is rebuilt within that rule: `set y^ = h(y^, &y^)` on a `u64`
passes the destination itself, the one case left. Both instances expect
`h`'s entry to agree and the run to exit 0.

The changed fixtures' green values above come from e183b42b2
([run 50821218445](https://github.com/Ming-Research/Whitefoot/actions/runs/50821218445)),
where all six proof stages exit 0. That run predates the update return's
separate statement (`UpdateReturnAgrees`) and the two copy fixtures. No other
expectation changed with these corrections. `popBeforeWrite`'s expectation is
recorded above.

### Block H's instances in item 942

The Lean model admitted two inputs that the draft excludes. The `proof`
check on `cab8eb8d9` ([run 48963896039](https://github.com/Ming-Research/Whitefoot/actions/runs/48963896039/job/150599177206))
failed on the three observations below in
`proof/Fixtures/OwnershipCounterexamples.lean`. The guards on the programs
and the steps passed. These are runs of the model with the fixtures'
lowering. Neither input needs a change to a source judgment.

- `repeatedHandleParam` creates two objects and passes both handles by
  value to two parameters named `p`. The row carries both handles, so
  `RowsKeepHandles` holds at the call. At the callee's entry the first
  object is live with count 1 and `handlesHeld` is 0. The entry returns
  status 0 with no end of the first handle. The ordinary frame checks
  report no finding. The same two assertions failed on `d62d47335`
  ([run 48963572189](https://github.com/Ming-Research/Whitefoot/actions/runs/48963572189/job/150598140681)).
  `controlMatches` compares the names with `Body.boundNames`, which repeats
  `p`. In `Interpreter.lean`, `bindArgs` writes both arguments to that one
  root. [TYPE-6] excludes two value parameters of one spelling in one
  signature. The earlier `twiceDeclared` probe below checked frame
  agreement, which does not count handles.
- `primitiveHandleCells` changes only the primitive flag of `Shared` in
  `returnLiveHandle`. With the ordinary cells that program fails
  `programReleasesOwners`. With the changed cells the return satisfies it
  and both rows satisfy `stepRealizes`, yet the binding left at the
  return has `releaseWork = true`. The return premise reads
  `TypeCells.primitive` and `fitsF` admits a handle by `TypeCells.handle`.
  The subscript, range, page and segment laws are unchanged. [TYPE-12]
  assigns primitives and handles separate rows.

Item 942's `model-premises`, option 1, puts both facts in the shared
realization premises. The declaration inventory supplies distinct names
for a function's parameters. `namesFormed` checks `Body.boundNames` including
the generated `entryName` bindings of reference parameters, whose prefix
`$in` a source name cannot use. The property table supplies the last clause
of `LawfulCells`, that a primitive type cannot be a handle.

The guards keep both erroneous outcomes and check the exclusions separately.
On `4b97d159c` the [proof check](https://github.com/Ming-Research/Whitefoot/actions/runs/48965664725/job/150604772427)
found that the duplicate still passed `namesFormed` and the cell law lacked
the new clause. The [same check on the correction](https://github.com/Ming-Research/Whitefoot/actions/runs/48965884534/job/150605460390)
passed on `d239086ea`. With parameters `p` and `q` each object has one
handle at call entry and one end at exit. The ordinary fixture rows keep
the two type classifications disjoint.

## Block H's parts

Item 942's `split-release`, option 1, divides H into four parts. Item 1036
groups them for item 814. The three proofs after item 942 can proceed in
parallel, each importing `OwnProofs/Handles.lean` and using the other
parts' statements. C1 to C5 follow the order in `ReleasedExactlyOnce`.

| Item | File in `OwnProofs/` | Result | Inputs |
| --- | --- | --- | --- |
| 942 | `Handles.lean` | C1 and C3, and `releasedExactlyOnce_of_obligations` | The trace uses realization, reachability and `ReachableWellFormed`. The composition also takes the frame, row, edge and three remaining obligations. |
| 1037 | `ReleaseOwners.lean` | `scopeAndReturn` proves `Realized.ScopeAndReturn` (C4 and C5) | Run premises, the three construct facts and the common inputs below |
| 1038 | `HandleCount.lean` | `countHandles_of_suspended` proves `Realized.CountHandles` at every passed machine | `SuspendedFramesAgree`, `Realized.Reached`, `RowsKeepHandles`, `ExitsWalkTheirType` and the common inputs |
| 1039 | `TerminalHandles.lean` | `Realized.TerminalHandles` gives C2 | The inputs of 1037, its row conclusions, the count throughout the run and `ReleaseTrace` |

The common inputs of the last three parts are `ReachableWellFormed`,
`RowEventsAgree`, `EdgeKeepsAgreement` and `Realized.ReachableFrames`.
The last gives `AllAgree` at any machine satisfying `Reached`. At a prefix,
the first conjunct of `PassesThrough` supplies reachability from the start
and the other facts of `Reached` concern the same program. Thus the count
has exactly the form of `StepsFaithful.counted` without needing race freedom.
The composition passes the two handle premises to the count and supplies
that count and the row conclusions to the terminal proof. Item 814 can
close the theorem table entry only after discharging the obligations.

`Realized.CountHandles` includes the machine after host termination.
Under EXEC-2, creation and sharing give handles. A context can move a
handle into its exit status, while a host termination [HOST-2] leaves
every holder in place. `handlesHeld` uses `Machine.endedByHost` to tell
these cases apart even with recording off. `stepAt_terminate` preserves
the count for each object, and `HandlesCountedIn.terminate` carries the
invariant across that step for any status. In `OwnershipCounterexamples.lean`,
`checkStatusHandle` checks the same status in both cases. The single
handle is in the binding when the host interrupts and in the exit status
when the entry moves it out and returns.

Item 942 proves `ReleaseTrace.of_reaches` by induction from the empty trace.
`reached_shape` gives a running strand and `stepRealizes_realizable` restricts
row controls to a jump, scope exit, call, return or shared creation.
Each write of an ordered return preserves the balance and free ordering.
The only possible host step here is termination. Its event leaves counts and
objects unchanged and appends no free. Only C2 excludes this step.
For each object, `handlesEnded + outstanding = handlesGiven`, where
`outstanding` reads the object table and gives zero for an absent object.
The creation counter bound in `ReachableWellFormed` gives a fresh identity.
Each successful `endHandle` subtracts one from a positive count, and
induction over `endHandles` covers a release of any number of handles.
The equality gives C1. A release that frees allocations emits its consume
and free together in that order on one strand. Appending such a pair or
any list with no free preserves C3, including during pending work.

Item 1037's `scopeAndReturn` uses `RowEventsAgree` at the successful row's
result, before `stepInTurn` can prevent a commit. For C4 the exit removes
each listed name from liveness and `scopesNameDeclared` rules out argument
temporaries. Thus `ownersLive` puts a release at the binding's root.
The walk of siblings left by a field move includes the whole binding after
its parts. Induction over the release list and `releasesMatch` therefore
gives membership of the whole binding in the machine's release list.

For C5 a live own-mode binding fits a primitive type at return by
`programReleasesOwners` and row agreement. Such a value has no release
work. To exclude the argument temporaries that `ownersLive` also allows,
an induction over execution prefixes keeps each occupied argument slot in
the top frame at a transfer-only node, even during pending releases.
The analysis pass preserves the exclusion of machine names from local
reference roots. A reached reference parameter's entry binding belongs to
a declared parameter, so its typed targets also exclude those names.
This covers indirect writes and saved update destinations. Matching the
recorded accesses to the events then leaves only a self-tail call able to
write an argument slot. Its successors are transfers by `tailCallsTransfer`,
and the transfer consumes every slot in the parameter range. This argument
also covers the entry return, which ends execution without checking the
activation for owners.

Writing the results in order preserves the reserved bindings of each
caller after every write. The pending queue holds releases and end-of-life
steps without receivers. The transfer in this view uses a jump, so it never queues a
frame drop. The single running strand excludes host production. Host
termination ends the execution, and the stack invariant applies only
while it runs.

Item 1038 proves `HandleCount.invariant_of_reached` by induction on successful
steps. Until host termination, the outstanding count for every identity,
even an absent one, equals its multiplicity in the store plus its multiplicity
in the status returned by the entry.
The single running strand carries no result or holding and has begun no
atomic statement. Thus `HandleCount.counted` gives `HandlesCountedIn`,
which `HandlesCountedIn.terminate` preserves for any host status.
`counted_of_reached` applies it at every prefix. The proof retains the
`EdgeKeepsAgreement` argument of `Realized.CountHandles` but needs no edge
argument once it has agreement at reached machines.

`RowsKeepHandles` accounts for the post-row store and the handles the
control carries. Calls bind arguments in a fresh activation. A creation
stores its input as the new object's state and writes one fresh handle.
The machine guards a return against discarding handles with the activation
or an unreceived result. Chapter 7's return event holds an optional source,
so `controlMatches` bounds the result list by one. A successful write to a
caller therefore has one destination. A return from the entry puts its
result in the exit status. Conjunct 7 of frame agreement rules out
displacing a handle at a result destination. Creation uses `RowEventsAgree`
for the running frame. Return uses block F's `SuspendedFramesAgree` after the row to
find the destination in the waiting frame of its activation. This last
premise is outside `Realized.CountHandles`, so supplying it gives the
count argument of `releasedExactlyOnce_of_obligations` unchanged.

`HandleCount.Ready` relates each pending release to the store after the
preceding releases. `ExitsWalkTheirType` establishes it at a scope exit.
An end of life can insert another release of a whole state root. Clearing
a whole root preserves the condition on the remaining queue. Without a
holding, a row cannot write a shared state, so the creation's walk still
applies when that state is released.

For a fitting value, `release_visits` proves that its walk visits exactly
the handle identities it contains. For a window this uses the occupied
slot membership check in `windowShapedExcept`. Logical indices may revisit
a slot. In this fragment only creation issues a handle, always for a fresh
identity, so the outstanding count is at most one. The store equality
bounds each multiplicity in the value by one, and successful `endHandles`
bounds each multiplicity in the walk by one. Hence membership gives equal
counts (`removed_count`) without an injectivity premise. This bound relies
on the absence of controls that share an existing object.

### Handles at termination (#1039)

In `OwnProofs/TerminalHandles.lean`, `terminalHandles` proves C2 under the
premises of `Realized.TerminalHandles`. It uses C5 at the returning row and
`HandlesCountedIn` at the final machine. Of the controls allowed in
`OwnProofs/Common.lean`, only the entry return ends the execution.
A host termination is a separate step. Its recorded event excludes the
run from C2. The count in #1038 still applies after that step.
The general machine also admits an explicit end without cleanup [EXEC-8].
C2 requires that the returned status carry no handle.

All creations in this fragment have one origin. The invariant in
`Terminal.Safe` bounds each handle number in the store by the next creation
number. At a return to a caller, `Safe.writeResults` preserves the bound
through each write in destination order. At creation, `RowsKeepHandles`
puts that same strict bound on the handles the new state receives. Thus a
state holds handles of strictly earlier objects. There is no atomic
holding under which a row could write the state. A state that remains
after its object's count reaches zero
still owes the end of life or the release of its root. Dead objects have
zero count.

The entry returns with no pending work or callers. C5 leaves no handle
in its bindings. With no result awaiting a join or atomic statement in
progress, every positive count must therefore come from a handle in a
newer object's state, and that object must itself have positive count.
Induction on the distance to the next creation number rules this out.
`ReleaseTrace.ended_eq` gives equality for every identity, including one
absent from the table. This argument needs no further assumption on the
walk applied to a created state.

## Block G's proofs

`proof/Whitefoot/OwnProofs/Consequences.lean`, on the day of item 820's last
commit: `NoReferenceInValues` is proved (`noReferenceInValues`), and
`ConsumedNotReused`, `ValidReferenceExists`, `StaticValidityIsRefValid` and
`HeaderSummaryCovers` are proved under `FramesAgree`
(`<name>_of_framesAgree`), their lines of `theorems.txt` open until item 814
proves `FramesAgree`. `ReleaseWalkOrder`'s second conjunct, a release's walk
on an edge, is proved (`releaseWalkOrder_edges`). The shared lemma is
`frameAgrees_running`: a running frame agrees with the analysis's state on
entry to its node, with no place exempt.

At that point each statement left open needed a lemma none of the blocks
had yet. For the node acceptance lemma used below, see
[the shared lemmas](#the-shared-lemmas).

- `ReleaseWalkOrder`, its first conjunct: only a creation adds a walk
  (`create` in `Objects.lean`), but every case of the step function
  (`stepStrand`, `applyControl`, the members', joins', pending and atomic
  steps) must be shown to keep `m.walks` but at a creation a running frame's
  row ends with, where `CreationsWalkTheirType` gives the walk.
- `RangeLenIsDifference` uses the
  [selection at formation](#which-binding-does-the-length-check-see-1078)
  and the [descriptor after earlier writes](#a-storage-exchange-and-a-slice-in-one-row).
  An entry fact about a reference can describe a longer selection.
- `ResolveAgreesWithConcretize`: that lemma for the first event's places
  (`accessRejection`), an invariant of the analysis that every holder is a
  reference-declared variable, and lemmas of concretization over
  `Loc.extend` and of a cover's anchor covering what `selStep` selects below
  it. A call's written paths (`ws`) are among `Ev.places`, and whether each is
  judged by `accessRejection` is not yet checked.
- `NoHoleObserved`: lemmas of `fitsTyExcept` along field, payload, index,
  range, page and `segAll` steps, the root's fit from conjunct 1, 4 or 6 or
  `constantsHeld`, and the acceptance lemma for a root's liveness.
- `ReleaseFixedPerEdge`: a lemma of what a row's execution changes in the
  store (`execRow`), tied to the accesses `accessesMatch` matches, so that a
  binding live after the node's events still holds its value at the exit;
  and that the node's release locations select distinct places.

### Which premises give the remaining consequences?

For `ReleaseFixedPerEdge`, try the lowering of a scope exit with one
binding listed twice, a consuming destructuring with one field covered
twice, and a field move with its owner initialized again before cleanup.
Compare the places of the successful row's release list, before any pending
release runs. Also try `missingField` with initialization and consumption in
one node. If the current premises exclude the programs or the row cannot
finish, that example gives no reason to add a premise. A list of distinct
places with one empty at row end would refute sufficiency of uniqueness
alone. A repeated place with every place occupied would refute sufficiency
of checking shape alone.

For `NoHoleObserved`, vary the subscript cell and the type of the base
separately. Can a bounded read of offset zero select a missing slot in a
value that fits its type? Check the read at entry, even when the row gets
stuck (`stepRealizes`). A failed shape, typing, bound or program premise
would rule the instance out. Compare with an ordinary window with the
same length and capacity and its slot filled.

Run [48964659302](https://github.com/Ming-Research/Whitefoot/actions/runs/48964659302)
of the proof check on `b2f1b2ed4` passed the guards in
`proof/Fixtures/OwnershipCounterexamples.lean`. These are instances of
the executable model, not examples of Whitefoot source programs.

| Instance | What the guards observed |
| --- | --- |
| `repeatedExit` | The exit releases the same live binding twice. |
| `repeatedCover` | The two entries for field 0 of one destructuring both release the same temporary. |
| `reusedShell` | The release of the sibling is followed by two releases of the root, the old shell's and the new owner's. |
| `missingSibling` | The sibling and shell are distinct, but a release selects an empty place. |
| `offsetRead`, ordinary window | The read selects the occupied slot 0 and the row succeeds. |
| `offsetRead`, successor map | The fitting window has length and capacity 1. Offset 0 selects slot 1 and the read is stuck. |
| `offsetRead`, three words | The three fields of a fitting struct give a descriptor but it has no slots. Offset 0 selects an empty place and the read is stuck. |

At that revision the exits passed the program checks and every step
realized its node. All the places in each repeated list were occupied at
row end. The instances have no positive queries, no calls and one strand.
For each read the
program and row checks use the indicated cells. The sole positive query
held at the read, the subscript was bounded, and `stepsTyped` accepted it.
Both offset maps are injective and the test cells have no segments.
`windowShapedExcept` checks the slots *in* the capacity, while
`LawfulSubscripts` asks only about equal outputs. Independently,
`stepsTyped` then compared the step's tag with the base type but never asked
whether the base has an element type [OP-4].

Three further comparisons separate the premises. Does a tail call with
a result destination actually fill it before the exit? Does rebinding a
range and slicing it in one row give a realized short slice, or does the
row fail realization? Compare a slice common to both ranges with one
that needs the new elements. Finally, does a formation at a ring subscript
tagged with the wrong storage type meet the step premises yet lose the
frame's fit? Compare with the same formation using the ring's own cell.

The guards passed in [48965561586](https://github.com/Ming-Research/Whitefoot/actions/runs/48965561586)
on `6a5ab196f`.

- `tailDestination` has an exit followed by a transfer and satisfies
  `tailCallsTransfer`. Its one release selects the empty result binding.
  In `References.lean`, `callStep` binds a destination even on a tail
  call. In `Realizes.lean`, `evAccesses` gives that call writes of
  argument temporaries only. FN-10 gives it no result destination.
  Since #1637 `evTyped` refuses the call, so `tailDestination` misses
  `callsTyped`.
- `sliceAfterRebind` rebinds a one-element range to two elements, then
  takes a prefix. The queries hold at the formation node in both runs.
  At that revision only the common prefix of length one realized the
  row. The machine took both elements for the longer prefix, but
  `boundRefsHeld` read the original store and refused the result.
  With `formedRefs`, both slices use the new binding and the guards
  require both runs to realize every step.
- `ringFormation` uses offset zero with head one. Both tags meet the
  program and step checks. With the ring's tag the frames agree. With
  the ordinary slots tag, the first disagreement after a row is at
  node 1 and the first on entry at node 2. `stepTy` takes the base's
  element type while `selStep` uses the tag's slot map. Checking the
  resulting type alone cannot establish the fit of a new reference.

Try the structural conditions on the accepted fixtures of
`Fixtures/OwnershipCases.lean` before choosing them. Check the base and
steps of slot paths, require unique scope and cover lists, separate a
moved owner's shell from reuse, and give a self-tail call no destination.
Reject this combination if it loses an ordinary case or fails to separate
the corresponding examples. Check whether `rowsCover` by itself requires
an entry for a parameter used directly as the base of a formation.

In [48965958485](https://github.com/Ming-Research/Whitefoot/actions/runs/48965958485)
on `a17169ed4`, the trial kept all the accepted cases in `labeled`, and
`twoCovers`, `twoDisplacements`, `shellOfLinear`, `shellOfKeeper`, the
correctly tagged ring and the common prefix of `sliceAfterRebind`.
It excluded the three repeated release lists, the tail destination, the
wrong ring tag and the subscript of the three-word struct. It kept
`missingSibling`. The temporary predicates at that commit served only
to compare candidate premises. The examples remain in the fixture.

For a direct `refParam` base, `rowsCover` accepted a formation at offset
zero with no entry in the effect row, and refused a read of the same
place. The cell in this comparison needs no descriptor read. A formation
can therefore name a place in `Ev.places` without an access to that place
in `evAccesses`. This tests the implication from row coverage alone.
It does not exhibit a call with a missing target.

### Return and share operands

Do the first-event statements see the indexed reads that compute a
return value or the value of a shared object? Both `NoHoleObserved` and
`ResolveAgreesWithConcretize` quantify over `Ev.places`. The fixture
also uses it in `nodeSyms` to recover captured indices and in
`frameChecks` to enumerate the subscripts it checks. The three operations
`evStep`, `evAccesses` and the lowering's `lastRow` walk the source's
leaves directly.

Compare `operandRead` in `Fixtures/OwnershipCounterexamples.lean` before
and after including the sources of both operations in `Ev.places`.
Under WIN-1 and TYPE-12 the bound index 0 of `ringHeadOne` reads 1.
Stepping as Slots selects the empty slot instead. Check the actual
row result independently. Reject the change if either operation omits
the place, uses symbol number 100 as the index, or lets the wrong tag
through the step typing check over the listed places. Also check an
aggregate with two uses and a literal, retaining the separate reference
of a return even when the checker would reject the escape.

In [48968599540](https://github.com/Ming-Research/Whitefoot/actions/runs/48968599540)
on `fa721d386`, both `operandResult` controls passed. Each row read 1
with the Ring tag and got stuck with the Slots tag. For both events,
the place list assertions failed for the single use and the aggregate,
`operandIndex` gave 100 instead of 0 and `operandTyped` failed to
distinguish the tags. The old `Ev.places` returned only the optional
reference for a return and no place for a share. Checking all listed
places therefore checked nothing in either single-use example.

In [48968821203](https://github.com/Ming-Research/Whitefoot/actions/runs/48968821203)
on `9008117c8`, the same assertions passed. `Src.places` projects each
use from the leaves in order for initialization, assignment, return and
share. A return also retains its optional reference. Both statements
and both fixture consumers now see those uses through `Ev.places`.

The pointwise `operandTyped` check does not establish that the program
premise `callsTyped` enforces that check. Test the premise separately
by applying `stepsTyped` to the places of each event. Require the
mistagged return, share and reference formation to miss exactly
`callsTyped` and keep their machine behavior. Reject the change if it
also excludes the correctly tagged controls, offsets into previously
selected elements or any accepted case in `labeled`.

In [48969235914](https://github.com/Ming-Research/Whitefoot/actions/runs/48969235914)
on `3daa29cc2`, only those three `missesOnly` assertions failed. The
pointwise checks passed. At that revision `callsTyped` tests `evTyped`
alone, which checks that the return supplies a value, that the shared
object's destination has a handle type and that the formed reference
has the expected referent type. None checks the subscript's tag.

In [48969566985](https://github.com/Ming-Research/Whitefoot/actions/runs/48969566985)
on `0a161a76f`, the same three assertions passed. `callsTyped` now checks
`stepsTyped` on every place in `Ev.places` alongside `evTyped`. The
definition moved to `Realizes.lean` so the call premise and the WIN-1
statement share it. The correctly tagged cases, the offset below a
range and the accepted fixtures passed. The machine still got stuck
on the two mistagged reads. The premise now excludes them from the
runs the statements quantify over. Matching the tag alone says nothing
about whether a base has an element type or its slot map stays in bounds.

### The remaining parts of block G

The architect chose option 1 for the owner on each of item 934's
`split`, `slot-premises`, `edge-premises` and `operand-coverage`. Part 1 supplies the common
interfaces. Parts 2 through 7 can then proceed together. Each imports
part 1 and uses another concurrent part only through its statement.
The files below are under `OwnProofs/`.

| Part | File | Result |
| --- | --- | --- |
| 1 (item 934) | `Consequences.lean` | Common corrections in `Realizes.lean` and `OwnStatements.lean`, `concretize_of_resolvePlace`, typed slot paths, indexed release correspondence, the first-event and release statements, and `releaseFixedPerEdge_of_parts`. |
| 2 (item 1076) | `Resolution.lean` | `firstEventReady` proves the shared validity and liveness facts. `resolveAgreesWithConcretize_of_framesAgree` takes `FramesAgree`. |
| 3 | `OccupiedSlots.lean` | Prove `NoHoleObserved` for the same first-event places using part 2's facts as a premise. |
| 4 | `RangeLength.lean` | Prove both clauses of `RangeLenIsDifference`, including re-slicing and a partial last page. |
| 5 | `DistinctReleases.lean` | Prove distinctness of the places of the machine's release list. |
| 6 | `OccupiedReleases.lean` | Prove that each such place holds a value after the row, before pending releases. |
| 7 | `WalkOrder.lean` | Prove the recorded object walks follow their types and combine with `releaseWalkOrder_edges` for `ReleaseWalkOrder`. |

Item 814 can supply part 2's `FirstEventReady` to part 3, then combine
`DistinctReleases` and `OccupiedReleases` using part 1's composition
theorem. `running_event_not_rejected` specializes item 933's
[shared lemmas](#the-shared-lemmas) to these runs. Use an empty prefix
in part 2 and `dropLast` in part 4. `FirstEventReady` quantifies over
the entire first event's `Ev.places` even on a stuck row. It requires
a valid holder through each reference and a live root for an owned
projection. A whole binding may be reinitialized.

### Which binding does the length check see? (#1078)

In `sliceAfterRebind`, keep the actual result of node 2 and repeat
`boundRefsHeld` and `stepLeaves` with just the input binding of `r`
replaced by its value after the first formation. The second formation
writes only `s`, so the output still supplies that value of `r`.
If the old binding accounts for the disagreement, both checks will
accept the one-element result with either input, and accept the
two-element result only with the replacement. Any other answer rules
out that explanation on this example. This comparison does not test
whether replacing the input store would be correct for other events.

In [48994868150](https://github.com/Ming-Research/Whitefoot/actions/runs/48994868150/job/150697587694)
on `bc424deab`, both comparisons passed in
`proof/Fixtures/OwnershipCounterexamples.lean` (`sliceChecks`). The original
input binding of `r` accounts for the refusal of the two-element result
in this row. The run failed only at the theorem table, which required the
still absent `Kernel.rangeLenIsDifference`. The comparison is retired
because the existing `sliceAfterRebind` guards already exercise both
runs and the changed input is not the machine's entry store.

That version of the example missed the realization premise of
`RangeLenIsDifference`. With the binding order of `formedRefs` in
`a579ff934`, the two-element example now has a positive realization
guard. Does the length judgment also read the new binding?

Compare page zero of a one-element window with page zero after rebinding
the same reference to a two-element window. If the page clause reads
the right length, both realized steps will have a result as long as the
base it names (the fixture page size is four). For a loop-carried range
described by a cover, shorten two elements to one and then request one
or two elements in the same node. If the bound on the written base
holds at formation, no realized step with true bounds can deliver one
element for the second request. Check the program premises, the actual
lowered steps, the queries at the node and the lengths independently.

On `648c166df`, [48999424458](https://github.com/Ming-Research/Whitefoot/actions/runs/48999424458/job/150712339150)
reported both disagreements in `proof/Fixtures/OwnershipCounterexamples.lean`.
The program checks passed and `checkRun` reported no findings for either
pair. The theorem table also reported the missing proof while its last
formation argument was being adapted to the new binding order.

- In `pageAfterRebind`, changing the target of the first binding from
  `a` to `b` changed the page's size from one to two. The statement's
  `lenOf` still gave one in both runs. The page clause in
  `proof/Whitefoot/OwnStatements.lean` read the written base in the
  node's entry store, before the rebinding.
- In `sliceAfterShortening`, the two requests both returned one element.
  The guards checked the cover at node 4 and the listed facts there.
  `rangeRejection` asks about the written base for a cover. At entry
  both upper bounds hold of `cur`, but after the first event only the
  smaller one does. `ProvesHolds` in `proof/Whitefoot/Realizes.lean`
  interprets queries at entry. In that run `Lowered.pr` supplied the
  same facts even before `cur` was bound, so the fixture checked them
  only at node 4. The [shared shortening fixture](#a-slice-formed-after-shortening-a-covered-range)
  names the source `r`, gives the length queries at the nodes using them
  and checks the facts throughout the run. (`rangeRejection` now asks
  about the slice `cur` holds after the first event, so the judgment
  refuses the longer request.)

To test whether a later binding hides an invalid formation, repeat both
prefix requests with a final legal one-element binding of the same
destination. Only the two-element requests should fail `boundRefsHeld`,
with or without that last event. In
[49001903397](https://github.com/Ming-Research/Whitefoot/actions/runs/49001903397/job/150720397380)
on `311cc81c0`, both two-element requests passed that check and had no
unrealized step. Both one-element controls passed. The page comparison
again read one instead of two after the change of target.

The shared formation check now uses `formationStep` before taking a
slice of an element list. It compares the requested upper endpoint
with the input length. Each result is retained in `nodeCaptures`, so
requiring every formation to succeed also covers earlier bindings of
the same name. The machine still takes the available elements. The fixture
checks that a request for two produces one and fails realization at
node 4. A premise local to the length theorem would have left that
step admissible to other proofs.

#### Empty slices and two bindings of the same name

After shortening to one element, compare `[1..1]` with `[2..2]`.
Both lower to empty lists. Only the first upper endpoint is in bounds
[REF-4], so checking the output length alone would miss the second.

In `pageAfterTwoBindings`, bind `r` first to `a`, then to `b`, then
take its page in that same node. Change only the first write to put
`b` in `r` both times. Both executions should leave the same two-element
page and meet the final binding check. If the check on the recorded
writes compares each of them with the last binding, it will refuse
the faithful execution and admit the changed one [REF-1].

On `6d9de44eb`, [the earlier model](https://github.com/Ming-Research/Whitefoot/actions/runs/49008409762/job/150741407042)
admitted both empty slices at node 4. On `380c2428a`,
[the formation check](https://github.com/Ming-Research/Whitefoot/actions/runs/49008412863/job/150741415360)
admitted only `[1..1]`. Both machine results still had length zero.
In that second run, both page executions satisfied `boundRefsHeld` and
gave a page and base of length two. Only the changed execution passed
`refBindsMatch`. The faithful one failed at node 3.

`refBindsMatch` pairs each named write with the capture at its
formation. The two writes of `r` therefore have the targets `a` and then
`b`. The final store is still checked against the last binding. Self-tail
argument temporaries and transfer copies have their own checks.

#### Replaced writes through a cover

Does checking each write against its own static location suffice when
the location is a cover? In `coveredWrites`, node 4 starts with two
elements of `a` in `r`. Bind `r` twice to its own slice `[0..2]`,
then restore the two elements directly from `a`. Compare the faithful
row with three changes to the first write alone. Keep only the first
element, reverse the elements, or change the base under the same anchor.
The second write should repeat the first selection and the last write
should restore the original one. The combined fixture checks the facts
throughout the run, including those used at node 4.

If the record check already rejects the shorter write, the suspected
omission for a covered re-slice is absent. The same-length comparisons
test whether the record also preserves order and base [REF-1, REF-4].

On `b2befae94`, [the proof job](https://github.com/Ming-Research/Whitefoot/actions/runs/49010567750/job/150748457231)
failed because `refBindsMatch` accepted all four rows at node 4.
In each row the second write repeated the first and the final store
passed `boundRefsHeld`. The static cover admitted all three changes.

On `5bf345c80`, `refBindsMatch` kept the selection of each formation
alongside the event prefix used for its static check. Both the record
check and the final store check used `eventRefs` to resolve each event
against the preceding bindings. [The same four cases](https://github.com/Ming-Research/Whitefoot/actions/runs/49011294651/job/150750992073)
passed. The faithful row realized every step. Each changed row first
failed at node 4, including the two that kept the original length.
All four final stores still passed `boundRefsHeld`.

#### A slice written directly in an argument

REF-4 includes a call argument. Would the bound still be checked if
the slice were passed directly instead of being bound to a name?
In `sliceArgument`, function 1 receives a two-element range. At node 4
it shortens the covered range `cur` to one element and passes
`cur^[0..hi]` to an ordinary call, an update or a self-tail call.
Compare endpoints one and two. In each case check that the formation
of `cur` succeeds and the lowered argument or argument temporary holds
one element. The argument check should pass only for endpoint one.
If it already rejects two in any case, that path does not exhibit the
reported omission. This argument fixture checks the facts at the node
under study only.

On `16a0cea9f`, [49006151949](https://github.com/Ming-Research/Whitefoot/actions/runs/49006151949/job/150734116135)
showed the same result for all three calls. The one-element controls
passed. Each two-element request passed the argument check and left
no unrealized step, although the argument held only one element.
All six lowered programs returned status zero.

`argsMatch` and `tailArgsHeld` now use the same `resolveFormation` as
named bindings. The store the call leaves already contains the new
`cur`. Resolving the argument there checks the upper endpoint before
selecting the elements. The static location checks use the call store
for bounds and the argument must still match the passed selection.

### Where to supply the missing facts

In [48970706255](https://github.com/Ming-Research/Whitefoot/actions/runs/48970706255)
on `c6034d40b`, the negative typing guards failed for both versions of
the three-word struct, including `tripleCells` with ordinary slot maps.
The implicit range step on the struct passed, as did a direct parameter
target absent from the row and a dereference of an owned window.
The indexed release example also failed to type check. The result of
`releasesMatch_at` lacked the concrete selection.

Part 1 assigns the facts as follows.

- L3 supplies `LawfulCells.slot_lt` in the shared `RealizesProgram`.
  `slotOf_lt` in `PropertyTable.lean` proves both the identity and
  modulo cases for offsets below capacity. The bound applies to all
  element storage and leaves the separate injectivity conditions intact.
  No extra traversal of a window is needed in `fitsTy`.
- `callsTyped` requires L3's typing of the listed paths, the implicit range step
  of `formRange` and the last slot of `pop`. `stepsTyped_of_callsTyped`, `slot_path_typed`
  and `slot_base_typed` give the root, prefix and storage checks.
  Each slot base has an element type [OP-4, TYPE-12]. An index or slice
  in already selected elements uses offsets. For a live owner use
  `fitsIn`, for an ordinary reference `heldFits`, for a constant
  `constantsHeld` and for a direct entry target the reached parameter
  clause of `fitsIn`. Only this last form requires a row entry.
  It also requires the first parameter of that name to be a reference.
  In [48973244494](https://github.com/Ming-Research/Whitefoot/actions/runs/48973244494)
  on `30e3dfd21`, `entryRingBody` put an owned Slots parameter before
  a Ring reference of the same name in the model. `fitsIn` checked the
  entry target as a Ring, but `Body.placeTy` used the first declaration.
  Accepting any matching reference let the Slots subscript select an
  empty slot. `slotRootTyped` now uses the first match too.
  Item 942 also rules out duplicate parameters in `namesFormed`.
  The fixture checks both exclusions independently.
- [48979498698](https://github.com/Ming-Research/Whitefoot/actions/runs/48979498698)
  on `6fdabd7d2` exposed two gaps in that typing premise. In `pageRead`,
  selecting page zero twice passed `stepsTyped`. The first selection
  kept the storage type in `stepTy` but gave `selStep` a list of places.
  An index reached the initialized slot. A second page selection failed
  to resolve and the read got stuck. Page, segment and window part steps
  now require a descriptor of the corresponding kind from L3's cells
  [TYPE-10, REF-4, OP-4]. An index or slice still uses offsets within
  the selected elements.
  In `popResult`, both a window and a three-word struct fit their types.
  The window yielded 7 and its length fell to zero. The struct had no
  last slot and the row got stuck. The written base alone passed
  `callsTyped` even for the struct. `evTyped` now checks the entire path
  through the implicit `.part t .last` that `evAccesses` consumes
  [WIN-2, OP-10, OP-17]. This also rules out arrays and selected pages.
- [48981641378](https://github.com/Ming-Research/Whitefoot/actions/runs/48981641378)
  on `d04e40385` showed why the last written step alone cannot establish
  that a reference selects a descriptor. In `pageLocal`, binding page zero
  to a Paged reference passed `callsTyped`. Its dereference selected one
  initialized element as a range. Selecting a page or taking the last slot
  through it got stuck. Both operations succeeded through a reference to
  the whole storage. A Range reference to the page allowed an element read
  and a slice of length one.
  `TypeCells.rangeElem?` excludes types supporting window parts, pages
  or segments from holding selected elements [TYPE-7, REF-4]. L4 uses
  this in `tyAgrees` for formations and arguments even when `stepTy`
  retains the destination's type. L2 checks the actual argument in
  `argsMatch` because a cover alone allowed a page in place of its
  storage (`coveredArg`). `selFitsExcept` applies the same condition to
  valid holders, reached parameter targets and self-tail temporaries,
  including empty ranges. `one_of_descriptor_fit` recovers the single
  place and its fit from this premise. The fixture for missing bounds
  on a slice of Paged declares the result as Run [REF-4].
- L2 supplies `EdgeInputs` for `ReleaseFixedPerEdge` and its two clauses.
  `releaseInputsFormed` requires unique names across the scopes of an
  exit, unique covered fields per consuming event and cleanup before
  reuse of a projected move's root [STOR-3, OWN-13, WIN-3]. It also
  required no self-tail destination [FN-10] until #1637, when the shared
  `evTyped` took that condition over. It checks every projected binding
  in the graph. The shared `nodeFormed` check uses the same `writesBinding`
  search for a proper move whose owner `ownRoot` identifies. Both checks
  exclude `reusedShell` at node 1. Its raw row still demonstrates the
  duplicate release. `afterCleanup` reuses the whole binding in another
  row. `missingSibling` separates these structural conditions from the
  fit of the owner at the move.
- On successful cleanup rows, `edgeMovesFit` pairs takes with consumptions
  in access order. For a projected move, `Row.beforeAccess` retains the
  preceding reads and writes for `execRow`. In that store
  `projectedMoveFits` checks the full value, actual field indices and
  active variant. Later writes and consumptions must leave the root
  alone, including through a cover. Whole moves already match their
  binding through `accessesMatch`. For a window end take the concrete
  consumption must be below the root, since a cover can include the
  root itself. These conditions do not inspect the release list.

`afterFieldMove` executes a row that initializes two complete owners
and moves the first field of one. A write to its sibling or a
consumption of that owner must fail `edgeMovesFit`. Both operations on
the other owner must pass. Only a row reaching its scope exit gives a
verdict. Passing an empty access suffix to `projectedMoveFits` failed
exactly the two same-owner guards in
[48975777304](https://github.com/Ming-Research/Whitefoot/actions/runs/48975777304).
Restoring the suffix after the consumption passed the same guards in
[48975779406](https://github.com/Ming-Research/Whitefoot/actions/runs/48975779406).

For parts 5, 6 and 7, `releaseAt_running` gives the static location and
type at the same index as a concrete release, its selection in the
store left by the row, and the derived walk on any owned value there.
It uses neither release clause. `releaseWalkOrder_edges` projects the
walk result. An empty place can still match, so part 6 must establish
occupancy from the ordered writes and preservation of the temporaries,
remaining siblings and shell. Part 5 must separate their static origins
and transfer separation to the selected places.

Part 2 uses the empty rejection list to carry each operand's validity
and liveness back to entry. Consumption can only remove those facts.
This includes the operands of a return or share. A substituted write
extends a checked reference argument by fields, payloads or measures.
The argument's owner must be live even for a whole argument, since the
write can project from it.

Static resolution looks up even an invalid holder. Induction on the
forward pass shows that every holder names a declared reference.
For a valid holder, frame agreement gives a location selecting its
captured targets. An exact path gives the same selection, including
a range's base. A cover contains each target and its descendants.
A further referent step cannot leave that cover because the original
targets hold owned values and no part of an owned value is a reference.

For REF-4, `RangeLength.lean` recovers the last binding from
`boundRefsHeld` and separates its final step from the base resolved
after all preceding events. For both exact paths and covers, a range
over storage has one place per offset. For a re-slice, the bound
checked on the selected elements ensures that dropping `lo` leaves
at least `hi - lo` elements. A page takes its extent from the length
word of the descriptor of that same selected base.

For object walks, `WalkOrder.lean` uses `reached_strands` from
`OwnProofs/Strands.lean`. The possible strand modes are running, joining
and waiting at an atomic statement, so the host cannot produce a waiting
call's result. Host termination preserves
`walks`, as do pending steps and each write in a return's `writePairs`.
Only creation appends a walk. `CreationsWalkTheirType` identifies the
entire function because agreement at the initial value alone would
give no equality on a later value.

## Pending state release inside an atomic statement (#1072)

Can a release at an object root affect a frame while its strand still
holds the object? The statement itself counts as a handle until completion
[EXEC-2, SHARE-2]. A release must end exactly the handles of the value
it consumes [EXEC-6, STOR-3].

In `proof/Fixtures/OwnershipCounterexamples.lean`, `atomicShell` creates
one object and begins an atomic statement with binding `v`. It moves the
original handle into a pair and takes the box from the other field. The
exit releases the handle field and then the remaining owner. `earlyEnd`
changes only the walk on that owner, using `walkOnShell`'s patch. The
walk agrees with the derived walk on the value the row leaves, which is
where `Realizes.lean` checks it in `releasesMatch`. On the empty owner
it ends one more handle, the statement's last one.

The [proof check on `ae2af6096`](https://github.com/Ming-Research/Whitefoot/actions/runs/50585479330)
checked both executions. The original reached status 0 without findings.
The changed one passed `premisesHold` and `realizedThroughout` with no
`RowsKeepHandles` finding. It failed `ExitsWalkTheirType` at function 0
node 3. After the end of life, `stateRelease` checked the single frame
at node 4 with the state release pending. Agreement, target sharing and
trace validity for `v` held. One `stepBy` consumed the state and left
the execution unended with `v` invalid in the trace and the frame out
of agreement.

### Does the instance meet the quantified premises?

Yes. The probe `OwnCounter.OwedProbe.premises` at
[`019911b3a`](https://github.com/Ming-Research/Whitefoot/actions/runs/50588404415)
proves `RunPremises` for every environment and every machine reached
from the start of `earlyEnd`. The kernel checks the unordered walk
to depth 16, including environment independence, recording, realization
and race freedom at the leaves. The code asks for no positive proof
answers. Induction on `RowFinishes` shows that changing the scope exit
leaves the creation walks equal as functions, even for continuations the
walk did not take. This discharges the premise that the lemma for a
lowering without patches cannot supply. A stuck leaf needs no progress
proof here.

At [`5c8566c74`](https://github.com/Ming-Research/Whitefoot/actions/runs/50589747924)
the kernel checked **`OwnCounter.OwedProbe.refuted : ¬ OwedStepAgrees`**
with `#standard_axioms_only`. Eight successful steps of the root strand
reach the source. The proof constructs `StepFrom`, including `AllAgree`
and `AllShare` with the empty target map, exhibits nonempty pending work
and contradicts `AllAgree` after the ninth step by reducing the only
possible body and analysis state. This still passed at
[`225ac78df`](https://github.com/Ming-Research/Whitefoot/actions/runs/50590352199)
with #1515's fresh binding record check. The ordinary begin writes that
record. The proof of the old statement's negation belongs to the trial
revision. It cannot remain a build target when realization changes.

### Would checking every walk at consumption suffice?

In the second pair at `019911b3a`, `two` creates two objects, begins
a statement on the first, moves the second handle to a local and exits
the scope of the handles. `twice` changes only the value written by the
move. It consumes the second handle but writes another copy of the first.
Both releases now end a handle of the first object. Both use the ordinary
derived walk on the handle they actually meet.

| Change to the lowering | Row conservation finding | Exit walk finding | Pending state release |
| --- | --- | --- | --- |
| Neither, in either control | None | None | Both exit with status 0 without findings |
| Walk on the remaining owner | None | Function 0 node 3 | Agreement lost at node 4 |
| Handle written by the move | Function 0 node 3 | None | Agreement lost at node 5 |

The second pair has executable checks of the program and rows, the
source frame, target sharing and trace validity and the actual pending
step. Only the first pair has the kernel refutation above. The two
faults are in admissible model lowerings. Neither is a source program
that can choose a release action or copy a handle.

### What the scope exit items already cover

A third probe, `wrongFrame` in `OwedExamples` at `1d99c9386`, has a
callee whose only statement end lies at a loop head that no forward edge
reaches. The callee's end completes its caller's statement and ends the
last handle. The pending state release then invalidates the caller's valid
binding `v` and breaks agreement (`crossedStep`, passed in
[proof run 50594063746](https://github.com/Ming-Research/Whitefoot/actions/runs/50594063746)
at `1d99c9386`). This is the fault of #1071's `skippedEnd`. #1071's
backedge check in `Body.atomicsClosed` refuses it, so the pending step
needs no correction of its own for this case. By that check's definition
the callee's backedge from node 4 reaches the unlabelled node 1, so
`wrongFrame true` fails `premisesHold` now that the check is on main
(PR1031). The
probe repeats `skippedEnd` and stays at that revision; the fixture no
longer has it.

The probe `extraTarget` (`cd31580e8`, also at `1d99c9386` and removed
since, as nothing reads it) asks whether the analysis alone
can tie a valid state selection to an open statement. It cannot. At a
join whose second predecessor has no path from the entry, the valid `r`
keeps a state alternative from that predecessor, while the run selects
the binding `x`. #1071's statement `StateRootsHeld`, which part 3 below
reads along the run (checked in #1585, proved by #1626, #1627, #1628 and
#1625), gives the link instead. Every state that a frame's valid
references, entry and argument selections, range bases or saved
destinations use is held by its strand.

That statement does not exclude the two faulty pairs above. At the
pending state release the strand still holds the object, as the guard
`st.holding == [([], 0)]` in `stateRelease` checks, and `v` names that
held state before and after the release. What is missing is a fact that
a held object's state is not being released.

### The boundary to check

Four forms of that fact were compared.

| Form | Reads | What the proof must add |
| --- | --- | --- |
| Each object has at least as many handles as strands with a statement begun on it | strands, handle counts | that a pending root release has zero handles |
| An object a strand's statement holds or has begun on is live | strands, life flags | that a pending root release follows the end of life |
| No strand owes an end of life or root release of such an object | strands, pending work | nothing |
| The machine refuses an end that would take a statement's last handle | none | changes to the machine and its step proofs |

The second form is chosen. It is the sentence of [SHARE-2] "The object
stays live until the statement completes" and the conclusion of L12's
open `HeldObjectsLive`, which derives it from `HandlesCountedIn`. It
reads no references, analysis, store, trace or pending work. The fact
it leaves to the proof holds by the machine's definitions. `endOfLife`
clears the life flag before it queues the root's release, and no step
sets the flag again. #1070's `Due` does not give this fact, since it
does not read the machine's objects. The third form needs no further
proof, but it is a premise about queued work that L12 cannot give
without that same fact. The fourth form is the alternative weighed
below. The count is stronger than needed, and its test follows.

`coversStatements` at `5c8566c74` tested the count. In both faulty
runs it holds at the exit and after the first release, fails immediately
after the second release with the object still live and zero handles,
and remains false after end of life. Only the following consumption
invalidates the reference. Testing just the live bit misses the
first failure but fails from the end of life on, before that consumption,
which is all the pending step needs. In a synthetic combination of the waiting and holding
phases the check passes with two handles and fails with one or a missing
object. The unordered walks of both controls, `atomicG` and `firstAtomic`
pass. In `atomicG` completion ends the statement's last handle while its
old binding is still stored. These count checks used evaluation. The
kernel proof for the first concurrent instance would have to include
the check in its existing subtree walks.

`Realized.StepFrom` takes neither of the two release inputs in
`OwnStatements.lean`. Deriving the bound by full handle conservation
would need both kinds of evidence above, plus the effects of controls,
result destinations, starts and joins and the walk of a potentially
modified shared state. The count argument in [block H](#handles-at-termination-1039)
uses the sequential fragment's one-handle bound. `Realized.CountHandles`
also needs `ReachableFrames`, the agreement this induction is to prove.
The open L12 statement `HeldObjectsLive` requires `HandlesCountedIn`
throughout the prefix and concludes the chosen liveness. This is the way
to discharge the premise for a lowering that is not walked. Neither result
is available here, so the premise is an input of `RealizesProgram`.
For the first concurrent case the walk's test at each machine checks it.

Another implementation of [EXEC-2] could refuse any ordinary end that
would take a statement's handle. It would change the machine and its
step and replay proofs. A check in every `endHandle` would also obstruct
legitimate completion, since `completeStatement` ends the handle before
the strand clears its holding. The realization premise leaves these
transitions unchanged and makes the obligation explicit for each
provider of a lowering. It only protects the objects of unfinished
statements. The release and counting statements still need their own
stronger inputs.

### The premise in `RealizesProgram`

The chosen form is `StatementObjectsLive` in `proof/Whitefoot/Realizes.lean`.
At every machine an execution reaches, ended ones included, each object `o`
with `o ∈ st.holding ∨ st.mode.begun o = true` for a strand `st` has a live
entry (`Machine.statementsLive`, `HeldObjectsLive`'s conclusion word for
word). `statementObjectsLiveB` decides it at one machine
(`statementObjectsLiveB_iff`). The premise is the second half of
`RealizesProgram`'s 15th conjunct, paired with `CapturesKept`. The proofs
that bind that position by pattern are `capturesKept_of_realizes` and the new
`statementObjectsLive_of_realizes`, and those that read `LawfulCells` after
it keep their patterns. `StepFrom` reaches it through `Reached`, so
`OwedStepAgrees` keeps its statement. `Mode.begun` moved unchanged from
`Concurrency.lean` to `Strand.lean`, which `Realizes.lean` reaches. The L12
fixtures' `framesAndInvariants` reads the same Bool in place of its own
`heldLiveB`.

A walk whose test at each machine includes the Bool gives the premise under
every environment (`statementObjectsLive_of_walk` in `WalkRealizes.lean`).
The host's termination keeps the strands and the objects
(`terminate_shape`, `terminate_objects`). `realizes_of_walk` takes that
test. Both instances of `RealizesProgram` add it to their walks:
`realizedTest`, which the kernel checks over the 102 subtrees of
`firstAtomic`, and the second case's `node` in `SecondCaseWalk.lean`. The
counterexamples fixture walks every interleaving with exactly the Bool as
its test. The results are false for `earlyEnd` and `twice` and true for
`atomicShell`, `two` and `atomicG`, and the same walks with no test are all
true, so the bound of 40 steps is not the cause of either false result.
Along the actual steps of each faulty run (`liveAlong`), the test is true at
the exit, after both releases and before the end of life. It is false at
the machine after the end of life, where the strand's `holding` still names
the object.

The [proof check on `77e8e8745`](https://github.com/Ming-Research/Whitefoot/actions/runs/50619393113)
passed the premise, both instances and the walks above. Its
`#standard_axioms_only` covers `firstAtomic_realizes`,
`firstAtomic_premises`, `realizes_of_walk`, `statementObjectsLive_of_walk`
and `statementObjectsLiveB_iff`. The instance check's extra kernel time is
not isolated. The [check before it](https://github.com/Ming-Research/Whitefoot/actions/runs/50618322668)
rebuilt 501 of 678 modules, because `Realizes.lean` changed. It built the
six subtree files with the new test in 26, 35, 32, 35, 35 and 41 s, side by
side on 4 processors, and `OwnershipAtomicRealizes.lean` in 11 s. That run
stopped at a proof that projects the second case's test and that the next
commit fixed. No log available to this work times those files without the
test under the same conditions. The probe under
[the walk's kernel time](#the-walks-kernel-time-what-the-probe-gave)
measured kernel time alone, one theorem after another in one process, so its
17 to 20 s per file is no baseline for these build times.

Main's `openStateFit` (PR1021) checks at the end of each row inside an open
statement that the statement's whole state is present. Since that check, the
step after the state release does not realize its node in either faulty run:
`checkRun` reports only `function 0 node 4: open state` for `earlyEnd` and
`function 0 node 5: open state` for `twice`. So neither run meets every
premise of `RealizesProgram` any longer, and the refutation at `5c8566c74`
does not carry over. The liveness premise refuses both one machine
earlier, at the end of life.

`openStateFit` reads a row's end, so it does not see a state released
after the last row that runs inside the statement. `thrice` in the
counterexamples fixture is such a run against current main's premises. Its
control `three` has three shared objects, a statement on `h`'s, and moves of
`k` and `n` into `u` and `w` before one scope exit releases all five
bindings. In `thrice` both moves write the handle of `h`'s object, the fault
of `twice` at two rows. The exit then ends that object's handle three
times. The second end takes the statement's handle, the last, so the
object's end of life and its state's release come next [EXEC-2]. The
third end meets an object that has no handle, and the run is stuck there,
so no row runs once the state is gone. The fixture checks that:

* `thrice` meets `premisesHold`, its run ends stuck, and every step of the
  run realizes its node, `openStateFit` included (no `realizes` finding);
* its `RowsKeepHandles` findings are the two moves, and that statement is
  an input of the release and counting statements, not of `StepFrom`;
* at the machine whose next step releases the state, `machineChecks`
  reports nothing, `targetsShared` holds with the empty map, the strand
  holds the object and the valid `v` names its state (`stuckRelease`);
* after that step the execution has not ended, `v` is invalid in the trace,
  frame agreement fails, and the strand's next owed step is stuck;
* `three` meets both premise checks and exits with status 0 and no
  findings;
* the walk testing exactly `statementObjectsLiveB` is false for `thrice` and
  true for `three`, and both walks with no test are true.

The [proof check on `4c92aaa9c`](https://github.com/Ming-Research/Whitefoot/actions/runs/50627606683)
passed these checks. They are evaluations, like `stateRelease`'s, not a
kernel proof of the quantified premises. So at current main the pending
step's statement is false of a run that the liveness premise refuses.
A caller inside a statement waiting under a callee that does not return
would escape `openStateFit` in the same way. It is not built, since one run
settles the question.

### The pending step's proof after the premise

The proof is the second of two parts. #1071's `StateRootsHeld` is on
main (PR1031, `OwnProofs/ExitStacks.lean`), so the proof starts once the
liveness premise is too. Its obligations follow.

1. #1070's `ExitFacts.accessible` admits `.state` roots on main
   (`OwnProofs/ExitFacts.lean`), so `ExitStackOrigins` can hold of a run
   that forms a reference through a statement's binding, and an
   implication from it speaks of such runs.
2. Prove, by `reaches_invariant` over realized runs, that a pending
   `.release ⟨k.root o, []⟩ _` of any strand names an object whose `live`
   is false. New entries come from four places:
   * a scope exit, whose places are bindings of the frame's activation
     (#1070's `scope_due` in `OwnProofs/ExitQueue.lean`);
   * a result no binding receives (`discardedResultPlace`, a binding);
   * `endHandle`, which adds ends of life only;
   * `endOfLife`, which clears `live` before it queues the root.
   No other step clears or sets `live`, and `create` appends a new entry.
3. Prove `ExitStackOrigins → PendingHeadOrigin → StateRootsHeld →
   OwedStepAgrees`, one case for each kind of head that
   `PendingHeadOrigin` allows.
   * An end of life without a receiver changes no store and only widens
     `pendingPlaces`.
   * An object root's release concerns an object that is not live by
     step 2. The premise then shows that no strand holds it or has begun
     on it, and `StateRootsHeld` shows that no frame of any strand uses
     its state. For `.frozen` and `.word` roots, `accessible` and
     `parameterRoots` exclude holders and entries. Saved destinations
     there are excluded by realized calls, which `controlMatches` matches.
   * A binding release is `bindingRelease`. Callers and other strands
     cannot name the top activation's bindings.
   * A discarded result and a retirement leave the acting strand with no
     frame.
   Each case uses one lemma for the store and trace after a consumption
   (item 2 under [the remaining step proofs](#remaining-step-proofs-1071-and-1072)). The waiting frames take
   `suspendedAgree_valuedAt` and the top frame `frameAgrees_of_capturesKept`.
   No case assumes agreement at an earlier machine.
4. `theorems.txt` lists `OwedStepAgrees` as proved once all three premises
   are ([the assembly](#the-steps-a-strand-owes-assembled-1630)).

### What the proof timings measure

The [first job](https://github.com/Ming-Research/Whitefoot/actions/runs/50585479330/job/156087675642)
restored no cache. Its 1,094.028 s against 235 s covered all 1,977 Lake
jobs. The [refutation job](https://github.com/Ming-Research/Whitefoot/actions/runs/50589747924/job/156100862710)
restored a cache, classified 142 of 664 modules for rebuilding and took
193.338 s against 100 s for that stage. Both logs give 32 s for building
`Fixtures.OwnershipCounterexamples` itself. The jobs have different
sources and rebuild sets. They do not isolate the incremental cost of
the witnesses or explain a same-source regression.

## Block E's proofs

After #818's corrections, #926 proves `EdgeKeepsAgreement` and
`StartAgrees` in `OwnProofs/Joins.lean`. For the two step theorems the
architect originally chose four parts for the owner (#927, `split`, option 1).
Splitting the third into five brings the total to eight. The four
groups under `OwnProofs/` share the following interface.

1. #927 supplies the shared corrections and counterexamples and writes
   the statements in `ExitFacts.lean`. They describe which roots the surviving
   references and their trace records can name, and what the head of a
   nonempty pending queue can affect. They assume neither step's conclusion.
   They add no premise to the program or the machine.
2. #1070 in `ExitHistory.lean` covers `ExitStackOrigins`,
   `ScopeExitRecords`, `TransferRecords` and `PendingHeadOrigin` from
   reachable executions. The first relates the current frames to the trace,
   the second reads the trace before the exit control, and the third
   requires a fresh binding at or beyond the previous trace length.
   The fourth classifies the next pending step.
3. The [scope exit work](#scope-exit-with-other-strands-1071) has five
   parts. #1071 supplies the correction and the shared statements.
   The last part proves `ScopeExitStepAgrees` in `Exits.lean` with
   `ExitStackOrigins`, `ScopeExitRecords`, `RowEventsAgreeShared`,
   `EdgeKeepsAgreement`, `SuspendedFramesAgree` and the result for
   the other strands.
4. `Owed.lean` gives `OwedStepAgrees` from `StateRootsHeld`,
   `ExitStackOrigins` and `PendingHeadOrigin`, all proved
   ([the assembly](#the-steps-a-strand-owes-assembled-1630)).

Parts 2 to 4 may also use B's and C's statements and can proceed
independently after part 1. Each reads a
concurrent proof only through its statement as a premise. #814 discharges
the premises at assembly.

`startAgrees` uses `realizes_at` on the initial machine to obtain the entry
body and its first node. By `entryTakesNothing` the body has no parameters.
Even at a loop head, `enterHolders` maps an empty list there. The empty
state agrees with the initial store and trace without any restriction on
the body's effect row.

`edgeKeepsAgreement` uses the following facts in `OwnProofs/Joins.lean`.

1. The shared `settle_eq_runPass` and `body_not_rejected` in
   `OwnProofs/NodeAcceptance.lean` identify the final pass and rule out
   rejections. Acceptance includes convergence, so `settled` gives the
   fixed point without assuming `HeaderSummaryConverges`. Each input uses
   the final outputs of its earlier predecessors (`recorded`).
2. Every pass keeps live bindings in scope, holder names unique and
   targets free of residual referent steps. The final pass supplies a
   recorded input at every node, so `programNodesFormed` gives the
   restriction on binding events for all passes (`bindings_formed`).
   The edge statement takes no `callsTyped`.
3. With `scopesClosed`, the absence of rejections in `joinLive` and
   `loopAgreement` gives equality of live membership. Both directions
   matter for `fitsIn` and `ownersLive`.
4. Every holder valid at the destination has a valid holder of the same
   name on each incoming edge. A witness to a property preserved under
   covering a target by a shorter prefix survives `contribute` and its
   fold. At the fixed point a backedge witness is either already at the
   head or passes through the summary (`carries_back`).
5. For a resolved target, `stable_holds` proves that `locHolds` has this
   property using the selection and containment lemmas in
   `OwnProofs/Overlap.lean`. A range's base may be the prefix's own base,
   even when no element covers it. `Transfer.agrees` uses this witness
   with the same store, trace, valuation and root types on both sides.

### The origins of references and pending releases (#1070)

At node 6 of main in `firstAtomic`, the analysis keeps `valueM` valid.
The machine holds a reference to the shared object's state [EXEC-2,
SHARE-2]. In [proof run 50581525028](https://github.com/Ming-Research/Whitefoot/actions/runs/50581525028)
the check of this selection passed and the old accessibility claim reduced
to false. The architect chose `atomic-state-root` option 1 for the owner.
The bound admits shared state. Determining whether an object remains live
takes a separate argument. [Proof run 50583056132](https://github.com/Ming-Research/Whitefoot/actions/runs/50583056132)
passed with the executed selection unchanged, the corrected bound and
checks excluding a foreign binding and a newer binding in
`OwnershipAtomicRealizes.lean`.

The four statements read `Reached`. Each induction starts at
`Machine.start` and uses `reached_strands` for all strands, including
those suspended at a join or an atomic header. An earlier machine in the
execution need not come with the agreement premises of `StepFrom`.

1. `StackOrder.lean` bounds bindings by origin and activation number.
   A call allocates a newer activation and a start passes only values.
   The strict bound for entry copies and prepared arguments covers the
   base even of an empty range. `ExitTrace.lean` tracks the last binding
   of every stored reference through rows, controls and pending steps.
   This includes the trace just after a row, before its control.
2. `ExitRoots.lean` relates each concrete local root of a valid holder
   to a possible target. The last source capture supplies the root, an
   atomic binding selects state, and an unbound holder inherits its
   targets. `ExitLanding.lean` transports this fact through the settled
   pass, including loop headers. `ExitFrames.lean` keeps it at each
   caller's resume point and at the successor of a waiting row.
   A step on another strand cannot install a reference in this frame.
   Thus the exit's invalidation of holders targeting the ending names
   excludes those roots from surviving selections. Older callers cannot
   name bindings of the exiting activation.
3. A transfer needs a new binding even when the same selection was
   already held. `TransferRow` in `RowNext.lean` locates the write to
   each reference parameter and its event at or beyond the old trace
   length. The prepared argument's strict bound excludes interference
   by the remaining handoff writes (`claimBeforeExit`, `claimAtHandoff`).
4. `ExitQueue.lean` reads the exit's release list in order. Displaced
   values, covered fields, consumed owners and departing bindings are
   outside the successor's live bindings and valid targets. A proper part
   still has a whole release of its root behind it. `ExitPending.lean`
   keeps this classification for every nonempty suffix. Ending handles
   during release or at the end of an atomic statement can prepend ends
   of life without receivers. These in turn can prepend whole object
   releases. This classification requires no equality of release walks
   as functions.
5. A context started by a whole statement can return a result no binding
   receives [WAIT-3]. It has no frames left and queues the result's
   release followed by retirement of its own activation. A realized
   transfer takes a jump, so only this return queues a retirement.
   `PendingHeadOrigin` exposes just the current head and the facts about
   its tail needed for `ownersLive` and retirement.

### Remaining step proofs (#1071 and #1072)

1. At a scope exit use `controlMatches`, `RowEventsAgreeShared` with
   the running frame's map from `StepFrom`, and
   `SuspendedFramesAgree` at the old valuation. Show that the optional
   `scopeEnd` misses each surviving holder, its recorded targets and range
   base. The point changes within the same function, so root types and the
   caller destinations stay the same. The exit's `releasedPlaces` become
   `pendingPlaces`. Obtain the successor or backedge's input state from
   the analysis pass even when work is pending and no row can run there.
   Use `EdgeKeepsAgreement` to go from the output state to this input.
2. Prove the store and trace facts for a consumption and the events that
   follow it, preserving the top and suspended frames, including
   `heldWellFormed` and `waitsHeld`. Use `frameAgrees_of_capturesKept` at
   the destination, where `CapturesCarried` transports the top frame's
   agreement to the next valuation, and `suspendedAgree_valuedAt` for
   waiting frames in both step proofs. This includes a step between two
   machines with work due (`capturedThenOwed`), a scope-exit step for the
   references its own node formed and the last step that empties the queue.

### Two backedges (#926)

`EdgeKeepsAgreement` quantifies over a store and a trace independently of
any run. In `proof/Fixtures/OwnershipCounterexamples.lean`, `rebindEdge`
checks `accepted`, `programFormed` and the self-backedge, then compares
`frameAgrees` at its source's output and destination's input for a single
store and trace. The reference `r` holds a reference to the constant `Y`.

* In `rebindAtEntry`, a parameter originally naming `X` is rebound to `Y`
  on the backedge to node 0. The entry state alone still selects `X`.
  This is a function body with a parameter. `StartAgrees` concerns the
  machine's parameterless entry.
* In `rebindAcrossRoots`, the paths entering node 1 are `X` and `X^`.
  The store holds a reference to `Y` at `X`. The referent step selects
  `Y`, outside the common prefix's cover `X.**`. This is a model input.
  [TYPE-7] excludes a referent step on a constant, and [REF-1] and [OWN-7]
  replace a step through a reference variable with the path it names.
  `stepTy` alone passes the type through a referent step.

The `proof` runs compare the same instances. Each pair gives the output
then the input. The guards on the first two revisions check the observed
pairs. The last two revisions have identical guards for the intended result.

| Commit | Run | Model | Entry | Across roots |
| --- | --- | --- | --- | --- |
| `3a7013716` | 48962780920 | As merged from #818 with the other blocks' changes | true, false | true, false |
| `04352472d` | 48963211335 | Only `References.lean` from #816 added | true, true | true, false |
| `2face2364` | 48963208810 | Also check the written steps of reference bindings in `nodeFormed` | true, true | accepted, fails program form |
| `9a2951e05` | 48963647342 | Both trial changes removed | agreement guard failed | program form guard failed |

The second trial checks `formRef`, `formRange` and `selectRef` with
`writtenSteps`. A leading referent step through a reference variable is
consumed by resolution. No step left after it may be a referent step. The
positive control rebinds `r` through `r^` and keeps agreement. The trials
establish the behavior of these instances only.

With #816 on the branch, run 48964793332 at `bc1226044` passed the entry
guard and failed the three program-form checks for a referent step on a
constant, a second referent step in a range and a referent step after a
field in a selection. Run 48964790257 at `172927b6b` passed the same guards
with `Ev.referentFormed`, including the legal forms of all three bindings.
The ownership checker still accepts the cross-root instance. Program
form excludes it before the edge theorem applies.

The `proof` check at `6cafa3213` (run 48967709968) passed the fixtures,
the exact theorem types `StartAgrees` and `EdgeKeepsAgreement` and the
`StandardAxioms` check for dependencies outside `propext`,
`Classical.choice` and `Quot.sound`.

## Scope exit with other strands (#1071)

The original single-strand argument in “Block E's proofs” predates #1221.
`reached_shape` now takes `prog.sequential`. The conclusion of
`ScopeExitStepAgrees` in `OwnProofs/Interface.lean` still covers every
strand, including all its callers. Can an allowed row before a scope exit
break agreement, even if executing the exit itself changes no stored value?

### Two failures of the implication

**Checked by the kernel.** On
[`11565bdc0`](https://github.com/Ming-Research/Whitefoot/actions/runs/50589042966/job/156098655348),
`Fixtures/ScopeExitProbe.lean` proves `¬ ScopeExitStepAgrees` twice,
as `stateWrite` and `backedge`. Both pass `#standard_axioms_only`.
This includes the merge at `8d691a8d4` requiring a fresh binding record
at an atomic begin. `Fixtures/ScopeExitResearch.lean` supplies the
executions and controls. The earlier
[executable checks](https://github.com/Ming-Research/Whitefoot/actions/runs/50586196494)
at `ab8ccb64b` passed. The first attempt to prove the negations at
[`150001569`](https://github.com/Ming-Research/Whitefoot/actions/runs/50588536998)
had two proof script errors and hit the elaboration limit. Separating
the walk, naming the table explicitly and fixing the scripts sufficed.
The successful build stages took 1196.074 s against 235 s for
`proof-build` and 465.976 s against 290 s for `proof-build-cached-wide`,
respectively. These different rebuilds do not measure the cost of a probe.

Each proof uses `realizes_of_walk` for all interleavings, the creation
walk as a function, lawful cells, no positive answers and no rebound
holders. The second table changes only the declared state of `Shared`.
`walksSame` proves this preserves the release walk on every input.
`reachedSteps` connects the chosen schedule to `Machine.start`.
`fails` supplies the actual `StepFrom`, including `AllAgree` and
`AllShare` at the source, and an executing frame in run mode with no
pending work. It checks the row ends in `.scopeExit` and contradicts
agreement for the root strand in the unended successor.
`Reached` asks for neither agreement at all earlier machines nor a
race-free execution. These are hand-built chapter 7 bodies. There is no
claim that a source passes the complete draft checks.

* In `storeState`, function 0 node 2 writes through the statement's
  reference to a shared word. An empty aggregate in place of the word
  passes realization. The binding remains valid in the trace but
  `heldFits` fails at node 3. Writing the integer 1 preserves both.
  `fitsAfter` reads live owners, reached entry targets and argument
  temporaries, none of which names this state. This is the exit case of
  #1516's state evidence. As merged, #1516 checks the captured state at
  row exit, allowing only a consuming update's pending destination to
  stay incomplete, and full fit at handback. `ScopeExitResearch.lean`
  checks that realization now refuses this write and still admits the
  integer. Its restored, waiting and pending-update controls are in
  `OwnershipState.lean`. #1071 adds no second check of the state.
* In `interference true`, the parent holds the shared record and a
  reference to field 0. It calls function 2. That function has no begin.
  The path is 0 → 3, a backedge to 1, then 2 → 4. Node 1 ends a
  statement and node 2 closes the named binding's scope.
  `applyControl` completes the statement the strand holds, which is
  the caller's. The child can now acquire the object. After 13 parent
  steps and two child steps, child node 1 writes a well-shaped record
  and exits. The parent still needs its reference. The whole write is
  to a proper prefix [REF-2], so the trace invalidates it. The child
  agrees. Writing just field 0 leaves the same value and both frames
  agree. In both examples the exit list is empty. No pending release
  has to execute to expose the failure.

**Additional executable controls** in the same successful check move
the start before the parent's statement and the join after it
(`outsideBlock`). The guard waits for a nonzero field. The parent writes
2, forms the field reference and calls function 2. While that function
is at node 2 and its caller waits at node 7, the child writes 1.
The whole-record and field writes again differ on the caller's validity
and agreement. These controls check the full walk for realization and
both invariants on the chosen source stacks, including the waiting
caller. Replacing only the unmatched end by an empty node (`ordinary`)
keeps the parent holding and the child's guard cannot take effect then.

**Since #1516 merged.** Its `openStateFit` in `Realizes.lean` checks the
state an end hands back at the statement the forward pass finds open,
and has no case for an end at a node where it finds none. So on main the
callee's end row no longer realizes its node, and the two `interference`
walks and the two `outsideBlock` walks with `skippedEnd` fail realization
before this work's graph check applies. `ScopeExitResearch.lean` now
checks that failure at that row (`endRefused`), while the `ordinary`
control still realizes. The raw executions are unchanged. By inspection,
`openStateFit` admits every other control at an unlabelled node, a begin
included, so it gives no label at the points `AtomicStackHolds` reads.
The graph check below is what lets part 2 prove that every reached node
of a body with an atomic event has a label.

### Closing the gap in the graph

**By inspection and the executable comparisons.** In `Realizes.lean`,
`Body.opensOnEntry` uses only forward predecessors. For node 1 the
outer option is absent. This differs from a reached node with no open
statement. At `11565bdc0`, `Body.atomicsClosed` skipped the absent case,
including the backedge from the labelled node 3. The check at labelled
nodes compared incoming edges and checked that the events could execute
with the incoming label. Every forward edge from such a node contributes
a label at its destination. The missing case is a backedge whose
source has a label but whose head has none.

**Selected in #1071, `atomic-backedge` version 1, option 1.** In a body
containing any atomic begin or end, each backedge from a labelled source
must reach a labelled head. An end alone must trigger the check.
Prove by induction from node 0 that all reached points in these
bodies have labels, including resumes, and that an end closes exactly
the statement of this activation [SHARE-2, SHARE-3]. Treat bodies
with neither event as preserving the enclosing statement. The isolated
comparison `labelledBackedges` at `11565bdc0` rejects `skippedEnd` and allows its
unreachable version, the first concurrent case, a loop in a statement
and a statement in a loop. It also rejects `ordinary` if applied to
every body, hence the restriction to bodies with either event. This leaves
out some irregular graphs containing atomic events even if the backedge itself
would be harmless. Propagating labels over all edges to a fixed point
could keep those graphs at the cost of another traversal and proof
of convergence. Checking just the end's spelling cannot identify the
activation that owns the open statement.

**Checking at the source.** By inspection, `backPreds b h` in
`References.lean` scans every node index for each head `h`. Each node
has at most one backedge. `Body.atomicsClosed` keeps the forward checks
and uses the successful `openAfter` result at each labelled source to check
its own backedge directly. `Body.hasAtomic` determines once per body whether
it has either atomic event. The comparison below is equivalent to the selected rule for
graphs satisfying `Body.edgesFormed`, which bounds each head by its
source index.

| Source | Head | Obligation |
| --- | --- | --- |
| Unlabelled | Either | None, as in the first disjunct of `leaves` |
| Labelled | Labelled | The source's output equals the head's input, the existing comparison |
| Labelled | Unlabelled | Accept this edge only in a body with neither atomic event |

A labelled source must still have a successful output even without a
backedge. A label saying no statement is open counts as a label. This
gives `Body.openAfter_backedge` in `OwnProofs/ExitStacks.lean` for part 2
without collecting the incoming backedges again.

The [old check](https://github.com/Ming-Research/Whitefoot/actions/runs/50591664242/job/156106730177)
at `800783cc6` failed the rejection checks for the end alone, the begin
alone and both pairs of interference graphs. It also disagreed with
the destination formulation. The [source check](https://github.com/Ming-Research/Whitefoot/actions/runs/50592330299/job/156108785453)
at `13094ba98` passed those checks and the comparison on those two
single-event cases, the ordinary and unreachable controls, an unlabelled
source with a labelled head, an unmatched end with no backedge,
`openOnBackedge`, `firstAtomic`, `statementInLoop` and
`branchAndLoopInBlock`. The temporary `destinationClosed` comparison
is preserved at that commit. The maintained fixtures check the expected
verdicts and the raw executions independently. The wide cached build
took 478.339 s against 205 s on that run. No build speedup was measured.

### The five parts of the scope exit work

The architect selected option 1 of #1071's `split` version 2. Part 1
merges first. Parts 2 to 5 can then proceed in parallel, using each
other's statements as premises. The two negations above establish the
need for correction. None of the four positive results follows from
those runs.

1. **Shared correction and statements (#1071).** The corrected graph
   check excludes the unmatched end. `Fixtures/ScopeExitResearch.lean`
   keeps the raw executions and controls, including the ill-shaped write
   that #1516's exit check refuses. The kernel negations at
   `11565bdc0` depend on the old realization premises. This part left
   the three statements in `OwnProofs/ExitStacks.lean` and the unchanged
   `ScopeExitStepAgrees` open; parts 2 and 3 have since proved the first two.
2. **Holding (`AtomicStackHolds`).** From `Reached` relate open
   statements on each stack to `holding` and show two distinct strands
   cannot hold the same object.
   Use `reached_strands`, the graph result, `controlMatches` and
   `atomicStep`. Before the guard takes effect the new binder exists but
   grants no access. During a call the open statement remains the
   caller's. After completion `evStep` invalidates its state paths
   before the binding leaves scope. An old binder read by `stackRootTy`
   supplies no evidence of holding or object lifetime.
3. **Origins (`StateRootsHeld`).** With part 2 as a premise, show that
   each state root needed by a frame belongs to an object its strand
   holds. Track the roots through actual selections and
   their formation, independent of earlier `AllAgree`. For state in a
   surviving holder, keep the link to the open local binding or an
   incoming selection under an older frame's statement. Carry this
   distinction through event prefixes, joins and backedges by root
   preservation (`Joins.Carries`), and through arguments, entry copies,
   tail preparation, transfers and saved update destinations. Include
   a range's base even when no element is selected. A start passes only
   owned arguments. Keep #1070's origin and strict parameter bounds for
   bindings. Its wider `accessible` classifies a state root only.
4. **Other strands (`OtherExitStacksAgree`).** Under the step hypotheses
   of `ScopeExitStepAgrees`, for each other strand in the unended
   successor prove `StackAgrees` with its pending places. Use parts 2
   and 3 to transport its stack through the acting row and the optional
   scope end. `FrameRecords` and `FrameWrites` alone do not say that
   the footprint misses the stack's observations. For external binding
   writes use `WritesUnderRow` and parameter origins. For state use
   `Access.admitted` and exclusive holding. Preserve root lookups,
   existence, declared types, each successful selection and its
   prefixes, the caller's saved destinations, and the trace suffix
   conditions for the recorded holder, targets and base. Obtain the
   global range well-formedness clause from the acting row's output.
   Carry valuations with `CapturesKept`.
5. **Scope exit (`ScopeExitStepAgrees`).** Use part 4 for all other
   strands. For the acting stack use `RowEventsAgreeShared` with the source
   target map, `SuspendedFramesAgree` and #1070's `ScopeExitRecords`.
   The scope end must miss the holder itself as well as the places
   just proved valid, for every caller too. Move the point with
   `edgeKeepsAgreement` and the final analysis pass, even if pending
   releases prevent running the destination. The exit queues releases.
   #1072 concerns the next step that performs one.

### Part 5 (#1587)

`scopeExitStepAgrees_of_obligations` in `OwnProofs/Exits.lean` has the
conclusion `ScopeExitStepAgrees` unchanged, for every program and with no
assumption that an earlier machine or the one after the step agrees. Its
premises are `RowEventsAgreeShared`, `SuspendedFramesAgree` and
`OtherExitStacksAgree`. `edgeKeepsAgreement`, `exitStackOrigins` and
`scopeExitRecords` are used as proved.

1. The machine after the step is read from the strand's identity
   (`scopeExit_after`): the row's store, the row's trace with one
   `scopeEnd` event appended when the exit ends a binding, the record
   kept, and the strand's frame at the successor with the exit's releases
   queued. `goto_after` cannot be used here, since `strands_after` reads
   the one strand of a program that starts and joins none.
2. The scope end misses every reference the output state holds valid
   (`frameAgrees_push`, from `Creation.valid_push`): `scopeExitRecords`
   gives each such holder's record and the roots of its targets and base
   outside the ending names, so the event neither invalidates it nor
   rebinds it. The same holds for each waiting caller's state
   (`suspendedAgree_extend`).
3. The point moves by `edgeKeepsAgreement` from the output state to the
   successor's input state, which `Joins.final_pass` gives for every node
   below the body's length even though the strand's pending releases
   keep any row from running there (`ExitHistory.edge_lt` bounds the
   successor). The releases are the places `pendingPlaces` reads from the
   queue, since `exitStackOrigins` gives no redirect.
4. A node that transfers stands alone and ends with a `goto`, so a scope
   exit's node does not transfer, as `scopeExitRecords` already uses.

The theorem table keeps `ScopeExitStepAgrees` open. What #814 still has to
supply is `RowEventsAgreeShared` and `SuspendedFramesAgree`.
`OtherExitStacksAgree` then follows by `otherExitStacksAgree_of_holding` of
#1586, whose other two premises, `AtomicStackHolds` (#1584) and
`StateRootsHeld` (#1625), are proved.

### Part 2 (#1584): holding

`atomicStackHolds` in `OwnProofs/ExitHolding.lean` has the type
`AtomicStackHolds`, whose statement in `OwnProofs/ExitStacks.lean` is
unchanged. It is proved for every program and uses Lean's three standard
axioms only (`StandardAxioms` builds with the model). It takes no other
statement of these parts as a premise: it does not read `StateRootsHeld`,
`OtherExitStacksAgree`, `ScopeExitStepAgrees`, `AllAgree`, `StepFrom`,
`SuspendedFramesAgree`, `RowEventsAgree`, `ReachableFrames` or
`ExitsWalkTheirType`. Nothing was found false, so there is no
counterexample to report.

**Structure.** The second and third conjuncts are small. A strand waiting
at a guard holds nothing (`atomicModeHoldsNothing`, from the strand shape
`StrandShape.mode`) and the objects held by two strands are disjoint
(`holdingsDisjoint`, from `Inv1`, which `reached_inv1` proves with the strand
shape); both are in `OwnProofs/ExitExclusive.lean`. The first conjunct
is the invariant `HoldInv` of `OwnProofs/ExitHoldBase.lean`, proved of every
reached machine by `reaches_invariant` (`hold_inv`). Its parts are

* `sh`: each strand's frames read at the labels of their nodes hold what
  the strand holds (`stackHolding`), the binding of each open statement
  referencing its object;
* `wr`, `wl`: a strand waiting for a guard has its binding already
  referencing the object, its frame at the begin's node, closed on entry,
  and its next node open at the statement; a strand at a join goes on at a
  node with the label of its own;
* `pn`: no release a strand owes is of a binding an atomic statement binds;
* `da`: no place a frame saves for its return is the binding of an open or
  awaited statement.

The statement's own work is the persistence of the store clause: no
step writes, consumes or ends the root of an open or awaited statement's
binding (`Pr`), which holds a reference. The original plan expected this to be
a lemma about rows. It needed new facts, which the invariant carries:

1. *Names* (`ExitWholeNames`, `ExitBinderRows`, `ExitBinderSet`): a
   whole-binding access of a realized row names a binding of `valueWrites`,
   a bound reference, a parameter or a machine temporary, none a binder of
   an open node; an access at a path has a typed root, which a binding that
   holds a reference is not.
2. *Rows and controls* (`ExitRootKept`, `ExitRowKept`, `ExitRowAcc`,
   `ExitDests`, `ExitControlSame`, `ExitStoreSame`, `ExitScopeOwn`): the
   row leaves such a root as it was, and each control either leaves the store
   or writes places that avoid it: a call and a start bind only the new
   activation, a return writes the places the frame saved and ends only its
   own activation, a scope exit's releases are of bindings no statement binds,
   a join writes own-mode bindings. `ExitActs` makes activations name one
   frame, so a write to one strand's binding is never another strand's.
3. *Labels* (`ExitLabels`, `ExitControls`, `ExitGuards`, `ExitPr`): in a body
   with an atomic event every node a frame reaches has a label (the graph
   check of part 1 and `Body.openAfter_backedge`); `ControlEdge` reads the
   edge each control `controlMatches` admits takes, including that a call or
   a start enters node 0 of a function, whose body `callsTyped` gives; the open node's events begin, end,
   transfer and return nothing (`Quiet`); and `stackHolding` moves with a frame
   pushed at a function's first node, popped, moved along an edge with its
   label, taken to the node a statement is open at, and moved to the node
   after its end.
4. *Steps* (`ExitHoldPend`, `ExitHoldWait`, `ExitHoldHead`, `ExitHoldRow`,
   `ExitHoldEnd`, `ExitHoldCall`, `ExitHolding`): one lemma for each kind of
   step, a release or end of life the strand owes, a join, the guard's read or
   the statement taking effect, and each control of a row: goto, scope exit,
   creation of a shared object, share, join, begin, end, call, return, start.

**Premises used.** `RealizesProgram` (the formed graph, `callsTyped`, the
entry node and the running-frame clause, which also gives the start state its
body), `controlMatches` through `ControlEdge`, `reached_inv1` and
`StackOrder` (activation order, counts, and the order of saved destinations,
which `destsBelow` gives and `Hold.destsBelowAct` in `ExitHoldRow.lean` reads
for a binding), `ExitHistory.due_at` and `FrameStep`'s counters for fresh
activations and strands. No file outside this work's new modules changed but
the module list, the theorem table and this record.

**Runs.** The `proof` check passed on these commits, with the time of its
build stage against its budget in that run:

| Commit | Run | Modules first built | Total | `proof-build` stage |
| --- | --- | --- | --- | --- |
| `c39535fc3` | [50643468989](https://github.com/Ming-Research/Whitefoot/actions/runs/50643468989) | `ExitExclusive`, `ExitLabels`, `ExitControls`, `ExitWholeNames`, `ExitRootKept`, `ExitRowKept` | 321 s | 235.61 s of 925 s |
| `044f0354e` | [50745956892](https://github.com/Ming-Research/Whitefoot/actions/runs/50745956892) | `ExitActs`, `ExitBinderRows`, `ExitGuards` | 332 s | 237.26 s of 456 s |
| `1386701ae` | [50753009169](https://github.com/Ming-Research/Whitefoot/actions/runs/50753009169) | `ExitBinderSet` | 170 s | 65.687 s of 163 s |
| `4f4c0d23c` | [50793837722](https://github.com/Ming-Research/Whitefoot/actions/runs/50793837722) | `ExitControlSame`, `ExitStoreSame`, `ExitScopeOwn`, `ExitRowAcc`, `ExitPr`, `ExitDests` | 127 s | 42.02 s of 152 s |
| `dbcdc65e7` | [50810007096](https://github.com/Ming-Research/Whitefoot/actions/runs/50810007096) | `ExitHoldBase`, `ExitHoldPend`, `ExitHoldWait`, `ExitHoldHead`, `ExitHoldRow` | 690 s | 582.507 s of 847 s |
| `671bdb4d1` | [50815383377](https://github.com/Ming-Research/Whitefoot/actions/runs/50815383377) | `ExitHoldEnd`, `ExitHoldCall`, `ExitHolding`, `atomicStackHolds` and the theorem table | 820 s | 716.382 s of 1162 s |

The stage-0 modules and the first persistence modules each passed their own
run before the later ones were added. The earlier failed runs, in which the
Lean errors were fixed one module at a time, are not listed.

### Part 4 (#1586): the other strands' stacks

`otherExitStacksAgree_of_holding` in `OwnProofs/ExitOthers.lean` has the
type `AtomicStackHolds → StateRootsHeld → RowEventsAgreeShared →
OtherExitStacksAgree`. None of the four statements changed. It is proved
for every program and uses Lean's three standard axioms only
(`StandardAxioms` builds with the model). Nothing was found false, so there
is no counterexample to report.

**Borrowed premises and what each is used for.**

* `AtomicStackHolds`, its third conjunct: two strands hold no object in
  common, so a state the acting strand `s` writes under its holding is
  unread by another strand `t`.
* `StateRootsHeld`: each state a frame of `t` reads (valid references,
  entry copies, argument temporaries, a range's base) is held by `t`.
* `RowEventsAgreeShared`: the one fact about the store as a whole that the
  frame invariant reads, that every range reference holds distinct slots of
  its base (`rangesWellFormed`). It is a fact about every root of the store,
  not only those `t` reads, and the acting frame's row writes the store, so
  it does not follow from what `t` reads. The acting frame agrees after the
  row (`scopeExit_node` shows a scope exit's node is not a transfer, the
  premise of `RowEventsAgreeShared`), and the scope end adds an event to the
  trace and leaves the store as the row left it (`exit_step`).

Used as proved: `exitStackOrigins`, `writesUnderRow`, `StackOrder.targetsAt`
and `refsAt`, `reachableWellFormed` (the store's roots have distinct keys),
`reached_strands` (an ordinary strand has no `within` set),
`ExitHistory.frame_ids` and `ExitHistory.endingNames`, and
`capturesKept_of_realizes`.

**Structure.**

1. `StrandLocal.lean` (no scope exit): the roots a strand's frames read
   (`Readable`: bindings of its own activations, constants, the states it
   holds), two stores that agree there (`SameOn`), and the frame invariant of
   one frame under such a store (`frameAgrees_local`), with
   `rangesWellFormed` of the new store as an explicit premise. A walk through
   the store (`concretize`) ends under the readable roots only if it stood
   under them at every step: only bindings hold references, and what a
   readable binding holds selects a readable root or a root that is no binding
   and holds no reference (`WalkFacts`, `selWalk_good`). No further premise
   about a binding the walk passes through is needed.
2. `StackLocal.lean` (no scope exit): the same for a whole stack, the running
   frame and the frames that wait, with the valuation each frame has after the
   step (`CapturesKept`: kept for a waiting frame, carried for the top one,
   `hloc_of_carried`) and the trace conditions on a holder's record
   (`valid_extend`).
3. `ExitSeparate.lean`: the row of a scope exit writes only under bindings of
   the acting strand's activations (a write to another activation lies under a
   place a `writes` entry selects below an entry target, which
   `StackOrder.targetsAt` bounds to the strand's activations) and under the
   states the strand holds
   (`Access.admitted`); the store and the trace the step leaves differ from
   the earlier ones only at roots the strand `t` does not read, and the scope
   end names roots of the acting activation.
4. `ExitOthers.lean` joins them: `t`'s record is unchanged by the step
   (`exit_other`), so `t`'s stack agrees at the machine before the step
   (`AllAgree`) and the stack lemma moves it to the machine after.

**The writeback condition of #930.** `CallEntryAgrees` and `ReturnAgrees`
are still open on main, and this proof does not use them. It reads of a
waiting caller only what `waitsHeld` reads, the entry copies and prepared
arguments of the caller's activation and of the activation above it, both
activations of `t` (`waitsHeld_congr`), and the saved destinations in the
frame records of `t`, which the step leaves as they were. So the check that
#930's writeback condition adds no dependence on another strand is not yet
made against a merged statement; it has to be made when #930 merges.

**Not done.** No fixture was added that makes two strands hold one object
and shows `t` then disagreeing; the plan made it optional. The exclusion
enters the proof at one place, the premise `hex` of
`ExitSeparate.exit_writes_apart`, and without it a write to a held state is
not kept out of what `t` reads. No run shows the disagreement.

### A root a release consumes (#1631): the frames still agree

`OwnProofs/ConsumeKeeps.lean` proves once what every step that consumes a
root needs of the frame invariant: the invariant of every frame of every
strand holds after a release, or after an object's end of life, when no frame
reads the root. Main had no such lemma. #1586 (`StrandLocal.frameAgrees_local`)
and #1587 (`Exits.lean`) prove two other things: a step that changes no root a
strand reads, and the event that ends the bindings of a scope. #1605 queues
the releases and ends of life these statements are about
(`PendingObjectsEnded.lean`). The four statements below are what
`OwedStepAgrees` needs for its release and end-of-life steps.

**The four closed statements** (`proof/Whitefoot/theorems.txt`, all proved):

| statement | premises beyond the step |
|---|---|
| `ConsumeKeepsFrames` | the consumed place's root holds no reference (`NoRef`); where only a part is consumed, another owed release under the root (`hpart`); no frame reads the root (`RootUnheld`) |
| `ReleaseOfBindingKeepsFrames` | `ExitStackOrigins`; the head frame's release of one of its bindings (`ExitFacts.bindingRelease`); `NoRef` |
| `ReleaseOfObjectKeepsFrames` | `ExitStackOrigins`, `StateRootsHeld`; the place is the root of an object |
| `EndOfLifeKeepsFrames` | `PendingHeadOrigin` (which gives the end of life no receiver) |

The conclusion of each is `(R.valuedAt m).AllAgree m'`: every strand of the
machine after the step agrees, the running frame but at the places the strand
still owes, **under the valuation of the machine before the step**
(`Realized.valuedAt`). `R.val` is an arbitrary function of the machine
(`OwnStatements.lean`), and the frame invariant reads it through the
locations of a valid reference, so the same statement about `R.val m'` is not
true of an arbitrary step. A user holds the step as `R.StepFrom m s st m'`
and moves a frame of the conclusion to `R.val m'` as the machine-level
statements do for a row, with `frameAgrees_of_capturesKept` (it takes
`hreal` from `hfrom.1.1`, `hreach` from `hfrom.1.2.2.1`, the step from
`hfrom.2.2.2.1`, and the frame's activation, which a release keeps).

**What the lemma needs of the store.** `Released d s s'` says every root but
`d` holds what it held, every entry of `s'` is old or the entry of `d` with no
reference, and `d` holds no reference in `s'`. A whole-root consumption
removes the root; a part consumption (`put p none` with a path) changes an
owned value, which never holds a reference. So `heldWellFormed` needs no
premise: the new roots are a sublist of the old, or `d` holds no reference.

**Why walks outside `d` read as before.** A location is read by walking the
store from a root (`concretize`). If `d` holds no reference, a walk that
stands under `d` stays under it (`selStep_sink`), so a walk that ends outside
`d` never stood under `d`, and reads the same in both stores
(`concretize_good`). The elements of a range lie under its base's root
(`rangesWellFormed`, `range_wf`).

**The events of a release.** One release appends the consumption at `d`, a
free where the value owns allocations, and one handle end for each handle it
ends; an end of life appends its own event and changes no store (with no
receiver). The reference check (`refValid`) reads the whole trace, and only
write, consume and scope-end events end a reference (`invEvOf` with
`fun _ => none`), so the lemma is about the events together
(`refValid_extend`): free, handle end and end of life leave every reference
valid, and a consumption leaves valid every reference that selects nothing
under its root. An end of life with a receiver also writes the receiver and
consumes the object's root: it is outside these statements, and
`PendingHeadOrigin` excludes it.

**Used by.**

* #1605 `OwedStepAgrees`: for the pending head, `PendingHeadOrigin` gives one
  of three cases: a release of an object's root
  (`releaseOfObjectKeepsFrames`), of a binding of the head frame
  (`releaseOfBindingKeepsFrames`), or of the discarded result of a context
  with no frame left, and an end of life with no receiver
  (`endOfLifeKeepsFrames`). The discarded result's release and the `drop` of
  an activation run with no frame in their own strand and do not use these
  statements: `OwedRetire.lean` (#1630) keeps the other strands' stacks by
  what those strands can read.
* #1586 (merged, `otherExitStacksAgree_of_holding`): it did not need this
  lemma. A consumption by the acting row at a root the other strand does not
  read is an event apart from what that strand reads (`EvApart`), and the
  other strand's stack is carried by `SameOn` and `valid_extend`. Its
  `frameAgrees_local` cannot take a frame of the strand that owns the
  consumed binding, and the statements here do not take a frame of another
  strand whose reads `SameOn` bounds more loosely than `RootUnheld`; they
  agree where both apply.
* #1587 (merged, `scopeExitStepAgrees_of_obligations`): the step it proves
  queues the releases of the bindings that leave scope; those releases run
  as later steps of the strand (`OwedStepAgrees`), which the statements above
  serve. #1587's own proof does not call them.

**Not shown.**

* `ReleaseOfBindingKeepsFrames` takes `NoRef p.root m.store`. `bindingRelease`
  gives the binding is not live and no valid holder or reference selects it,
  but not that it holds an owned value. For a release of a part the premise
  follows from the put (it needs an owned value at the root); for a whole
  binding it is `WholeBindingReleaseHoldsNoRef`, proved by #1630.
* `ReleaseOfObjectKeepsFrames` for the state of a shared object reads that no
  strand holds the object. That follows from `pendingObjectsEnded` and the
  realization's `StatementObjectsLive` (a strand holding it keeps it alive).
  For a frozen object's value and a one-word cell's word, no frame reads
  them: neither root is `accessible`.
* The third case of `PendingHeadOrigin` (the discarded result) is not covered
  by a corollary; `OwedDiscardAgrees` (#1630) proves it.

**Two counterexamples** (`Fixtures/OwnershipCounterexamples.lean`, end of
the file). A reference to a place bound and the place then consumed is
invalid (`refValid` false), and valid when another place is consumed: the
premise of `refValid_extend` that the reference selects nothing under the
root cannot be dropped. A dead binding holding a handle is owed a release
only while a release under its root is owed (`ownersLive`): where the release
of a part leaves none, the value is owed no release, so `hpart` cannot be
dropped.

A third instance, at the store level (`concretizesB`, end of the same file),
shows why `NoRef` is a premise and not a consequence of `bindingRelease`: a
location is walked from its root, so a path `x.*` through a consumed root `x`
that holds a reference selects the reference's target before the release and
`x` itself after it. `bindingRelease` constrains the places a valid holder or
reference selects, not the locations in the analysis state, so it does not
exclude this walk. The instance is not a reachable run: whether a root with
release work can hold a reference is the open question left to the item that
needs whole-binding releases (`releasesMatch` checks a release walk only
where the place holds an owned value and is silent otherwise).

**Lemmas that repeat #1586's.** The proof started before `StrandLocal.lean`
merged, and #1586's `frameAgrees_local` does not cover a consumed root: its
premise `hact` puts every binding of the frame's activation in the readable
set, and the consumed binding is one. The definitions that do not depend on
the readable set (`selRoot`, `SelWF`, `selWalk`, `concretize_selWalk`,
`selWalk_cons`, `selWalk_none`) are #1586's, imported from `StrandLocal`. The
walk lemma is the part both prove, as each states it:
`wordAt_same` (`ConsumeKeeps.lean:511`), `descriptor_same` (516),
`selStep_same` (521), `WalkSame` (753), `concretize_good` (758) and
`rootSel_same` (338). The congruence lemmas of the frame invariant repeat as
`holdsFitExcept_release` (289), `selFitsExcept_release` (295),
`liveFit_release` (360), `entryTargetsFit_release` (374),
`temporariesFit_release` (390), `fitsIn_release` (470),
`typedAt_release` (1018), `bindingTyped_release` (1032),
`entriesTyped_release` (1057), `holderTyped_release` (1078),
`refsTyped_release` (1090), `heldFits_release` (1105),
`rowsApartHeld_release` (1129), `ownersLive_release` (1159),
`heldWellFormed_release` (230), `writeEntryPlaces_release` (1731),
`waitsHeld_release` (1756) and `stackRootTy_release` (1618), against
`StrandLocal`'s `holdsFitExcept_congr` through `waitsHeld_congr`,
`stackRootTy_congr`. The two sets differ in what the store before and after
agree on (`SameOn Z`, with `Z` the readable roots; here every root but `d`,
and at `d` no reference) and in the sink argument for `d` itself. A common
form of both would take `Z` as every root but `d` and the walk facts for `d`
as a premise; it is not made. `ExitHistory.frame_ids` of #1586 is used here,
in place of a lemma of the same statement this work wrote first.

### The step that releases a binding (#1634)

`OwnProofs/OwedBinding.lean` proves the case of `OwedStepAgrees` whose
pending head is a release at a place under a binding root
(`OwedBindingStepAgrees`, theorem `owedBindingStepAgrees`). It reads
`ExitStackOrigins` and the statement `WholeBindingReleaseHoldsNoRef` below,
and keeps the conclusion of `OwedStepAgrees`, `R.AllAgree m'`.

* **Which case.** `PendingHeadOrigin` lists four heads of a nonempty queue.
  The release of an object's root and the release of a binding of the running
  frame differ in the root's form, a state, frozen or word root against a
  `binding` root, so a head whose place is under a binding root with a frame
  left is the second alternative (`release_head_is_binding`); the discarded
  result's release has no frame and an activation's retirement is no release.
  The release of an object's root is `ReleaseOfObjectKeepsFrames`.
* **The proof.** `ReleaseOfBindingKeepsFrames` (#1631) gives agreement of every
  strand's frames under the valuation of the machine before the step. A release
  step leaves every strand's frames as they were (`release_keeps_frames`, #1633), so
  the running frame is carried to the valuation of the machine after by
  `frameAgreesAt_of_valued` and the waiting frames by `suspendedAgree_after`
  (`allAgree_of_valuedAt_kept`, #1632).
* **`NoRef`.** The release of a part of a binding is defined only where the
  binding holds an owned value, so it holds no reference (`noRef_of_part`).
  The release of a whole binding is defined for a reference too
  (`release` in `Objects.lean`), and `ExitFacts.bindingRelease` constrains the
  valid holders and the places references select, not the binding's value;
  `ownersLive` constrains only the values whose release does work. That the
  binding a scope exit queued holds none is `WholeBindingReleaseHoldsNoRef`,
  the premise for a whole binding, which #1630 proves
  ([below](#the-steps-a-strand-owes-assembled-1630)).

### The owed step that changes no store (#1632): `OwedEndOfLifeAgrees`

`OwnProofs/OwedNoStore.lean`. The statements of #1631 conclude
`(R.valuedAt m).AllAgree m'`; `OwedStepAgrees` concludes `R.AllAgree m'`, each
frame under its own machine's valuation. The step from one to the other is the
same for every owed step, because a release, an end of life and a drop leave
every strand's frame list as it was: the first frame of a strand moves by
`frameAgreesAt_of_valued` and the frames that wait by `suspendedAgree_after`,
both from `CapturesKept`. `allAgree_of_valuedAt_kept` states it once, with the
step's `StepFrom` and "every strand's frames are as before" as its premises,
so the items for the release of an object's root, the release of a binding and
the assembly can use it without proving it again.

`OwedEndOfLifeAgrees` is then `OwedStepAgrees`' statement for a queue whose
head is the end of an object's life, under `PendingHeadOrigin` (which gives it
no receiver and so no store change): the quantifiers and the conclusion are
`OwedStepAgrees`', the premise is the step `StepFrom` and the head, and no
earlier machine is assumed to agree beyond `StepFrom`'s own `AllAgree m`. It is
proved from `endOfLifeKeepsFrames`'s proof (`ConsumeKeeps.allAgree_endOfLife`)
and the conversion; the strand's frames are as before because the step
replaces the strand by itself with a longer queue and one more step
(`ConsumeKeeps.strand?_replace`).

**Not covered.** A release and the `drop` of an activation change the store:
the items of the releases (#1633, #1634) and #1630 prove those steps.

### Origins (#1585): the executable reading of `StateRootsHeld`

**Question.** Is `StateRootsHeld` true of every machine of every
interleaving of the programs this research already has, and does it need
the exemption of invalid holders? The statement reads the frame's saved
destinations, the actual selection of each holder the analysis keeps valid
at the frame's point, and the entry copy and prepared argument of each
reference parameter, with a range's base even when it selects no element.
**Criterion, written before the runs.** The reading must hold at every
machine of every walk of the programs that realize, and it must fail where
the strand's holding is cleared or names another object, and where a holder
the analysis has invalidated is read. A reading that could not fail would
say nothing.

**Reading.** `heldAt` in `proof/Fixtures/StateRootsHeld.lean` reads the
analysis state on entry to a frame's node, as the statement does, and the
store's selection of each binding. A state selection is held when its
object is in the strand's `holding`. The walk is `walk` with the fixtures'
lowering, to depth 60, so every interleaving is read.

**What it holds on.** The programs of #1071 (`firstAtomic`,
`statementInLoop`, `branchAndLoopInBlock`, `outsideBlock` in both variants,
the caller of `interference` with the corrected callee), and programs added
here that pass a state reference down a call (`passState`, directly and
through a holder, with the caller waiting), through a self transfer
(`selfPass`, the prepared argument and the entry copy), over a state range
that selects no element (`emptyRange`, whose base is the state) and at a
join the analysis keeps an extra state alternative at (`extraTarget`, the
probe of #1072 restored: node 5's valid `r` has the state alternative
`.state "v"` and no path reaches it, while the run selects the local `x`
and the strand holds nothing). A loop that begins the same statement twice
(`statementInLoop`) and the loop inside a block (`branchAndLoopInBlock`)
cover re-entry and the backedge. All pass `proof` (run 50645309993 at
`2f1540652`, which includes `extraTarget`; run 50643261556 at `a4e74e179`
had every other program).

**What it refuses.** Reading the holders the analysis has invalidated too
fails on `outsideBlock`: after its statement ends the store keeps `r`'s
selection of the state while the strand holds nothing. So an old binding
the store still keeps gives no evidence of holding, and the proof must
tie the analysis's invalidation to the run, not read the trace's validity,
which needs the agreement earlier machines need not have. Clearing the
strand's holding, or naming another object, fails on the callee's frame of
`passState` and on the empty range's base. The `extraTarget` machine shows
why the analysis alone is not enough: a valid holder with a state
alternative where the strand holds nothing.

**Premise borrowed.** The reading, and the proof that follows it, take
`AtomicStackHolds` of part 2 as given: each stack's labels account for the
strand's holding, and no two strands hold one object. It is stated in
`OwnProofs/ExitStacks.lean` and proved by #1584.

**The proof is four further items**, joined by their statements
(decision l4-state-origins-are-proved-in-four-parts), because the whole is
estimated at 2000 to 3500 lines: #1070's history for local roots took the
eight `Exit*` files, 2592 lines, and `StackOrder.lean`, 1805 lines (`wc
-l`).

1. #1626: apart from the completion of a begin and an end on the top
   frame, no step changes `holding`. The machine changes it in two places
   only: the control of an `atomicEnd` sets it empty and the step at which
   a guard takes effect sets it to the object (`Interpreter.lean`).
   Proved in `OwnProofs/HoldingChanges.lean` as two statements, so that the
   other three items read the step's own facts without waiting for
   `AtomicStackHolds`, which #1584 proves:
   - `HoldingChangePoints` is of the machine's step alone, with the
     premises `R.Reached m`, `m.strand? s = some st` and
     `stepBy R.code R.env m s = some m'`, and none of `AllAgree`, `AllShare`
     or `StepFrom`: those are invariants the later items and #1584 prove
     step by step, so a statement without them can be read at any source of
     a step, and #1584 can use it too. It says
     the strand `s` still has a strand `st'` at `m'` whose holding is
     unchanged, or the guard takes effect (`st` waits in mode `atomic` at an
     `AtomicWait` frame holding nothing, owing nothing, and `st'` holds that
     statement's object, runs rows, and has its top frame at the statement's
     next point), or the statement ends (`st` runs the row of a top frame
     whose node's last event is an `atomicEnd`, and `st'` holds nothing at
     the end's successor in the same function). Every other strand is kept
     with the same holding, and a strand `m` lacks and `m'` has holds
     nothing. The proof is the case split of `step_shape`
     (`OwnProofs/Strands.lean`) over the pending steps, each control a
     realized row ends with, the join and the atomic wait, using the
     strand-list lemmas that file already has for every control and the
     `controlMatches_stays` result that excludes a host or overlap control.
   - `HoldingChangesAreLabelled` is `AtomicStackHolds → …`, of a step with
     `m'.ended = none`: where a guard takes effect, `m'`'s top frame is
     labelled with an open statement `x` (`opensAt`), `x`'s binding names
     `.state o` in `m'`'s store, and the frames below are accounted for by
     no object (`stackHolding … rest []`); where a statement ends, `m`'s top
     frame is labelled with the open statement whose binding names `.state
     o` in `m`'s store, and the frame it goes on in is labelled closed. The
     object is read from the open label and the binding of the statement the
     label names, in the machine at which that frame holds, never from a
     binding the store still keeps after a statement has ended: `outsideBlock`
     keeps `r`'s binding of the state with nothing held, as the reading above
     shows. The top frame is the one that carries the object because, with
     the frames below accounted for by no object before the guard takes
     effect, the object `AtomicStackHolds` accounts for at `m'` can only
     stand on the frame the step re-pointed (`stackHolding_empty`).
   `AtomicStackHolds` is only a premise; its instance check on the
   hand-written graphs is `stackHoldsEverywhere` of
   `Fixtures/ScopeExitResearch.lean`. `proof` ran green on the file (GitHub
   Actions run 50744999853 at `36714a65d`, whose `lake exe theorems` lists
   both rows `proved`, and whose build of `StandardAxioms` allows only
   Lean's three standard axioms).
2. #1627: the tracking of `OwnProofs/ExitRoots.lean` for every kind of
   root, with the types of the merged theorems unchanged (section "Roots
   of every kind (#1627)" below).
3. #1628: a valid holder's state selection belongs to the statement open at
   the frame's label, or to an entry target, with the cases of a begin, an
   end and a join.
4. #1625: the preservation of entry copies, prepared arguments and saved
   destinations over calls, returns, self transfers and pending steps, and
   the assembly of `AtomicStackHolds → StateRootsHeld` (section "The states
   a frame names, and the assembly (#1625)" below).

The table of statements lists `StateRootsHeld` as proved: `stateRootsHeld`
has exactly the statement's type, by the assembly applied to #1584's
`atomicStackHolds`.

**Relation to the decision on the exit history's roots.** The decision
l4-exit-history-bounds-reference-roots rejected relating every valid state
reference to an unfinished statement inside `ExitStackOrigins` and the
exit history, because that would widen the interface of the parallel exit
proofs. `StateRootsHeld` is a statement of its own that the exit proofs
read as a premise, and the four items leave the exit history's statements
unchanged.

### The release of an object's root (#1633): `OwedObjectReleaseAgrees`

`OwnProofs/OwedRelease.lean` and `OwnProofs/OwedObject.lean`. One of the three
origins `PendingHeadOrigin` gives a queued release is the root of an object
(`⟨k.root o, []⟩`). #1631's `releaseOfObjectKeepsFrames` already reads what that
needs: the object's life has ended (`pendingObjectsEnded`, #1605), no strand
holds it or has begun on a statement that uses it (`StatementObjectsLive`,
#1072), `StateRootsHeld` gives that no frame selects a state its strand does not
hold, and a frozen value's root and a word's root are not accessible to a frame.
Its conclusion is under the valuation of the machine before the step
(`(R.valuedAt m).AllAgree m'`). `OwedStepAgrees` concludes `R.AllAgree m'`, each
frame under its own machine's valuation, so the statement here adds the one step
from the first to the second.

That step is the same for every release, whatever the place:

* `release_keeps_frames`: a release replaces the acting strand by itself with a
  longer queue and one more step (`release_step_shape`, `strand?_replace`), so
  every strand of the machine after has the frames it had before;
* `allAgree_of_valuedAt_kept` (#1632) then moves the agreement to the
  valuation of the machine after.

The release of a binding (#1634) reads the same two lemmas.

**Premises of the statement:** `ExitStackOrigins` and `StateRootsHeld`, both
proved.

### The steps a strand owes, assembled (#1630)

`owedStepAgrees_of_stateRootsHeld` (`OwnProofs/Owed.lean`) gives
`OwedStepAgrees` for every program from `StateRootsHeld` alone. The statement
of `OwedStepAgrees` is unchanged. `PendingHeadOrigin` splits the head of the
queue into the end of an object's life (#1632), the release of an object's
root (#1633), the release of a binding of the running frame (#1634) and the two
steps with no frame left below. Three things were missing.

**A binding queued for a whole release holds no reference**
(`OwnProofs/ReferenceNames.lean`, `wholeBindingReleaseHoldsNoRef`). The
invariant is about names: a binding of a frame's activation holds a reference
only where the function declares it a reference variable, it is the entry copy
of a reference parameter, or it is an argument temporary (`MayHoldRef`).

* A row records every reference it writes. By `RowRun.source_records` the
  record names a formation's or a selection's binder, an atomic statement's
  binding, both declared as reference variables (`evTyped`), or an argument
  temporary of a tail call.
* A self transfer writes its parameters and their entry copies
  (`TransferRow.refs`); a value parameter takes an owned value
  (`transferLeaves`).
* A call's values are matched with its arguments (`argsMatch`) and those with
  the parameters' modes (`argsTyped`), so a reference goes to a reference
  parameter or its entry copy. An update's first value is its target's, an
  owned one. A start passes no reference (`StackOrder.Passed`).

The induction over a run is `FrameSteps.lean`'s, with `nameTracking` as its
instance. `ExitHistory.DueBinding` now also says that the binding queued is no
reference variable of the function, which holds because the static releases name
own bindings and temporaries that hold values.

**The release of a result no binding receives** (`OwedDiscardAgrees`) **and the
retirement of the last activation** (`OwedDropAgrees`), both in
`OwnProofs/OwedRetire.lean`. The strand has no frame before or after the step,
so its own stack agrees. Both steps change only bindings of the strand's own
activations and record only a consumption of one of them or the end of their
scope. No other strand reads such a binding (`StrandLocal.Readable`), so the
other stacks keep their agreement by the lemmas a scope exit uses for them
(#1586), `ExitOthers.stackAgrees_of_unread`. `frameless_step_agrees` states
the case of a strand with no frame once for both. The premise is
`StateRootsHeld`, as for a scope exit. Whether the discarded result holds a
reference does not matter here.

**The premise.** #1625 proves `StateRootsHeld`, so `owedStepAgrees` gives
`OwedStepAgrees` with no premise, and `theorems.txt` lists it as proved.

### Where a frame's state selections come from (#1628): research

**Question.** What invariant shows that each state a frame's valid holder
or argument temporary actually selects is the state of the statement open at
the frame's node, or a state passed in through an entry target, and does it
need #1626's or #1627's statements?

**Criterion, written before the runs.** A candidate invariant must hold at
every machine of every walk of #1585's programs and of a program with two
statements on one object, and each of its parts must be needed: leaving out
the open statement, leaving out the entry targets, reading invalidated
holders, or taking the statement's binding from the store instead of the
node's label must each fail somewhere.

**Readings.** `originsEverywhere` in `proof/Fixtures/StateRootsHeld.lean`
reads the statement to prove: a state a valid holder or an argument
temporary selects is held by the strand where the node's label opens a
statement, or is selected by the last binding the trace records of a
reference parameter's entry target. `trackedEverywhere` reads the invariant
the induction keeps at frames of running and beginning strands: such a held
state is reached through a target of the holder rooted at the label's
binding, and a valid statement binding stands only where its own statement
is open. Both hold on every program of #1585 and on `twoStatements`; the
four controls fail as required, and so does `trackedEverywhere` with the
binding taken from the store (`byStore`). All pass `proof` (run 50746684674
at `eb010b748`).

**Findings.**

1. A scope exit leaves a binding in the store (`Interpreter.lean`, the
   `scopeExit` control only emits `scopeEnd`), so after a statement ends its
   binding still names the object. `twoStatements` reaches a machine where
   the ended statement's `v` and the open statement's `w` both name the held
   object. The store therefore cannot tell which statement a state belongs
   to; the node's label does.
2. A formation's actual selection is the run-time resolution of its source
   place (`boundRefsHeld` requires `h.selects sel`, `sel` from
   `resolveFormation`), and so is a call's reference argument (`argsMatch`)
   and a self-tail call's temporary (`preparedRefsMatch`). Its states are
   therefore those of the source holder's own selection, or of the binding
   or entry target the place's root names. The match `locHolds` makes with
   one of the holder's targets is not enough: two targets rooted at the two
   bindings of finding 1 would both match.
3. #1627's root tracking judges a state target compatible with any state
   (`RootOK` of `.state _` is `∃ o, R = .state o`), so it does not say which
   statement a selection belongs to and cannot show that the statement's end
   invalidates the holder. The invariant tracks the label's binding itself.
   #1626's change points are not needed either: in an induction by step
   kind, the strand's `holding` changes only in the cases of the end and of
   taking effect. The one premise is `AtomicStackHolds`, already the premise
   of the whole of `StateRootsHeld`, for the object a formation through the
   statement's own binding reaches.
4. An entry target's origin is read from its last recorded binding, which
   only a call into the activation (`bindEvents`) or its self transfer
   (`transferBindMatches` in `refBindsMatch`) records, so it
   persists with no proof that nothing overwrites the binding in the store;
   `recordedAt` (`ExitTrace.lean`) relates the store to that record.
5. Validity at a join or loop head implies validity on the edge the run
   took, with the destination keeping that edge's target roots
   (`Joins.Carries`, `edge_transfer`); the label on the run's edge follows
   from `Body.atomicsClosed` forward and `Body.openAfter_backedge` back.
   An alternative the analysis keeps from an edge not taken (`extraTarget`)
   is never read, because the invariant speaks of the actual selection.
6. While a guard waits, the frame's point is the begin node, whose label is
   closed, and the statement's binding is not valid there; the reading at
   that point needs only entry targets. The run induction tracks the begun
   object at the resume point, as `ExitFrames.lean` tracks a waiting frame.

**Size.** The proof mirrors #1070's root history (`ExitRoots.lean`,
`ExitLanding.lean`, `ExitFrames.lean`, 1073 lines, `wc -l`) with labels, the
statement's binding, entry records and the waiting readings added: an
estimate of 1500 to 2000 lines, a guess from that comparison. The proof is
three items, joined by their statements (decision
l4-state-selection-origin-is-proved-in-three-parts); the next section holds
the statements and what this first item proves.

### Where a frame's state selections come from (#1628): the statements

`OwnProofs/StateOrigins.lean` states the two facts the other items prove, both
under `AtomicStackHolds` and neither reading `AllAgree`.

- `FrameStateOrigins`: at every reached machine, each state that a valid
  holder, or the argument temporary of a reference parameter, actually
  selects at its frame's own point is the object of the statement the node's
  label opens, which the strand holds, or is selected by the last binding the
  trace records of an entry target (`ExitFacts.originsAt` with `stateOrigin`;
  #1641 reads any entry name, see its section). A range's base counts even when no element is
  selected. `Fixtures/StateRootsHeld.lean`'s `originsB` is its executable
  reading.
- `StateOriginsLanding`: a successful row of the running frame that keeps
  what is tracked at its frame (`ExitFacts.trackedAt`: the holder has a target
  rooted at the binding of the open statement, and a valid statement binding
  stands only where its statement is open, with a target rooted at its state
  as #1641 added) leaves, at the next point of its
  control, the tracked facts of the frame at its resumption with the holding
  the control leaves (`ExitFacts.originLanding`). A join and a begin leave the
  frame at its own point while the strand waits, so the frame is read there
  too; a call or a start gives the new frame arguments whose states have the
  caller's origins. `trackedB` is its executable reading.

Where the states of a selection the machine forms come from is the fact the
two proofs share, and it is proved here (`resolved_states`). A formation, a
call's reference argument and a self-tail call's prepared argument select the
run-time resolution of a written place (`boundRefsHeld`, `argsMatch` and
`preparedRefsMatch` of `Realizes.lean`). When the place has no referent step
below its holder, the states that selection uses are those of the selection
its start holds: the one the holder's reference variable holds in the node's
earlier bindings or in the store, the one the entry target holds, or the one
the open statement's binding holds. The place has no such step at each of the
three uses, and each has its own source: a formation by the node's form
(`Ev.referentFormed`); a call's or an update's reference argument by the
node's check at the argument's operand, a fresh resolution that takes no
referent step (`argumentSources_noDeref`, `RowRun.refArg_noDeref`); and a
prepared argument by the proved `RowTailSelections`. The type check does not
give it: a path's type can pass a referent step, and `stepsTyped` judges only
the slot steps.

**Proved here.** `selStep_uses` and `fold_uses` (a step other than a referent
step uses a state only where the selection it steps from does),
`resolved_states` (the four sources above), `argumentSources_noDeref`,
`RowRun.refArg_noDeref` and `originsAt_of_trackedAt`, with no `sorry` and the
three standard axioms. `FrameStateOrigins` and `StateOriginsLanding` stay
open in the table of statements. The fixture's two readings, with their four
controls and the `byStore` control, pass `proof` (run 50753345675 at
`8a01551d1`; the added readings, run 50791857437 at `33a7acf73`).

**Two readings added for the landing statement.** The fixture had no start or
join and no check of a call's arguments, which the landing statement reads.
`chainEverywhere` reads, for each callee frame and the caller frame it sits
on, that every state the callee's entry records select is the state of the
statement open at the caller's resume point, which the strand holds, or a
state the caller's own entry records select. It holds on `passState` (with and
without the holder), `selfPass`, the caller of `interference` and the new
programs below, and it fails on `passState false` and on `selfPass` without
the open statement's origin. `joinInCallee` is a callee with a reference
parameter that starts `echo` and joins it, with a result binding
(`.joinOne`) or without (`.join`), called inside the caller's statement. It
is accepted (`statics` and `realized`), the strand waits at the join with two
frames, the holding non-empty and the parameter valid, and `originsEverywhere`,
`trackedEverywhere`, `chainEverywhere` and `StateRootsHeld`'s own reading
hold on every interleaving; `originsEverywhere` without the entry origin fails
on it. A start passes only owned values, so no start argument selects a state
and the landing statement's argument conjunct has nothing to read there.
`trackedEverywhere` skips a joining strand, as the induction reads it at its
resumption.

### Where a frame's state selections come from (#1641): the one row

`OwnProofs/StateLanding.lean` proves `StateOriginsLanding`
(`stateOriginsLanding`) from `RowRun`, with neither `AllAgree` nor the
`frameAgrees` of `RowContext`, the three standard axioms and no `sorry`.
`FrameStateOrigins` follows by the induction over the run (#1642, below).
The `proof` check passes with it, the fixture's readings and their controls
included (run 50811653199 at `c0a99f15c`).

**Two corrections of #1628's statements.** Both are in
`OwnProofs/StateOrigins.lean`, and the fixture's readings follow them.

- `trackedAt`'s third clause now also asks that a valid holder of a
  statement's binding have a target rooted at the binding's state. The end
  of a statement invalidates exactly the holders with such a target
  (`evStep (.atomicEnd x)`, an `.other` invalidation of the locations rooted
  at `.state x`), and the node after an end has no statement open. Without
  the target, a step could not show that the binding's own holder is invalid
  after the end, and the third clause would not hold there. The begin gives
  the binding the target `.path ⟨.state x, []⟩`, and an edge keeps a target's
  root (`Joins.Retains`). The new control reads the clause at the
  parameter root of the same name instead and fails on `firstAtomic`.
- `entryRecords` reads the last record of any entry name, not only a
  reference parameter's. A place rooted at `.refParam x` with no reference
  variable needs only that `x` is declared, of either mode (`argsTyped`,
  `placeTy`), and a one-row step has no fact that ties an entry binding to a
  reference parameter. That only reference parameters have entry bindings is
  proved privately, for sequential programs only (`ReleaseOwners.lean`). The
  fixture's `entryStates` reads each entry name the trace binds in the
  activation; in the fixture's programs every such name is a reference
  parameter's, so its verdicts are unchanged.

**How the row is read.** A node's events are read through the selections
the run captures (`captureSelection`), never through the analysis's
possible targets. `CapturesKept` carries, for each holder valid before an
event, that every state its newest capture selects has an origin through the
holder's own targets (`Src`): an entry target's last record, or the open
statement's object, held by the strand and reached through a target rooted
at the statement's binding. A capture's states come from where its
resolution starts (`RowTail.resolved_states`): an earlier capture of the
node, which the invariant covers; a reference variable the node has not yet
bound, which holds its binding from the row's start (`snapshot_binding`) and
so the input's tracked facts cover it; or an entry target, whose binding at
the row's start agrees with the snapshot (`RowRun.entry_root_agrees`). A
state root cannot start a written place (`RowTail.place_not_state`). A holder
the node does not bind keeps its binding (`ExitHistory.inherited`), and an
entry target's last record does not change in a row that does not transfer
(`no_entry_bind`). The label at the next point is the node's own when the
node neither begins nor ends a statement (`label_step`); a begin and an end
stand alone in their nodes, and their labels come from the strand's
statement stack (`AtomicStackHolds`) through the forward pass
(`begin_open`, `end_open`).

The reference a call, an update or a self-tail call passes is resolved
afresh in the store the row leaves (`argsMatch`, `preparedRefsMatch`).
`ref_origin` has two branches: the place starts at a reference variable,
valid where its event is judged (`arg_valid`), whose binding in the store the
row leaves has its states' origins (`store_src`), or it starts at an entry
target, whose binding the trace records (`ExitHistory.recordedAfter`).

**Each control.**

- `goto`, `scopeExit`, `create`, `share`: the facts after the node cross the
  edge (`Joins.edge_transfer`); a target rooted at a statement's binding
  keeps its root through a join and a loop head (`transfer_has`).
- `call`: the values bound to the callee's parameters are each a reference
  argument's selection (`argsMatch_refs`), and the entry copies are the same
  references (`entryArgsMatch`, `entry_copies`). An update's first value is
  owned.
- `start`: every value passed is owned, so none selects a state.
- `join`, `joinOne`: the node is one event alone that binds no reference, so
  the frame's facts at its own point still hold (`origins_here`).
- `atomicBegin`: the binding's holder selects the object the control names,
  which the strand holds at the next point; no other valid holder is the
  binding's, since no statement is open at the node.
- `atomicEnd`: every holder with a target rooted at the binding becomes
  invalid, so what stays valid has an entry target's origin.
- A self transfer: node 0 has no statement open; each reference parameter
  holds the reference its entry target holds (`entryHeld`), and no argument
  temporary holds a reference (`noPreparedRefs`).

**Not taken.** A static lemma over the whole forward pass that a holder of a
statement's binding always has a target rooted at its state would have
proved the first correction's fact apart from the run; the row's invariant
gives it where the proof needs it, with the analysis's own transfer facts.
A program-form premise that a parameter-rooted place names a reference
parameter, or a run invariant that only reference parameters have entry
bindings, would have kept `entryRecords` as it was; both add an obligation
that no part of the proof needs, since an entry target's record is an origin
whatever the parameter's mode.

### Roots of every kind (#1627)

**Question.** Does #1070's history of local roots generalize to shared
state by a mechanical change, with the types of the merged theorems
(`tracked_row`, `aligned_pending`, `scopeOfTracks`, `pendingOfAligned`,
`exitStackOrigins`, `scopeExitRecords`, `transferRecords`,
`pendingHeadOrigin`) and the text of `Points`, `Tracks` and `Aligned`
unchanged? The plan's fallbacks were the parameterization of the tracking
by a class of root with one obligation list per class (approach A2) and a
second, parallel tracking of states (approach B).

**Approach taken (A1).** No class parameter. The tracking of #1070 asks
that, for each local root `.binding act x` a valid holder's actual selection
reaches, the analysis keeps a target whose root is `.binding x`. The only
facts the induction used about a target were that a join, a loop head and a
shortening keep the root a location is compatible with (`known_root`,
`root_atHeader`, the `Retains` of `Joins`), and that `selected_root` gives
`RootOK act r q.root` of every place a formation selects. `RootOK` is
already the compatibility of a static root with an actual one (it is what
`ov_rootOK_apart` separates), so the generalization replaces the equation
`l.root = .binding x` by `RootOK act l.root r` for any root `r`:

- `RootPoints store act name r`: the reference bound to `name` selects the
  root `r`, a range's base included;
- `RootTracks store act a`: for every valid holder `h` of `a` and every `r`
  with `RootPoints store act h.name r`, some target `l` of `h` has
  `RootOK act l.root r`; `RootAligned R store f` reads it at the frame's
  node.

`Points`, `Tracks` and `Aligned` are not rewritten as instances. They
follow (`RootTracks.tracks`, `RootAligned.tracks`): `RootOK act (.binding y)
(.binding act x)` says `x = y`, and a reference parameter, a constant and a
state target are excluded by `RootOK`'s own clauses. This differs from the
background's wording, "the existing definitions are rewritten as the
local-root instance", in that the definitions keep their text; it meets the
wording's aim, which is that the case split is written once and the merged
types do not change. The case split of rows, joins, backedges, calls,
returns and self transfers (`ExitRoots.lean`, `ExitLanding.lean`,
`ExitFrames.lean`) is stated for `RootPoints` only; the local version is no
longer proved separately, which removed `Tracks.keep`, `Tracks.transfer` and
`binding_source`.

**What the tracking says of a state.** A callee's reference parameter can
select the caller's state. The analysis keeps one target for it, the
parameter's own `.refParam p`, and no `.state` target (`passState` of
`Fixtures/StateRootsHeld.lean`, whose callee frame is the example).
`RootOK act (.refParam _) r` holds for every root that is no binding of this
activation, a state included, so the tracking is true there, and a version
that accepted `.state _` targets only would be false. What `RootOK` gives of
a state selection is its kind only: `.state x` names the atomic binding, not
the object `o` the actual selection names, and `RootOK act (.state _) r`
asks only for some `o` with `r = .state o`. The plan had a corollary for
#1628 that a valid holder whose actual selection names a state has a target
with a `.state _` or `.refParam _` root. It was not written: the architect's
report from #1628 (O5441) says that #1628 cannot use it, since it does not
say which statement's binding the target is, and finds the statement by the
frame's node label itself, and #1625 has no use for it either.

**The three open points of the plan.**

1. A call's or start's new activation is not hit by the parameters' writes.
   `Keeps.bind` is now `KeepsExcept act`: it holds for every activation but
   the new one, whatever roots the arguments select. The new activation is
   fresh for the frames already on the stack because a call allocates
   `(origin, counts.acts)` and `StackOrder.counted` bounds every frame's
   number by it, and other strands have another origin; for a start, the
   child's id is the origin extended by one element, so it differs from the
   acting strand's, and `FrameStep.Inv.ids` (`Reserved`) keeps every other
   strand's id from being the next child. These are the premises `fresh` and
   `unborn` of `control`, now in `FrameSteps.lean` (#1642), discharged in
   `row`.
2. A holder's name is not `tempName "arg" i`. `RowRun.output_user` gives
   that a holder of the state a node leaves is no machine name; the prepared
   argument is written to `tempName "arg" i`, which is one
   (`Creation.argument_machine`), so `inherited` carries that
   `machineName name = false` beside the name's absence from `refWrites`.
3. The invariant holds in every case. Source captures use `selection_root`
   (the generalization of `binding_source`, for the range's base too); an
   atomic begin's holder has the single target `.path ⟨.state x, []⟩`
   (`atomic_holder`) and its selection `.ref ⟨.state o, []⟩`, which `RootOK`
   accepts; a holder not written by the row keeps its earlier tracking
   through `inherited`; an entry's holders have the target `.refParam`, and
   the `outside` facts of `Entry.aligned` and `row_landing` (the
   arguments' `ArgumentsOutside`, and `StackOrder.parameterRoots` for a self
   transfer) say that no reference selects a binding of the new activation.
   No case needed an argument of a class of root of its own, so neither A2
   nor B was needed.

**What this gives to the rest of `StateRootsHeld`.** For a machine `m` that
has not ended and a strand `st` of it, `ExitHistory.rootAligned_ready` gives
`Ready R m.store st`, whose frames are `RootAligned`: the running frames at
their points, and for a strand waiting at a join or an atomic header, with
no queued work, the frames with the top one at the point where the strand
goes on. `rootAligned_pending` is the case of a strand with queued work,
which is at its actual point, and `rootTracked_row` is the row's version, at
the state the row leaves. Each says of every root a valid holder's actual
selection reaches (a range's base included) that the holder keeps a
compatible target. `tracked_row` and `aligned_pending` are their local-root
consequences, with the types they had. The step-by-step induction of
`ExitFrames.lean` is now the root instance of the induction over a run in
`FrameSteps.lean` (#1642, below); the theorems above keep their types.

### The run induction of state origins (#1642)

**Question.** Does `FrameStateOrigins` follow from `StateOriginsLanding`
(#1628's two statements) by one step-by-step induction over the run, with
#1627's case split written once and not copied, and without assuming
`AllAgree` of earlier machines?

**The skeleton.** `FrameSteps.lean` holds the case split of `ExitFrames.lean`
(the controls, the queued steps, the row, a strand's step, a join's
completion, an atomic guard and the induction from the start machine) over a
structure `Tracking R` of a fact and its obligations:

- `At u t h g rest`, the fact of frame `g` at its point with the store `u`,
  the trace `t`, the strand's holding `h` and the frames `rest` below it;
  `Wait`, the fact of a waiting frame at its own point; `Closed g`, a frame
  that reads no holding;
- `keep`: a step that keeps, for every frame of `g :: rest`, the roots its
  references select (`RootPoints`) and the last bindings of its activation
  (`Quiet`) keeps `At` and `Wait`;
- `children`, `reheld` (a closed frame is read with any holding), `closed`
  (at a reached machine, the frames of a strand that holds nothing or is in
  atomic mode are closed), `initial`, `landing` (a row leaves `Lands`, the
  per-control facts at the next point, plus `Wait` at a join or a begin),
  and `call` and `start`, the fact at the frame a call or a start begins.

The stack fact `Stack` reads each frame with the frames below it, so #1625's
chain from a callee's entry records to its caller's origins is another
instance; neither instance here reads `rest`. The trace enters the fact
because the entry records are last bindings: every step but a row, a call and
a start emits no binding event (`Silent`, one lemma per machine operation),
a row's binding events bind only its frame's activation (`row_binds`, from
`refBindsMatch` as `other_row` reads it), and a call's and a start's only the
new one (`bind_quiet`). The holding enters only at the atomic begin and end
controls, where the frames below the top are closed: `AtomicStackHolds` at
the machine after the step gives `stackHolding` with no holding, so no label
below the top is open (`closed_stack`, with `label_closed` for a body
without atomic events, whose forward labels are all closed). A guard taking
effect needs no such argument: the waiting strand was already read with the
holding `[o]` it takes.

**The root instance.** `ExitFrames.rootTracking` reads `RootAligned` and
nothing else; `rootAligned_ready`, `rootAligned_pending`, `rootTracked_row`,
`tracked_row`, `aligned_pending` and `frame_ids` are derived from the
skeleton's `ready` with their types unchanged. `StackOrder.Passed` now says of
a start that its arguments hold no reference (what `Push` already proved),
from which the root instance derives the old `ArgumentsOutside`.

**The state instance.** `StateRuns.stateTracking` reads `trackedFrame` at a
frame's point and `originsAt` at a waiting frame's own point. Its call
obligation: a valid holder at node 0 is a reference parameter
(`Joins.entry_transfer`, `SelfTransfer.entry_holder`); the call binds the
parameter and its entry copy to the same reference (`call_entries` in
`CallCover.lean`, from `entryArgsMatch`), and `recordedAt` at the machine
after the call gives the copy's last binding, so `entryRecords` holds; no
argument temporary of the new activation is bound
(`ReleaseOwners.no_argument`, and the activation has no binding before the
call by `PlaceFrame.reached`'s `RootsExist` and `Bounds`); and no atomic
binder is a parameter (`atomicsFormed`). A start binds values only, so no
valid holder selects a state. `frameStateOrigins_of_landing :
StateOriginsLanding → FrameStateOrigins` reads the running frames through
`originsAt_of_trackedAt`, a waiting strand's top frame through `Wait`, and in
atomic mode the frames below the top, read with `[o]`, with the strand's
holding `[]` through `reheld`.

With #1641's corrections of `StateOrigins.lean`, the call obligation reads
`entryRecords` of any entry target, so it needs no parameter's mode, and the
binder clause holds at node 0 because no valid holder there is an atomic
binder.

**Result.** The proof uses only Lean's three standard axioms and no
`AllAgree`, `AllShare` or `StepFrom`. With #1641's `stateOriginsLanding`,
`StateRuns.frameStateOrigins` proves `FrameStateOrigins`, and its row in
`theorems.txt` is proved. The `proof` check passed before #1641's merge on
fda0008ae (https://github.com/Ming-Research/Whitefoot/actions/runs/50815139918)
and after it on 212a35416
(https://github.com/Ming-Research/Whitefoot/actions/runs/50832435587), with `FrameSteps.lean` at 1,097 lines,
`StateRuns.lean` at 521 and `ExitFrames.lean` down to 135.

### The states a frame names, and the assembly (#1625)

**Question.** `FrameStateOrigins` says that each state a frame's valid
holder or argument temporary selects is held by the strand, where the
frame's own statement is open, or is selected by the last binding recorded
of one of the frame's entry targets. What shows that the states the entry
records select, and those the frame's saved destinations are in, are held
too, so that `StateRootsHeld` follows for every reached machine?

**The relation.** Frame `g` *names* the state of `o` (`Names`,
`OwnProofs/StateHeld.lean`) where the last recorded binding of an entry
target of its activation selects it, or a destination it saves for its
return is in it. The fact kept along the run is `NamesHeld`: each object a
frame names is in the strand's holding, and a frame below it has an open
statement at its point. It reads the machine's own records only: actual
last bindings, saved destinations, the labels of the frames below and the
holding. It reads no target of the analysis and does not assume `AllAgree`.

**Why both halves.** The holding alone does not carry over the end of a
statement: the strand then holds nothing, and nothing would say that no
remaining frame names the object given up. With the open frame below, the
end is direct: `AtomicStackHolds` at the machine before it accounts for the
one object by the ending frame, so no frame below that one is open, and the
ending frame names no state. No frame above it exists, since the row that
ends the statement is the top frame's. A begin needs the holding half: the
strand holds nothing before it, so its frame names nothing. A frame's own
open statement never counts for the states it names, because the call that
made them came before that statement.

**The instance.** `heldTracking` is another instance of `Tracking` in
`FrameSteps.lean` and adds no case split over the machine's steps. Its
obligations are discharged from these facts:

- the start's activation has no record;
- an ordinary row records no entry target and changes no saved destination,
  so its frame names what it named (`row_leaves`);
- a self transfer binds an entry target only from the argument temporary of
  the same parameter (`entry_param`, `TransferRow.reference`), and a
  temporary's state has an entry origin there, because no statement is open
  at a node that transfers;
- a call's new frame names what an argument or the target of its in-place
  update selects (`ordinary_calls`). Each has an origin in the caller by
  `call_args_origin` and, for the update's target, `place_origin` over the
  machine's own place resolution. The caller's open statement is the open
  frame below, and an entry origin is a name of the caller, whose own open
  frame is below the new frame too;
- a start passes owned values only and saves no destination in the new frame;
- a return, a join, a wait, its resumption and the pending steps change no
  record and no saved destination of the frames that remain.

The skeleton gained what this instance needs and the others ignore. The
records of an activation that a call or a start begins are those of its
arguments (`Passed`), since no earlier record names an activation the counts
have not numbered (`unrecorded`). At a begin the strand holds nothing. A
frame is read with another holding (`reheld`) only where the frames below it
are closed too.

**The four parts together.** `stateRootsHeld_of_holding` has the type
`AtomicStackHolds → StateRootsHeld`. A saved destination and an entry copy
are names of the frame. A valid holder or an argument temporary has an
origin by `frameStateOrigins` (#1628), which is the held state itself or a
name of the frame. In atomic mode the strand still holds nothing while the
induction reads its frames with the object to come; the frames below the top
are closed, so they are read with the empty holding (`reheld`), and the top
one is read at its own point. `stateRootsHeld` applies it to
`atomicStackHolds` (#1584) and is the row of `theorems.txt`. Of the other
parts, #1627's root tracking is used through the skeleton, which was written
as its induction. #1626's `HoldingChangePoints` and
`HoldingChangesAreLabelled` are not premises: an induction by kind of step
meets the two changes of the holding in its own cases.

**Checks.** `updateState` in `proof/Fixtures/StateRootsHeld.lean` updates a
field of the state in place through a callee with no reference parameter, so
the callee's frame names the state by its saved destination alone. The
reading of `StateRootsHeld` at that frame alone holds, and fails with an
empty holding. `namesHeldEverywhere` reads `NamesHeld` at every machine of
every interleaving of #1585's programs, `twoStatements`, `joinInCallee` and
`updateState`. At the callee's frame of `updateState` and `passState` the
reading fails with the holding emptied, and with the caller moved past its
statement's end while the holding stays.

With the row claimed and no theorem, `proof` fails with `the draft model has
no theorem Kernel.stateRootsHeld` (GitHub Actions run 51045818781 at
`9a2230a44`). It passes with the proof (run 51048076274 at `af2ca141a`),
whose build of `StandardAxioms` allows only Lean's three standard axioms.

**Limits.** The theorem is of the draft model: of runs that realize an
accepted program (`Reached`), at machines that have not ended. It says which
states a frame's selections use, not that the frame agrees with the
analysis. `OtherExitStacksAgree` and `ScopeExitStepAgrees` still need
`RowEventsAgreeShared`, and the second `SuspendedFramesAgree`.
`OwedStepAgrees` follows by #1630's assembly.

## Instances found before block F's proofs

The research for block F (#819) ran twelve more programs against the
invariant as it is written, of which eleven are instances still. Each meets
every premise of `RealizesProgram` that judges the program (`premisesHold`),
every step of its run realizes its node (`realizedThroughout`), and a frame
of a machine it reaches does not agree.
On commit `18132635b`, with no correction made, the `proof` check (GitHub
Actions run 48117262315) ran their guards green; a first form of
`shadowedEntry` (commit `553856f44`, run 48114503415) released the local its
entry binding named, so its return was not realized, and was rewritten.
`updateWhole` was added after them and ran on commit `8d27cf225` (run
48128547331), and `constRef` on commit `c650b831b` (run 48131201904). On
commit `df49c1f83`, the merge of main at `d45058f04` with item 820's
corrections (typed formations, `boundRefsHeld`, invariant conjunct 6, the
run premise `constantsHeld`, numbered temporaries), the check (run
48133568294) ran the guards of the eleven green, `constLocal`'s for the first
time, and the four clauses below over every accepted run; `wrongRefVar` went
at that merge, since `callsTyped` now refuses its formation, as item 820's
`mistypedFormation` shows. They are the section "Instances of `FramesAgree`
found before block F's proofs" of
`proof/Fixtures/OwnershipCounterexamples.lean`. The last column says what each
needs and which block's statement it is. Item 819's part 1 corrects six of
them, `shadowedEntry`, `lenRef`, `headWrite`, `unreachedBelow`, `constRef` and
`constLocal`, each checked before its correction by the runs above, and the
section now checks the correction: a premise the program misses, every other
holding (`missesOnly`), or, for `unreachedBelow`, no frame that fails to
agree. `headSwap`, the exchange of [TYPE-2]'s third condition, was written
with the correction, and its guards show it meets every other premise.
`summarizedMeasure` was a probe until the `proof` check on commit
`737256185` (GitHub Actions run 48515607008) showed it meets every premise,
realizes every step and has a frame that does not agree, with `measuresKept`
as it then was; its clause on formations was added then. In the same run two
more probes showed no instance, and were not kept: a body that declares one
name twice, of two types and modes, met every premise, realized every step
and kept every frame in agreement (`twiceDeclared`); and an event that names
a binding its body does not declare was refused by the judgment and by
`callsTyped` (`undeclaredName`).
`backwardSucc` went at the merge of main at `f7f7e07d5`: block E's
`Body.edgesFormed` refuses it, and block E's `backSucc` shows the same
defect. At the merge of main at `b3daea40e`, with block D's corrections,
`contentWrite`'s section went, block D's `heldIndex` showing the same defect
that `CapturesKept` excludes, and `vacantArg`'s guards say that the call's
step is now the first not to realize its node. At the merge of `f7f7e07d5`
block E's `tempRef` and block H's `tempInScopeExit`,
which name a temporary of the machine's, became programs the names premise
(`namesFormed`) refuses as well, and their guards say so. Conjunct 8 refuses
the references of block E's `stateOutlives` and `tempRef` at every machine,
since their places have no declared type (the formations miss `callsTyped`):
their trails of block E's defect are read with those roots given a type, and
a guard each says the frame does not agree at the first machine under the
strand's own types.

| Instance | Statement it breaks | Why | What it needs |
| --- | --- | --- | --- |
| `contentWrite` (removed) under a valuation that gives every symbol 0 at one machine | `FramesAgree` at node 4; `SuspendedFramesAgree` reads a waiting frame's valuation at two machines | `Realized.val` is any function of the machine and the frame, and the premises read it only at the node a running frame is at | corrected by item 817: `CapturesKept`, which keeps every symbol of a frame that waits, as block F needs; `heldIndex` is its section |
| `shadowedEntry`: `f(p)` declares a reference variable named `entryName "p"` and binds it to its local | `FramesAgree`: `f`'s frame at node 2 and, by `argsHeld`, `main`'s | a body's names are any strings, and `rootSel` reads `.refParam p` from the binding of that name | corrected by item 819: `RealizesProgram`'s premise `namesFormed`, that no name a body declares or an event names begins with `$` or `%`, the machine's names; no premise that names are distinct and declared, since two probes showed no instance (below) |
| `wrongRefVar` (removed): `r: &Box<u64>` bound to `&x` with `x: u64`, then `f(r^)`, which writes a box through `p^` | `FramesAgree`: `f`'s frame at its entry, then `main`'s | no premise typed a formation | corrected by item 820: `callsTyped` types a formation (`evTyped`), and `mistypedFormation` is its section |
| `lenRef`: `f(&w.len)`, and `f` writes 1 through it | `FramesAgree`: `main`'s frame after the call | [TYPE-2]'s third condition, no place through a measure written as a target or passed where the callee's row writes it, is no premise | corrected by item 819: `RealizesProgram`'s premise `measuresKept`, over the resolved places of an assignment's target, an update's target, both operands of an exchange and a reference argument at a parameter the callee's row writes; a row's own path may name a descriptor word (`RowStep.measure`), which a window operation below it writes; item 923 takes every reference argument through a measure, whatever the callee's row says, since a descriptor word has no typed position (`lenRead`) |
| `headWrite`: `r = &w[0]` on a full ring, then `w.head = 1` | `FramesAgree` at node 3, by block D's `RowEventsAgree` | as above | as above |
| `headSwap`: as `headWrite`, with `swap(w.head, x)` [OP-11] | as `headWrite` | as above | as above |
| `summarizedMeasure`: `s = &w[0]`, `r = &w.len`, a loop that binds `r = &w.head`, then `r^ = 1` | `FramesAgree` at node 8, by block D's `RowEventsAgree` | the loop head's description of `r` is a cover anchored at `w`, so the write through `r` resolves to no place through a measure; a summarized description keeps each readonly restriction crossed at formation [REF-1], and the analysis's cover does not | corrected by item 819, stricter than TYPE-2: `measuresKept` also takes no reference variable formed or selected at a place through a measure, which leaves out a program that forms a reference to a measure only to read through it; the correction that is not stricter keeps the restriction in the analysis's summary |
| `vacantArg`: `f(&w[1])` on a window of length 1 and capacity 2 | `FramesAgree` at `f`'s entry, by `CallEntryAgrees` | [OP-4]'s bound of a subscript is no premise where a reference is formed, as an argument included | corrected by item 817: `locHolds` reads each subscript below its base's `len` (`Loc.boundedAt`), and `callArgsMatch` reads the call's arguments by it, so the call's step is the first not to realize its node; `pastLen` is the same bound at a formation |
| `unreachedBelow`: `f(&e, &e.0[1])`, `f`'s row writes `p^` only, and `f` assigns `e`'s other variant | `FramesAgree`, by `argsHeld`, at `main`'s frame while `f` runs | `argsHeld` speaks of every reference parameter, and `fitsIn` of those the row reaches | corrected by item 819: the clause for waiting frames reads only the references the frames hold (`waitsHeld`, below), and no frame of the run fails to agree |
| `updateUnderRef`: `s = &x`, then `set x = f(move x)` | `FramesAgree` and `StaticValidityIsRefValid`, by block D's `RowEventsAgree` at the update's node | the analysis keeps a reference at an update's target [OP-12], and the machine's step consumes the target, which ends the reference by the trace [REF-2] | OP-12 says the update's effect is a write of its target, with no program point between the old value's entry and the commit, and `programArgsApart` keeps every other argument apart from the target; so the reference is kept, and what departs is the record of a consumption of the target, or `refValid`'s reading of it |
| `updateWhole`: `bump(&o)` with body `set r^ = keep(move r^)` | `FramesAgree`, at `bump`'s frame while `keep` runs and after it returns | as `updateUnderRef`: the reference ended by the trace is the parameter `r` itself, whose target is the update's target | as `updateUnderRef`; the analysis cannot be what changes, since ending `r` at an update of `r^` would refuse every use of the parameter after it |
| `constRef`: `f(&C)` with `C` a named constant and `f`'s row `reads(p^)` | `CallEntryAgrees`: `f`'s frame at its entry (conjunct 4) | the machine's start bound no constant then (`Machine.start`), so the place `p` was passed held no value; `constantsHeld` was a conjunct of `RunPremises` at the last machine only, and a step obligation takes `Reached`, which did not have it | corrected by item 819: the premise that the store holds the program's constants is stated of the start's store in `Reached` and `RunPremises`, and `constantsHeld_reached` gives it at every machine the run reaches; a constant admits no write (`Access.admitted`), so no premise is needed for a write of one; in a store that holds `C` the frame agrees. Since item 1116 the start binds the values the code gives (`Code.consts`), and `constRefHeld`, whose code gives `C` a `Pair`, meets every premise |
| `constLocal`: `r = &C`, then a read of `r^.0` | block D's `RowEventsAgree`: `main`'s frame after the formation (conjunct 6, `heldFits`) | as `constRef`; "Why blocks D, E and F can keep conjunct 6" above gives the fit of a constant from `constantsHeld`, which `RowEventsAgree` cannot read | corrected as `constRef` |
| `backwardSucc` (removed): node 5 goes on at node 2 by its `succ` | `FramesAgree` at node 2, by block E's `EdgeKeepsAgreement` | `preds` joins only the predecessors before a node | corrected by block E (item 818): `Body.edgesFormed` in `programFormed`, and `backSucc` is its section |

### What block F's statements need beyond the instances

Read from the definitions, not run, unless a check is named.

`SuspendedFramesAgree` had no hypothesis that the running frame agrees. Its
proof reads the running frame's entry targets: that each holds an owned
value, so that the places its row's entries select lie under them, and that
its entries are apart (`rowsApartHeld`). Every use has it, from `AllAgree`,
so the statement now takes `R.FrameAgreesAt m st.frames f [] []`.

`CallAliasing` may take `FramesAgree` as a premise. The cover at one machine
is the statement `WritesUnderRow`, whose hypothesis is the running frame's
agreement there, which `SuspendedFramesAgree` takes. Thus no proof reads
`FramesAgree` to prove an obligation. Part 1 allowed `FramesAgree` for
`EffectCover` too, on the ground that a parameter's entry binding that
selects nothing covers no write. With the correction in "Block F's cover"
such a binding cannot select the write in the first place.

`argsHeld`, the clause as first written, said each entry target of the frame
above lies under a place some reference argument of the call selects now.
That is too much for a parameter
the row does not reach (`unreachedBelow`) and too little for the argument
that keeps a waiting frame in agreement, which needs three facts of the
references the frames hold, and a fourth for block H's clause, none of which
reads the waiting frame's arguments, a valuation or a selection made again in
the current store:

1. Cover. Each place a `writes` entry of the frame above selects, below its
   entry targets and argument temporaries, is a place of the waiting frame's
   activation, is rooted at no binding, or lies under such a place of the
   waiting frame's own row (`coverHeld`). A place rooted at no binding is
   never written in a realized run: a constant admits reads only, and an
   object's state a write only within an atomic statement on it
   (`Access.admitted`). A call gives it from `callArgsMatch`, `writesFromRows` and
   `rowsCover`; a self transfer keeps it by `rowsCover` and
   `tailArgsFromParams`.
2. Protection. No such place of a structural entry, one whose declared type is
   not primitive, is a proper prefix of a place a reference the waiting frame
   holds valid selects, or covers a range's base (`protectHeld`), and each
   lies under a structural entry of the waiting frame's own (`coverHeld`),
   which carries the protection down the stack (item 1612). A call gives it from the judgment that ended the
   references its written paths may be a proper prefix of (`callStep`), which
   needs that judgment's soundness, a statement of the form of block B's that
   is not among its five.
3. Types. Each place a frame's reference selects is the part of its
   reference's type in the own-mode binding it is rooted at (`typedAt`,
   `typeAtPath`), or is rooted at a named constant, which no step writes
   (`Access.admitted`) and whose fit the constants premise gives. `fitsIn` and block G's clause say the place holds a value of
   the reference's type, which a value of another type may also be (a window
   with no element is of every window type's shape), so they do not give that
   a value written there keeps the containing values of their types' shapes.
   The fact is of every frame, and its proof at a formation reads that the
   root's value is of its type's shape, so it is a part of the invariant and
   not a second induction over the run. Where the place is the binding
   itself the fact reads no value (`typeUnder`): while the callee of an
   atomic update of a whole binding runs, the binding holds none, and a
   reference parameter's entry target may be that binding (`updateWhole`).
4. Liveness. Such a place of the waiting frame's own activation is rooted at
   a binding the waiting frame's state holds live (`liveHeld`), so a frame
   above writes no value into a binding the waiting frame holds dead, which
   block H's clause on dead bindings needs.

`coverHeld` and `protectHeld` hold at every machine of every accepted run of
`proof/Fixtures/OwnershipCases.lean`, and refuse a store with one entry
target rewritten (commit `18132635b`, run 48117262315). So does the third,
`typedChecks`, of every frame of those machines, the running one included,
and it refuses a store with an entry target at a path its binding's value
has no part at (commit `f3ef4791a`, run 48121148686). So does the fourth, and
it refuses a state that holds the written binding dead (commit `fbbb4c8c9`,
run 48121832284). The four also hold at every machine of `updateWhole`'s run
(commit `8d27cf225`, run 48128547331), and over every accepted run on main's
definitions after item 820's corrections (commit `df49c1f83`, run
48133568294). No accepted run names a constant, so the third's case of a
constant is checked on no run: `typedChecks` as committed answered false at
one (`constLocal`), and the conjunct answers true. Item 819 made the first,
second and fourth the clause `waitsHeld` and the third the conjunct
`refsTyped` of `frameAgrees`, and the fixtures' check of every frame of every
accepted run (`stackChecks`) now reads them in its one pass over the runs.

The judgment that a write may be a proper prefix of a reference's place
(`mayProperPrefix`) has no statement of its soundness: that where it answers
no, no place the write selects is a proper prefix of a place the reference
selects. Block D needs it for a row's own writes and block F for a call's
written paths; block B's `ContentWriteKeepsValidity` is the other direction.

### Block F's parts

Block F is several thousand lines of Lean by item 819's count of its lemmas,
an estimate, and its statements were false as written at five places (the
table above). Parts 2, 3 and 4 build on part 1. Parts 3 and 4 also use
the shared corrections from items 815, 817, 820 and 821, including
`CapturesKept`, the bounds in `locHolds`, the restriction on what a
transfer writes and the ending of references below a binding an event
initializes. Both use the correction of `updateUnderRef` from #1010.

For #931 the architect chose option 1 for the owner on both
`shared-corrections` and `split`. The waiting and aliasing proofs build
independently on those corrections.

For #1082 the architect chose option 1 for the owner on
`waiting-arguments`, `update-destination` and `split`.
Item 1082 supplies the shared call conditions, tests and statements.
Item 1146 then proves the common fact about older callers. Items 1144
and 1145 can then proceed in parallel.

For #1083 the architect chose option 1 for the owner on both
`segment-boundaries` and `split`. The call-aliasing work proceeds in
order from the shared cell law (#1083) to a single call's coverage
(#1148) to the induction over the run (#1147). Other proofs can use the
cell law before either proof is complete. Since the owner's answer to
`call-places-store` (see "Which store selects a call's written places?
(#1148)"), the single call's coverage is the selection at the call, which
needs no cell law.

Each proof may use merged lemmas and takes a concurrent proof's statement
only as a hypothesis. Item 928 delivers the block to item 814, which
discharges the hypotheses.

| Part | File | What it does | Premises it may take |
| --- | --- | --- | --- |
| 1 (item 819) | `Realizes.lean`, `OwnStatements.lean`, `OwnProofs/Interface.lean`, `OwnProofs/Calls.lean` | the five corrections: a premise on a body's names, a premise that no program writes a measure [TYPE-2] or forms a reference at one, the constants premise stated of the start's store and read by every step obligation (`Reached`), the clause for waiting frames (cover, protection, liveness) in place of `argsHeld`, and the typed-position conjunct of `frameAgrees`; the running frame's agreement as a hypothesis of `SuspendedFramesAgree`; `FramesAgree` as a premise of `EffectCover` and `CallAliasing`; the statement `WritesUnderRow`; and `OtherStepsAgree` | none |
| 2, the cover (item 929) | `OwnProofs/Cover.lean` | `WritesUnderRow` and `EffectCover` from one place selected by a write entry below an entry target | none |
| 3, calls and returns (item 930) | `CallSteps.lean`, `CallAccess.lean`, `CallReplay.lean`, `CallProjection.lean`, `CallPosition.lean`, `CallFill.lean` in `OwnProofs/` | Sequential cases of `CallEntryAgrees`, `UpdateEntryApart` and `ReturnAgrees` (other programs belong to item 1514) | Entry takes `RowEventsAgreeShared`, `SuspendedFramesAgree`, `RowBoundaryWitnesses` and `RowBoundarySelected`. Update separation takes `RowBoundaryWitnesses`. Return takes `SuspendedFramesAgree` and `UpdateReturnAgrees`, the return to a caller waiting at an update, which item 1674 proves. |
| 4, shared corrections (item 931) | `OwnStatements.lean`, `Realizes.lean`, `proof/Fixtures/OwnershipTesting.lean` | Resume edges, actual reference arguments and checks of the originating call, transfer, binding and update records | No theorem |
| 4, waiting conditions (item 1082) | `Realizes.lean`, `OwnProofs/Interface.lean`, `OwnProofs/Waiting.lean`, ownership fixtures | Call and update checks, the waiting relation, preservation under narrower writes and the implication for `UpdateEntryApart` | Selection of the callee's writes and soundness of the comparison at the call |
| 4, older callers (item 1146) | `OwnProofs/` | `WaitingStackOrder` excludes references and saved destinations into newer activations | Realized reachable executions, with the machine's well-formedness if needed |
| 4, the row (item 1144) | `OwnProofs/Waiting.lean` | `SuspendedFramesAgree` and `WaitingDestApart` | Item 1146, D's `RowEventsAgree`, with `writesUnderRow` and B's proved lemmas |
| 4, creation (item 1145) | `OwnProofs/WaitingCreate.lean` | `CreateKeepsSuspended` of every program: the state write leaves every root the strand reads, and the handle's write is one to a local binding, as a return's (`localWriteBelow`) | None |
| 4, segment boundaries (item 1083) | `Realizes.lean`, `proof/Fixtures/OwnershipTesting.lean` | Stability under edits to elements and their parts, the excluded table and the fixed-boundary control | A law for L3 to discharge in `LawfulCells` |
| 4, one call (item 1148) | `OwnStatements.lean`, `OwnProofs/CallCover.lean`, `proof/Fixtures/OwnershipTesting.lean` | `CallAliasing` restated from the call over its duration (`ReachesAbove`); each `writes` entry of the callee selects at entry what the call's substituted path selects in the store its calling row left (`entry_places_selected`), and a step's outside writes are covered where its entries select under those places (`writes_under_call`) | None |
| 4, call aliasing (item 1147) | `OwnProofs/Aliasing.lean` | `callAliasing` follows the callee along `ReachesAbove`, covering each external write by the original call's selections through nested calls and self transfers | None |

Part 2. After the correction in "Block F's cover", `stepWriteCover` in
`OwnProofs/Cover.lean` gives both proofs the same entry and place. It takes
the realization of the program, a running frame, the node and body lookups
and a successful step. Neither proof needs `FramesAgree` or the running
frame's agreement, which `WritesUnderRow` still accepts for its callers.

1. `accessesMatch` gives each write or consumption a location of the same
   kind in `nodeAccesses`. Follow `programEvsAll` and `nodeAccessesFrom`
   through the same event states. In `evAccesses` only the names of the
   old value and covered fields depend on the event index. Each such
   location is a whole local binding, so the row check at index zero gives
   the same answer at every index.
2. `concretizesB` gives a place selected by the known path that covers the
   access, by reflexivity for a path and directly for a cover. With no
   referent step, `ov_fold_covers_nd` in `OwnProofs/Overlap.lean` takes
   this place back to a selection of the root. Only a reference parameter
   can select a binding of another activation.
3. `underRow` gives a write entry. By `ov_judge_same` its path equals the
   prefix judged against it. Split the known path there and apply
   `ov_fold_covers_nd` to the suffix. Transitivity gives a place selected
   by the entry that covers the access, as `EffectCover` asks.
4. Any such selected place belongs to the list `WritesUnderRow` uses.
   From one target the field, payload and measure steps append exactly
   `RowPath.below`. From a range the empty path selects its elements and
   any nonempty list of these steps fails on the first step. This is
   inclusion in one direction. Mapping offsets over a range alone would
   give places the row path never selects.

Part 3. At a call, the caller's frame after its row's events agrees with the
state after its node but at the destination (`RowEventsAgree`), and so with
the state at the node it resumes at (`EdgeKeepsAgreement`); the frames below
it stay in agreement (`SuspendedFramesAgree`). The callee's frame agrees with
its entry state: its activation is new, so it has no binding but its
parameters and their entry bindings (a lemma that a strand's activation
counter is above every activation the store holds); an owned argument fits
its parameter's type (`callArgsMatch`); a reference argument matches its
static location (`locHolds`) and its exact selection, with bounds and
new payload selections checked in the store at the call (`argsMatch`).
To prove that each selected place exists, has the required type and
holds a fitting value, use `callsTyped` with the caller's fit and the
typed positions of its references, or with the constants premise for a
named constant. A range needs these facts for each element and distinct
slots of its base. Prove the entries apart using `refArgsApart` and the
path argument of `OverlapSound`. The clause for the caller as a waiting
frame: cover from `callArgsMatch`, `writesFromRows` and `rowsCover`;
liveness from the analysis refusing an argument rooted at a binding it holds
dead, and `programArgsApart` keeping a consumed argument apart from the
others; protection from `callStep` having ended every reference a written
path may be a proper prefix of, which needs that judgment's soundness. A
return ends the callee's activation, whose scope end ends no reference of a
lower frame (their targets are not rooted in it), and writes the result,
which fits the destination's type (`retFits`, `callsTyped`), into the
destination the waiting frame agreed but at.

Part 4. A write of the running frame to another activation's binding lies under one of
its `writes` entries' places (`WritesUnderRow`), which lies, frame by frame
down the stack, in a waiting frame's activation or under one of that frame's
own `writes` entries' places (cover). So for each waiting frame: no reference
it holds valid has the write as a proper prefix of its place, and its trace
keeps it valid (protection for a structural write, and no place below the
written one for a primitive write); the write is into no binding it holds dead
(liveness); and each of its values that contains the written place keeps its
type's shape, since the place is the part of the writer's parameter's type in
that value (typed positions) and the writer's entry target holds a value of
that type after the step (`RowEventsAgree`), which needs a lemma that
replacing a typed part of a value of a type's shape by a value of the part's
type's shape keeps the shape (over `fitsF`). A self transfer of the running
frame gives its entry bindings the references of its argument temporaries,
which the clause already speaks of. The proposed argument for
`CallAliasing` also needs the call that installed that frame and its
substituted written paths in the current store. The following instances
show where the two arguments need corrections.

### Block F, part 4: testing the two conclusions (#931)

Can the proof recover each call's written places from the run with the
present premises? Compare the witnesses of `CallAliasing` with the same
search allowing the backedge that `controlMatches` allows. Require a write
outside the callee's activation at the specified step. Compare a reference
passed at a join with code passing the other branch's target, and a self
transfer with code putting a different reference it read into an argument
temporary. Keep the program and its row fixed within each pair. A realized
write with no witness even with the backedge rules out repairing the edge
alone.

For `SuspendedFramesAgree`, check the whole stack before the row and its
waiting frames immediately after the events, with the old valuation, the
same stack for root types and the control's pending destination added to
the holes. Compare a field update with a whole update through a parameter
while a caller keeps a reference to the target. Also check the preparation
of a self transfer and the transfer itself. Disagreement after the events
with agreement before them and the realization premises met rules out a
proof by changing only the argument about the following control. Check the
program premises and the steps of the run separately from both conclusions.

The first probe (commit `c4e400683`, proof run 48963415685) gave the
following failures in `proof/Fixtures/OwnershipTesting.lean`. Each of the
four runs passed the program and step checks (`runPremises`). They end
on the only strand, have no creation, no proved query and no captured
binding. The valuation is the identity. The fixture cells give the identity
slot map or a rotation modulo capacity, injective below a length at most
capacity, and no segment extent. The probes are executable instances, not
Lean proofs of the universally quantified premises.

| Instance | Observation at the row boundary |
| --- | --- |
| `callOnBackedge` | The call clears the loop guard. Only the search that includes the backedge finds the write. |
| `otherBranchCall` | The true edge bound the reference to x. Passing y instead, in both the argument and the entry binding, meets `argsMatch`. Agreement holds throughout, but neither search finds the write. The unmodified `joinedCall` has both witnesses. |
| `otherTemporary` | Before preparing the self transfer the stack agrees. Putting the other reference the row read into the written parameter's temporary leaves the caller's `waitsHeld` false. The later write has neither witness, but already starts with a disagreeing stack. Unchanged arguments in `passBoth` pass all three checks. |
| `waitingUpdate` | Before the update the stack agrees. The write has both witnesses. After its events the outermost caller at node 3 disagrees and its reference fails the trace check. The field update in `updateThroughParam` keeps its caller in agreement. |

Next compare exact selection at the start of the node with selection at
the call, after the row's events. Either test must reject both substitutions
and admit a reference rebound in the same node as the call. Compare a
normal reference rebinding with a claim at the binding, which records a
write without a reference binding in `execRow`. A realized claim followed
by a failure of the waiting caller would rule out relying on the last
binding in the trace without accounting for claims.

At `a1e87e01a` (proof run 48964013488), replacing the rebinding's
`write` with a `claim` in the case now named `waitingClaimRebind` kept agreement before the
callee's write and both write witnesses, but left the caller at node 5
in disagreement. The same program with a normal write passed. The test
of the same-node rebinding had a syntax error in this run. Compare the
two extra conditions (exact arguments at the call and no claim matching
an ownership access) against `acceptedRuns` as well as the paired
instances. A failure on a faithful lowering or an extra condition that
misses its instance rules it out.

The probes passed at `90f3a04f6` (proof run 48964475878) and after the
merge at `1aa1e6491` (48964720356). In `rebindAndCall`, r points to x
on entry, then to y at the call. Exact selection in the initial store
fails and selection after the events succeeds. The latter also succeeds
in `updateWithWrite`, where the old value takes the first argument and
the callee writes through the second while the first place awaits its
result. The new checks in `boundaryFailures` report only the following
rows in the altered runs and none in the controls or `acceptedRuns`.

| Run | Condition missed | Function and node |
| --- | --- | --- |
| `otherBranchCall` | argument at the call | 0, 5 |
| `otherTemporary` | argument in the self-tail call's temporary | 1, 1 |
| `waitingClaimRebind` | no claim among the accesses | 0, 3 |

At the write in `waitingClaimRebind`, `lastBind` gives x.0 and the store gives
y.0. The claim in `Step.lean` has the access kind of a write, which
`accessesMatch` accepts, but omits the binding that `RowEvent.ofWrite`
records. It would also prevent proving agreement of the last binding
with the store for block D. The ordinary write in `rebindBeforeWrite`
keeps agreement. The guards for `narrowRowDelegate` and `subRangeTransfer`
also check the waiting frames at a nested field write, a transfer of a
subrange and a write to one of its slots.

One more comparison concerns the transfer itself. `RowEventsAgree`
excludes transfers. `nodeFormed` allows accesses in their node before
the transfer, and `tailCallsTransfer` is a premise of the release
statement only. Transfer a reference to the first page of a five-slot
value, writing the fifth slot in the same row before the transfer.
Compare a value of its element type with a value of the wrong shape.
If both realize the node, the latter leaves the waiting frame in
disagreement and both pass the extra boundary checks, then checking
the shape at the new entry and the argument boundary cannot suffice.

The first versions omitted the exchange's two operand reads. Both
failed realization at the transfer (run 48965761241, `7e08da7ee`).
With those reads, run 48965983643 on `6cff52ad7` failed only on the
waiting frame of `transferMisfit`, function 0 node 2. Both runs met
`runPremises`, both writes had both witnesses and both passed the extra
boundary checks. `transferGood` puts the word back. `transferMisfit`
puts an empty struct there. The four transferred slots remain distinct
and fit, and the fifth no longer fits. `fitsAfter` reads the entry
binding *after* the transfer, by then the first page only. This is an
artificial graph and row admitted by the model. An exchange with itself
keeps the value [OP-11] and the handoff follows cleanup [FN-10].
Since #1637 `writesMatchSources` compares what an exchange writes, and the
step of `transferMisfit` no longer realizes its node.

The guards at `ffca69e28` (run 48966436424, proof and static) and
`3298bd615` (run 48966688536, proof) reproduce the failures and check
the controls. The trial `separateTransfer` rejects both composite rows
and accepts every transcribed case in `labeled`. These runs predate the
shared fixes.

The type check in #934 requires a reference to a Paged descriptor
to select the storage itself. A page cannot serve as that parameter on
the next iteration. To keep the handoff test independent of this
rejection, the integrated fixtures pass the five slots as a Run, then
pass its first four slots to the next iteration. Both calls form their
ranges at node 1 of their respective functions. `factsHoldAt` checks
the bounds there. Both writes and their witnesses, the fifth slot's
shape and the four fitting transferred slots are checked as before.

#### Two calls with one resume point (#931)

Does a witness found by searching all the caller's nodes identify the
call that pushed the callee? In `CallAliasing` the caller node is chosen
after the access. Two calls of the same function can have different
written paths and the same resume point. Compare the search with checking
the node from which the machine actually took the call step, using the
same current store, valuation and accesses in both checks.

Run each branch unchanged, then change only the reference passed by the
first call and its entry copy, as in `otherBranchCall`. Require an actual
external write at the callee's entry in all three runs. If the search
accepts a write covered only by the untaken branch, it cannot establish
the link to the actual invocation. A disagreement on an unchanged call
would also rule out using the proposed check without further investigation.

The comparison ran on `2b3291cc9` (proof run 48982035669), with main
through `4c79b80d0`. In `sharedResume`, node 6 calls through r, which
holds x, and node 7 calls on y. Both resume at node 8. `coversFromCall`
steps the machine from the executed call to the callee's entry and
checks each external write against the two searches. Each unchanged
branch produced one write covered by both. In `wrongAtSharedResume`,
node 6 passed y in both copies. The program and run checks passed,
including frame agreement. The guard expecting both searches to fail
reported `[(true, false)]`. Node 7 supplied a witness for a write outside
node 6's declared paths. This shows the limitation of the existential
search even when the resume edge is an ordinary successor.

Keep this comparison when realization excludes the wrong argument.
Check the first failure at node 6 separately from the write the machine
executes if given those arguments. The comparison covers the callee's
first step. Extending it through the lifetime of the call is a proof
obligation.

#### Agreed corrections and integration checks (#931)

Run 48982344427 on `d21704508` passed proof and static. It checks the
merged transfer and trace corrections in the last two bullets below.
Both ordinary calls with substituted arguments still passed realization.
Only the experimental argument check refused them, at function 0 nodes
5 and 6 respectively. The comparison at the shared resume point gave
`[(true, true)]` for each control and `[(true, false)]` for the altered
call. These are observations about the executed rows before the shared
argument and resume-edge corrections.

* `CallAliasing` allows the resume edge `k ∈ node'.succ ∨
  node'.back = some k`, as in `controlMatches` and `waitsHeld`.
  The write witness still reads the current store. A proof by induction
  over the run with the old premises fails even after the edge change
  (`otherBranchCall`).
* `argsMatch` checks the static location and bounds in the store at
  the call (#1113) and keeps #934's check that the parameter admits a
  range. The `coveredArg` controls isolate that check with a matching page
  passed as storage, and the selection check with a range parameter
  receiving the storage instead of the page it holds.
  It also compares each reference with `resolveFormation` in the store
  the row leaves, using `Held.selects` for the place or the base and
  ordered slots. The call ends the node (`nodeFormed`), so that store
  includes earlier rebindings and descriptor writes. `programArgsApart`
  keeps arguments consumed during evaluation apart from each reference
  argument.
  `callArgsMatch` uses this comparison for ordinary calls and for the
  remaining arguments after the old value of an update.
* Item 920's `tailArgsHeld` checks the temporary against the selected
  reference. `otherTemporary` first fails realization at function 1
  node 1, when preparing the call. The shared `nodeFormed` requires a
  transfer alone in its node. Both composite programs have exactly one
  unformed node, function 1 node 2. Checking declarations alone would
  miss the bad write through the declared parameter. Allowing a prefix
  would require a second check on the old entry targets before handoff.
  Leave the other release-specific conditions of `tailCallsTransfer`
  with release.
* Item 1010's `stepActs` checks the claim's value and destination
  [SHARE-3, REF-1]. `waitingClaimRebind` first fails at the rebinding
  at function 0 node 3. The scalar controls in
  `OwnershipCounterexamples.lean` still realize their rows. For [OP-12],
  the marked take matches the destination and first argument. It empties
  the place and counts as a write for [REF-2]. In `waitingUpdate` the
  outer reference stays valid across that take while its place is empty.
  The row, stack and trace checks through return pass for this case,
  `updateUnderRef` and `updateWhole`. The shared checks replace the
  exploratory restrictions on claims and transfers.

#### Reference arguments of updates and ranges (#931)

Does the argument check distinguish the selected reference when the call
also takes an old value, or when a loop summary gives only a cover?
In `joinedUpdate`, update a separate binding o and pass the reference r
that the taken branch bound to x. In `otherBranchUpdate`, change just
the second parameter and its entry copy to y. Check the static location,
typing, entry copy, marked take, destination and old value in both runs.
Require a write covered by the executed update in the first run and a
write outside its paths in the second.

At the loop head of `rangeThroughCover`, pass the first two elements
of the held range or an empty range. Change both copies together,
repeating or reversing the elements, or changing only the empty range's
base. All three alterations stay under the cover. Reject the proposed
comparison if a control fails or if an altered call still realizes its
node. Check the first failing step separately from what the machine
executes.

Proof run 48984004997 on `9923ff975` found no realization failure in
`otherBranchCall`, `wrongAtSharedResume` or `otherBranchUpdate`, nor in
any of the three altered ranges. The controls and `updateChecks` passed.
The write through y in `otherBranchUpdate` had neither a witness at the
update nor one at another site. The altered argument and its entry copy
passed the old check even with the right mark, destination and old value.

Proof and static passed on `f62a30de4` (run 48984616007). The only
finding in each of the three branch substitutions was the check of
what the step leaves in function 0, at node 5 for the call and the
update and node 6 for the call with a shared resume point. The altered
ranges first failed the same check at node 4. Both range controls,
the same-node rebinding and the unaltered calls and update passed.
The backedge search found the write that the forward search missed.
The shared-resume comparison still found a witness only at the untaken
site for the altered call.

The two searches in `waitingAt` are independent of `CallAliasing`.
Their results show why the backedge matters, but stay the same if the
statement loses that edge. The Lean `example` beside `callOnBackedge`
checks by definitional equality that the statement itself admits either
edge with the same write witness. Its negative control changes just the
edge in the statement to a forward successor. Since #1148 the statement
names the call step itself and no resume edge, and `waitingAt` has one
search, among the places the written paths of the call recorded along
the run select at the call (see "Which store selects a call's written
places? (#1148)").

Run 48984616007 checked the experimental `argumentsAtCall` beside realization
on the two altered ordinary calls, the controls and `acceptedRuns`.
Both identified the same two mismatches. The separate `boundaryFailures`
walk and its argument check were then removed. The fixture runs already
apply `stepRealizes` at each row, including in the composite transfer
examples. The comparisons of the executed writes and the selected
references remain independent of the realization verdict.

#### Consecutive bindings before the call (#931)

Does a binding through another reference read its most recent target
in the node [REF-1]? In `chainedCall`, r names x and s names y on entry
to node 5. The node binds s through r, binds r through s, then passes r.
Both bindings must select x. In `staleChainedCall`, change only the
write to r to give it y. In both runs the ordinary call reads r and
copies that reference at entry. Check the actual targets, the binding
and argument judgments separately, and the whole run. Reject the
binding check if it refuses the first run or admits the second. The
second must fail at node 5's `what it leaves` despite matching arguments.
In `capturedCall` the second binding names y directly. This must pass
with s still naming x, ruling out resolving both bindings in the final
store.

Proof run 48988810350 on `0dcd26e40` gave the opposite verdicts for the
pair. The binding and call checks gave `(false, true)` for the ordinary
row and `(true, true)` for the changed row. Only the ordinary run reported
a finding, at function 0 node 5. Both calls passed the reference r held
and its matching entry copy. The binding check resolved the second source
in the node's entry store, where s still named y.

Reading all sources in the final store instead (`d78673f16`, run
48991538157) failed the existing `resliced` control. That row rebinds a
range to a slice of itself. The failure in the imported module prevented
the new call tests from running. A separate control (`cad724521`) starts
binding resolution in the argument store only at nodes ending in a call
or update. This tests whether `capturedCall` detects the later r being
read when s is bound.

At that revision `formedRefs` resolved the written sources in event
order. Each event read the selections captured by preceding events,
using the entry store for references those events had yet to bind.
All payload binders of one event saw the same preceding selections.
`boundRefsHeld` compared each final reference with its last captured
selection and kept the bounded static-location check. This sufficed
for the binding changes here. A descriptor write also needs the store
at formation, as the page after a removal in #1113 shows.

Run 48991535441 on `9f2343fbb` passed both proof and static. The same
fixtures gave `(true, true)` for the ordinary row and `(false, true)` for
the changed row. Only the changed run failed realization at node 5.
`capturedCall` and `resliced` both passed.

#### Proof obligations after those corrections

For `SuspendedFramesAgree` (#1144), use `WritesUnderRow` before the events and
pass the cover down the stack until the owning activation. Carry
`ctl.pendingDest.toList` and append the destination of each frame above
the next caller. The waiting frames have no pending releases here. Use
the original root types and valuation. Prove preservation of a containing
value by induction over relative paths and `fitsF`, with `exemptUnder`
for pending holes. Take the fit of changed parts at the end of the
whole row. Intermediate writes have no such guarantee. Prove separately
that `typeUnder` still reads the same types, that a valid selection's
binding, bounds and descriptor reads survive and that its last recorded
binding still describes it. Check the liveness and no-owner conditions
at old and new holes. `RowEventsAgree` gives the store-wide range
condition for ordinary rows. A separate transfer changes only its own
bindings, copying the earlier temporaries. Show it preserves distinct
slots, and show that preparing those temporaries can only narrow the
possible writes, using the substituted row and `tailArgsFromParams`.

For `CallAliasing` (#1147), the statement since #1148 fixes the call or
update and its duration, the machines `ReachesAbove` reaches at the
caller's depth from the one after the call step, and selects the call's
written paths in the store its calling row left. So no caller node is
recovered from the current machine, and nothing the waiting caller holds
has to survive for the selection. `entry_places_selected` in
`OwnProofs/CallCover.lean` gives that, in the machine after the call
step, each `writes` entry of the callee selects exactly what one of the
call's written paths selects at the call: `controlMatches` names the
bound values by `Body.boundNames`, `argsMatch` gives each reference
argument as the selection of its path by `resolveFormation`,
`entryArgsMatch` copies it to the entry binding, `writesFromRows` gives
the substituted path, and a row path's steps read no store.
`writes_under_call` gives a step's outside writes covered wherever its
`writes` entries select under those places. `callAliasing` in `OwnProofs/Aliasing.lean` carries
that cover along `ReachesAbove` for the frame with the caller's depth
below it. The origin's activation count excludes a second occurrence on
another strand and a new push above it. A return cannot pop the tracked
frame while the depth condition holds.

The same cover applies to the reference argument temporary for each
entry's parameter position. A preparation resolves the argument with the
entry's steps appended. `tailArgsFromParams` supplies the parameter root
and `rowsCover` supplies the covering entry of the old row, possibly a
different entry. An exact capture keeps a prefix of the selected elements.
For a cover, appending steps keeps its anchor. The argument uses actual
selections throughout, so an empty range contributes no places and a
captured length is never projected from an element. The transfer copies
the saved selections into the new entry bindings. The proof needs only
the run premises in `CallAliasing`.

#### A reference argument held across a second call (#1082)

Can a waiting frame hold a self-tail argument whose target disappears
while a nested call runs? [FN-10] puts only releases between capture and
handoff. The restriction on the graph, `tailCallsTransfer`, belongs to
`programReleasesOwners`. The premises of `SuspendedFramesAgree` do not
read that predicate. A reference parameter absent from the row has no
entry check in `entryTargetsFit`, but `temporariesFit` checks its prepared
argument. `protectHeld` reads valid holders, which do not include the
argument temporaries.

Compare the same capture of a window and its first element with the same
ordinary call through the window. Put the call after the transfer, after
capture in the same node, or in the next node before transfer. Have the
callee replace the window with an empty one, then restore the original
before returning. As a control, replace it with a full one instead. Use
the ordinary lowering, no proved queries and no changed machine rows.
Require each program to pass the program judgments, every row to realize
its node through exit, and the whole stack to agree before the write.
Inspect the exact waiting suffix after the events, the temporary's target,
fit and type, and the suffix after restoration. A missing premise or a
failure only in the running frame rules out that witness. If the delayed
transfers keep agreement too, this comparison gives no grounds for moving
the graph restriction. If only the delayed transfers lose agreement on
emptying, check whether the existing restriction separates them from the
immediate transfer and from the transcribed cases.

On `09e491932`, [proof run 48998373981](https://github.com/Ming-Research/Whitefoot/actions/runs/48998373981/job/150708920551)
failed just the two assertions that the waiting suffix still agreed after
the first write. Function 1 disagreed at resume node 2 for `lostSame` and
node 3 for `lostNext`. In both, the complete stack agreed before it, the
outermost caller still agreed afterwards and both searches found a cover.
The argument still named slot 0. Its type was still `u64`, but the slot
held nothing and the temporary no longer fit. Both checks of fit recovered
at the next write and the suffix agreed there. The guards on the full run
and on the running frame's row passed. Moving the call after handoff
(`handedOff`) or leaving the slot filled (`keptSlot`) kept agreement.
`tailCallsTransfer` admitted the immediate handoff and all transcribed
cases, excluding both delayed handoffs even when the write kept the slot.
These are graphs of the model. [FN-10] already requires the handoff after
the releases.

#### A copied update target in a waiting frame (#1082)

[OP-12] excludes a callee write to a prefix of the target. [EFF-5]
includes a by-value copy as a read in the comparison. In the model,
`argumentsApart` compares a consuming first argument with the other
arguments and `refArgsApart` compares the reference effects. Can an
update of a primitive payload pass its containing enum to a writer?
Compare passing the same enum with passing a second enum. The writer
replaces the word variant by a variant with an allocated window and
restores the word before return. Use the same graph and values in both,
without any self transfer. Check each complete run and its caller's
state at the writes as above. Inspect the destination's release work
and the waiting frame's `ownersLive`. If a premise already excludes the
alias or the destination remains free of release work, this example
does not justify extending the comparison.

On `c9105e83b`, [proof run 48999029298](https://github.com/Ming-Research/Whitefoot/actions/runs/48999029298/job/150711032840)
failed only the preservation assertion for the same enum. The stack agreed
before the write, both cover searches succeeded and the waiting frame
failed at function 0 node 2. Its values still fit with the destination
exempted. The destination now held release work. Checking ownership without
the pending destination succeeded, and restoring the original variant
recovered agreement on ownership with that destination. Passing the other
enum kept agreement. Both runs realized every step through exit and the
running frame's row checks passed.

#### Selecting a destination and protecting it (#1082)

Can a copied update break agreement even before any callee write? At a
join let the running reference select a local word variant on the branch
taken and the caller's enum on the other. Change only the destination
in the call control to the field in the caller. Leave the read, argument,
return and all written paths alone. Require that the actual selection
still names the local word, the other field holds release work, the
original run is clean and the altered run realizes every step through
exit. A failed premise, or agreement of the older caller with the new
destination pending, rules out this witness.

Compare candidate restrictions on the same inputs. Contrast the graph
order of [FN-10], absence of prepared references at suspension, and
protection of prepared references against a write above an element or
over its range base. Insert a read-only call before transfer to distinguish
the last two. For [EFF-5], compare separating the update target from
the substituted writes in the graph with separating the destination
from the callee's entry writes on the stack. Compare passing a writer
and a reader of the same enum. Reject a candidate if it misses its
counterexample or excludes the immediate handoff, the disjoint writer,
the same-enum reader or an accepted run in `acceptedRuns`. Test the
destination against actual selection separately. These comparisons test
necessary conditions for a proof, not their sufficiency.

On `880d00802`, [proof run 49000253050](https://github.com/Ming-Research/Whitefoot/actions/runs/49000253050/job/150715018073)
failed only the assertion of agreement for `otherDestination`. Before the
update the stack agreed. The step made no external write. The actual
selection and the copied value still agreed, but the destination differed
from the selection and held release work. With that destination added,
function 0 node 2 failed. Both executions passed `runPremises`. The
unchanged `joinedDestination` also passed `cleanRun`. A destination from
any static alternative, as in `controlMatches`, is insufficient for a copy.
Only a consuming update has a marked take in `accessMatches`.

All comparison guards on that run passed. The table gives the predicates
that would exclude each execution. The graph checks are `tailCallsTransfer`
and `targetApart`. The next three are observations on adjacent frames
in `reservationChecks`. Selection compares the copied destination with
the actual path in `selectedDestination`.

| Execution | Handoff order | Static update conflict | Prepared reference | Unprotected reference | Destination conflict | Wrong selection |
| --- | --- | --- | --- | --- | --- | --- |
| `lostSame`, `lostNext`, `keptSlot` | yes | no | yes | yes | no | — |
| `interveningRead` | yes | no | yes | no | no | — |
| `argAtReturn` | yes | no | no | no | no | — |
| `coveredDestination` | no | yes | no | no | yes | — |
| `joinedDestination` | no | no | no | no | no | no |
| `otherDestination` | no | no | no | no | no | yes |

The five checks common to the executions also admitted `handedOff`,
`siblingDestination`, `readDestination`, `updateWithWrite`, `waitingUpdate`,
`createBelowCaller` and all of `acceptedRuns`. Both reads had clean runs.
The fixtures record the exact failing suffix together with the condition
that distinguishes it. Once the shared checks change, the negative tests
should require failure at the originating call or graph check. Keeping
the execution probes independent of admission distinguishes that change
from a machine that no longer exercises the fault.

#### Consequences for the proof (#1082)

* [FN-10] already orders capture, ordinary releases and handoff. Checking
  that the activation left by a suspending call has no prepared reference
  expresses just the consequence needed here. It permits `argAtReturn`
  to keep testing the separate release premise. Reusing the full graph
  check also rules that case out and needs a proof about which activation
  holds the temporaries. The private `Ready` invariant in
  `OwnProofs/ReleaseOwners.lean` has that information, but `valid_reached`
  requires `ReachableFrames`, downstream of these obligations. Protecting
  prepared references like holders would admit the intervening reader.
  That extra generality serves no lowering of [FN-10] and requires carrying
  targets and range bases through every change of the callee's write set.
  Checking either condition only on waiting frames would leave the
  obligation to establish it at the original call unsupported.
* [EFF-5] supplies a static comparison of the first argument of an update
  with substituted writes. The model already records these with
  `writesFromRows`. Use the existing overlap judgment, retaining the
  separate consumed-argument comparison. An actual-address comparison
  alone would miss unresolved alternatives. For [OP-12] also match the
  copied argument and destination to the selected place, as the reference
  arguments already do at the end of the row. Leave marked takes intact.
  The separation needed later is between a pending update and the possible
  writes of the frame above, including prepared writes. Carry it on the
  adjacent pair. An ordinary call can return into an entire primitive
  binding, so the blanket destination check in the probe is too broad
  as a general rule. The caller must still show such a binding never holds
  release work. The comparison does not establish that proof.
* `OwnProofs/RowNext.lean` now proves `gotoStepAgrees_of_obligations`
  from waiting-frame preservation. Use its transfer lemmas directly.
  Likewise `OwnProofs/RowCreate.lean` uses both waiting obligations.
  Its `installed_at` uses `at_creation` and takes `ReachableWellFormed`
  to obtain freshness of the object from the count before the row.
  Take that open statement as an explicit implication hypothesis when
  reusing this proof. The other inputs, including `passedRefsOutside`,
  come from the creation step and the running frame's row obligation.
  A separate argument must show older frames cannot select the running
  activation's handle binding. Being outside one's own activation alone
  gives no such order on the stack.

The comparisons exercise the decidable program premises and the recorded
steps of these single-strand programs. The new witnesses have no proved
queries, captured symbols or creations. The fixture table in
`Fixtures/Lowering.lean` uses identity slots or addition modulo capacity
(bounded and injective below capacity), no segment extents and disjoint
primitive and handle types. The guards do not prove the quantified
`RealizesProgram` proposition or either general preservation statement.

On `d9176f598`, [proof and static run 49000869459](https://github.com/Ming-Research/Whitefoot/actions/runs/49000869459)
passed with the failing suffix and the selection mismatch checked together
for the untaken branch. The shared definitions were unchanged. This checks
reproduction of the counterexamples and the comparisons above.

#### Selected call conditions and proof interfaces (#1082)

The [comparison after merging the release-walk proof](https://github.com/Ming-Research/Whitefoot/actions/runs/49001321161)
also passed at `752471cb4`. The examples above describe the uncorrected
conditions. The [regression run](https://github.com/Ming-Research/Whitefoot/actions/runs/49007222283/job/150737562085)
at `1542020e3` showed the old model missing the failures at suspension,
in the substituted row, in the waiting pair and at the actual update.
The common checks now implement the following choices.

* A row that suspends its activation for a call or update leaves no
  reference in that activation's self-tail argument temporaries. Inspect
  the store after the row so both placements of the prepare are covered.
  Test the same property on the waiting activation in each adjacent pair.
  It excludes `keptSlot` and `interveningRead` too. Both suspend before
  the handoff even though their writes cause no loss of fit. Preserve
  ordinary entry references, including unused parameters, and owned
  temporaries. Keep the full graph order in the release premises.
* For a copying update compare the first operand against each substituted
  write by the ordinary overlap judgment at the event. Keep the existing
  comparison for consumption. [OP-12] locates the update when the first
  argument is evaluated. The ordinary assignment rule [SET-1] still
  evaluates its target after its right-hand side. In the realized row,
  use one check of the selection and the saved destination, the first
  operand's access and the value passed. A search for any read of the
  selected place would let another argument supply the witness.
* Pass the destination saved in the upper frame to the waiting relation.
  Carry separation from the possible writes of that frame, including
  writes through prepared arguments. Use the actual saved place throughout.
  Resolving the caller's target again in the changed store can give a
  different place. Ordinary returns to a whole primitive binding of the
  waiting activation need only the existing no-release guarantee. At
  an update even a primitive target undergoes the full comparison.
  Check the pair independently of program admission, so rejecting the
  graph cannot mask an omitted protection in the invariant.

In `OwnProofs/Interface.lean`, compute `writeEntryPlaces` once per frame
of the pair, and once more for its structural entries. Check coverage,
liveness and destination separation together for each upper write, and
coverage and reference protection for each structural one. Keep the call witness, resume
state lookup and absence of prepared references outside that traversal.
The upper list can be empty, as in `interveningRead`. Keep each clause
testable on its own, as in `Fixtures/OwnershipCounterexamples.lean`.

`WaitingView` fixes the waiting activation, its row
selections and those of its structural entries, live bindings, valid references with their targets and bases,
and the protected destinations in the callee's ordered list `Frame.dests`.
`updateMatches` requires an OP-12 update to have exactly one destination.
If every new write is covered by some old write, and every new structural
write by some old structural one, all the checks carry over. By
`ov_covers_iff` and `ov_covers_trans` in `OwnProofs/Overlap.lean`, a
descendant has the same root and inherits coverage. If it were a strict
prefix of a target, its ancestor would be one too (`machineRel` in
`Interface/Relations.lean`). Coverage of a range base also propagates
back to the ancestor, even for an empty range. `ov_apart_of_covers`
preserves separation from each fixed destination. `WaitingView.allows_of_cover`
handles one write and `allowsStructural_of_cover` one structural write.
`WritesNarrow.keeps`, `WritesNarrow.keepsStructural` and `WritesNarrow.apart` lift
these checks and strict separation respectively to lists. Establishing
that a particular step narrows the writes still belongs to #1144.

#### Shared return point and individual writes (#1082)

Can an ordinary call write a whole primitive binding and return to it,
while an update of the same binding must exclude that write? Compare
two branches calling the same function and resuming at the same point
with destination `x`. The ordinary call passes a literal and a reference
to `x`. The update copies `x` and passes a reference to `y`. Change just
that reference and the corresponding substituted write to `x` in the
negative case. Check the actual event before the push and separation
from the saved destination at entry and after the callee writes. A
blanket separation requirement fails if the ordinary branch can pass
every premise with overlapping writes. Inferring the call kind from the
callee, resume point and destination fails if these coincide on both
branches. Test the waiting condition independently of graph admission.

For [OP-12] and [EFF-5], compare copying field zero of a `Pair` while
the callee writes field one with adding a second write to field zero
through the same argument. The first must pass and only the latter must
fail the call comparison. A failure of another premise would leave the
example inconclusive. These cases distinguish comparing every substituted
path from comparing just the first write or just the roots.

At `927165d1a` the [proof check](https://github.com/Ming-Research/Whitefoot/actions/runs/49005929934/job/150733389192)
failed only the two assertions that expected `refArgsApart` to fail.
Both negative examples passed the executable program premises and
realization checks. The comparison with every write (`targetApart`)
rejected both. Copying field zero while writing just field one passed
that comparison and the run checks. The two branches of `mixedDestination`
with the update writing `y` both passed `runPremises` and `cleanRun`.
`mixedReservation` checked entry and the state after the first write.
Both calls resumed at node 4, called function 1 and saved the whole
binding `x`. The ordinary call wrote `x`, the update wrote `y`, and
changing the update to write `x` produced overlap at both observations.

Use the actual last event at the caller's point **before** the push.
`applyControl` in `Interpreter.lean` replaces that point with the resume point.
The search in `waitsHeld` can establish a possible edge, but cannot
recover which event ran. Separate the guarantees as follows.

* In the unannotated pair, require separation for every destination
  except a whole primitive own binding of the waiting activation. Decide
  this shape from the saved place and the caller's declaration alone.
  `ownersLive` still checks the saved place for release work.
* For an actual update, additionally establish strict separation of the
  saved destination from every upper write at the push, even for that
  primitive shape. Keep the implication for this event available to
  callers of the entry proof. Use the same per-write predicate with the
  whole saved destination as its argument.
* Prove preservation for **any** fixed destination already separated
  from the old writes. Each new write is below an old one, so separation
  propagates as long as the pair remains on the stack. The proof starts
  at the actual update step and composes that implication along the
  execution. It needs neither a call kind recorded on the machine nor
  a choice of predecessor at resumption. The shape condition alone
  would lose the guarantee for primitive updates.

#### Related call proofs and the stack order (#1082)

Two parallel implementations exercise the same call boundary. In #930
the [loop-cover comparison](https://github.com/Ming-Research/Whitefoot/actions/runs/48999746639)
at `1ad2c5f24` let a field's parent receive the result. The
[proof run](https://github.com/Ming-Research/Whitefoot/actions/runs/49003153063)
at `81d9716fe` passed with destination equality. In #1113, changing
only the first read after a rebinding still passed realization in the
[comparison](https://github.com/Ming-Research/Whitefoot/actions/runs/49002022608)
at `3e691ed0b`. The [proof run](https://github.com/Ming-Research/Whitefoot/actions/runs/49002658633)
at `ca2335bb7` passed with `updateMatches`. It locates the read by
skipping the accesses of earlier events and those resolving the target.
It also checks the old value and destination. Neither change was in
`10120efcc`. The common implementation uses `updateMatches` and keeps
both sets of regression cases. The production comparisons and direct
observations of suspension, saved places and possible writes replace
the exploratory `targetApart` and `reservationChecks`. The latter's
blanket comparison would also exclude the ordinary branch above.

`UpdatePush` ties the last event to the original node, successful row,
call control and pushed destination. `UpdatePush.selected` gets the
actual selection from realization. `updateEntryApart_of_selections`
uses the comparisons at that event. For a copy, `copyTargetApart`
compares the target with each substituted write. For a consumption,
`argumentsApart` compares the target with the original reference
argument. `UpdatePush.writeSelections` asks the call proof for the
selections and soundness of that comparison. For a consumption it
also asks for the argument's concrete target covering the write.
`ov_apart_of_covers` then gives separation from the write.
`UpdateEntryApart` remains open until that input is supplied.
`WaitingDestApart` carries the conclusion between the same two
activations across a step.

In `OwnershipTesting.lean`, `consumingField` consumes through `p` and
writes only `q.0`. The oracle answers that `p` is apart from `q`. For different
reference roots, `judge` asks about the complete paths and `ProvesHolds`
only constrains positive answers. The [proof run at
`67a9abf84`](https://github.com/Ming-Research/Whitefoot/actions/runs/49010850643/job/150749480515)
failed when the selection proof asked for `p` apart from `q.0`.
`consumingSelections` checks both static comparisons and the concrete
write at the actual call. With #1236's `apartGround`, the
[proof job on `533585e9a`](https://github.com/Ming-Research/Whitefoot/actions/runs/49706106278/job/153115044195)
failed the old clean-run expectation. The enclosing row covers only
`q.0`, so its caller did not compare all of `q` with `p`. The original
input must report exactly that missing ground at both running nodes.
`consumingFieldWithRead` adds a read of `q` on return and the corresponding
entry. Both inputs must give the same three comparisons at the update.

For #1146, `WaitingStackOrder` states the fact at each cut of a reached stack into a prefix,
a frame and its older callers. Each older activation differs from the
frame's. References stored in older bindings, including entry copies and
range bases even for empty ranges, cannot name the frame's activation.
The destinations saved in that frame and in older frames cannot name it
either. The machine stores a caller's return position in the frame it
pushes (`Interpreter.lean`, `applyControl`). A destination saved in a
younger frame may therefore name this activation. The statement covers the case
for the store after a successful running row, before control installs a
result. Only the previously saved destinations are subject to this
condition. The row's new destination can be local.

The call proof at `81d9716fe` has private `StoreBelow`, `EarlierRefs`,
`StackBelow` and `SavedBy` in `OwnProofs/CallSteps.lean`. If merged,
factor out the needed conclusions for #1146. A witness of which call
saved a destination still needs a proof about the destination's root.
Do not require the frame invariant on every reachable machine to obtain
this fact. For #1144 retain the original stack and valuation, adding
the pending destination to the suffix. For #1145 take that agreement
after the row as input and remove only the creation's own destination
after the two writes, as `createKeepsSuspended` does. These are proof
obligations internal to L4.

### A segment selected after a loop summary (#1083)

Can a call pass a segment through a loop-carried reference and lose the
cover of a later write? `boundedIn` refuses a segment in the known path.
For a cover, `Loc.boundedAt` tests the anchor. The segment added to the
suffix by `resolve` is still evaluated by `resolvePlace` at the call.
Before #1083, `LawfulCells` bounded each successful extent independently. REF-4 and
OP-4 of the draft select elements between the boundaries of the run.

Keep the code and actual arguments fixed. Let the loop choose between
two runs held by one owner. Pass segment zero of the selected run and
write twice to element zero of the passed range, in separate rows.
Compare two tables with identity slot maps. On a run of two elements
both start with boundaries 0, 1, 2. One keeps them, the other moves
the middle boundary to zero when the first element becomes one.
Even the latter splits the run into disjoint intervals in each store.

Check the cell laws, the program premises, the cover at the call,
realization throughout the run, the stack and the trace. At both writes
check the same external slot against the actual calling node in the
store before the write. Reject this instance if either run misses a
premise, the first write lacks a witness, the fixed boundaries lose
the witness, or the moving boundaries keep it. This tests the Lean
interface. The draft gives no operation to edit a boundary by storing
an element.

On `0a4c87b18`, [run 48998560571](https://github.com/Ming-Research/Whitefoot/actions/runs/48998560571)
failed only at the assertion that both writes had a witness with moving
boundaries. The pair was `(true, false)`. With fixed boundaries it was
`(true, true)`. In `SegmentCall` in `proof/Fixtures/OwnershipTesting.lean`,
Lean proved both tables meet `LawfulCells`. With each table the program
passed the static premises and the loop summary was a cover. The run
exited with status zero, recorded its trace, had no race and had no
findings from the step, frame or release checks. The program has one
strand, no creations, no symbol bindings and no proved queries. As with
the other probes these are executable checks of the runs. The fixture
does not prove the universally quantified `RealizesProgram`.

The only calling node passes one range, selected through the cursor.
The ordinary fixture lowering has no segment selector. Its replacement
row at the call reads the cursor and passes the same single slot in
both runs, checked by `callArgsMatch`. The callee keeps that slot.
The caller's path, evaluated again for the second write, selects the
empty interval in the moving table. This qualifies the earlier statement
about `pastLen` excluding segment steps. It excludes one in an exact
location or anchor, and leaves the suffix of a cover unchecked.

Compare two corrections on these inputs. Test whether checking for a
segment in the suffix as well would exclude the stable control. Test
the alternative law that changing one slot or any part of it by
`Owned.setAt`, including making a hole, preserves each extent.
Reject the law if the moving table meets it or the fixed table fails
it. A law about one value at a time, even disjointness of all segments
in it, cannot distinguish these two tables. OP-13 builds the boundaries
from the list of lengths, and REF-4 selects between them.

On `8ef83b922`, [run 49000407817](https://github.com/Ming-Research/Whitefoot/actions/runs/49000407817)
passed. At the same call, `SegmentCall.bounds` gave `(true, false)` for
each table. Excluding a segment in the suffix loses both calls, including
the one with fixed boundaries. This compares the bound at the argument.
It does not change the checker. Lean proved `SegmentCall.Stable` for the
fixed table over all replacements and removals, and refuted it for the
other table by the first replacement in the run. The negative test
retains the missing second witness to identify the failure this law
excludes. The requirement on the fixed table is still both witnesses.

The segmented type clause of `LawfulCells` now requires the law.
For each successful `Owned.setAt`
on `Layout.slots :: j :: rest`, every index must give the same
`segmentExtent` before and after the edit, including an absent result.
`Store.put` uses this operation for replacement and removal below a
root. The law allows a take to leave a hole even if the resulting run
temporarily fails `windowShaped`. It permits replacing the entire run
with one having different boundaries. Requiring equal extents for all
runs with equal lengths would lose that distinction.

On `50346a0fb`, [run 49004983816](https://github.com/Ming-Research/Whitefoot/actions/runs/49004983816)
failed at the assertion `¬ LawfulCells (table true)`. The proof that both
tables met the old premise reduced the goal to `False`.
On `f8a7f7d8c`, [run 49005589816](https://github.com/Ming-Research/Whitefoot/actions/runs/49005589816)
passed proof and static. `SegmentCall.extentBound` proves the original
bound for both tables independently. `fixedLawful` proves the shared
premise for the fixed table, and the call still covers both writes.
`movingNotLawful` applies `LawfulCells.segmentExtent_setAt` to the first
replacement, from `[0, 0]` to `[1, 0]`. Segment zero changes from
`[0, 1)` to `[0, 0)`, excluding that table. The same run still exhibits
the missing second witness. Part L3 owes the new clause once for the
type table supplied to `RealizesProgram`.

The model libraries passed `StandardAxioms`. For the separate fixture
library, [the proof job](https://github.com/Ming-Research/Whitefoot/actions/runs/49005589816/job/150732295521)
reported the transitive dependencies with `#print axioms`. `lenFromFirst`
used only `propext` and `lenKept` also used `Quot.sound`. `extentBound`,
`fixedLawful` and `movingNotLawful` used those two and `Classical.choice`.

This comparison isolates one missing fact about a selector. To lift it
to a call whose written paths are selected again before each write, a
proof would have to establish which edits can reach each base. For a chosen path through slots, keep the binding and the descriptor
reads of the path to the selected slot. An edit inside the slot uses the
cell law at a segment step. An edit replacing an ancestor needs a covering
entry for the ancestor itself. A descriptor word beside a slot can affect
its selection despite their disjoint machine paths. Prove its preservation
or coverage of its base, including for the length write paired with the
last-slot consumption in `evAccesses` for `pop`. Neither disjointness of
the leaves nor `CapturesKept` proves this. Recover a successful selection
from `effectCover` or the shared proof in `OwnProofs/Cover.lean`.
`selPlaces_entry` in `OwnProofs/Overlap.lean` and `heldRowPlaces_target`
in `OwnProofs/Interface.lean` go from that selection to a held target. The converse for
arbitrary paths would apply a field step to a range, which `selStep`
does not do.

### Which store selects a call's written places? (#1148)

Can the cover of one call be kept while the store changes, from the
present premises? `CallAliasing` selects the caller's written path again
in the store before each write. Compare, for one call that passes a ring
and its slot `w[0]`, the ways a callee could change a descriptor word
`selStep` reads for that slot. A realized run that changes the word while
every program and step check passes would reject a preservation lemma
stated over the places a call declares written.

What a selection reads, from `rootSel` and `selStep` in `Places.lean`: the
binding of a reference parameter's entry or of a handle; the binding a
referent step starts from; the `head` and `cap` words of each base a
subscript or a range steps from, and `len` as well for a page, `all` and a
window's part; the whole run and its descriptor at a segment index. A
field, payload or measure step and every step from selected elements read
nothing. So the row's own steps below an argument read nothing, and an
edit strictly inside a slot keeps each word and, by
`LawfulCells.segmentExtent_setAt`, each extent. The reads that can move a
selection are the three words of a base, which are siblings of its slots.

On `42ec68e24`, [run 49017948043](https://github.com/Ming-Research/Whitefoot/actions/runs/49017948043)
passed the check `proof`, which builds the fixtures and fails on a failed
`expectEq` as the runs above did. `DescriptorBeside` in
`proof/Fixtures/OwnershipTesting.lean` holds the instances, each the call
`f(&w, &w[0])` of a ring and its slot. The second row gives
`judgedPremisesHold`, `premisesMissed`, `realizedThroughout` and whether
the frame report is empty.

| Rows of `f` | Result |
| --- | --- |
| `writes(p.field(head))`, `writes(q)` | misses `refArgsApart` |
| `writes(p.measure(head))`, `writes(q)`, the word never written | `(true, [], true, true)` |
| A `pop` through `p`, the row naming the three words and `writes(p.len)` | misses `rowsCover` |
| The same `pop` under `writes(p)` | misses `refArgsApart` |

The second row is the one that bears on the lemma. A `writes` entry on a
descriptor word beside a slot argument meets every premise, because
`stepJudge` separates a measure below `Layout.slots` from a slot step. A
write at that place would move the selection of `w[0]`, so "an edit under
a place the call declares written keeps each written path's selection" is
not a consequence of the places alone. What keeps `CallAliasing` is that
no event writes such a word by itself. In `evAccesses` only `pop` writes
through a measure, and its consumption of `last` needs an entry at or
above the window (third row), which the judgment does not separate from
the slot (fourth row). A field step into the descriptor is not separated
from a slot either (first row).

On that commit two more instances assigned `head` through a field step,
in one frame and in a callee given `&w` alone, while the caller held
`r = &w[0]`. Both gave `(true, [], true, false)`. On `51ad48c23`,
[run 49020393655](https://github.com/Ming-Research/Whitefoot/actions/runs/49020393655)
passed with two controls, each `(true, [], true, true)`: the word assigned
its own value, and the assignment with no reference into the ring. So the
finding needed both the changed word and the held reference. Main has
since added `layoutTyped` to `callsTyped` (item 923's corrections), which
asks a field step for a struct, and these instances were removed. The
first row's expectation now asks only that `refArgsApart` is among the
premises missed, and the check `proof` keeps the four call instances.

So a proof in the current store needs more than the selection lemmas. It
has to carry, for each live call, that no `writes` entry place of the
callee lies at or below a descriptor word of a storage another argument's
entry place lies in the slots of. `rowsApartHeld` does not give it, since
a word and a slot of one storage do not overlap. Deriving it at the call
needs a lemma about `judgeSteps` position by position for paths of one
root, the entries of the caller's own row for paths of two reference
parameters, the bounds of each path in the store the row leaves, and a
second argument for measure entries from the accesses of `pop`. None of
this was proved here. It would be a statement that no write of a live
call lands on a descriptor word, kept by an induction over every kind of
step. Decision `lean-model-leaves-references-to-descriptor-words-out`
records that form as refused for the frame invariant.

The alternative is to state the cover against the store the calling row
left. EFF-5 of the draft gives each index of a substituted path its value
once, at the call. There the premises already give the link with no
descriptor argument:
`controlMatches` names the bound values by `Body.boundNames`, `argsMatch`
gives each reference argument's value as the selection of its path by
`resolveFormation`, `entryArgsMatch` copies it to the entry binding, and
`writesFromRows` gives the written path `e.path.subst p`. A row step acts
alike on the same selection in either frame, including where it fails on
selected elements. A later write is under an entry place by
`WritesUnderRow`, and entry places change only at a self transfer, from
temporaries the row prepared. The owner chose this statement for #1148,
which changed the statement of `CallAliasing` and the search in
`waitingAt`. On main at `0502c09ec` no Lean proof reads `CallAliasing`
yet.

On `72ff903f4`, [run 50495042048](https://github.com/Ming-Research/Whitefoot/actions/runs/50495042048)
passed the check `proof` with `OwnProofs/CallCover.lean`, the restated
statement and its pin. There `waitingAt` searches each write among the
places the call recorded along the run selected at the call. Under both
the fixed and the moving table, `SegmentCall`'s two writes are covered
at the call, while `witnesses true`, the search in the store before the
write, still gives `(true, false)`. The same tree with the search moved
back to the store before the write
([run 50495042401](https://github.com/Ming-Research/Whitefoot/actions/runs/50495042401)
on `77b09b0cc`) failed that expectation alone, the moving table giving
`(true, false)`. So the second witness no longer depends on the
boundaries.

## Realization at the event that selects a place (#1113)

Does a row follow the reference the program selected and enter the
callee the construct table names? The instances in
`proof/Fixtures/OwnershipTesting.lean` run the fixture lowering with
`execRow`. For each changed row, `realizesAt` requires a successful step,
the program premises checked by `premisesHold` and a completed trace
checked by `traceChecks`. A missing result fails the comparison.

On the model after #931 and #1084, [proof run 48999189240](https://github.com/Ming-Research/Whitefoot/actions/runs/48999189240)
at `26e3a85a6` gave these results before corrections.

| Instance | Required by the draft | Observed |
| --- | --- | --- |
| `updateAtJoin`, `takeOtherTarget` | [REF-1, OP-12] The taken arm binds r to x. Only x can supply the old value and receive the result. | Both realized the node. The changed row took y, passed its value 2 instead of x's 1 and named y as destination. |
| `skippedCall` | [EXEC-5, GRAM-13] The call enters the callee before resuming. | The row read r and went straight to the successor. It realized the node without reaching the callee. |
| `bindTwice`, `bindLastTwice` | [REF-1] Two bindings of r to x and then y must record x and then y. | The faithful row failed realization. Recording y twice passed. Both left r naming y. |
| `pageAfterRebind` | [REF-4] Page zero captures two elements from y after r changes from x to y. | The row realized the node and held two elements. The length expression in the page clause of `RangeLenIsDifference` gave one from the entry store. |

The range instance already has its regression in
`proof/Fixtures/OwnershipCounterexamples.lean`. Both `sliceAfterRebind`
guards for ends 1 and 2 passed with those lengths and no unrealized step.
The page comparison exercises the expression on a concrete execution.
It does not prove or refute the universal statement under all its premises.

[Proof run 48999648774](https://github.com/Ming-Research/Whitefoot/actions/runs/48999648774)
at `5aa36738d` separated the checks. In `bindingChecks`, the final store
passed `boundRefsHeld` in all three rows. Only the faithful pair failed
`refBindsMatch`. It applied `boundTargets` to the whole node for each
record, so both records were judged against y. Replacing the first write
by a value write removed its record and also passed. The same run admitted
an empty scope exit in place of the call and a jump in place of a copy
update. Checking only jumps or only marked consumptions misses one of
these cases. For the page, resolving the base with the preceding bindings
selected y, the base whose length the machine read, and gave two.

### A copied first operand

Does checking the destination alone tie the first argument to the read
that supplies it [EXEC-5, OP-12]? In `copyAtJoin`, r selects x. The
update reads x (1) through r, reads y (2) as its second operand and
commits to x. Keep the destination and the second argument fixed. A read
of y for the first operand must fail even if the call passes 1. Passing
2 must fail even if the first read was at x.

In [proof run 49000335102](https://github.com/Ming-Research/Whitefoot/actions/runs/49000335102)
at `0a05c473c`, the ordinary row passed. All three `changedCopy` rows
also realized the node, changing the read alone, the value alone or
both. `copiedAtJoin` checked the selected reference, both operand
accesses, the passed values and the destination on the executed rows.
The first read is unmarked, so `accessMatches` allows either joined
location. For a copy, `callArgsMatch` checked the value's shape and
skipped `updateArgMatches`. The second operand shows why the position of
the first read matters when several operands read joined targets.

[Proof run 49001115904](https://github.com/Ming-Research/Whitefoot/actions/runs/49001115904)
at `8dd68d3da` isolated the destination too. In `otherCopyDest`, r still
named x, the first read was at x and passed 1, and the second read was
at y and passed 2. Changing only the destination to y passed realization.
Matching the first read and value alone would still allow that row.

### A binding through a joined reference

The same run compared `bindAtJoin` and `bindOtherAtJoin` [REF-1].
The node binds s through r and then binds s to y. At the first binding,
`firstBindingChoices` checked that r held x and that both x and y passed
`locHolds` for the targets after that event alone. Both rows left s
naming y and passed `boundRefsHeld`. The row recording x then y failed
`refBindsMatch` and realization, while the row recording y twice passed
both. Checking the static targets separately at each event would allow
both rows. The first record must also match the selection through r.

### Correction and results

In `reboundCopy`, s changes from y to x before the update. Both operands
read x. In `staleCopyRead`, only the first read changes to y. Both values
passed are still 1 and the destination is x. `readsAfterRebind` checks
the old and new bindings, the two reads, both values and the destination.
[Proof run 49002022608](https://github.com/Ming-Research/Whitefoot/actions/runs/49002022608)
at `3e691ed0b` accepted that changed row, bringing the total to 17 failed
comparisons. Looking for any read of x would also accept it.

In `Realizes.lean`, `controlMatches` checked a jump or scope exit against
the permitted continuation and `callArgsMatch` let the unmatched case
pass. The latter now requires a call control exactly when the final
event calls a function and resumes. `updateMatches` resolves the target in
the call store and checks the destination against it. A marked take
must already be at that destination and supply the recorded value.
For a copy, the number of earlier events' accesses plus the accesses to
resolve the target gives the position of the required read. The value
remains there at the call because later consuming operands must be apart
from the target (`programArgsApart`).

The former `refBindMatches` checked each record in isolation.
`matchRefRecords` now pairs source records with `nodeCaptures` in order,
leaving the temporary and transfer cases to `transferBindMatches`.
The initial correction used `Ev.captures` for the final store and
looked up the descriptor in the entry store after resolving earlier
bindings. `OwnStatements.lean` and `pageLengths` share `pageBaseLen`.
The fixture checks the machine's base, descriptor read and captured
extent independently.

[Proof run 49002658633](https://github.com/Ming-Research/Whitefoot/actions/runs/49002658633)
at `ca2335bb7` passed. The faithful rows realized their nodes, all changed
rows above failed realization, and `pageLengths` gave (2, 2). Both slice
cases still passed. This checks the page instance after rebinding.
The general statement `RangeLenIsDifference` was open at that revision.

### A descriptor write before formation

In `pageAfterPop`, y has two elements. The node removes the last
element, forms page zero in s and optionally rebinds s to its first
element as a slice. `stalePageAfterPop` retains the removed slot in just
the first capture. `popCaptures` checks the descriptor change, vacant
slot, recorded places, final range and bounds facts. Both rows with a
slice leave the same one-element range in s.

[Proof run 49004876171](https://github.com/Ming-Research/Whitefoot/actions/runs/49004876171)
at `5de606949` reported five failed comparisons. The entry length of two
made the faithful page fail both the record and final-store checks.
With the slice, both final stores passed, but the records of lengths
[1, 1] failed and [2, 1] passed. The page clause also gave two.

`rowStoreBefore` now runs the prefix up to the formation with
`Row.beforeAccess` and `execRow`, using the frame's actual row, reach
and initial store. `nodeCaptures` counts the accesses of preceding
events with `evAccesses`. At this revision `resolvePlace` read both
earlier bindings and descriptor writes from that prefix.
All binders of the same event share its prefix. `boundRefsHeld` reuses
the last capture of each name. `pageBaseLen` uses the same prefix for
the last event. In the creation proof, `Tracked.formation` follows the
resolved static path back to its entry root even when the set of slots
changes. No extra trace record is needed.

[Proof run 49005800832](https://github.com/Ming-Research/Whitefoot/actions/runs/49005800832)
at `996163849` passed. The faithful page and slice both realized their
node. The stale first record failed while its final store still passed.
The shared descriptor lookup gave one.

### Passing a shortened page and reading the selected length

[Proof run 49007975298](https://github.com/Ming-Research/Whitefoot/actions/runs/49007975298)
at `660619be3` reported two failed comparisons in `OwnershipTesting.lean`.

* `passShortPage` passes s immediately after the removal and page
  formation in the same node [OP-10, REF-4, GRAM-13]. The capture and
  final store checks both passed. The argument selected the sole
  remaining slot at the call, yet realization refused the row.
  `argsMatch` checked the actual selection at the call but used the
  entry length of two for the bounded static location. It now checks
  both in the call store. In the creation proof, `origins_at` first
  accounts for the binding records, then uses `Tracked.row` to track
  the store in which the arguments are passed.
* In `joinedPage`, r names x and both x and y have length one.
  `otherPageLen` reads y's length instead. `pageReadFrom` checks the
  read of r, the descriptor access and the write to s, with the same
  base x and slot zero in both results. Both rows passed because
  either static location satisfied `accessMatches` and the resulting
  reference was correct. For each written page step of a binding,
  `pageLenReads` resolves the base at formation and counts the accesses
  through evaluation of the index. `refBindsMatch` requires the read
  at that position to name that base's length [EXEC-5, REF-4].

[Proof run 49009436948](https://github.com/Ming-Research/Whitefoot/actions/runs/49009436948)
at `5bf352427` passed. The call received the shortened page and the
faithful join passed. Reading the other descriptor failed realization.

### Page formation in call arguments

Does the same descriptor check apply to a page formed directly in an
argument [GRAM-13, REF-4]? In `directPageArg`, the binding of s reads
x's length through r. An ordinary call or update then reads a numeric
operand and forms the page again through r. `wrongDirectPageArg` changes
only the second length read to y's. In `tailPageArg`, a self-tail call
passes two window references before forming its last argument through
the joined r. `wrongTailPageArg` changes that length read to y's.
`pageArgumentFrom` checks the actual read position and both lengths of
one. `exactArgument` checks that the argument still selects x's page.

[Proof run 49011730650](https://github.com/Ming-Research/Whitefoot/actions/runs/49011730650)
at `f9767fd42` admitted all three changed rows. The page check visited
only source bindings, and a call has no such binding. The selected page
alone cannot distinguish these executions. `callPageReadsMatch` counts
the preceding events' accesses. `argPageReadsMatch` counts resolution
accesses and the extra read or consumption of each owned place, including
the update's first operand [OP-12]. Both bindings and arguments use
`pageLenReads` to locate the required read and `pageReadsMatch` to
compare its kind and place.

The same run refused `tailPageAfterPop`. The step removes x's last
element through parameter p, then passes page zero of p to s [OP-10,
REF-4, FN-10]. `shortenedTemporary` checks that the length goes from two
to one, the temporary holds just slot zero and the transfer copies that
page to s. The transfer passed separately. `tailArgsHeld` resolved the
argument in the store the call leaves, but `transferBindMatches` checked
the temporary against the entry length of two. It now uses the call
store for the bounds while `formationStore` retains the parameter's
entry target. The transfer itself still checks copies against its input.

The creation proof uses `Tracked.formation` for the temporary. Its
static path must stay under its entry root, so the known prefix must
have no remaining referent step [REF-1, TYPE-7]. In `tailPageWith`,
passing s itself reads only the three reference bindings. Adding a
second referent step to s leaves the fixture machine's selection
unchanged. [Proof run 49012695719](https://github.com/Ming-Research/Whitefoot/actions/runs/49012695719)
at `70e2cf45a` admitted both and repeated the four failures above.

[Proof run 49012698472](https://github.com/Ming-Research/Whitefoot/actions/runs/49012698472)
at `7b342be6c` passed. The three wrong descriptor reads and the extra
referent step failed realization. The faithful calls, the bare reference,
the shortened temporary and its transfer passed.

### Resolved reference arguments

Does passing a captured page to an ordinary call or update reject the
same extra referent step as a self-tail call [REF-1, TYPE-7]? In
`capturedPageArg`, the node binds s to a page before passing s to a
callee with an empty row. With or without the extra step, `exactArgument`
reports that the argument matches the selection after the binding.
For a range held across a loop join, `capturedRangeArg` checks that
the analysis gives cur only covers. Appending the step puts it in a
cover's suffix, leaving the anchor and the selected range unchanged.

[Proof run 49014668867](https://github.com/Ming-Research/Whitefoot/actions/runs/49014668867)
at `4c4900f19` returned `some true` for all three extra steps. Each
execution met the program and trace checks. The range selection survives
the step in `selStep`, and `locHolds` checks a cover's anchor alone.
The callee has no row entry to substitute for this argument.

`argsMatch` and the temporary clause of `transferBindMatches` now share
`argLocHolds`. After resolution replaces the leading referent step, it
checks that neither the known path nor a cover's suffix contains another
one, then checks the location and bounds as before.
[Proof run 49015154058](https://github.com/Ming-Research/Whitefoot/actions/runs/49015154058)
at `52e46fe07` passed. The three extra steps gave `some false` and the
bare arguments passed, including the self-tail control.

### Combining the range proof and the formation store

The proof of `RangeLenIsDifference` in #1078 needs the selections of
earlier source bindings in order. In `coveredWrites` a changed row may
write a shorter range, use it again and restore the correct final
binding. The source still requests the two elements it originally
selected. In `pageAfterPop` the descriptor itself changes before the
binding. Reading the entry descriptor would give the wrong length.

`capturesThrough` advances the static state and access count together.
Each event uses the preceding source captures for reference substitution
and the executed prefix for descriptors. `resolveFormation` checks each
re-slice against that selection, even if its result is overwritten
(`sliceAfterShortening`). The record and final store checks share these
captures. `pageBaseLen` returns both the base and its length from the
prefix before the final event. In `OwnProofs/RangeLength.lean`,
`last_reference` identifies the corresponding capture and `page_length`
derives the REF-4 extent from the descriptor at that base.

[Proof run 49016440569](https://github.com/Ming-Research/Whitefoot/actions/runs/49016440569)
at `9fc20608a` checked both clauses of `RangeLenIsDifference` with
these captures. The rebinding case gave two elements and the page
after removal gave one. The changed writes in `coveredWrites` failed
realization despite the restored final binding. In `sliceArgumentChecks`,
ordinary calls, updates and self-tail calls all admitted the one-element
slice and rejected the two-element request after shortening.

## The shared lemmas

`OwnProofs/NodeAcceptance.lean` (#933) gives block G and the other blocks
`node_not_rejected` and `event_not_rejected`. Both take `accepted` and a
successful `nodeAt?` lookup, which `nodeAt?_some` unpacks. The first gives
an empty rejection list for the node's event fold from the recorded entry
state. The second gives it for one event after any prefix, in the state
that prefix leaves. Use the empty prefix for the first event and the
prefix `dropLast` for the last, as in `stateBeforeLast`. Neither needs
`FramesAgree`. For a single pass, `runPass_node_not_rejected` needs only
empty pass rejections and the entry and node lookups.

`OwnProofs/Store.lean`: what a whole-root write (`Store.setRoot`), the
beginning of an activation and a row's execution (`own_execRow_extends`,
`own_execRow_finishes` with `RowFinishes`) do;
part L7's `RelProofs.lean` has the reads (`rel_get?_owned`,
`rel_get?_of_root`, `rel_placeExists_of_get`). `OwnProofs/Common.lean`: the
induction over a run (`reaches_invariant`), the controls a realized step ends
with, the parts of a realized step (`stepRealizes_ok`), the step clause at a
running frame (`realizes_at`), the analysis's state at a node
(`Realized.stateAt_of`, `Realized.ins_of_stateAt`, `Realized.outAt_of`), the
parts of what a step leaves (`stepLeaves_parts`), the conjunct on captured
symbols (`capturesKept_of_realizes`), and the valuations equal on a place's
symbols, under which it selects (`concretize_congr`), is bounded
(`boundedIn_holds_congr`) and holds a reference (`locHolds_congr`) alike.
`OwnProofs/Interface.lean`, after the invariant: a frame agrees alike under
two valuations equal on the state's `heldSyms` (`frameAgrees_congr_val`), so
across a step under the two machines' valuations
(`frameAgrees_of_capturesKept`); and a frame's agreement, what a waiting frame
holds and the waiting frames' agreement depend on a machine only through its
store, its trace and the frames' valuations (`Realized.frameAgreesAt_valuedAt`,
`waitsHeldAt_valuedAt`, `suspendedAgree_valuedAt`), which carry the statements
concluded under `Realized.valuedAt` to the next machine.

`OwnProofs/RowNext.lean` (#920), for block D's steps to a node of the
function and creations: what a row's events, claims and `Machine.afterRow`
leave of the store, the record, the strands and the counts; that no strand of
a realized run redirects a place (`NoRedirect`, `reached_noRedirect`), so a
creation's handle lands on its node's binding; at a step from a realized
machine, its one strand (`stepFrom_strands`) and its row step
(`rowStep_of_stepFrom`); the machine after a `goto` and after a shared
creation (`goto_machine`, `create_machine`) with its store, trace, record and
strand (`goto_after`, `create_after`); the analysis's state at the running
frame (`stateAt_running`); that a waiting frame's agreement and what it holds
do not change when the frame above moves within its function
(`stackRootTy_point`, `waitsHeldAt_point`, `suspendedAgree_point`); and the
frames' agreement carried from `Realized.valuedAt` to the next machine
(`frameAgreesAt_of_valued`, `suspendedAgree_after`).

## Header identities of rebound references (#1149)

Question: how does the model give a loop head's rebound index values the
opaque identities REF-1 states, and what replaces `CapturesKept` so that the
runs `recaptured` and `staleAlias` stop being left out by a false premise?
This section records what was read, the trial builds and the design they
support. The trial builds were exploratory: no criterion was written before
them, and each conclusion is limited to what its run shows. They were taken
back; what the work merged is the last subsection.

### What the model lacked

REF-1's loop-header lines say that a description is "the finite set of
entering static path shapes with opaque captured offsets", that "an incoming
static shape already present in the entering set keeps that set", and that
"each potentially rebound index, page index or range endpoint has a finite
opaque identity distinguished by loop, holder, path and endpoint". The model's
join (`contribute`) carries the coverage marks of both lines
(`825c18b1275706f1`, `a594dfbe717ecef5`) and models neither: a head's
description keeps the symbol of the formation that entered it, so

- two alternatives of one shape that differ only in symbols (`values[0..4]`
  and `values[1..3]`) become a cover, where REF-1 keeps the one shape, and
- a formation in the body reads again a symbol the head's description still
  names, which is what makes `CapturesKept` false of `recaptured` and
  `staleAlias` (the table of block E's corrections above).

The compiler has the identities: `CaptureId::LoopHeader { loop_id, holder,
path, position }` with an opaque term (`compiler/src/semantic/places.rs`),
`ResolvedPlace::loop_carried` replacing every index, page index and range
endpoint, given at a head only to "a holder whose source body may rebind it"
(`enter_loop_header` in `compiler/src/semantic/check/references.rs`), where
the holders are those a `set` that can reach the loop's next header targets
(`continuing_reference_rebindings` in
`compiler/src/semantic/check/control/loops.rs`). This was read, not run.

No sentence of the draft was found wrong: the model deviated, not the rule.

### Trial builds

Each is a commit of the work's branch, taken back by 006a39049 and cdae3807d,
and a run of the check `proof`; every run failed, as a trial with unproved
lemmas or unchanged fixtures must.

| Commit | What it holds | Run | What the run shows |
| --- | --- | --- | --- |
| f44084ae8 | `Sym` as an inductive type, a source occurrence or a header identity, in place of `abbrev Sym := Nat` | 49542153767 | every error is under `Fixtures/`; the library `Whitefoot`, which the fixtures import, and all its proofs build unchanged |
| 29cabb64b | the identities in the join (`Loc.atHeader`, `reboundAt`, `enterHolders`, `addBack`), five lemmas of `OwnProofs/Joins.lean` and `OwnProofs/Resolution.lean` left unproved, a harness that values the identities on arrival, a probe `Fixtures/HeaderProbe.lean` | 49544695680 | only the declarations depending on the unproved lemmas were listed |
| 547eed975 | the same, the axiom check printing one count | 49545682950 | 48 declarations depend on the five unproved lemmas; the probe's five lines below |
| 06ea13d7b, 01c56b83d, 6e7b4c9e9 | the same, with shorter summary lines and the fixtures' remaining valuations typed | 49547416240, 49591011542, 49592224675 | the complete list of fixture guards that change, below |

The probe (run 49545682950):

- every transcribed conformance case keeps its recorded verdict and every
  accepted case's run is clean (`disagreeing = []`, `unclean = 0`);
- `recaptured` is accepted and its run is clean, exit 0; at head 6 `r` is
  `y` or `x[ι]` with `ι` the identity of loop 6, holder `r`, a path of one
  step, endpoint 0;
- `staleAlias` is rejected with REF-2 at node 11, the read through `q`;
- the same program with the read before the write is accepted and its run is
  clean, exit 0.

The fixture guards whose expectation changes, all of them (runs 49591011542
and 49592224675): in `OwnershipCounterexamples.lean` lines 299, 300
(`rangeThroughCover`), 313, 316 (`rangeOutsideCover`), 2517
(`recaptureLoop 200`), 3631, 3632 (`resliced`), 3807 to 3810 (`recaptured`),
3936, 3937, 3939 to 3943 (`staleAlias`), 4226, 4233 (`coveredElement`), 5324,
5329 (`staleTarget`), 5873 to 5883 (`sliceAfterShortening`), 5923 to 5926
(`coveredWrites`), 5993 to 5998 (`sliceArgument`); in `OwnershipTesting.lean`
lines 681 (`rangeCall`), 695 (`changedRanges`), 2038, 2041
(`capturedRangeArg`). `OwnershipHeaderTesting.lean` has none. Three causes:

1. `recaptured`, `staleAlias` and `recaptureLoop 200` are the runs the item
   is about: the first and third now run clean with no moved symbol, the
   second is rejected.
2. A fixture that built a cover from two alternatives differing only in
   symbols now has one path with identities, so `coveredAt` is false and a
   check that read the cover reads a path (`rangeThroughCover`,
   `rangeOutsideCover`, `coveredElement`, `staleTarget`,
   `sliceAfterShortening`, `coveredWrites`, `sliceArgument`, `rangeCall`,
   `changedRanges`, `capturedRangeArg`). A fixture that is to exercise a cover
   must make the shapes differ: the plan changes one formation of each such
   program (a rebinding through the variable itself, `cur = &cur^[1..3]` for
   `cur = &values[1..3]`, which leaves the run's values as they are) and keeps
   every guard's text and expected value, so that no expectation is taken from
   the changed model's output.
3. A re-slice through a head's path asks its bound of a place that names the
   identities (`leLen hi a[ι0..ι1]`), which the fixture's `facts`, written
   over the entering symbols, do not answer (`resliced`, and part of cause 2):
   the formation is rejected in the first round, binds nothing, and the
   summary settles with the rejection. The facts are restated over the
   identities; `rangeRejection` needs no change. Parts L8 and L9 will meet the
   same: a question at a re-slice may name a head's identities.

### The design the builds support

- Symbols: `Sym` is a source occurrence `at n` or
  `header loop holder root path endpoint`, where `path` is the kinds of the
  steps from the root down to the selector's own step (a new `StepTag`) and
  `endpoint` is 0, or 1 for a range's upper end. Keying by the step kinds
  makes the conversion commute with taking a prefix, which the cover of a
  common prefix needs, and makes it idempotent. A number encoding was set
  aside: the type states the key, and the library builds unchanged with it.
- Two readings of the key. REF-1 says an identity is "distinguished by loop,
  holder, path and endpoint". The plan reads "path" as the path from the root
  down to the selector, so one position has one identity across a holder's
  alternatives and two indices of one path have two. The compiler keys an
  identity by the ordinal of the alternative in the holder's list of paths
  and a count of the captured values along it (`ResolvedPlace::loop_carried`,
  `compiler/src/semantic/places.rs`; its callers in
  `compiler/src/semantic/check/references.rs` pass `enumerate`'s index), and
  its join compares prefix steps by equality. The two agree while a holder
  has one alternative. With several, the compiler's identities of
  `x[i].a` and `x[j].b` differ when their ordinals do, and their cover is
  `x.**` where the plan's is `x[ι].**`. Both are sound; they can differ on a
  program, none of which was constructed, and no transcribed conformance case
  tells them apart (run 49545682950). The sentence does not say which is
  meant, and under the compiler's reading it lacks the count along the path:
  the plan asks the owner (`identity_reading`).
- Rebound holders: `reboundAt b h` is the reference variables bound by an
  event (`formRef`, `formRange`, `selectRef`) of a node from which a backedge
  of `h` is reached inside the loop, the model's reading of "a structurally
  continuing body path may rebind" and the compiler's.
- The join: `Loc.atHeader h g` replaces every symbol of a location's known
  prefix by the identity of its position and turns a cover into the head's
  own (`asOwn`'s case). The trial converted inside `enterHolders` and
  `addBack`, which changed four functions' arguments and broke five lemmas.
  The plan converts in a pass of its own over a state's holders, applied to
  the entering holders before `enterHolders` and to each backedge's state
  before `headerHolders`: the verdicts are the same by unfolding
  (`enterHolders` seeds each holder with its own targets, `addBack` reads the
  back state's holder of the same name), the join's functions and their
  lemmas stay as they are, and the conversion is proved once. This structure
  was read, not built.
- The premise: a step that brings the first frame of a strand to a node, or
  leaves a frame waiting on the call it made, relates the valuations before
  and after it holder by holder. For a holder valid at the node that the node,
  a loop head, may rebind: if any valuation makes the head's description
  select what the binding holds, the new one does. For every other valid
  holder: each symbol its description names keeps its value. A frame waiting
  before and after keeps every symbol, as now. `EdgeKeepsAgreement` takes the
  two valuations and this relation, and the lemma that carried agreement
  across a step by equal symbols (`frameAgrees_of_capturesKept`) becomes an
  implication at the reached machine's store.
- Why it is sound: for a rebound holder the edge's proof exhibits the
  valuation that gives each identity the value the delivered alternative's
  selector at that position has; under it the converted location selects what
  the delivered one selected (`selStep`, `Loc.boundedAt` and `locSelects` read
  a symbol only through its own step), and `contribute_has`, `fold_has` and
  `stable_holds` carry the witness into the head's description as they do
  now, for any valuation. `Retains` is restated over the conversion.
- Set aside: a premise that states each identity's value from the edge taken
  (it implies the one above, names the leaving state and the edge, and gives
  no theorem more); an existential valuation inside `frameAgrees` (every
  block's proofs follow, the ground decision
  captured-symbols-are-kept-by-a-premise already gave against a recorded
  valuation).

### Open after this research

- The compiler's verdict on the source form of `staleAlias` was not run: the
  rejection is inferred from the code read above. No conformance case has
  the form (the nearest are `eff5-pos-loop-rebound-index-disjoint`,
  `eff5-neg-loop-rebound-index-may-overlap` and
  `ref2-neg-bystander-loop-backedge`).
- The sizes are estimates from the lemmas' present lengths: about 100 lines of
  `OwnProofs/Joins.lean` are replaced, the transport of a selection under the
  conversion is new, and 42 guards over 14 fixtures are restated.
- Of the works in progress read on 2026-12-15, #930's branch calls
  `edgeKeepsAgreement`, `capturesKept_of_realizes`,
  `frameAgrees_of_capturesKept` and `enterHolders`, and #927's names
  `EdgeKeepsAgreement`; #916's statements include `HeaderSummaryConverges`,
  which is stated of the analysis the join's functions build, and no branch of
  it was at hand to read. The guards of `OwnershipHeaderTesting.lean`, which
  check the summaries' rounds, are unchanged by the trial (run 49592224675).

### What the work merged

- `Sym` is a source occurrence or a header identity keyed by loop, holder,
  root, the kinds of the steps down to the selector, and endpoint
  (`proof/Whitefoot/Places.lean`), the reading of the key the owner took
  (`identity_reading`). The compiler's key differed then where a variable has
  several alternatives; #1253 gave it this key ("The compiler's headers" below).
- `passInput` and `nextSummaries` convert, before the join, the entering
  holders and each backedge's state of every variable `reboundAt` names
  (`Holder.atHeader`, `AState.atHeader`); the join's functions and their
  lemmas are as they were (`proof/Whitefoot/References.lean`).
- `CapturesKept` relates the valuations before and after a step by
  `CapturesCarried` for the first frame of a strand and for a frame a call
  leaves waiting, and keeps every symbol of a frame waiting before and after
  (`proof/Whitefoot/Realizes.lean`). For a valid holder the loop may rebind,
  if some valuation makes its description select what it holds, the arrival
  valuation does. For every other valid holder all symbols of every location
  keep their values (`Loc.syms`), including a cover's anchor and suffix.
  `EdgeKeepsAgreement` takes both
  valuations and that relation; its proof carries a rebound holder's witness
  through the valuation `headerVal`, which gives each identity the value of the
  symbol at its position (`locHolds_atHeader`), and every other holder's by the
  kept symbols (`Transfer.agrees` in `proof/Whitefoot/OwnProofs/Joins.lean`).
- The fixtures' run harness gives a head's identities, on a frame's arrival,
  the first values below 5 under which a rebound variable's description
  selects what it holds, where it does not already, and checks the three
  clauses of `CapturesKept` (`arriveSyms`, `capturesMoved` in
  `proof/Fixtures/Lowering.lean`). A check of one step reads occurrences as
  their own numbers and identities as the run values them (`ownAt`).
- The fixtures that built a cover from two alternatives differing only in
  symbols now differ in shape with the run's values unchanged: a rebinding
  through the variable itself (`rangeThroughCover`, `sliceAfterShortening`,
  `sliceArgument`); in `staleTarget` the second rebinding is
  `x = &arr[1..3][0..2]`, since the plan's `x = &x^[1..3]` would re-slice
  `arr[1..3]` past its length in the third iteration; in `coveredElement` the
  two formations are in the two rings of a value of the new fixture type
  `RingPair`, so that the head's cover is anchored at the root and reaches the
  second ring's head word. Their facts state the first round's bound of the
  head's path over the identities (`headRange`), and `coveredWrites`, whose
  node ends with `cur = &a[0..2]`, states the backedge's bound of that path.
  The guards that read a cover by its literal anchor in `staleTarget` read a
  cover under `arr` with the target identity (`ownCover`).
- Two programs of `Fixtures/OwnershipTargets.lean`, which merged beside this
  work (#1140), held a cover of `arr` from `x = &arr[0..2]` and
  `x = &arr[1..3]` alone. `freshTarget` and `joinedTarget` now rebind `x` to
  `arr[1..3][0..2]` there, as `staleTarget` does, so the head's cover is
  anchored at `arr[ι0..ι1]`, which the run values at `x`'s selection on
  arrival. `joinedTarget`'s first formation of `y` is `arr[0].0` in place of
  `arr[2].0`: under that anchor, `arr[0..2]` in the first iteration,
  `arr[2].0` lies under no anchor of `y`'s cover, and the program witnesses a
  location that selects the reference and reads below no target only if one
  does. Every guard of the file keeps its expected value, the counts of the
  table in "Block D's part 5c" among them.
- `EdgeKeepsSharing`, then open for part 5c2, had one valuation on both sides of
  the edge, for every valuation, and so was false at a head under the
  identities: on `recaptured`'s backedge, the state leaving the node holds
  `r` at `x[10]` with the valuation giving 10 the value 1, both premises hold,
  and with the identity `ι` of `r`'s description `x[ι]` given 0 no location
  selects `x[1]` under any map (read from the definitions, from the review).
  It now takes the valuations before and after the edge and `CapturesCarried`,
  as `EdgeKeepsAgreement` does, and concludes under the valuation after. The
  harness's check of it (`edgeSharing`) reads the state leaving the node under
  the frame's valuation for the step and the state reached under the
  valuation at the next machine.
- Preserving only the anchor's symbols would suffice for `locHolds` but
  would miss the suffix that `Loc.readsBelow` reads from a target. On edge
  6 to 7 of `ringWithin`, `x` selects a ring of length 2 and `y = &x^[0].0`
  names symbol 0 only in its suffix. The empty suffix of `x` fixes their
  shared target to that ring. Changing just symbol 0 to 2 on arrival makes
  `formationStep` fail its bound. `ringSuffixMoved` in
  `proof/Fixtures/OwnershipTargets.lean` checks that the valuation premise
  excludes this change and that the same edge with its original valuation
  keeps sharing. The accompanying Lean example derives equality of the
  subscript's values directly from `CapturesCarried` for this cover.

### The compiler's headers (#1253)

Question: does the compiler give the verdicts REF-1 and this model give where
a loop header describes a holder with several alternatives? The programs below
are tests of `compiler/src/semantic/tests/references.rs` and
`compiler/src/driver/draft_rules/tests.rs`, first run on the compiler before
the change (runs 51046857547 and 51051406630), and four of them are cases of the draft's
ledger (`tests/conformance/next/ledger/t6.jsonl`, `ref2-*-loop-*`). Three
differences were found and are gone from the compiler.

- The key. The compiler numbered a holder's alternatives, so `xs[1].b` and
  `xs[2].b` had two identities, and `xs[1].b` had another identity after an
  alternative of `ys` than before it. Joined with `xs[k].a`, the cover was
  `xs.**` in place of `xs[_].**`, and a write through the holder ended a
  reference to `xs`'s measure in one order of an `if`'s arms and not in the
  other. The key is now the model's. The draft's REF-1 states it, where
  "distinguished by loop, holder, path and endpoint" left "path" open. This
  model needed no change (`sharedEntry` in
  `proof/Fixtures/OwnershipHeaderTesting.lean`).
- The entry. What entered a header was seeded as it came: an entering cover
  kept its sender's target and suffix, and two covers of one root stood side
  by side, until some rebinding changed the description. The compiler accepted
  a program in which the write through `x` may replace what `q` names
  (`enteringProjection`). A header now forms one description per root from
  what enters it in each visit, and joins what its rebindings added.
- The contributions. The compiler joined every rebinding on a continuing path,
  also one that a later rebinding of the same holder replaces before the
  backedge. `set x = &y; set x = &e^;` with `y` local to the body then made
  the header name `y`, and a write through `x` was refused with SET-1. The
  model reads what the backedges deliver (`replacedRebinding`), and the
  compiler now joins only a rebinding with a path to the header on which the
  holder is not rebound again.

One difference is left, in the model: it keeps several entering covers of one
root apart, where REF-1 gives a root one description and the compiler joins
them (`entering_covers_of_one_root_join_whether_or_not_the_walk_restarts`).

### What a header's cover forgets (#1253)

A cover at a header belongs to the receiving holder and has no suffix [REF-1].
So a holder that enters an inner loop below another holder's target loses its
relation to that target, although each iteration keeps it:

```wf
fn probe(e: &Pair, z: &Part) -> result: u64 writes(e), writes(z) {
  let total = 0_u64;
  let q = &e^.left;
  for (i in 0_u64..2_u64) {
    if i == 0_u64 {
      set q = &e^.right;
      continue;
    }
    let x = &q^.inner;
    for (j in 0_u64..2_u64) {
      set x^ = box_new::<u64>(value: 5_u64);
      set total = q^.tag;
      set x = &z^.inner;
    }
  }
  return total;
}
```

`Part` is a struct of `inner: Box<u64>` and `tag: u64`, and `Pair` one of
`left: Part` and `right: Part`. The outer header describes `q` as `e^.**`. The
write through `x` reaches `q^.inner` or `z^.inner`, never a proper prefix of
the place `q` names, but the inner header describes `x` as `e^.**` with `x`'s
own target, so the write ends `q` and the read of `q^.tag` is refused with
REF-2. The draft refuses it by the sentence above. The compiler and the model
refuse it as well
(`a_projection_rebound_in_an_inner_loop_ends_the_outer_reference`, and
`enteringProjection` entered below `q`'s target alone).

On 2026-12-22 the owner chose to leave REF-1 as it is and to record the loss
here. The other option let a projection keep its suffix below an outer
holder's target. It accepts such programs, and changes how the draft, the
compiler and the model pass a holder's identity.

## Realization for several strands (#1221): what the reading found

Read on main at `f1b778535` (2026-12-15), before any change of the relation.
Each line says how it was confirmed. The design that follows from it is a
proposal until its work merges.

**Where the relation is one-strand.** `controlMatches` (`Realizes.lean`)
admits `goto`, `scopeExit`, `call`, `ret` and the creation of a shared object
and refuses every other control, so no realized step starts or joins a strand
or begins an atomic statement; `reached_shape` (`OwnProofs/Common.lean`)
derives one strand in mode `run` from that. `Ev` (`Ownership.lean`) has no
event for a start, a join, an atomic statement's begin or end, or a further
handle. `AllAgree` and `FramesAgree` already speak of every strand; what is
one-strand is the relation, `RunningFrame` (mode `run` only) and the proofs.
`reached_shape` is used at eight places (`Calls.lean`, `Handles.lean`,
`ReleaseOwners.lean` twice, `RowCreate.lean`, `RowNext.lean` twice,
`WalkOrder.lean`). `HandleCount.lean`, `TerminalHandles.lean`,
`ReleaseOwners.lean`, `RowNext.lean` and `RowCreate.lean` also build on
`m.strands = [st]`, an empty `redirect` and an empty `holding` (`Plain`,
`Clean`, `NoRedirect`, `admitted_ne`). Confirmed by reading and `grep`.

**`OtherStepsAgree` is proved only because no such step exists.**
`otherStepsAgree` (`OwnProofs/Calls.lean`) closes its goal from
`reached_shape`: under the present relation no step is one of the others. A
relation that admits starts, joins and atomic statements makes it a statement
about real steps: the step of a strand in mode `joining` or `atomic`, a
strand's last return, and what a step of one strand leaves of another
strand's frames. Confirmed by reading.

**The rows of the first concurrent case realize no chapter-7 program.**
`firstCaseCode` runs the construct table's rows (`Rows.lean`), and
`RealizesProgram` refuses them whatever program is named, for reasons that
have nothing to do with strands:

1. The counted loop's first row writes the bindings `%lower@[1]` and
   `%upper@[1]` (`Rows.lean`, `for_stmt`; the return rows write `%ret`, a
   result `%result`). `accessesMatch` asks each access of a step to be at a
   place a location of its node's accesses selects, a location of a binding
   comes only from an event that names the binding, and `namesFormed` refuses
   a program whose events name a binding that begins with `%` or `$`.
   Confirmed by a run and by reading: a temporary fixture printed the rows of
   one execution of `firstCaseCode` (commit `b9630b094`, the fast check's
   run 49531525571), and the row at `main[1]/0` makes the accesses
   `w %lower@[1], w %upper@[1], w index@[1, 0]` and ends with `goto`.
2. A return whose scope has releases writes its value to `%ret`, ends with
   `scopeExit [] rel` and returns from a later row (`returnRest`), while
   `controlMatches` asks a `scopeExit` control to carry the roots its node's
   scope exit ends, and a node's return follows its scope exits. By reading.
3. `set p = e` is one write and `goto`; `Ev.assign` over a live place of a
   type with drop is `Target.displaces`, whose accesses read the old value
   into `$old k` and release it. By reading.
4. `firstCaseParams` creates the shared object with the walk
   `Owned.handles` and releases with a stand-in (`prm.release`);
   `CreationsWalkTheirType` asks for `releaseWalk tc t` as a function. By
   reading.

No code other than the fixtures' lowering (`Fixtures/Lowering.lean`) has been
shown to realize a program, and no theorem states `RealizesProgram` of any
code. (Since #1224 one does, of the fixtures' lowering of the first case's
transcription: `OwnFixture.firstAtomic_realizes`, in the section
"Realization for several strands (#1224)" below.) Bringing the construct table's rows and the relation together is work
of its own, which a whole program proved through parts L2 and L4 (#1222) and
the delivery of the interface (#762) meet too.

**The state root reads the handle again.** `rootSel` gives `SRoot.state h`
the state of the object the binding `h` holds at the moment of the reading,
while [SHARE-2] says the statement reads its handle once, when it begins, that
the handle forms no path through the binding, and that the binding's root
leaves scope when the block ends. The rows agree with the rule: the begin row
reads the handle and writes the binder a reference to the object's state
(`Rows.lean`, `atomic_stmt`). In the model a block that moves or reassigns
the handle's place would leave the binder's reference valid by the analysis
(`rootsApart` separates a binding from a state) and false at the frame
(`locHolds`); `staticRel.rootIs` ends no reference rooted at a state when
anything leaves scope (the fixture `stateOutlives`); and `Body.placeTy` gives
a state no type, so `callsTyped` refuses every formation there. No run meets
this today, since no realized step holds an object (`admitted_ne`). Reading
the root from the statement's binder (the reference it holds) gives the
rule's meaning, a type (the binder's declared one) and a scope (the
binder's). By reading.

**Steps that no row governs.** A strand in mode `joining` or `atomic` steps
without a row, its frame staying at the node whose row set the mode. The
frame invariant then has to hold of a frame past its node's row and before
the node's successor: a join node whose only event is the join, and an atomic
begin node that only reads the handle and binds the reference, leave the
entry state's agreement in place while the strand waits. The join's step
writes each joined strand's result to its destination, so the invariant needs
that a completed strand's result fits its function's result type; the step at
which an atomic statement takes effect needs that the state of a shared
object no strand holds fits its state type, for which the type cells need the
state type of a handle type (part L3's `stateStepTys` has it). A step of one
strand keeps another strand's frames in agreement only if no reference or
destination of one strand's frames selects storage another strand writes:
part L12's `ReferencesStayInContext` and `RowsStayLocalIn` (block I, #827)
with `FrameWrites` and `FrameRecords` (#1197). By reading.

## Realization for several strands (#1221): starts and joins

Built by #1221, the first of three items the owner split the work into (the
others: a further handle and atomic statements; the relation of the
transcribed first case as a theorem). Each line says how it was confirmed.

**What the relation now admits.** `Ev` has a start (`start f args dest`,
owned arguments only, `dest` the binding of a binding statement), a join of
every strand the activation started (`join`) and the join of one binding
(`joinOne x`), which binds `x` as `init` would (`References.lean`, `evStep`).
`controlMatches` admits `.start`, `.join` and `.joinOne` at a node whose last
event is the matching event (`Realizes.lean`); `callArgsMatch` checks a
start's argument values against the callee's parameter types; `evTyped`
asks a started function's parameters to be own-mode and its result to be the
destination's declared type, or to have drop where there is none;
`resultsLandDead` asks a `joinOne`'s binding to be dead or primitive; and
`nodeFormed` asks a join to be its node's only event (`Ev.standsAlone`), as a
transfer is. The step clause of `RealizesProgram` adds
`joinsTakeUnboundStarts`: a step that ends with `.join` joins no strand whose
result goes to a binding, since the join's step writes each joined result to
the binding its strand names (`joinResults`) and the analysis holds that
binding dead. By the build of the library.

**The shape of a realized run.** `Strands.reached_strands`
(`OwnProofs/Strands.lean`) proves `StrandsShape` of every machine a realized
run reaches, by `reaches_invariant`: distinct strand identities; every strand
redirects nothing, reaches through no other strand's atomic statement and
holds no object; its frames are at nodes and a completed strand has none; it
runs rows, or waits at a join node for the strands its join names, going on
at a successor in the same function, a join of every strand naming none whose
result goes to a binding and a join of one binding naming the one strand
whose result goes there; and every strand a frame started and has not joined,
and every strand a waiting strand joins, is a strand of the machine whose
result, where it goes to a binding of the frame's activation, fits the type
that binding is declared with (`ResultFits`): while the strand runs, the
function it began with has that result type, and once it has completed, the
result it holds fits it (`fitsTy`). The last clause rests on `retFits` at the
started strand's last return and on the start's typing (`evTyped`), and on no
agreement of frames, so it is a clause of the shape and neither a conjunct of
`AllAgree` nor a statement of its own. `reached_shape`, the one strand of a run
of a program that starts and joins no strand (`Program.sequential`), is its
corollary. By the build and the axiom check.

**What stays one-strand.** The proofs that read `m.strands = [st]`
(`Calls.lean`, `Handles.lean`, `HandleCount.lean`, `ReleaseOwners.lean`,
`RowCreate.lean`, `RowNext.lean`, `TerminalHandles.lean`) take
`prog.sequential = true`, and their block statements, all open rows, take it
as a premise; `otherStepsAgree_of_sequential` keeps the old proof of
`OtherStepsAgree`, whose row is open again: it now speaks of the step of a
strand waiting at a join. The compositions `gotoStepAgrees_of_obligations`,
`createStepAgrees_of_obligations` and `releasedExactlyOnce_of_obligations`
give their statement's conclusion for one realized program `R` with
`R.prog.sequential = true`, a premise of that `R`; asked of every realized
program, the premise would hold of none that starts a strand, and nothing
could apply them. `ReleaseWalkOrder` stays proved for every program:
`WalkOrder.lean` splits on the stepping strand's mode, and a joining step
creates no object. `StartStepAgrees` and `JoinStepAgrees` are new open rows,
premises of `framesAgree_of_obligations`. Beyond the eight uses of
`reached_shape` the plan counted, `ReleaseOwners.lean`'s `route` needed the
premise too (it ruled out every control but the five a one-strand step ends
with), and `RowCreate.lean` names `Joins.Resolved` in full, since
`Strands.lean` imports part L12's `FrameStep`, which brings `Kernel.Resolved`
of `OpJudgments.lean` into scope. By the build.

**What the fixtures showed.** `Fixtures/OwnershipStrands.lean` runs
programs through the fixtures' lowering, which now lowers the three events,
and `checkWalk` (`Fixtures/Lowering.lean`) follows every interleaving
(`nextMachines`), judging each strand in its mode (a strand waiting at a join
by its frames' agreement with the state on entry to the join's node) and the
mirror of `StrandsShape` at every machine:

1. Five accepted programs (a bound start joined and used; two whole-statement
   starts joined at the return; a started function that calls another in a
   loop; a bound start whose binding's scope closes before its join; a self
   transfer with a bound start unjoined, joined after the transfer) have no
   finding on any interleaving, and every interleaving ends with status 0.
   The first meets a machine with two strands that have not completed, one
   with a strand waiting at a join, and more than one interleaving.
2. A join node that initializes a binding of a type with release work before
   its join is refused by `nodeFormed`, and accepted by the analysis and
   `callsTyped`; without that condition, the only
   finding of the walk is the waiting strand's frame against its join node's
   entry state. So a join node holds only its join.
3. A bound start of a function whose result has release work, joined only by
   a join of every strand, has the program's form and typing, and is refused
   by `joinsTakeUnboundStarts` and by no other condition of a step;
   without it, the frame disagrees after the joining step, at the node after
   the join, where the binding holds the result the analysis holds dead. The
   strand waiting at that join is the walk's one strand out of the mirror of
   `StrandsShape` (its clause `Joining`), so the mirror reports a machine out
   of shape.
4. A start of a function with a reference parameter is refused by
   `callsTyped`; without it, a frame of the walk disagrees. A lowering whose
   start passes a reference, and one whose join writes another binding, are
   refused by `stepRealizes`; a use of the result before its join by the
   analysis; a join of one binding onto a live binding that is not primitive
   by `resultsLandDead`.
5. `controlMatches` holds of the start control the construct table's row of
   the first case ends with (`main` at `[1, 0, 1]`) and of the join of one
   binding a machine of its execution runs, against a body that transcribes
   the two statements with the table's binding names, and not of the start
   control against a body whose start names another destination. The whole
   `stepRealizes` is not asked of these rows: the hidden bindings fail it for
   other reasons (above, "The rows of the first concurrent case realize no
   chapter-7 program").

Confirmed by the `proof` check, which builds the fixtures and runs their
checks. The walk follows a tree: the fixtures keep each started function, and
the starter's stretch between a start and its join, to a few steps.

## Realization for several strands (#1223): a further handle and atomic statements

Built by #1223, the second of the three items #1221 split the work into. Each
line says how it was confirmed.

**The state root before #1223.** `SRoot.state h` named the binding of a
handle, and every reading of a state-rooted place read that binding again
(`rootSel`, `resolveAccesses`, `selectionReads`, the fixtures' lowering), so a
reference to an object's state followed the handle's binding and not the
object. SHARE-2 says otherwise: an atomic statement reads its handle once, as
it begins, the handle forms no path, and the root is the statement's binding,
which leaves scope with the block. Probe: on main's model at `76a2b11d9`, a
shared handle `h`, `r = &h.state`, then `h` moved into `g`, with the state
given the type `u64` its creation names; the root frame agrees on entry to the
node after the formation and not on entry to the node after the move
(`PROBE2 n2 [(0, true)] n3 [(0, false)] s []`, the `proof` check of the probe
commit `172660a16`, reverted by `dc47b71d8`). The reference still names the
object's state, which the move does not touch; the model lost it because it
read the handle's binding again. The same program on main is accepted by the
analysis and has the program's form, but not its typing, since an object's
state had no type (`callsTyped` false; probe commit `3c9c3d890`).

**What the relation now admits.** `Ev` has a further handle (`handle x h`), an
atomic statement's begin (`atomicBegin x h guard`) and its end
(`atomicEnd x`). `SRoot.state x` names the statement's binding `x`: the begin
binds `x` to `⟨.state x, []⟩` as a formation binds, and the root's selection
reads the reference `x` holds, which the begin's row writes from the handle it
read (`rootSel`, `Places.lean`; `evStep`, `References.lean`).
`staticRel.rootIs` ends a reference rooted at the state when `x` leaves scope,
and the end ends every reference rooted at it, `x` included, by an `.other`
invalidation: the statement's access ends there, and the object's life may end
with it where the statement held its last handle [SHARE-3, EXEC-2].
`TypeCells.state` gives a handle type's state type; `evTyped` asks a
creation's value to be of it, a further handle's binding to be of the shared
handle's type and the statement's binding to be declared with the state type,
`LawfulCells` unchanged. `Body.atomicsFormed` asks no written place to be
rooted at a state, no event but the begin to bind a statement's binding, and
the construct table's order: the end alone in its node, each successor the one
scope exit that ends the binding, which no other node ends
(`Rows.lean`: phase 7 completes, phase 8's edge ends the binding).
`controlMatches` admits `.share`, `.atomicBegin` and `.atomicEnd` against
those events, a share and a begin naming the object the handle they read
holds, the begin's binding holding the reference to its whole state; the
begin's write of the binding is a reference record `refBindsMatch` takes
(`atomicBindMatches`). The guard's reads are steps of the statement in mode
`atomic`, which the relation leaves to part L12's guard rules, as the steps of
a strand waiting at a join are left to `OtherStepsAgree`. By the build.

**The frame invariant's type of a state.** `stackRootTy` takes the store and
types `Root.state o` with the declared type of an atomic binding of a frame of
the stack that holds `.ref ⟨.state o, []⟩`. A program that runs no atomic
statement has no such binding, so its types do not depend on the store
(`stackRootTy_store`), and the one-strand proofs convert between the stores
they judge in. By the build.

**The shape.** `StrandShape` allows a strand to hold one object, and to wait
in mode `atomic` at a node whose last event begins a statement, holding
nothing, going on at a successor. A step in mode `atomic` keeps the strand
waiting or takes effect: it then holds the object and runs rows at the
statement's next point (`atomic_strands`). `reached_strands` stays proved for
every realized run. By the build and the axiom check.

**What stays open.** `ShareStepAgrees`, `AtomicBeginStepAgrees` and
`AtomicEndStepAgrees` are new open rows, premises of
`framesAgree_of_obligations`. `OtherStepsAgree` now also speaks of the steps of
a strand whose statement has begun and not taken effect.

**A starting call's handles.** `RowsKeepHandles` compares the handles a
row's store holds, with those its control carries, against the handles before
the row (`Control.carriedHandles`, `OwnStatements.lean`), and #1221 left a
starting call's arguments out of what a control carries. The first case's
start of `wait_until_set` moves its handle into the started strand, and the
walk reported `RowsKeepHandles` at that start (`proof` check of `81880ee4a`);
`carriedHandles` now counts a starting call's arguments as a call's, and the
finding is gone (`proof` check of `6c277b281`). No proof read the start's
case: the count's proofs rule out every control a sequential run does not
take.

**What the fixtures showed.** `Fixtures/OwnershipAtomic.lean`, with the
lowering's rows for the three events and `checkWalk` judging a strand whose
statement has begun and not taken effect by its frames' agreement with the
state on entry to the begin's node (`FrameAgrees atomic`):

1. The first case, transcribed in the construct table's order with the
   table's binding names, is accepted, has the program's form and typing,
   and has no finding on any interleaving, each ending with status 0. The walk
   meets a machine with a strand waiting at an atomic statement, one with two
   strands that have not completed and one with a strand holding the object,
   along more than one interleaving.
2. The state root's witness, a block that moves its handle into another
   binding and then writes the state through its binding, is accepted with no
   finding.
3. A begin's node that also initializes a binding of a type with release work
   is refused by `nodeFormed`, and accepted otherwise; the walk's only
   findings are the waiting strand's (`FrameAgrees atomic`). So a begin
   stands alone in its node.
4. An end followed by another event before its binding's scope exit, and the
   binding's scope exit before the end, are refused by `atomicsFormed`; so is
   a formation into the statement's binding, and a formation whose place is
   written rooted at a state.
5. A lowering whose further handle writes another binding is refused by
   `stepRealizes` at that node.
6. A statement's binding declared with another type than the state's, and a
   creation whose value is not of its handle's state type, are refused by
   `callsTyped`, and accepted and formed otherwise; without the typing, the
   walk reports a frame finding.
7. A reference formed to the state in the block and used after the binding's
   scope exit is refused by the analysis at the use.
8. A block that passes its handle to a function that releases it, so that the
   statement holds the object's last handle and its end ends the object's life
   before the binding leaves scope, is accepted with no finding. With the
   end's invalidation dropped (the end then ends no reference), the walk
   reports the frame's disagreement on entry to the binding's scope exit, the
   node after the end, and `StaticValidityIsRefValid` of the binding there:
   the analysis still holds the binding's reference valid while the state it
   names has been released (`proof` check of the probe commit `321c19a66`,
   reverted by `a9d564e4e`). So the end's invalidation is what keeps the
   frame in agreement between the end and the scope exit.
9. `controlMatches` holds of the further handle, the begin, the end and the
   binding's scope exit the construct table's rows of the first case end with
   (`main` at `[1, 0, 0]`, `[1, 0, 2]`, phase 7 and phase 8), against the
   transcription, and not of the further handle against a body whose further
   handle binds another name.

**Statements closed on every path.** The form as first written judged the end
only by the scope exit after it, so two programs met every decidable premise
of the relation and still had walks that were not clean (`proof` check of
`e24e5b737`, run 49647975972, `Fixtures/OwnershipAtomicTesting.lean`): an end
naming a reference variable other than the open statement's binding, after
which the machine had completed the statement and released the object while
the analysis held the open statement's binding valid; and a callee that
returned with its statement begun, after which its caller's statement on the
object never took effect (no strand has a step). SHARE-3 completes the
statement whose block ends, SHARE-2 ends the binding's scope on every edge
that ends the block, and the construct table gives no code for an edge that
leaves the block before its end (`leavingAtomic`). `Body.atomicsClosed` now
asks, in one pass in source order, that a begin be reached with no statement
open, an end with its own statement open, and a return or a transfer with
none open, and that the edges meeting at a node, forward or back, leave one
statement open. Both programs are refused by it alone, being accepted and
typed with walks that are not clean; so are a statement begun inside another,
an arm that ends the statement joining one that does not, and a backedge that
leaves a statement open at its loop's head, each refused by its own part of
the pass; a block with a branch and a loop inside it walks clean.

The transcription's assignments end their node with a scope exit that leaves
no scope, which releases the value the assignment displaced, as every fixture
of chapter 7 writes an assignment; without it, `stepRealizes` refuses the
node, since its control leaves the displaced value's release undone
(`proof` check of `81880ee4a`). Confirmed by the `proof` check of
`6c277b281`.

## Realization for several strands (#1224): the first case's instance theorem

The third of the three items #1221 split the work into: a theorem that the
first case's transcription, lowered by the fixtures' lowering
(`OwnFixture.firstAtomic`, `Fixtures/OwnershipAtomic.lean`), realizes its
program (`RealizesProgram`) under every environment, and a proved ownership
statement applied to it. The step clause of the relation speaks of every
machine an execution reaches, so the kernel walks every interleaving
(`walk`, `Walk.lean`) with a test at each machine that every running frame's
step realizes its node.

### The kernel's cost: question and criterion, written before measuring

- **Question.** Can the kernel check the walk of `firstAtomic`, testing at
  each machine that no strand reads the environment or is stuck (`checked`),
  that the run records its trace, and that each running frame's step realizes
  its node (`stepRealizes`, `joinsTakeUnboundStarts`), within the cost a proof
  build can carry on every run?
- **Comparison.** A temporary probe counts natively the machines the walk
  passes under the empty environment with every order open and its longest
  execution, and evaluates the walk natively. Where the count is at most
  20 000 machines and the native walk is true, it times the kernel's check of
  the walk (`decide +kernel`) and of the program's decidable premises by
  elaborating each and reading the clock around it, as the relay probe of
  [FIRST-CASE.md](../places-and-progress/FIRST-CASE.md) did. One run of the
  `proof` check reports the numbers; the probe is removed after it.
- **Criterion.** Over 20 000 machines, the kernel is not run: that counts as
  over the criterion, and the work stops to ask the owner, since a
  precomputed analysis lessens the work at each machine, not the number of
  machines. With the kernel's check of the walk at most 60 s, the kernel walk
  is taken. Over 60 s, the test reads the analysis through a table computed
  once, and the probe runs again; still over, the work stops to ask the owner.

### The kernel's cost: what the probes gave

Each number is from one `proof` check of a probe commit, the probe removed
after it ran.

- **Native.** The walk passes 4765 machines and its longest execution takes
  33 steps; the native walk with the full test is true, and false with 33
  steps (commit `0bc961e31`, run 49677928407; `b11f191b9`, run 49677925745).
- **Decidable premises.** The kernel checks the program's decidable premises
  in 501 ms and the absence of a valid reference variable a loop rebinds in
  333 ms (commit `1ea624b48`, run 49677027805).
- **The whole walk.** The kernel's check of the walk with the full test
  stopped at the build's memory limit of about 13.9 GB (commit `0185aa2b0`,
  run 49675711468). With no test at any machine it took 46.6 s (commit
  `b11f191b9`); with `checked`, the record of the trace and no race at each
  end, the memory limit again (commit `0bc961e31`).
- **The analysis read from a table.** The lowering's rows and the test then
  read the states on entry to the nodes from a literal list
  (`Lowered.ins`, `nodeAtIns`), which the kernel checks against the analysis
  once; the walk with the full test (`envFree` in place of `checked`) still
  stopped at the memory limit (commit `d9e654308`, run 49679955731).
- **Subtrees.** At depth 16 the walk splits into 102 subtrees of at most 154
  machines, 4574 machines together (commit `7cfd46cce`, run 49681704464).
  The kernel checks the largest in 739 ms with no test, 3213 ms with
  `envFree`, the record of the trace and no race at each end, and 3764 ms with
  the realization added, within the memory limit. The realization is about a
  seventh of the test's cost; the environment and race tests are most of it.
- **Decision by the criterion.** The kernel's check of the whole walk is over
  the criterion with the table as well, so the work asks the owner how to
  carry the cost. At the subtree's rate, about 24 ms a machine, the whole walk
  would take the kernel about 115 s split into subtrees (an estimate, not
  measured).

**What the realization compares.** A lowering whose root writes 3 to the
shared state where the transcription writes 1 walks true with the full test
(same run): `stepRealizes` judges the places, the accesses, the fit of what a
step leaves and the control, not which value of a type a literal gives, so a
control of the test must break one of those. A lowering whose further handle
is written to another binding walks true without the realization and false
with it, in five machines.

### The analysis table: question and criterion, written before measuring

The walk is split into subtree theorems (the owner's answer to the question
of the walk's cost, option 1). The lowering's rows and the test read the
states on entry to the nodes from a literal table checked against the
analysis once (`Lowered.ins`), which no measurement has yet shown to save
anything, and which widens the generic bridge with a table and a premise.

- **Question.** Does reading the table in place of the analysis make the
  kernel's check of a subtree's walk faster?
- **Comparison.** In one file and one process, the kernel checks the walk of
  the largest subtree at depth 16 (154 machines) with the full test four
  times, alternating the lowering with its table and the same lowering with
  no table (`ins := []`, so that the rows and the test read the analysis),
  each timed by reading the clock around its elaboration. One run of the
  `proof` check reports the four times; the probe is removed after it.
- **Criterion.** The table stays only if the mean of its two times is at
  least 10% below the mean of the two without it. Otherwise the table, its
  check and the bridge's table parameter are removed, and the bridge reads the
  analysis.

### The analysis table: what the probe gave

The kernel's check of the largest subtree with the full test took 4646 ms and
4838 ms with the table and 8470 ms and 8306 ms reading the analysis, in that
alternating order (commit `b1210ee35`, run 49684686468): the table's mean,
4742 ms, is 43% below the analysis's, 8388 ms. By the criterion the table
stays: the lowering's rows and the test read `Lowered.ins`, which
`firstAtomic_insAgree` checks against the analysis once, and the generic
bridge takes the table with the premise that it is the analysis's (`hins`).

### The walk as it is checked

- `WalkSplit.lean` (`Whitefoot`) holds the generic split. `walkTop` walks a
  machine to a depth as `walk` does with nothing carried, and at that depth
  asks only that the path of successor indices that reached the machine be
  in a list. `walk_of_split_at` gives the whole walk from a true top and a
  true walk (`walkAt`) of the machine each listed path names (`machineAt`),
  with the steps left. `pathsAt` computes the paths at a depth; nothing rests
  on it, since the top asks every path it meets to be listed.
- `Fixtures/OwnershipAtomicRealizesWalk.lean` lists the 102 paths at depth 16
  (`firstAtomicFrontier`, computed natively by `lit%`) and defines the
  subtree walks of the 18 steps left. `OwnershipAtomicRealizesWalk1.lean` to
  `OwnershipAtomicRealizesWalk6.lean` hold 17 subtree theorems each, by
  `decide +kernel`, one after another in each file (`Elab.async false`), and
  import none of each other, so the build checks the six side by side.
  `OwnershipAtomicRealizes.lean` checks the top (`firstAtomic_top`), joins
  the subtrees (`firstAtomic_subtrees`) and gives `firstAtomic_walk`.
- A guard shows that the top is false with the list's last path removed, so
  the top reads the list.
- `WalkRealizes.lean` holds the bridge from such a walk to `RealizesProgram`
  (`realizes_of_walk`) and to `RunPremises` (`runPremises_of_walk`);
  `firstAtomic_realizes` and `firstAtomic_releaseWalkOrder` apply them.
- The control: the lowering `handleElsewhere`, whose further handle at node
  (0,3) is written to `cell`'s binding, walks true with the test
  `envFree && m.record` and false with `realizedAt`; the walk of `firstAtomic`
  is false at 33 steps.

All of it built in the table probe's run (`b1210ee35`, run 49684686468),
where the only error was that probe's report.

### The walk's kernel time: what the probe gave

A last probe (commit `a8aeaa1ee`, run 49685903553, removed by `77853ae84`)
had the kernel check the top and the 102 subtree theorems one after another
in one process, timing each by reading the clock around its elaboration. The
six files of subtree theorems were left out of that build, so nothing ran
beside the probe.

- The top took 6221 ms.
- The 102 subtrees took 118 050 ms in all, the longest 3368 ms.
- The first three files' 17 subtrees each took 17 294, 20 000 and 18 814 ms.
  The log's tail, which is all a failed job shows, ends there.

So the whole walk costs the kernel about 124 s of one processor, against the
estimate of about 115 s above. Each file takes about a sixth of that, so the
build's wall time grows by less than the sum where processors are free for
the six side by side (inferred from the files' independence, not measured).

### The proof check's time

GitHub's step times for the `proof` job of the fast workflow on this work's
commits:

| Commit | Run | `proof` step | Job |
|---|---|---|---|
| `77853ae84`, the probes removed | 49685908712 | 235 s | 274 s |
| `773676006`, main merged | 49687179506 | 252 s | 293 s |
| `990ead0b8`, main merged again | 49690133253 | 364 s | 398 s |
| `fcefc386a`, main's part L6 merged, the bridge carried over it | 49699142053 | 223 s | 261 s |

Each of these restores the Lake build main last kept and rebuilds the
modules changed since, this work's and main's alike. Between `773676006` and
`990ead0b8`, only main's merge changed anything (7 files of `proof/`); why
the step grew by 112 s is not known.

Main's part L6 (`863a62d5e`) gave the machine the host's steps, among them
its termination of an execution, and removed the lemma that carried a walk
under the empty environment to every environment: a walk under another
environment may also take the host's termination, which the empty
environment names none of. The bridge now reads `reaches_empty` (`WalkSafe.lean`): every
machine an execution reaches is one the walk reaches or the host's
termination of one. A frame runs only where the execution has not ended
(`walk_live_node`), and the termination keeps the record of the trace
(`terminate_record`) and adds at most its own event, which is no access, so
the realization, the record and the race freedom hold at every machine as
before. The walk itself, its 102 subtrees and its 34 steps, did not change:
under the empty environment the host neither terminates nor produces an
outcome for a strand `envFree` admits. The check of the merge before this
change (run 49697859618) rebuilt 447 of 506 modules, as a wide build held to
the row of `proof-build`, and failed at the removed lemma. The times of the stages inside the step, which `.github/time-budgets.txt`
holds to its rows (`proof-build-cached`, `proof-build-cached-wide` and
`proof-build`), are only in the job's log, which GitHub gives only to a user
with administrator rights on the repository, and this work's tools have
none. The check before the merge runs `proof.yml` and judges each stage
against its row; a stage over its row is put to the owner in the pull
request, and this work leaves the table as it is.

