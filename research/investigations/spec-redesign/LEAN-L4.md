# Part L4 of the Lean model: the blocks of its proofs and the frame invariant

Item 492 (L4) models chapter 7 of `spec/next/kernel-spec.md`, places,
ownership, release and references, and states its 21 statements in
`proof/Whitefoot/OwnStatements.lean`. Item 506 split their proofs into nine
blocks, one item each, and did the first: it corrected the statements and
the realization relation where a one-step instance showed them false, wrote
the lemmas the blocks share, stated the invariant thirteen statements rest on
(`FramesAgree`) and proved it from one obligation per kind of step. This note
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
| A | 506 | `Store.lean`, `Common.lean`, `Interface.lean` | the shared lemmas; `framesAgree_of_obligations` | none |
| B | 815 | `Overlap.lean` | `OverlapSound`, `SameOrDisjointSound`, `CoverSound`, `ContentWriteKeepsValidity`, `WindowPartsSound` | none |
| C | 816 | `Static.lean` | `HeaderSummaryConverges`, `ReleaseTraversalTerminates`, `NodropNeverReleased` | none |
| D | 817 | `RowSteps.lean` | `RowEventsAgree`, `GotoStepAgrees`, `CreateStepAgrees` | B's; `GotoStepAgrees` also `RowEventsAgree`, E's `EdgeKeepsAgreement` and F's `SuspendedFramesAgree` |
| E | 818 | `Joins.lean` | `StartAgrees`, `EdgeKeepsAgreement`, `ScopeExitStepAgrees`, `OwedStepAgrees` | B's and C's; `ScopeExitStepAgrees` also D's `RowEventsAgree` and F's `SuspendedFramesAgree` |
| F | 819 | `Calls.lean` | `SuspendedFramesAgree`, `CallEntryAgrees`, `ReturnAgrees`, `OtherStepsAgree`, `EffectCover`, `CallAliasing` | `CallEntryAgrees` and `ReturnAgrees` D's `RowEventsAgree` and E's `EdgeKeepsAgreement`; `SuspendedFramesAgree` `EffectCover`; `CallAliasing` part L6's statement that a function's effect rows cover its body's accesses (item 494) |
| G | 820 | `Consequences.lean` | `ConsumedNotReused`, `ValidReferenceExists`, `HeaderSummaryCovers`, `StaticValidityIsRefValid`, `ResolveAgreesWithConcretize`, `NoHoleObserved`, `RangeLenIsDifference`, `NoReferenceInValues`, `ReleaseFixedPerEdge`, `ReleaseWalkOrder` | `FramesAgree` and B's |
| H | 821 | `Handles.lean` | `ReleasedExactlyOnce` | `FramesAgree` and E's |
| Z | 814 | a closing file of its own | `FramesAgree`, then every statement above unconditionally | all of the above |

The premises have no cycle. The three statements other blocks take from D, E
and F (`RowEventsAgree`, `EdgeKeepsAgreement`, `SuspendedFramesAgree`) take
nothing from D, E or F but `EffectCover`, which takes nothing from them. Item
814 proves B, C, `EffectCover` and those three first, then the step
obligations, then `FramesAgree` by `framesAgree_of_obligations`, then G and H.

A block that finds a statement it shares with another block wrong commits, in
its own work, the instance in `proof/Fixtures/OwnershipCounterexamples.lean`
with the same form as the sections there, makes the smallest correction,
records it under "Corrections before the proofs" below, and asks the owner in
a question, since the other blocks prove against the statement it changes. A
defect of a rule of `spec/next/` itself is amended there as a draft rule is.

## The frame invariant

`frameAgrees` (`OwnProofs/Interface.lean`) says that one frame of an activation
agrees with the analysis's state at its node: each own-mode binding the state
holds live holds a value that fits its declared type (`fitsTy`); each
reference variable the state holds valid holds a reference that one of its
locations selects in the store (`locHolds`), to places that exist, valid by
the trace (`refValid`); and each argument temporary of a guaranteed self
transfer that holds a reference holds one to places that exist. A frame
waiting on a call is judged against the state on entry to the node it resumes
at, the binding the call's result goes to exempt (`Frame.destName`).
`FramesAgree` says that on every machine of a realized run whose execution has
not ended, every frame of every strand agrees.

`framesAgree_of_obligations` proves `FramesAgree` from eight obligations by
induction on the run (`reaches_invariant`). A step is a step the strand owes
after a scope exit (`OwedStepAgrees`), a row step that ends with one of the
five controls a realized step can end with (`goto`, `scopeExit`, `call`,
`ret`, the creation of a shared object), or any other step
(`OtherStepsAgree`); the start is `StartAgrees`. Lean checks that the cases
are every step: a row step's control is one of the five
(`stepRealizes_realizable`).

A realized run has one strand. `controlMatches` admits only the five
controls, so no step starts, joins or overlaps a context, and none reaches a
host or atomic statement. `OtherStepsAgree` is about the steps a realized run
does not take, or a step of a strand with no frame or a row that is not
defined, which gives no machine; F's "other strands" says nothing more until
a work extends `controlMatches` to the controls of chapters 11 and 12.

The invariant is checked on runs before it is proved: `checkRun`
(`proof/Fixtures/Lowering.lean`, `stackChecks`) checks `frameAgrees` at every
step of every transcribed accepted run of `proof/Fixtures/OwnershipCases.lean`,
of every frame of the strand, and two `#guard`s there check a frame that
agrees and the same frame with its reference rewritten to a place its
location does not select, which does not. The counterexample of a struct
written as `()` reports the invariant broken at the next node.

## What the code of a program owes: the interface to part L2

`RealizesProgram` (`proof/Whitefoot/Realizes.lean`) is what part L2's
construct table must give of the code it lowers a program to, and what the
statements read of code:

- each step of a running frame makes its node's accesses and ends with its
  node's control (`stepActs`), and leaves what its node gives (`stepLeaves`):
  - every reference it writes into a whole root is a binding of the step's
    own activation and is one of three: a reference variable an event of the
    node binds, which a location the variable is bound to selects in the
    store before the step; a self-tail call's argument temporary, which a
    location of the call's reference argument selects; or a value the step
    read or consumed, written unchanged (`refBindsMatch`);
  - a call's or an update's argument values are owned values for its owned
    arguments and references its reference arguments' locations select
    (`callArgsMatch`);
  - after the step each own-mode binding live in the state after the node
    holds a value that fits its type, the binding the node's control writes
    later exempt, and so does each place a reference parameter selects
    (`fitsAfter`);
- every creation carries the derived walk of its type as a function
  (`CreationsWalkTheirType`), which the fixtures' lowering is proved to meet
  (`lowering_creationsWalkTheirType` in `proof/Fixtures/LoweringWalks.lean`,
  through `RowFinishes`: every control a row can finish with);
- the entry takes no parameter (`entryTakesNothing`).

A return carries a value (`Control.ret`'s `Option Owned`): REF-3 makes a
result a value, so no code can be written that returns a reference.

## Corrections before the proofs

Each section of `proof/Fixtures/OwnershipCounterexamples.lean` holds one
accepted program and code that departs from the transcribed lowering at one
point (`Lowered.patch`), whose run met every hypothesis of a statement as
first written at one step while its conclusion failed: the `#guard`s check the
decidable hypotheses and the failing conclusion, and each section's comment
argues the rest. On commit `1943b61b3`, before any correction, the `proof`
check ran every section's `#guard`s green (GitHub Actions run 47975197421).
The run that has ended (`returnsMoved`) was found after the corrections: its
guards check the hypotheses as first written directly, at the machine the run
ends with (the frame at its node, its step realizing the node, the binding
live by the judgment and holding no value), and that the execution has ended,
which `RunningFrame` now excludes.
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
| `entryParam`: the entry takes a parameter | `ConsumedNotReused` | `Machine.start` binds nothing, so the parameter the judgment holds live held no value | `RealizesProgram` takes an entry with no parameter (`entryTakesNothing`); an entry that takes arguments [PROG-3] is covered once the machine's start binds them |
| `returnsMoved`: the frame the ending return leaves behind | `ConsumedNotReused` | the return that ends the execution leaves its frame at the return's node, where the judgment holds the moved binding live | a running frame is one of an execution that has not ended (`RunningFrame`) |
| `narrowWalk`: a creation's walk equal to the derived walk at the created value only | `ReleaseWalkOrder` | `controlMatches` compared the walk at one value | `CreationsWalkTheirType`, a conjunct of `RealizesProgram` [STOR-3] |
| `ringFrame`: ring offsets `0` and `cap`, ranges `[0,1)` and `[cap,cap+1)`, and offsets below a `len` past the capacity | `OverlapSound` | the slot map `(head + i) mod cap` sends an offset past `len` to the slot of an offset below it, and the judgment separates on order facts alone | `OverlapSound` takes lawful subscript cells (`LawfulSubscripts`, the form of part L3's `SlotMapInjective`) and speaks of places whose subscripts and ranges the state bounds by their bases' `len` (`boundedIn`) through storage of WIN-1's shape (`shapedAlong`) |

`boundedIn` excludes a place with a segment step: a segment's extent comes
from `TypeCells.segmentExtent`, and neither the cells nor part L3 state that
the extents of distinct segment indices are disjoint and below `len`, so
`OverlapSound` says nothing of segments until a work gives that a statement
and a premise of the same form.

`SameOrDisjointSound` is unchanged: its conclusion is that each pair of
selected places is equal or does not overlap, and two offsets the slot map
sends to one slot select one place, so the wrapping instance meets it.

## The shared lemmas

`OwnProofs/Store.lean`: what a whole-root write (`Store.setRoot`), the
beginning of an activation and a row's execution (`own_execRow_extends`,
`own_execRow_finishes` with `RowFinishes`) do;
part L7's `RelProofs.lean` has the reads (`rel_get?_owned`,
`rel_get?_of_root`, `rel_placeExists_of_get`). `OwnProofs/Common.lean`: the
induction over a run (`reaches_invariant`), the controls a realized step ends
with, the parts of a realized step (`stepRealizes_ok`), the step clause at a
running frame (`realizes_at`) and the analysis's state at a node
(`Realized.stateAt_of`, `Realized.outAt_of`).
