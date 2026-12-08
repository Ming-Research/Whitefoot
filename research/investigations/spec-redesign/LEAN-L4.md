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
agrees with the analysis's state at its node, but at a list of places,
`holes`:

1. each own-mode binding the state holds live holds a value that fits its
   declared type (`fitsTy`);
2. each reference variable the state holds valid holds a reference that one
   of its locations selects in the store (`locHolds`), to places that exist,
   valid by the trace (`refValid`);
3. each argument temporary `$arg i` of a self-tail call holds an owned value
   that fits parameter `i`'s type, or a reference to places holding values
   that fit the parameter's referent or element type;
4. each reference parameter the state holds valid selects a place, or
   elements, holding values that fit its referent or element type.

Conjuncts 1, 3 and 4 are `fitsIn` (`proof/Whitefoot/Realizes.lean`), which a
realized step's `fitsAfter` also reads. A check at a place `q` reads the holes
at or under `q` as paths relative to it (`exemptUnder`) and judges the value
by `fitsTyExcept`: the part at a hole may hold anything or nothing, and every
other part is still judged, so a sibling of a pending target that does not
fit fails. A place under a hole is accepted whole.

The holes of a frame are the destinations of every frame above it in its
strand (`Frame.dest`): the places their returns write, a call's destination
binding or an update's target, which hold no value until then. In
`RowEventsAgree` and `SuspendedFramesAgree` the running step's control's
pending place (`Control.pendingDest`) is one too. `StackAgrees` and
`SuspendedAgree` thread the list down the stack, so the frame that owns an
update's target is exempt at it however many frames above it the update runs.

A waiting frame `g` also holds what the frame `above` it was passed
(`ArgsHeldAt`, `argsHeld`): `g`'s function has a node whose last event calls
`above`'s function, or updates through it, and whose step goes on at `g`'s
resume node, such that each reference `above` holds in its reference
parameter at position `k`, or in its temporary `$arg k`, is `a.below s` for a
place `a` that a location of the caller's reference argument at `k` selects
now, in the state before the call, with the type at `s` under `a`
(`typeAtPath`) the parameter's type, or its element type for a range. An
update's argument `i` is its callee's parameter `i + 1`. Since a frame records
only its resume point, the call node is searched among the function's nodes.

Why block F can keep the clause, and the fit of the caller's bindings across
a callee's writes: for a plain call `s` is empty and `callsTyped` gives the
argument's place the parameter's type. A self transfer in `above` passes a
reference on through a `$arg` temporary and its parameter; `tailArgsFromParams`
roots every such argument at `above`'s own reference parameters, so the new
target is under the old one, `s` grows by the argument's steps, and
`callsTyped` of the tail call, in `above`'s own function, gives the type at
the new suffix. A callee's write through its parameter then writes a value of
the parameter's type at a part of that type of the caller's binding, which
keeps the binding's fit.

`FramesAgree` says that on every machine of a realized run whose execution
has not ended, every frame of every strand agrees.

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
(`proof/Fixtures/Lowering.lean`, `stackChecks`) checks `frameAgrees` and
`argsHeld` at every step of every transcribed accepted run of
`proof/Fixtures/OwnershipCases.lean`, of every frame of the strand. The
accepted case `updateThroughParam` runs an update through a reference
parameter, consuming its target, so that three frames are on the stack while
the target holds no value. `#guard`s there check a frame that agrees and the
same frame with a state that breaks one conjunct, which does not: a reference
rewritten to a place its location does not select (2); an owned `$arg`
rewritten to a value its parameter's type does not take (3); a caller's
binding a reference parameter selects rewritten to another shape (4); a
callee's range parameter rewritten to a place its caller's argument does not
select (`argsHeld`); and, while `updateThroughParam`'s update runs, a value of
another shape at the pending target, which every frame still agrees with,
against one at its sibling, which breaks `bump`'s frame and `main`'s. The
counterexample of a struct written as `()` reports the invariant broken at the
next node.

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
  - a call's or an update's argument values are owned values that fit their
    parameters' types for its owned arguments, an update's target fitting the
    callee's first parameter, and references its reference arguments'
    locations select (`callArgsMatch`);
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
- the entry takes no parameter (`entryTakesNothing`).

Two premises of `RealizesProgram` judge the program, as `programArgsApart`
does, and are part L6's to discharge, since they are chapter 9's rules of
calls:

- `callsTyped`: each call passes one argument per parameter, of the
  parameter's mode, a reference argument naming a place of the parameter's
  type or, for a range, of its element type (`tyAgrees`); a call's destination
  has the callee's result type; an update's target has the callee's result
  type and first parameter's type, and its other arguments are the callee's
  parameters from the second on; a self-tail call and its transfer name the
  function itself, and the transfer moves every parameter; and a function that
  declares a result returns a value at every return [FN-1, FN-6, FN-10,
  OP-12]. A function that declares none may still return a value, which a call
  with no destination drops.
- `tailArgsFromParams`: every reference argument of a self-tail call names, in
  the state before it, only places under the function's own reference
  parameters, FN-10's second condition. The transfer that follows ends the
  storage the activation owns.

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
`ownArgThroughTail` up to the transfer realizes its node, and after the
release of `x` the frame at the transfer's node does not agree; only the step
after the transfer, which leaves `r` selecting the released place, does not
realize its node. The obligations prove the invariant one step at a time, so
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
| `entryParam`: the entry takes a parameter | `ConsumedNotReused` | `Machine.start` binds nothing, so the parameter the judgment holds live held no value | `RealizesProgram` takes an entry with no parameter (`entryTakesNothing`); an entry that takes arguments [PROG-3] is covered once the machine's start binds them |
| `returnsMoved`: the frame the ending return leaves behind | `ConsumedNotReused` | the return that ends the execution leaves its frame at the return's node, where the judgment holds the moved binding live | a running frame is one of an execution that has not ended (`RunningFrame`) |
| `narrowWalk`: a creation's walk equal to the derived walk at the created value only | `ReleaseWalkOrder` | `controlMatches` compared the walk at one value | `CreationsWalkTheirType`, a conjunct of `RealizesProgram` [STOR-3] |
| `ringFrame`: ring offsets `0` and `cap`, ranges `[0,1)` and `[cap,cap+1)`, and offsets below a `len` past the capacity | `OverlapSound` | the slot map `(head + i) mod cap` sends an offset past `len` to the slot of an offset below it, and the judgment separates on order facts alone | `OverlapSound` takes lawful subscript cells (`LawfulSubscripts`, the form of part L3's `SlotMapInjective`) and speaks of places whose subscripts and ranges the state bounds by their bases' `len` (`boundedIn`) through storage of WIN-1's shape (`shapedAlong`) |

| Instance | Statement it broke | Why | Correction |
| --- | --- | --- | --- |
| `retNone`: a callee's row returns nothing where its node returns a `Token` | `ConsumedNotReused` | `controlMatches` accepted a return whatever it carried | a return carries a value exactly where its node's does (`controlMatches`), of the declared result type (`retFits`), and a call's destination has the callee's result type (`callsTyped`) |
| `holeArg`: a call passes a window with a vacant slot below `len` | `NoHoleObserved` | `argsMatch` asked of an owned argument only that it is owned | an owned argument fits its parameter's type (`callArgsMatch`) |
| `misfitTailArg`: a self-tail call writes a `u64` to the temporary of a `Box<u64>` parameter | none as first written, which refused the transfer after it; the invariant's clause on temporaries at the transfer's node | a temporary has no declaration, so no clause judged its value where the tail call writes it | `fitsAfter` reads the temporaries against the parameters (`fitsIn`) |
| `wrongRefType`: `&x` with `x: Token` passed for `r: &u64` | `CallEntryAgrees`, as the invariant is now written | nothing typed a reference argument | `callsTyped` |
| `ownArgThroughTail`: a self-tail call passes `&x` of its own local, which its scope exit releases | none as first written; the invariant at the transfer's node, after the release of `x`, every step before it realized | FN-10's second condition was in no premise, and a released root still exists, so the read through `r` is not defined while `ValidReferenceExists` holds | `tailArgsFromParams` |
| `headMovedInLoop`: `r = &w[0]` on a ring, then a loop that sets `w` to a ring of another `head` | `HeaderSummaryCovers` | the statement spoke of every holder, and one the loop's body ended still holds the slot it was formed with | the statement speaks of the holders valid at the header, as `ValidReferenceExists` does |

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
