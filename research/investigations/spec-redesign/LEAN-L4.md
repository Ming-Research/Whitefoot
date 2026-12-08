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
| F | 819, 929, 930 and 931, as "Block F's parts" below gives; item 928 delivers the block to item 814 | `Calls.lean` and one file per part | `SuspendedFramesAgree`, `CallEntryAgrees`, `ReturnAgrees`, `OtherStepsAgree`, `WritesUnderRow`, `EffectCover`, `CallAliasing` | as "Block F's parts" gives; `EffectCover` reads each function's declared row (`Body.row`) and `CallAliasing` each call's written paths, both through `RealizesProgram`'s premises `rowsCover` and `writesFromRows`, part L6's (item 494) |
| G | 820 | `Consequences.lean` | `ConsumedNotReused`, `ValidReferenceExists`, `HeaderSummaryCovers`, `StaticValidityIsRefValid`, `ResolveAgreesWithConcretize`, `NoHoleObserved`, `RangeLenIsDifference`, `NoReferenceInValues`, `ReleaseFixedPerEdge`, `ReleaseWalkOrder` | `FramesAgree` and B's |
| H | 821 | `Handles.lean` | `ReleasedExactlyOnce` | `FramesAgree` and E's |
| Z | 814 | a closing file of its own | `FramesAgree`, then every statement above unconditionally | all of the above |

The premises have no cycle. The three statements other blocks take from D, E
and F (`RowEventsAgree`, `EdgeKeepsAgreement`, `SuspendedFramesAgree`) take
nothing from D, E or F but `WritesUnderRow`, which takes nothing from them.
Item 814 proves B, C, `WritesUnderRow` and those three first, then the step
obligations, then `FramesAgree` by `framesAgree_of_obligations`, then G, H,
`EffectCover` and `CallAliasing`, which take `FramesAgree`.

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
   which conjuncts 3 and 4 read too).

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
resume node, such that each reference `above` holds for its reference
parameter `k`, as the target `k` was passed on entry (`$in k`) or in its
temporary `$arg k`, is `a.below s` for a place `a` that a location of some
reference argument of the call selects now, in the state before the call,
with the type at `s` under `a` (`typeAtPath`) the parameter's type, or its
element type for a range. The parameter's own binding, which an assignment
may rebind [REF-1], is not read. The argument is any of the call's, not the
one at `k`'s position, since a self transfer may pass one parameter's target
on as another's (`exchangeTransfer`). Since a frame records only its resume
point, the call node is searched among the function's nodes.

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

The overlap judgment's question `Query.apart p q`, `judge`'s case for two
different roots that `rootsApart` does not separate, and `Query.holds`' case
are copied from item 494's branch (`work-494-26e0fade` at `c7ca51221`) byte
for byte, following the owner's answer to that item's question
`two-reference-parameters`. Part L6 answers `.apart` at a node of a function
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
which may be one caller's storage. Those are separated only by `.apart`, whose
ground is the function's row: each place its reference parameters' targets
hold is known only along the paths the row names [STATE-6], and every caller
judged those paths, substituted with its arguments, disjoint where one writes
(`refArgsApart`). So the model admits "different roots" of two reference
parameters exactly where the rows make them so, and treats every other pair of
different roots as `rootsApart` does.

### Why block F can keep the invariant

The clause: for a plain call `s` is empty and `callsTyped` gives the
argument's place the parameter's type. A self transfer in `above` passes a
reference on through a `$arg` temporary and its parameter;
`tailArgsFromParams` roots every such argument at `above`'s own reference
parameters, so its target lies under some parameter `j`'s entry target,
which lies under some argument of `g`'s call; `s` grows by the argument's
steps, and `callsTyped` of the tail call, in `above`'s own function, gives the
type at the longer suffix. A callee's write through its parameter then writes
a value of the parameter's type at a part of that type of the caller's
binding, which keeps the binding's fit.

`rowsApartHeld` is established at a call's or an update's step:
`refArgsApart` at the caller's node judged each substituted pair disjoint;
`OverlapSound` of the running caller, whose `.apart` case is `ProvesHolds`,
makes the places the pair selects disjoint; and `callArgsMatch` binds `$in k`
to what argument `k` selects. At a tail call's step the same gives the `$arg`
form, and `entryHeld` carries it to `$in` at the transfer. No frame above
writes a waiting frame's `$in` or `$arg` binding.

It is used to keep a waiting frame `g`'s reached parameters fitting. A write
by a frame above lies under a place of `g`'s call's written paths
(`CallAliasing`); those paths are the callee's substituted `writes` entries
(`writesFromRows`); each lies under a `writes` entry of `g`'s row
(`rowsCover`); and `rowsApartHeld` keeps that entry's places apart from `g`'s
other parameters' entries, so a reached parameter of `g` still fits, or is
under the written entry itself, whose fit the writer keeps. A callee's
reached parameter is reached in its caller, since its substituted entries lie
under the caller's (`rowsCover`): so a callee's entry target holds a value
fitting its type whenever its caller's reached parameter's does, with
`argsHeld` giving the position and `callsTyped` the type.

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
  another valid holder's selection (this conjunct).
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
select (`argsHeld`); `paramUnderParam`'s callee, its row removed so that no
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
selects, does not agree, and agrees with its row removed.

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
  - each reference variable an event of the node binds holds, after the
    step, a reference that one of the locations it is bound to selects in the
    store before the step, and that is exactly what the run-time resolution
    of the place its last binding event forms selects there (`boundRefsHeld`,
    `resolvePlace`, `formedAt`): a step that writes a value in place of the
    reference records none, so `refBindsMatch` alone does not judge it, and a
    loop head's cover selects every place under its anchor and no length, so
    the location alone does not fix the reference;
  - a call's or an update's argument values are owned values that fit their
    parameters' types for its owned arguments, an update's target fitting the
    callee's first parameter, and references its reference arguments'
    locations select, each reference parameter's entry target bound to the
    reference it takes (`callArgsMatch`);
  - a self transfer leaves each reference parameter and its entry target
    holding one reference (`entryHeld`);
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

Five premises of `RealizesProgram` judge the program, as `programArgsApart`
does, and are part L6's to discharge, since they are chapter 9's rules of
calls:

- `callsTyped`: each call passes one argument per parameter, of the
  parameter's mode, a reference argument naming a place of the parameter's
  type or, where the argument forms a range (`RPlace.formsRange`), of its
  element type (`tyAgrees`, TYPE-8); a call's destination
  has the callee's result type; an update's target has the callee's result
  type and first parameter's type, and its other arguments are the callee's
  parameters from the second on; a self-tail call and its transfer name the
  function itself, and the transfer moves every parameter; and a function that
  declares a result returns a value at every return [FN-1, FN-6, FN-10,
  OP-12]. A function that declares none may still return a value, which a call
  with no destination drops. A formation names a place of its reference
  variable's declared type, or, where it forms a range, of the variable's
  element type, as a reference argument does (`tyAgrees`), and each binder a
  selection through a reference binds is declared the payload field's type
  (`evTyped`'s `.formRef`, `.formRange` and `.selectRef`, added by item 820
  for invariant conjunct 6, the owner's answer to its question
  `formation-typed`).
- `tailArgsFromParams`: every reference argument of a self-tail call names, in
  the state before it, only places under the function's own reference
  parameters, FN-10's second condition. The transfer that follows ends the
  storage the activation owns.
- `rowsCover` [EFF-1, EFF-2]: every access location of a node rooted at a
  reference parameter lies under an entry of that parameter, a `writes` entry
  for a write or a consumption; every entry of a callee's row, substituted
  with its argument's path at a call, a self-tail call or an update (whose
  argument `i` is the callee's parameter `i + 1`), lies under an entry of the
  caller's row of the same or a wider category; and an update's target lies
  under a `writes` entry. "Lies under" is judged as the removed `RowCovers`
  judged it: the entry's place is the location's known prefix of its length,
  judged one place.
- `writesFromRows` [EFF-5]: each call's, self-tail call's and update's written
  paths are, as a set, the callee's `writes` entries substituted with their
  arguments' paths. `CallAliasing` reads the written paths, so this is among
  its premises.
- `refArgsApart` [EFF-5]: at each call and update, each `writes` entry of a
  callee's parameter and each entry of another parameter, both substituted
  with their arguments' paths, are judged disjoint by `judge` in the state
  before the event, `.apart` included. Entries one argument supplies are not
  compared. `wholeArgsApart`, a comparison of whole arguments kept in the
  fixtures, refuses `fieldBeside` and `narrowRowDelegate`, which EFF-5
  accepts.

A return carries a value (`Control.ret`'s `Option Owned`): REF-3 makes a
result a value, so no code can be written that returns a reference.

`programFormed` also requires that every binding the analysis holds live on
entry to a node is an own-mode binding the body declares (`nodeFormed`,
`Body.isOwn`). The analysis makes a name live at its initialization whatever
its declaration (`AState.bind`), and invariant conjunct 1 fits only declared
own-mode bindings, so `ConsumedNotReused`'s proof reads this. The construct
table meets it, since a name it binds is one the source declares; no instance
of a live name holding no value was built, since a consumption rooted in a
binding not declared own is refused [OWN-1].

`RunPremises` also takes that the store holds each named constant a body
declares, with a value of its declared type's shape (`constantsHeld`): a path
may be rooted at a named constant [REF-1], and `NoHoleObserved`'s proof reads
the fit of a constant's slots, which no invariant conjunct gives. The
machine's start (`Machine.start`) holds no constant, so the premise holds of a
run of a program whose bodies declare none; it is discharged for the others
by part L1's machine once its start holds the program's constants, the owner's
answer to item 820's question `constant-fit`.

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
| `rangeAsValue`: the formation `view = &values[0..2]` writes the value `0` in place of the range | `RangeLenIsDifference`, and `FramesAgree` through `RowEventsAgree` | a value write records no reference (`RowEvent.ofWrite`), `refBindsMatch` judges only the references recorded, and `fitsIn` judges own-mode bindings only | each reference variable a node binds holds, after the step, a reference one of its locations selects (`boundRefsHeld` in `stepLeaves`) [REF-1], the owner's answer to `bound-reference-written` |
| `ringHeadOne`: `w[a]` on a `Ring<u64>` of `head` 1, stepped as a `Slots<u64>` subscript | `NoHoleObserved` | a subscript step selects by its own type's subscript cell, which need not be the storage's, and the statement spoke of every place a resolution selects | the statement speaks of the subscripts a node's first event names (`resolvePlace`), where the state bounds every subscript and range (`boundedIn`), proves each payload step's variant (`variantsProved`), each step names its storage's type (`stepsTyped`) and no window part is named; invariant conjunct 6 fits what a reference variable selects (`no-hole-scope`, option 2), and `constantsHeld` a constant's (`constant-fit`, option 1) |
| `mistypedFormation`: `r: &u64` formed to `x: Token` | `FramesAgree`, by conjunct 6 | no premise typed a formation, while a call's reference argument was typed | `callsTyped` types `.formRef`, `.formRange` and `.selectRef` (`formation-typed`, option 1) |
| `twoDisplacements`, `twoCovers`: two displacing assignments, or two destructurings each covering field 0, in one node | `ReleaseFixedPerEdge`: the scope exit released one place twice, and `ReleasedExactlyOnce` a value no release reached | the temporaries were named by their kind and field alone, so the second event's overwrote the first's | each temporary is named by its event's index in the node as well (`tempName "old" k`, `coverName k i`) [WIN-4, OWN-13] |
| `rangeThroughCover`, `rangeOutsideCover`: `view = &cur^[0..1]` in a loop where `cur`'s description at the head is the cover `values.**`, writing a range of no element, or of a place under `values` that does not exist | `RangeLenIsDifference`; `RowEventsAgree`, and through it `FramesAgree` and `ValidReferenceExists`: the frame did not agree after the formation | a cover selects every place under its anchor and no length, and `boundRefsHeld` and `refBindMatches` judged a formation by its location alone (`locHolds`) | a reference variable a formation or a selection through a reference binds holds exactly what the run-time resolution of the formed place selects in the store before the step (`boundRefsHeld`, `resolvePlace`, `formedAt`) [REF-1] |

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

Each statement left open needs a lemma none of the blocks has yet:

- `ReleaseWalkOrder`, its first conjunct: only a creation adds a walk
  (`create` in `Objects.lean`), but every case of the step function
  (`stepStrand`, `applyControl`, the members', joins', pending and atomic
  steps) must be shown to keep `m.walks` but at a creation a running frame's
  row ends with, where `CreationsWalkTheirType` gives the walk.
- `RangeLenIsDifference`: the formation binds what `resolvePlace` selects
  (`boundRefsHeld`), so a range over one place has `hi - lo` elements by
  `selStep`; over a range reference's elements, `hi` at most their number
  needs the formation's `rangeRejection` to be none, which gives the state's
  `leLen` fact: a lemma that the events of a node of an accepted program
  reject nothing in the state on entry (`accepted`, `settle`, `runPass`).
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
`proof/Fixtures/OwnershipCounterexamples.lean`. No correction of block F's is
made yet: the last column says what each needs and which block's statement it
is.

| Instance | Statement it breaks | Why | What it needs |
| --- | --- | --- | --- |
| `contentWrite` under a valuation that gives every symbol 0 at one machine | `FramesAgree` at node 4; `SuspendedFramesAgree` reads a waiting frame's valuation at two machines | `Realized.val` is any function of the machine and the frame, and the premises read it only at the node a running frame is at | block D's correction, whose branch has instances of the same defect (`heldIndex`, `staleCapture`); block F needs of it that a frame that takes no step keeps its valuation |
| `shadowedEntry`: `f(p)` declares a reference variable named `entryName "p"` and binds it to its local | `FramesAgree`: `f`'s frame at node 2 and, by `argsHeld`, `main`'s | a body's names are any strings, and `rootSel` reads `.refParam p` from the binding of that name | a premise: the names a body declares are distinct, each name an event names is declared, and none is a name the machine gives a binding (`entryName`, `tempName`, `copyPlace`) |
| `wrongRefVar` (removed): `r: &Box<u64>` bound to `&x` with `x: u64`, then `f(r^)`, which writes a box through `p^` | `FramesAgree`: `f`'s frame at its entry, then `main`'s | no premise typed a formation | corrected by item 820: `callsTyped` types a formation (`evTyped`), and `mistypedFormation` is its section |
| `lenRef`: `f(&w.len)`, and `f` writes 1 through it | `FramesAgree`: `main`'s frame after the call | [TYPE-2]'s third condition, no place through a measure written as a target or passed where the callee's row writes it, is no premise | a premise of that condition, over the resolved places of an assignment's target, an update's target and a reference argument at a parameter the callee's row writes; a row's own path may name a descriptor word (`RowStep.measure`), which a window operation below it writes |
| `headWrite`: `r = &w[0]` on a full ring, then `w.head = 1` | `FramesAgree` at node 3, by block D's `RowEventsAgree` | as above | as above |
| `vacantArg`: `f(&w[1])` on a window of length 1 and capacity 2 | `FramesAgree` at `f`'s entry, by `CallEntryAgrees` | [OP-4]'s bound of a subscript is no premise where a reference is formed, as an argument included | a premise that the places a node forms references to are bounded and typed step by step; block D's branch has the same defect at a formation (`pastLen`) |
| `unreachedBelow`: `f(&e, &e.0[1])`, `f`'s row writes `p^` only, and `f` assigns `e`'s other variant | `FramesAgree`, by `argsHeld`, at `main`'s frame while `f` runs | `argsHeld` speaks of every reference parameter, and `fitsIn` of those the row reaches | the clause on what a waiting frame passed speaks of the parameters the row reaches (below) |
| `updateUnderRef`: `s = &x`, then `set x = f(move x)` | `FramesAgree` and `StaticValidityIsRefValid`, by block D's `RowEventsAgree` at the update's node | the analysis keeps a reference at an update's target [OP-12], and the machine's step consumes the target, which ends the reference by the trace [REF-2] | OP-12 says the update's effect is a write of its target, with no program point between the old value's entry and the commit, and `programArgsApart` keeps every other argument apart from the target; so the reference is kept, and what departs is the record of a consumption of the target, or `refValid`'s reading of it |
| `updateWhole`: `bump(&o)` with body `set r^ = keep(move r^)` | `FramesAgree`, at `bump`'s frame while `keep` runs and after it returns | as `updateUnderRef`: the reference ended by the trace is the parameter `r` itself, whose target is the update's target | as `updateUnderRef`; the analysis cannot be what changes, since ending `r` at an update of `r^` would refuse every use of the parameter after it |
| `constRef`: `f(&C)` with `C` a named constant and `f`'s row `reads(p^)` | `CallEntryAgrees`: `f`'s frame at its entry (conjunct 4) | the machine's start binds no constant (`Machine.start`), so the place `p` was passed holds no value; `constantsHeld` is a conjunct of `RunPremises` at the last machine only, and a step obligation takes `Reached`, which does not have it | the premise that the store holds the program's constants, stated of the start's store, where the machine's start will bind them, in `Reached` and `RunPremises`, with a lemma that it then holds at every machine the run reaches; a constant admits no write (`Access.admitted`), so no premise is needed for a write of one |
| `constLocal`: `r = &C`, then a read of `r^.0` | block D's `RowEventsAgree`: `main`'s frame after the formation (conjunct 6, `heldFits`) | as `constRef`; "Why blocks D, E and F can keep conjunct 6" above gives the fit of a constant from `constantsHeld`, which `RowEventsAgree` cannot read | as `constRef` |
| `backwardSucc`: node 5 goes on at node 2 by its `succ` | `FramesAgree` at node 2, by block E's `EdgeKeepsAgreement` | `preds` joins only the predecessors before a node | block E's correction, whose branch probes the same defect |

### What block F's statements need beyond the instances

Read from the definitions, not run, unless a check is named.

`SuspendedFramesAgree` has no hypothesis that the running frame agrees. Its
proof reads the running frame's entry targets: that each holds an owned
value, so that the places its row's entries select lie under them, and that
its entries are apart (`rowsApartHeld`). Every use has it, from `AllAgree`,
so the statement takes `R.FrameAgreesAt m f []`.

`EffectCover` and `CallAliasing` are false of a machine whose frames do not
agree: a parameter's entry binding that selects nothing covers no write. They
take `FramesAgree` as a premise, as block G's statements do. Block F proves
the cover as a lemma whose hypothesis is the running frame's agreement at
that machine, which `SuspendedFramesAgree` uses, so no proof reads
`FramesAgree` to prove an obligation. The lemma needs none of block B's
statements: `underRow`'s `.same` compares a row's path, whose steps are
fields, payloads and the referent step, with a prefix of the same length of
the written location, and two such paths judged one place are the same steps.

`argsHeld` says each entry target of the frame above lies under a place some
reference argument of the call selects now. That is too much for a parameter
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
2. Protection. No such place is a proper prefix of a place a reference the
   waiting frame holds valid selects, or covers a range's base
   (`protectHeld`). A call gives it from the judgment that ended the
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
constant is checked on no run: `typedChecks` as committed answers false at
one (`constLocal`), and the conjunct will answer true.

The judgment that a write may be a proper prefix of a reference's place
(`mayProperPrefix`) has no statement of its soundness: that where it answers
no, no place the write selects is a proper prefix of a place the reference
selects. Block D needs it for a row's own writes and block F for a call's
written paths; block B's `ContentWriteKeepsValidity` is the other direction.

### Block F's parts

Block F is several thousand lines of Lean by item 819's count of its lemmas,
an estimate, and its statements were false as written at five places (the
table above). It is proved in four parts, each an item: part 1 first; part 2
once part 1 has merged; parts 3 and 4, together, once part 1 and the other
blocks' corrections of the shared definitions have merged (the invariant's
clauses of items 815 and 821, item 820's having merged; item 817's `CapturesKept`, its clause on
what a transfer writes, its bound in `locHolds` and its ending of the
references below a binding an event initializes; and a correction of
`updateUnderRef`). A part reads a part that has merged through its lemmas,
and one written beside it only through its statement as a premise.

| Part | File | What it does | Premises it may take |
| --- | --- | --- | --- |
| 1 (item 819) | `Realizes.lean`, `OwnStatements.lean`, `OwnProofs/Interface.lean`, `OwnProofs/Calls.lean` | the five corrections: a premise on a body's names, a premise that no program writes a measure [TYPE-2], the constants premise stated of the start's store and read by every step obligation (`Reached`), the clause for waiting frames (cover, protection, liveness) in place of `argsHeld`, and the typed-position conjunct of `frameAgrees`; the running frame's agreement as a hypothesis of `SuspendedFramesAgree`; `FramesAgree` as a premise of `EffectCover` and `CallAliasing`; the statement `WritesUnderRow`; and `OtherStepsAgree` | none |
| 2, the cover (item 929) | `OwnProofs/Cover.lean` | `WritesUnderRow`: at a machine whose running frame agrees, each write of its step outside its activation lies under a place a `writes` entry of its row selects below an entry target; and `EffectCover` from it | `EffectCover` takes `FramesAgree` |
| 3, calls and returns (item 930) | `OwnProofs/CallSteps.lean` | `CallEntryAgrees` and `ReturnAgrees` | D's `RowEventsAgree`, E's `EdgeKeepsAgreement`, `SuspendedFramesAgree`, B's `OverlapSound`, and the soundness of `mayProperPrefix` for a call's written paths |
| 4, the waiting frames (item 931) | `OwnProofs/Waiting.lean` | `SuspendedFramesAgree` and `CallAliasing` | `WritesUnderRow`, D's `RowEventsAgree`, B's; `CallAliasing` takes `FramesAgree` |

Part 2. A write access of a realized step is at a place one of its node's
locations selects (`accessesMatch`), every such location rooted at a
reference parameter lies under a `writes` entry of the row (`rowsCover`,
`underRow`), and a location rooted at a reference parameter is selected from
the parameter's entry binding (`rootSel`), which the premise on names keeps
the body from binding again. What it needs: that the places an extended place
selects lie under those its prefix selects, where the entry target holds an
owned value, which the frame's agreement gives for a parameter the row
reaches; and that two paths of fields, payloads and descriptor words judged
one place are the same steps, so that it takes no statement of block B. The
second is read from `stepJudge` and has no proof yet: if it fails, part 2
takes `SameOrDisjointSound`.

Part 3. At a call, the caller's frame after its row's events agrees with the
state after its node but at the destination (`RowEventsAgree`), and so with
the state at the node it resumes at (`EdgeKeepsAgreement`); the frames below
it stay in agreement (`SuspendedFramesAgree`). The callee's frame agrees with
its entry state: its activation is new, so it has no binding but its
parameters and their entry bindings (a lemma that a strand's activation
counter is above every activation the store holds); an owned argument fits
its parameter's type (`callArgsMatch`); a reference argument selects, within
its bounds (`locHolds`), a place that holds a value of the parameter's type
at a typed position, from the caller's fit, `callsTyped` and the typed
positions of the caller's own references, or, rooted at a named constant,
from the constants premise and `callsTyped`, which also gives each reference
parameter's own holder its fit (conjunct 6); the entries are apart
(`refArgsApart`, `OverlapSound`). The clause for the caller as a waiting
frame: cover from `callArgsMatch`, `writesFromRows` and `rowsCover`;
liveness from the analysis refusing an argument rooted at a binding it holds
dead, and `programArgsApart` keeping a consumed argument apart from the
others; protection from `callStep` having ended every reference a written
path may be a proper prefix of, which needs that judgment's soundness. A
return ends the callee's activation, whose scope end ends no reference of a
lower frame (their targets are not rooted in it), and writes the result,
which fits the destination's type (`retFits`, `callsTyped`), into the
destination the waiting frame agreed but at.

Part 4. A write of the running frame outside its activation lies under one of
its `writes` entries' places (`WritesUnderRow`), which lies, frame by frame
down the stack, in a waiting frame's activation or under one of that frame's
own `writes` entries' places (cover). So for each waiting frame: no reference
it holds valid has the write as a proper prefix of its place, and its trace
keeps it valid (protection); the write is into no binding it holds dead
(liveness); and each of its values that contains the written place keeps its
type's shape, since the place is the part of the writer's parameter's type in
that value (typed positions) and the writer's entry target holds a value of
that type after the step (`RowEventsAgree`), which needs a lemma that
replacing a typed part of a value of a type's shape by a value of the part's
type's shape keeps the shape (over `fitsF`). A self transfer of the running
frame gives its entry bindings the references of its argument temporaries,
which the clause already speaks of. `CallAliasing` then reads the cover at
the first waiting frame against the call's written paths, selected in the
current store, which the frame's unchanged bindings and valuation
(`CapturesKept`) and the premise on measures keep selecting the places they
selected at the call.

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
